"""Render just the rows used by each four-record dual witness for Lean replay."""

import argparse
import json
from fractions import Fraction
from pathlib import Path
from four_records import CERT, FEATURE, ROOT, box_rows, bounds_at, child_boxes

DEST = (
    Path(__file__).resolve().parents[1]
    / "SubadditiveProphet"
    / "Verification"
    / "FourRecordData.lean"
)
SOURCE_DEST = DEST.with_name("FourRecordSources.lean")


def active_leaves(box, node):
    if isinstance(node, list):
        k, left, right = node
        a, b = child_boxes(box, k)
        yield from active_leaves(a, left)
        yield from active_leaves(b, right)
    else:
        rows = box_rows(box)
        for p in node["at"]:
            rows.extend(bounds_at(box, [Fraction(n, 1024) for n in p]))
        yield [(w, rows[i]) for i, w in node["weights"]]


def lean_rat(q):
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator}/{q.denominator})"


def vector(values):
    return "![" + ", ".join(map(str, values)) + "]"


def certificate_sources(box, node):
    if isinstance(node, list):
        k, left, right = node
        a, b = child_boxes(box, k)
        yield from certificate_sources(a, left)
        yield from certificate_sources(b, right)
        return
    descriptions = [f".pairOrder {j} 0" for j in range(1, 6)]
    descriptions.extend(f".pairOrder {j} 1" for j in (2, 3, 4))
    for j, ((lo, hi), feature) in enumerate(zip(box, FEATURE)):
        if lo > min(feature):
            descriptions.append(f".boxLower {j}")
        if hi < max(feature):
            descriptions.append(f".boxUpper {j}")
    assert len(descriptions) == len(box_rows(box))
    # Modest outward slack on the common scaling keeps the rational
    # threshold weights easy to certify against exponentials in Lean.
    shrink = Fraction(999999, 1000000)
    for raw_point in node["at"]:
        point = "⟨" + vector(raw_point) + "⟩"
        _, (weight, layer, choice) = bounds_at(box, [Fraction(n, 1024) for n in raw_point], describe=True)
        layer_strings = [
            "⟨{" + ", ".join(map(str, types)) + "}, " + lean_rat(increment * shrink) + "⟩"
            for types, increment in layer
        ]
        layers = "[" + ", ".join(layer_strings) + "]"
        weights = vector(lean_rat(w * shrink) for w in weight)
        choices = vector(f"⟨{j}, {'true' if chord else 'false'}⟩" for j, chord in choice)
        descriptions.extend((f".budgetLayer {point} {weights} {layers}",
                             f".budgetFixed {point} {choices}", f".nearHit {point}"))
    yield [descriptions[i] for i, _ in node["weights"]]


def render_sources():
    names = []
    lines = [
        "import SubadditiveProphet.Budgets.FourRowSource",
        "",
        "/-! Supporting-line descriptors for the four-record certificate. -/",
        "namespace SubadditiveProphet.Verification",
        "open Budgets.FourRecords",
        "",
    ]
    for i, rows in enumerate(certificate_sources(ROOT, json.loads(CERT.read_text()))):
        name = f"sources{i}"
        names.append(name)
        lines.append(f"private def {name} : List RowSource := [")
        lines.append(",\n".join("  " + row for row in rows) + "]")
    lines.extend(("", "def fourRecordSources : List (List RowSource) := [",
                  ",\n".join("  " + ", ".join(names[i:i+10]) for i in range(0, len(names), 10)) + "]",
                  "", "end SubadditiveProphet.Verification", ""))
    return "\n".join(lines)


def render():
    tree = json.loads(CERT.read_text())
    text = [
        "import SubadditiveProphet.Budgets.BoxTree",
        "import SubadditiveProphet.Separation",
        "",
        "/-! Generated from the four-record split tree by search/export_lean.py. -/",
        "namespace SubadditiveProphet.Verification",
        "open Separation Budgets.Interval",
        "",
    ]
    names = []
    for i, leaf in enumerate(active_leaves(ROOT, tree)):
        name = f"leaf{i}"
        names.append(name)
        text.append(f"private def {name} : Certificate := [")
        text.append(
            ",\n".join(f'  ({w}, [{", ".join(map(str,row))}])' for w, row in leaf) + "]"
        )
    leaf_names = iter(names)

    def render_tree(node):
        if isinstance(node, list):
            k, left, right = node
            return f".split {k} ({render_tree(left)}) ({render_tree(right)})"
        return f".leaf {next(leaf_names)}"

    text += [
        "",
        "def fourRecordLeaves : List Certificate := [",
        ",\n".join(
            "  " + ", ".join(names[i : i + 10]) for i in range(0, len(names), 10)
        )
        + "]",
        "",
        "def fourRecordRoot (j : Fin 11) : Box :=",
        "  ⟨0, if j.val < 6 then 1 else if j.val < 10 then 2 else 3⟩",
        "",
        "def fourRecordTree : BoxTree 11 Certificate :=",
        "  " + render_tree(tree),
        "",
        "set_option maxRecDepth 10000 in",
        "theorem fourRecordTree_certificates :",
        "    (fourRecordTree.leaves fourRecordRoot).map Prod.snd = fourRecordLeaves := rfl",
        "",
        "theorem fourRecordTree_covers (p : Fin 11 → ℝ) (hp : ∀ j, (fourRecordRoot j).Contains (p j)) :",
        "    ∃ R C, (R,C) ∈ fourRecordTree.leaves fourRecordRoot ∧ C ∈ fourRecordLeaves ∧",
        "      ∀ j, (R j).Contains (p j) := by",
        "  obtain ⟨R,C,hRC,hC⟩ := BoxTree.exists_covering_leaf fourRecordTree fourRecordRoot p hp",
        "  refine ⟨R,C,hRC,?_,hC⟩",
        "  rw [← fourRecordTree_certificates]",
        "  exact List.mem_map.mpr ⟨(R,C),hRC,rfl⟩",
        "",
        "set_option maxRecDepth 10000 in",
        "set_option maxHeartbeats 0 in",
        "theorem fourRecordLeaves_pass : fourRecordLeaves.all passes = true := by decide +kernel",
        "",
        "theorem fourRecordLeaves_exclude {C : Certificate} (h : C ∈ fourRecordLeaves)",
        "    (p : Fin 15 → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :",
        "    ¬ ∀ z ∈ C, rowValue p z.2 ≤ 0 :=",
        "  excludes C (List.all_eq_true.mp fourRecordLeaves_pass C h) p hp hs",
        "",
        "end SubadditiveProphet.Verification",
        "",
    ]
    return "\n".join(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        if DEST.read_text() != render() or SOURCE_DEST.read_text() != render_sources():
            raise SystemExit("Lean certificate data differs from the split tree")
        print("Lean rows agree with the independently reconstructed bounds.")
    else:
        DEST.write_text(render())
        SOURCE_DEST.write_text(render_sources())
