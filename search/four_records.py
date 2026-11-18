"""Generate and replay rational separating certificates for the four-record bound.

Each row represents an affine lower bound, evaluated at the fifteen simplex
vertices. A hypothetical counterexample makes every row nonpositive. A leaf
contains nonnegative integer row multipliers with strictly positive weighted
sum at each of the vertices.
"""

from fractions import Fraction as F
from itertools import combinations, product
import argparse
import json
from pathlib import Path
from constants import G, H, I, U, Z, beta, c, ell, r
from intervals import SCALE
from verify_early_rebates import jmax

PART = [
    p
    for p in product(range(4), repeat=4)
    if p[0] == 0 and all(p[i] <= max(p[:i]) + 1 for i in range(1, 4))
]
SUB = [s for n in (2, 3, 4) for s in combinations(range(4), n)]
PAIRS = SUB[:6]
FEATURE = [[len(s) - len({p[i] for i in s}) for p in PART] for s in SUB]
UNAN = [int(len(set(p)) == 1) for p in PART]
ELIG = [
    [
        [
            k
            for k, (a, b) in enumerate(PAIRS)
            if i not in (a, b) and p[a] != p[i] and p[b] != p[i]
        ]
        for i in range(4)
    ]
    for p in PART
]
ROOT = [(F(0), F(len(s) - 1)) for s in SUB]
UNIT = 10**12
BASE = Path(__file__).resolve().parent
CERT = BASE / "four-record-certificate.json"
ZERO = I(0)
ONE = I(1)


def exp_line(n, lo, hi, center, tangent):
    """Coefficients of an affine bound on exp(l-n), avoiding cancellation."""
    if tangent or hi == lo:
        slope = I(center - n).exp()
        return slope * (1 - I(center)), slope
    left, right = I(lo - n).exp(), I(hi - n).exp()
    slope = (right - left) / I(hi - lo)
    return left - I(lo) * slope, slope


def symmetry_rows():
    # 01 has maximal overlap. Among 02,03,12,13 place a largest pair first.
    rows = [[x - y for x, y in zip(FEATURE[k], FEATURE[0])] for k in range(1, 6)]
    return rows + [[x - y for x, y in zip(FEATURE[k], FEATURE[1])] for k in (2, 3, 4)]


def floor_coeff(x):
    return x.lo * UNIT // SCALE


def box_rows(box):
    rows = [[UNIT * x for x in row] for row in symmetry_rows()]
    for (lo, hi), feat in zip(box, FEATURE):
        # Round towards minus infinity when converting to the certificate lattice.
        if lo > min(feat):
            rows.append([int((lo - v) * UNIT // 1) for v in feat])
        if hi < max(feat):
            rows.append([int((v - hi) * UNIT // 1) for v in feat])
    return rows


def bounds_at(box, prob, *, describe=False):
    """Two valid lower rows for this box. prob chooses tangent points only."""

    def mean(v):
        return sum(p * t for p, t in zip(prob, v))

    t = [mean(f) for f in FEATURE]
    for i, (lo, hi) in enumerate(box):
        t[i] = max(lo, min(hi, t[i]))
    x = I(mean(UNAN))
    ex = (-x).exp()
    zx = 2 * r**3 * (1 - ex) - r**4 * (1 - ex**2) / 2
    slope = r**3 * ex * (2 - r * ex)
    const = 4 * (U - c + Z + H - zx + slope * x) + 1 - 4 * r - G
    xc = -4 * (slope + jmax)
    base = [const + xc * a for a in UNAN]
    deleted = [G - 4 * (ell + beta) - 1 for _ in PART]
    for i, s in enumerate(SUB):
        n = len(s)
        a, b_ = exp_line(n, *box[i], t[i], n % 2 == 0)
        sign = (-1) ** n
        for j, v in enumerate(FEATURE[i]):
            y = (a + b_ * v) * sign
            base[j] += y
            deleted[j] += (n - 1) * y
    # Pointwise per-partition premium from the best eligible rival pair.
    # A finite layer-cake sum integrates all positive weight thresholds.
    # A date set of length p has integral of exp(-s) at least r*(exp(p)-1).
    # Use rational lower weights to make the order exact.
    high = [
        min(box[k][1], box[0][1], (box[1][1] if k in (2, 3, 4) else F(1)))
        for k in range(6)
    ]
    weights = [max(0, (ONE - I(h - 1).exp()).lo) for h in high]
    val = [
        sum(max((weights[k] for k in opts), default=0) for opts in pat) for pat in ELIG
    ]
    prev = 0
    prem = [ZERO for _ in PART]
    layers = []
    for threshold in sorted(set(val) - {0}):
        active = [int(v >= threshold) for v in val]
        layers.append(([j for j, flag in enumerate(active) if flag], F(threshold - prev, SCALE)))
        p = I(mean(active))
        slope_ = p.exp()
        coef = I.raw(threshold - prev, threshold - prev) * r**4
        for j, ind in enumerate(active):
            prem[j] += coef * (slope_ * (1 + ind - p) - 1)
        prev = threshold
    row1 = [floor_coeff(a + b_) for a, b_ in zip(base, prem)]
    # For each buyer one can instead fix a rival pair across eligible dates.
    # Lower-bound 1-r exp(h) by its chord on [lo,hi]. Multiplying by
    # integral u over eligible dates admits two affine minorants (McCormick).
    fixed = [ZERO for _ in PART]
    choices = []
    for i in range(4):
        best = None
        for k in range(6):
            if i in PAIRS[k]:
                continue
            active = [int(k in pat[i]) for pat in ELIG]
            p = I(mean(active))
            E = p.exp()
            lo, hi = box[k]
            w0 = 1 - I(hi - 1).exp()
            w1 = 1 - I(lo - 1).exp()
            a, bb = exp_line(1, lo, hi, t[k], False)
            # e^p-1 >= tangent at p; r(e^p-1) is in [0,c].
            for use_chord in (False, True):
                coeff = w1 if use_chord else w0
                vals = [r**4 * coeff * (E * (1 + v - p) - 1) for v in active]
                if use_chord:
                    vals = [
                        v + r**3 * c * (1 - a - bb * h - w1)
                        for v, h in zip(vals, FEATURE[k])
                    ]
                score = sum(int(v.lo) * f for v, f in zip(vals, prob))
                if best is None or score > best[0]:
                    best = (score, vals, k, use_chord)
        choices.append((best[2], best[3]))
        for j, v in enumerate(best[1]):
            fixed[j] += v
    row2 = [floor_coeff(a + b_) for a, b_ in zip(base, fixed)]
    rows = [row1, row2, [floor_coeff(v) for v in deleted]]
    if describe:
        return rows, ([F(w, SCALE) for w in weights], layers, choices)
    return rows


def quantize(p):
    # Any simplex point is valid. Integer masses make replay deterministic.
    a = [max(0, int(round(float(v) * 1024))) for v in p]
    a[max(range(15), key=a.__getitem__)] += 1024 - sum(a)
    return a


def weighted_min(rows, weights):
    return min(sum(w * rows[i][j] for i, w in weights) for j in range(15))


def child_boxes(box, k):
    a, b = box[k]
    mid = (a + b) / 2
    return [box[:k] + [v] + box[k + 1 :] for v in [(a, mid), (mid, b)]]


def generate():
    import numpy as np
    from scipy.optimize import linprog

    stats = [0, 0]

    def node(box, seed, depth):
        rows = box_rows(box)
        points = []
        p = seed
        for _ in range(6):
            if p in points:
                break
            points.append(p)
            rows.extend(bounds_at(box, [F(z, 1024) for z in p]))
            mat = np.array(rows, dtype=float) / UNIT
            # Minimize the largest violated row over the simplex.
            res = linprog(
                [0.0] * 15 + [1.0],
                A_ub=np.c_[mat, -np.ones(len(rows))],
                b_ub=np.zeros(len(rows)),
                A_eq=[[1.0] * 15 + [0.0]],
                b_eq=[1.0],
                bounds=[(0, None)] * 15 + [(None, None)],
                method="highs",
            )
            if not res.success:
                raise RuntimeError(res.message)
            dual = -res.ineqlin.marginals
            if res.fun > 1e-10:
                mult = [
                    [j, int(round(w * 10**11))] for j, w in enumerate(dual) if w > 1e-12
                ]
                if weighted_min(rows, mult) > 0:
                    stats[0] += 1
                    if stats[0] % 1000 == 0:
                        print(f"{stats[0]} certified leaves", flush=True)
                    return {"at": points, "weights": mult}
            p = quantize(res.x[:15])
        # Split where the outer exponential bounds or eligible weights are
        # least precise near the current feasible point.
        pr = [z / 1024 for z in p]

        def score(k):
            lo, hi = map(float, box[k])
            v = min(hi, max(lo, sum(a * b for a, b in zip(FEATURE[k], pr))))
            if k >= 10:
                return 0
            if k >= 6:
                return (hi - v) * (v - lo) + 0.008 * (hi - lo) ** 2
            return 0.18 * (hi - v) + 0.008 * (hi - lo) ** 2

        k = max(range(10), key=score)
        if depth > 120:
            raise RuntimeError(f"Convergence failure at {box}, {p}, {res.fun}")
        stats[1] = max(stats[1], depth)
        l, h = child_boxes(box, k)
        return [k, node(l, p, depth + 1), node(h, p, depth + 1)]

    tree = node(ROOT, quantize([1 / 15] * 15), 0)
    CERT.write_text(json.dumps(tree, separators=(",", ":")) + "\n")
    print(f"{stats[0]} leaves generated, depth {stats[1]}.")


def replay():
    def visit(box, node):
        if isinstance(node, list):
            k, left, right = node
            if type(k) != int or not 0 <= k < len(SUB):
                raise ValueError("bad split")
            l, h = child_boxes(box, k)
            return visit(l, left) + visit(h, right)
        rows = box_rows(box)
        for point in node["at"]:
            if (
                len(point) != 15
                or any(type(x) != int or x < 0 for x in point)
                or sum(point) != 1024
            ):
                raise ValueError("bad tangent point")
            rows.extend(bounds_at(box, [F(x, 1024) for x in point]))
        weights = node["weights"]
        if any(
            type(i) != int or type(w) != int or not 0 <= i < len(rows) or w < 0
            for i, w in weights
        ):
            raise ValueError("bad multiplier")
        if weighted_min(rows, weights) <= 0:
            raise ValueError("invalid separation")
        return 1

    n = visit(ROOT, json.loads(CERT.read_text()))
    print(f"Four records: {n} rational separating certificates passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    if parser.parse_args().generate:
        generate()
    replay()
