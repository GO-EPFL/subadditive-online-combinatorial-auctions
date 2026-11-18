"""Check the local import graph and the committed dependency pin."""

import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
lib = "SubadditiveProphet"
sources = {
    ".".join(p.relative_to(root).with_suffix("").parts): p
    for p in (root / lib).rglob("*.lean")
}
sources[lib] = root / (lib + ".lean")
visited = set()


def visit(name):
    if name in visited:
        return
    visited.add(name)
    source = sources[name].read_text()
    forbidden = re.search(r"\b(sorry|admit|axiom|native_decide)\b", source)
    if forbidden:
        raise ValueError(f"{name}: unexpected proof escape {forbidden.group()}")
    for dep in re.findall(r"^import (SubadditiveProphet[\w.]*)$", source, re.M):
        visit(dep)


visit(lib)
if visited != set(sources):
    raise ValueError(f"Missing public imports: {set(sources) - visited}")
config = (root / "lakefile.toml").read_text()
revision = re.search(r'^rev = "([a-f0-9]{40})"$', config, re.M).group(1)
package = next(
    p
    for p in json.loads((root / "lake-manifest.json").read_text())["packages"]
    if p["name"] == "mathlib"
)
if package["rev"] != revision or package["inputRev"] != revision:
    raise ValueError("mathlib revision differs between the Lake files")
print(f"Public imports and mathlib pin verified across {len(sources)} Lean modules.")
