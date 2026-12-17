# Subadditive Prophet Upper Bounds

[![Lean 4.32.2](https://img.shields.io/badge/Lean-4.32.2-4F46E5?style=for-the-badge&labelColor=172554)](lean-toolchain)
[![Build and axiom audit](https://img.shields.io/github/check-runs/GO-EPFL/subadditive-online-combinatorial-auctions/main?nameFilter=verify&style=for-the-badge&logo=githubactions&logoColor=white&label=Build%20%2B%20Axiom%20Audit&labelColor=172554)](https://github.com/GO-EPFL/subadditive-online-combinatorial-auctions/actions/workflows/lean.yml?query=branch%3Amain+event%3Apush)

This repository formalizes [**The 4/9 Prophet Inequality Fails for Subadditive Online Combinatorial Auctions**](The%204-9%20Prophet%20Inequality%20Fails%20for%20Subadditive%20Online%20Combinatorial%20Auctions.pdf) in Lean 4 with mathlib.

The paper constructs a sequence of finite markets with independent subadditive valuations for which the limsup of the optimal online-to-prophet welfare ratio is strictly below $0.443766804040883$. In particular, Theorem 1 gives the strict bound $4/9-\varepsilon$ with $\varepsilon=1/1500$. [Theorem 1 in Lean](SubadditiveProphet/Refined/Theorem.lean) · [How the construction improves the bound](docs/RefinedBound.md)

## Build and verify

The full Lean 4.32.2 build and the axiom audit of all 32,815 project declarations passed locally.

Install [elan](https://github.com/leanprover/elan), Git and Python 3.9 or later. From the repository root, run:

```sh
bash scripts/cache.sh
bash scripts/verify.sh
```

The project pins Lean `4.32.2` and mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`. The transitive revisions are fixed in `lake-manifest.json`.

## Read the proofs

```lean
import SubadditiveProphet
```

| Source | Contents |
| --- | --- |
| [Market.lean](SubadditiveProphet/Market.lean) | Finite independent types, online policies and the prophet benchmark |
| [Refined](SubadditiveProphet/Refined/) | The refined construction, cover bounds, and main theorem |
| [Construction](SubadditiveProphet/Construction/) | Market construction, online upper bound and prophet lower bound |
| [Budgets](SubadditiveProphet/Budgets/) | Full-inventory cover estimates and exact interval checks |
| [Verification](SubadditiveProphet/Verification/) | Four-record certificate data |

The [formalization guide](docs/Formalization.md) maps the paper's claims to Lean. The [numerical guide](docs/NumericalVerification.md) describes the Lean interval checks for the refined bound and the independent Python replay for the earlier bound.

The [workflow](.github/workflows/lean.yml) checks public import coverage, replays the numerical bounds, builds the library and runs the [axiom audit](scripts/CheckAxioms.lean). The proof dependencies use only `propext`, `Classical.choice` and `Quot.sound`.
