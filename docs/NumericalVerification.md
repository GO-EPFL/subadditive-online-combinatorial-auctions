# Numerical verification

## Refined bound

Run the [repository verification commands](../README.md#build-and-verify) to check the bound of $0.443766804040883$. The Lean proof checks the interval subdivisions for the record-count cases and proves the final strict ratio comparison. The [formalization guide](Formalization.md) points to the theorem and the cover-bound assembly. The three-record replay checks 4,455 interval leaves. The four-record replay checks 7,044 interval leaves over a simplex with 15 vertices. [Three-record replay](../SubadditiveProphet/Refined/ThreeCertificate/Certificate.lean) · [Four-record proof](../SubadditiveProphet/Refined/FourCertified.lean)

## Independent replay for the earlier bound

The computations were reconstructed from the manuscript. The repository includes a fresh four-record split tree and integer multipliers. The default command replays the committed tree and all other interval computations using Python's standard library.

```sh
python3 search/verify-early-rebates.py
```

| Calculation | Result |
| --- | --- |
| Opening price | Approximately 0.6510306185269824123 |
| Offline lower-bound constant | Approximately 1.4655887085204604331 |
| Ratio of these constants | Strictly between 0.444210995037079 and 0.444210995037080 |
| Local inequalities | Passed on 1,000 date intervals, split at the boost discontinuity |
| Two-record addition | Net gain exceeds 0.00008710506 before row erasures. The combined erasure coefficient is below 0.008. |
| Three-date addition | The retained kernel integral, including the erasure allowance and the factor r³, exceeds 0.00000222026. |
| Three-record shortfalls | Both estimates passed using 349 terminal boxes across the checks |
| Four-record feasibility | 337 leaves and 15 simplex vertices per leaf |
| Five-record small-overlap region | 27,076 terminal boxes, including boxes excluded by the overlap constraints |
| Other record counts | Scalar bounds for five through seven and both endpoints for eight or more passed |

### Arithmetic and integration

Interval endpoints are integers in units of 10⁻³⁰. Addition is exact on this lattice. Multiplication and division round outwards. For a nonnegative exponent, the evaluator accumulates the positive Taylor series. When subsequent term ratios are at most one half, twice the first omitted term bounds the entire tail. Negative exponents use reciprocals. The Lean proof of the final interval uses mathlib's independent real-exponential remainder bound. [Interval arithmetic](../search/intervals.py) · [Lean constants](../SubadditiveProphet/Constants.lean)

On the early window, put u = exp(−s). The normalized rebate Y is a Laurent polynomial in u with powers −1, 0 and 1. Expanding the four-term polynomial p(Y) gives a finite Laurent polynomial. Its integral uses T for the constant monomial and (1 − exp(−iT))/i for a monomial of nonzero degree i. This avoids a fine quadrature grid at the narrow two-record margin. For the three-date integral, each bin triple is counted with its distinct permutations. Each fixed first bin contributes to its own section, so the maximum section also bounds the erasure cost. [Two-date and three-date calculations](../search/verify_early_rebates.py)

The three-record shortfall uses midpoint evaluation with outward enclosures of the two partial derivatives. Each rectangle uses one applicable synchronous deduction and boost-recovery formula throughout. At a positive-part kink the slope enclosure includes zero and both endpoint slopes. The square touching the origin uses the derivative test and an exact zero at the origin. For the pair secant term the checker uses exp(x)(exp(y) − 1), which is an allowed bound on the triangle x + y ≤ 1. [Three-record calculation](../search/three_records.py)

### The four-record certificates

There are fifteen partitions of four records. A vector of partition frequencies is a point in the simplex. Relabel the records so that 01 is a maximally overlapping pair, and 02 maximizes the overlap among its four cross pairs. Write h(S) for the mean number of duplicate columns among the records in S. The limiting profile has all-miss probability exp(h(S) − |S|) on S. These are the only subset probabilities the checker needs.

The two bad inequalities require both a budget at most G and a probability of at least three hits at least G − 4(ℓ + β). The program weakens them to affine inequalities on each overlap box. Positive exponential contributions use lower tangents and negative ones use upper chords. The base rebate loss Z(x) uses its upper tangent. Each affine form is stored by its values at all fifteen vertices. Rounding each value down preserves a necessary inequality because the frequencies are nonnegative and sum to one.

The reconstruction also uses the following two ways to bound the integrated premium.

1. **A common premium at each partition.** The box gives an upper overlap for each eligible rival pair, hence a lower premium weight 1 − r exp(σ). Each record chooses the best eligible pair in that partition. Sort the resulting total weights. At each threshold the eligible dates have a known total length p, affine in the partition frequencies. The integral of exp(−s) over those dates is smallest on [1−p,1], where it equals r(exp(p)−1). Summing the weighted threshold increments and taking exponential tangents yields an affine minorant.
2. **A fixed rival pair per record.** For each candidate pair take the same lower bound on the date integral and a chord lower bound on its overlap weight. If the integral is I in [0,c] and the weight is w in [w₀,w₁], then Iw ≥ Iw₀ and Iw ≥ Iw₁ + c(w−w₁). The second inequality follows by expanding (c−I)(w₁−w) ≥ 0. The program can select either minorant and any eligible fixed pair before adding across records.

These bounds produce a different subdivision from the one reported in the manuscript. At an internal node the replay bisects the specified interval at its exact midpoint and visits both children. At a leaf it checks the integer multipliers, reconstructs the rows, and verifies that their nonnegative weighted sum is strictly positive at every vertex. A point satisfying every row would make that sum nonpositive. [Generator and replay](../search/four_records.py) · [Committed split tree](../search/four-record-certificate.json)

Lean verifies the split tree's coverage and derives each supporting row from the analytic inequalities. The kernel checks the coefficient comparisons using rational interval enclosures and checks positive integer separation with the additional downward rounding allowance. The three- and five-record interval replays also check proposed subdivisions in Lean, evaluating the selected inequalities in independent batches. [Row soundness](../SubadditiveProphet/Budgets/FourRowChecks.lean) · [Four-record replay](../SubadditiveProphet/Budgets/FourCertificates.lean) · [Three-record replay](../SubadditiveProphet/Budgets/ThreeCertificates.lean) · [Five-record replay](../SubadditiveProphet/Budgets/FiveSmallProof.lean)

### Generating a new tree

Only the search step uses a numerical optimizer. The committed tree was generated with SciPy 1.15.3. Run from the repository root in an environment containing NumPy and SciPy.

```sh
python3 search/four_records.py --generate
python3 search/export_lean.py
bash scripts/verify.sh
```

The optimizer proposes split locations and integer multipliers. All accepted certificates undergo exact replay. Search results can depend on solver versions. If the number of leaves changes, update the leaf-count check in the verification target. Extend the batches in FourCertificates.lean if the tree exceeds their checked coverage.
