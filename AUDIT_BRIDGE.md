# AUDIT_BRIDGE: Erdős #101, Lean 4 PARTIAL package

Classification: **PARTIAL**. The conjecture `erdos_101` (t(n) = o(n²)) is **not** proved or disproved here. The upper bound proved is quadratic (about n²/12) and does not bear on the o(n²) question.

Write t(n) for `numLinesWithFourPointMax n`: the maximum number of lines with exactly four points of S, over n-point sets S ⊂ ℝ² with no five collinear points.

## Definition bridge
| Formal Conjectures source | This package (`Incidence.lean`) | Status |
|---|---|---|
| `EuclideanGeometry.NonCollinearFor` | `FourPointLines.NonCollinearFor` | same body |
| `EuclideanGeometry.linesWithPointsFor` | `FourPointLines.linesWithPointsFor` | same body |
| `Erdos101.numLinesWithFourPointMax` | `FourPointLines.numLinesWithFourPointMax` | same body |

The bodies were compared by eye on 2026-12-30 with upstream `main` (`FormalConjecturesForMathlib/Geometry/2d.lean` and `FormalConjectures/ErdosProblems/101.lean`; the latter is identical to the supplied `formal-conjecture.lean`). They are **copies**: this package does not import Formal Conjectures, so there is no Lean-checked equality with the upstream constants. `lean/audit/StatementPins.lean` proves the fully unfolded form of our definition. The copied definitions originate from Formal Conjectures (Apache-2.0).

There is no separate "normalized line" model: lines are mathlib's `AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))`.

## Lean declaration → mathematical step
All names are in namespace `FourPointLines`; `IsLinearFourFamily P B` means four-element blocks in P, pairwise sharing at most one point.

| File | Declaration | Certified statement |
|---|---|---|
| Counting | `sum_choose_two_le` | sets in Q pairwise sharing ≤ 1 element satisfy ∑ C(\|f i\|,2) ≤ C(\|Q\|,2) |
| Counting | `IsLinearFourFamily.six_mul_card_le`, `card_le_choose_div`, `card_le_div_twelve` | 6k ≤ C(n,2), and divided forms |
| Counting | `IsLinearFourFamily.sum_degree`, `degree_le`, `four_mul_card_le` | ∑ deg = 4k; deg ≤ ⌊(n−1)/3⌋; 4k ≤ n⌊(n−1)/3⌋ |
| Counting | `IsLinearFourFamily.sum_choose_degree_le` | ∑ C(deg p,2) ≤ C(k,2) |
| Obstructions | `mul_le_choose_add_choose` | r·d ≤ C(r+1,2) + C(d,2), all naturals r, d |
| Obstructions | `IsLinearFourFamily.moment_bound`, `eight_mul_card_le` | 4rk ≤ n·C(r+1,2) + C(k,2), all r; r = 2 gives 8k ≤ 3n + C(k,2) |
| Obstructions | `IsLinearFourFamily.union_growth` | 4k ≤ \|∪B\| + C(k,2) |
| Obstructions | `IsLinearFourFamily.card_le_of_moment` | bounds k by extracting a subfamily of exactly k+1 blocks (no monotonicity assumed) |
| Obstructions | `card_eq_zero_of_le_three`, `card_le_one_of_le_six`, `card_le_two_of_le_eight`, `card_le_three_of_le_nine`, `card_le_five_of_le_ten`, `card_le_six_of_le_eleven` | k ≤ 0,1,2,3,5,6 for n ≤ 3,6,8,9,10,11 |
| Obstructions | `rigidity_twelve_eight` | n=12, k=8 forces eight points of degree 3 and four of degree 2 (abstract families; nothing about realisability) |
| Obstructions | `IsLinearSystem` | blocks of **arbitrary size** in P, two distinct blocks sharing ≤ 1 point |
| Obstructions | `IsLinearSystem.sum_degree` | ∑ deg = I, where I = ∑ \|b\| |
| Obstructions | `IsLinearSystem.sum_choose_degree_add_disjointPairs` | ∑ C(deg x,2) + D = C(k,2), where D = `(disjointPairs B).card` counts **unordered** disjoint pairs of distinct blocks |
| Obstructions | `IsLinearSystem.defect_identity` | in ℤ: 2C(k,2) + n·r(r+1) = 2rI + 2D + ∑ (deg x − r)(deg x − r − 1) |
| Obstructions | `defect_nonneg`, `defect_eq_zero_iff`, `two_le_defect` | each summand is ≥ 0, is 0 iff deg ∈ {r, r+1}, and is ≥ 2 otherwise |
| Obstructions | `IsLinearSystem.stability` | rI + (D + E) ≤ n·C(r+1,2) + C(k,2), where E counts points with deg ∉ {r, r+1} |
| Obstructions | `IsLinearSystem.saturation_iff` | rI = n·C(r+1,2) + C(k,2) ⇔ all pairs of blocks meet and every deg ∈ {r, r+1} |
| Obstructions | `IsLinearSystem.card_degree_succ`, `IsLinearFourFamily.saturated` | then exactly I − rn points have degree r+1 |
| Obstructions | `rigidity_twelve_nine`, `rigidity_twelve_eight_meet` | n=12: k=9 forces all blocks to meet and all degrees 3; k=8 forces all blocks to meet, eight points of degree 3 and four of degree 2 |
| Incidence | `lines_eq_of_two_mem` | two counted lines with two common points are equal |
| Incidence | `plane_saturated` | the equality case for real lines: lines meet in points **of the set**; point degrees are counted in actual lines |
| Incidence | `line_eq_of_mem` | two distinct points determine the line |
| Incidence | `exists_trace_family` | **geometry → traces**: the traces of the four-point lines form a linear four-family of the same cardinality |
| Incidence | `max_le_of_family`, `max_le_div_twelve`, `four_mul_max_le` | transfer: t(n) ≤ ⌊n(n−1)/12⌋ and 4t(n) ≤ n⌊(n−1)/3⌋, all n |
| Incidence | `attained_bddAbove`, `ncard_lines_le_max` | the `sSup` is over a bounded set, so every admissible set gives a genuine lower bound |
| Constructions | `toPlane_mem_line_iff` | integer point on a real line ⇔ determinant = 0 |
| Constructions | `IsWitness.nonCollinearFor`, `card_le_ncard`, `card_le_max` | a finite integer check gives no five collinear in ℝ² and L.card ≤ t(P.card) |
| ExactValues | `isWitness4` … `isWitness12` | the explicit configurations pass the check |
| ExactValues | `max_eq_zero`, `max_four` … `max_eleven`, `max_values` | exact values below |
| ExactValues | `max_twelve_mem` | 7 ≤ t(12) ≤ 9 |
| ExactValues | `plane_ten_five` | ten points with five four-point lines: every point is on exactly two lines and all lines meet in the set |
| ExactValues | `plane_eleven_six` | eleven points with six lines: all lines meet in the set; two points on three lines, the rest on two |
| ExactValues | `plane_twelve_eight`, `plane_twelve_nine` | **necessary** structure if 12 points had eight or nine lines; neither case is excluded or realised here |

## Results by n
| n | 0–3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| t(n) | 0 | 1 | 1 | 1 | 2 | 2 | 3 | 5 | 6 | 7 ≤ t ≤ 9 |

Witnesses for n = 4,…,10 are the prefixes of the ten intersections (−(i+j), −ij) of the lines y = ix + i², i = 0,…,4. For n = 11: two points and the nine intersections of three lines through each. For n = 12: an explicit integer set. No-five-collinear is checked over **every** pair of points, not only the listed lines.

## Witness checks
| Check | How |
|---|---|
| `isWitness4` … `isWitness12` | `decide +kernel` on at most 12 integer points: evaluated by the Lean kernel, no compiler trust (no `ofReduceBool` in the axiom audit) |

**Python certificate mapping: not applicable.** No Python certificate is used. `lean/audit/gen.py` only writes the list of theorem names to audit.

## External Theorems Ledger
| Paper (Authors, Year, ID) | Exact Numbered Statement | Required Parameter Range | Our Instantiated Parameters |
|---|---|---|---|
| None | **Zero external theorems used**, beyond mathlib library lemmas (checked by Lean) | N/A | N/A |

## Build and audit
Command: `zsh lean/audit/release.sh`. Its build step is `cd lean && rm -rf .lake/build && lake build`.

| Check | Result | Log |
|---|---|---|
| Cold project build | exit 0, 34 s, all 6 modules rebuilt; also passed in an isolated copy that started with no project oleans | `lean/logs/build_cold.log`, `.status` |
| Axioms, 95 named theorems | 95/95 `[propext, Classical.choice, Quot.sound]` | `lean/logs/axioms_audit.log` |
| All 223 constants of the 6 modules | no other axiom | `lean/logs/coverage.log` |
| Statement pins | exit 0 | `lean/logs/statement_pins.log` |
| Forbidden-token scan | 0 matches | `lean/logs/source_scan.log` |

The script exits nonzero if any check fails. (Earlier versions always exited 0, so their exit code was not evidence; their per-check statuses were recorded separately.) As a test, a theorem proved by a placeholder was injected in an isolated copy: the coverage audit and the source scan both rejected it and the script exited 1.

Axiom coverage: the named audit lists every `theorem` in the five modules; `Coverage.lean` checks every constant, including definitions and generated declarations.

"Cold" covers this project only: the prebuilt mathlib cache was kept. The build emits only warnings that the files do not use Lean's `module` header. Versions: Lean 4.37.1, mathlib v4.37.1 (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). Locally `lean/.lake/packages` is a symlink to an existing checkout; elsewhere run `lake exe cache get` first (not tested here).

## Limitations
- The o(n²) conjecture is untouched, and no asymptotic lower bound is included.
- t(12) is not determined. Nine blocks on 12 points are possible abstractly (the dual of the affine plane of order three; standard fact, not formalized), so the counting argument alone cannot give t(12) ≤ 8. Excluding 9 or 8 real lines needs an argument about the real plane, which is not given.
- No novelty is claimed: the small values and packing bounds are elementary, and no literature search was made.
- The optional 4×4 grid was not formalized.
