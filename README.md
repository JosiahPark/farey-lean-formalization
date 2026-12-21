# Farey discrepancy and sparse sampling

Josiah Park, [*Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary*](https://arxiv.org/abs/2612.25953v1), arXiv:2612.25953v1 [math.NT], 16 December 2026. Result and equation numbers in this repository follow the arXiv version.

## Lean verification status

[![Verify Farey on main](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain)
**[Interactive roadmap](https://josiahpark.github.io/farey-lean-formalization/)** · [Paper results](ROADMAP.md#paper-results) · [Axiom audit](verification/STATUS.md)

**21 December 2026 review.** The [Lean audit on main](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain) covers **123 public theorems** across twelve modules, all depending only on `propext`, `Classical.choice` and `Quot.sound`. They support **17 of 36 work items** (A1–A6, B1–B3, B6–B10, D1, D2 and D5). The signed transform B4 is split into B7 (the cutoff b and its Mellin transform W(s)/s, verified), B8 (the Dirichlet series ∑ f(j) j^(−s) = ζ(s+1)/ζ(s) for Re s > 1, verified) and B9 (the signed sum V and the Mellin identity (2.3) for Re s > 1, verified); B4 itself, the poles at zeta zeros, remains. The positivity principle B5 (Lemma 2.2) is split into B10 (ordinary Dirichlet series with nonnegative coefficients, verified), B11 (generalized Dirichlet series) and B12 (Mellin transforms of nonnegative functions). Of 17 paper results, **three** have all their mapped items verified, seven have partial support and seven remain open.

| Result | What Lean establishes | What remains |
| --- | --- | --- |
| [Equation 1.1](https://josiahpark.github.io/farey-lean-formalization/#P11) | The diagonal plan attains the minimum squared cost E(n)/m + 1/(3m²) over split Borel plans. | All listed steps are complete. The identification with the paper’s joint measures is outside the Lean proof. |
| [Lemma 2.1](https://josiahpark.github.io/farey-lean-formalization/#L21) | `lemma_2_1`: 12 m E(n) + 1 = vᵀGv = ∑_{d ≤ n} w(d) F(n/d)², with F = ∑ f, \|f(j)\| ≤ 1 and 6/π² ≤ w(d) ≤ 1. | All listed steps are complete. |
| [Equation 1.2](https://josiahpark.github.io/farey-lean-formalization/#P12) | `sobolev_eq_transport`: over absolutely continuous f on [0, 1] with ∫₀¹ f′² ≤ 1, the largest equal-weight quadrature error is the square root of the least transport cost in (1.1), and it is attained. | All listed steps are complete. |
| [Lemma 2.2](https://josiahpark.github.io/farey-lean-formalization/#L22) | B10 in [Positivity.lean](Farey/Positivity.lean), for ∑ a(n) n^(−s) with a(n) ≥ 0: `lseries_singular_at_abscissa` (if the abscissa of absolute convergence is the real number c, no function holomorphic on a disk around c agrees with the series to the right of c) and `lseries_abscissa_le_of_regular` (if the series converges absolutely somewhere, a holomorphic continuation to an open set containing every real y > θ forces abscissa ≤ θ). | B11 for generalized Dirichlet series ∑ wₙ e^(−s uₙ) (the sampled transform of Theorem 4.3) and B12 for Mellin transforms of nonnegative functions (applied to C X^θ − V(X) after (2.3)), then B5. |
| [Theorem 4.3](https://josiahpark.github.io/farey-lean-formalization/#T43) | B7 in [Mellin.lean](Farey/Mellin.lean): the cutoff b has Mellin transform W(s)/s for Re s > 0, W(s) = (2^(1−s) − 1)/(1 − s) with W(1) = log 2, \|W(s)\| ≤ 1 for Re s ≥ 0, and every zero of W has real part 1. B8 in the same file: `lseries_fareyf`, ∑ f(j) j^(−s) = ζ(s+1)/ζ(s) with absolute convergence for Re s > 1. B9: `mellin_signedV`, the Mellin identity (2.3) ∫₀^∞ V(X) X^(−s−1) dX = W(s)ζ(s+1)/(sζ(s)) for Re s > 1, with absolute convergence, V = 0 on X < 1 and \|V(X)\| ≤ X. B10: the positivity principle for ordinary Dirichlet series. | B4 for the poles at zeta zeros (the continuation of (2.3) to Re s ≤ 1), B11 and B12 to complete the positivity principle B5 (B10 is done), then C3, D3, E2 and D4. |
| [Corollary 4.4](https://josiahpark.github.io/farey-lean-formalization/#C44) | D1, D2 and D5 give the abstract criterion. [Criterion.lean](Farey/Criterion.lean) proves zero reflection and the conditional deduction for the paper’s scale. | Prove [Theorem 4.3](https://josiahpark.github.io/farey-lean-formalization/#T43) (D4), then instantiate the deduction for the actual sampled values (D6). |
| Theorems [5.1](https://josiahpark.github.io/farey-lean-formalization/#T51), [7.1](https://josiahpark.github.io/farey-lean-formalization/#T71), [7.3](https://josiahpark.github.io/farey-lean-formalization/#T73) and Corollary [7.4](https://josiahpark.github.io/farey-lean-formalization/#C74) | B3 supplies the divisor-square form of Lemma 2.1 used in each. | C3 and E1 for Theorem 5.1; [F1 · Weak Mertens](https://josiahpark.github.io/farey-lean-formalization/#F1) (ready) for Theorem 7.1; F2–F4 for Sections 7.2–7.4. |

**Theorem 4.3 remains unproved.** B7 supplies only the Mellin transform of the cutoff b, B8 only the Dirichlet series of f in its half-plane of absolute convergence Re s > 1, B9 only the Mellin identity (2.3) in that same half-plane, and B10 only the positivity principle for ordinary Dirichlet series, not for the generalized series used with the samples. The conditional deduction in D6 does not establish the exponent identity for the paper’s samples or prove RH.

### Next proofs

The [checklist by result](ROADMAP.md#paper-results) traces each unfinished result back to the items that can start now. “Ready” means all listed prerequisites have audited proofs.

| Goal | Ready now | Next steps |
| --- | --- | --- |
| Sampled exponent and RH criterion | [B4](https://josiahpark.github.io/farey-lean-formalization/#B4) signed transform, B11 and B12 positivity, D3 holomorphic quadrature, E2 reciprocal zeta | B7, B8, B9 and B10 are done. Prove B4 (poles of W(s)ζ(s+1)/(sζ(s)) at zeta zeros) to enable C1–C3. Prove B11 and B12 to complete B5. Combine reconstruction with B5, D3 and E2 in D4. Apply the conditional deduction in D6. |
| Mean squares and applications | F1 weak Mertens equivalence, F2 spectral approximation | Prove F1 independently of RH. Keep RH, simplicity and (7.6) explicit in F2, then combine these results for F3 and F4. |
| Conditional bounds and inert primes | E2 reciprocal zeta, E5 inert primes | C3 also feeds E1 and E3. E4 needs E3 and C2. E5 can proceed independently under Dirichlet GRH. |

[![Verification progress by paper section. Select the image for the ordered checklist.](docs/roadmap.svg)](ROADMAP.md)

**[Dependency graph](https://josiahpark.github.io/farey-lean-formalization/?view=graph#D4)** · [Full SVG](docs/dependencies.svg) · [Work items](https://josiahpark.github.io/farey-lean-formalization/explorer.html) · [Ordered proof checklist](ROADMAP.md) · [Theorems and axioms](verification/STATUS.md) · [Verification runs](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml)

Solid lines connect prerequisites and dashed lines connect work items to paper results. The dependency graph traces prerequisites in teal and consequences in purple. Green indicates a verified work item, amber means all listed prerequisites are verified, and white means at least one is missing. The counts describe coverage of the roadmap. The remaining items vary in difficulty.

## Scope of the proofs

A5 in [Nodes.lean](Farey/Nodes.lean) orders the positive reduced Farey nodes without duplicates and proves the two sums used in A4. Reflection sends q to 1 − q on the closed set of nodes. Removing zero preserves the sum.

A6 in [Transport.lean](Farey/Transport.lean) proves that the diagonal plan attains the minimum in (1.1). A plan consists of Borel measures indexed by source cell and target node. Only the restrictions to the source cells are used. Testing against all sums uᵢ(t) + vⱼ fixes the uniform source and equal target masses. The proof integrates each cell, applies reflection, and uses a dual price at each target to bound every competing plan. The paper states the minimization over joint measures.

B1 in [Quadratic.lean](Farey/Quadratic.lean) first proves a finite grid decomposition for arbitrary complex functions on rational nodes. Möbius cancellation assigns each reduced node total weight one. Applying the decomposition to the positive exponential gives the divisor sum in Lemma 2.1 for every positive integer frequency, both for `orderedNodes` and for the one-based real nodes `node n k`. The regression suite checks the grid weights exactly and compares frequencies 1–100 numerically at each order.

B2 in [Parseval.lean](Farey/Parseval.lean) computes ∫₀¹ D² for the centered discrepancy D(x) = N(x) − m x + 1/2 in two ways. Between consecutive nodes D is linear, which gives m E(n) + 1/12 (`integral_discrepancy_sq`). The grid decomposition of B1 gives D(x) = −∑_{d ≤ n} M(n/d) ψ(dx) on [0, 1] with ψ(t) = {t} − 1/2 (`discrepancy_eq`), and Franel's integral ∫₀¹ ψ(ax) ψ(bx) dx = gcd(a,b)²/(12ab) (`franel_integral`) then gives vᵀGv/12. The paper evaluates this second integral by Parseval. Franel's integral is the same Fourier computation in elementary form: it is proved from Hermite's identity, periodicity and reduction to coprime a and b.

B3 in [Divisor.lean](Farey/Divisor.lean) writes gcd(a,b)² = ∑_{d ∣ gcd(a,b)} J₂(d) with Jordan's totient J₂ = μ * (·)², proves J₂(d) = d² w(d), and regroups vᵀGv by d. It also proves F = ∑ f with f = μ * (1/j) = j⁻¹ ∏_{p ∣ j} (1 − p), |f(j)| ≤ 1, w(d) ≤ 1 and 6/π² ≤ w(d), the last from the Euler product for ζ(2).

B6 in [Sobolev.lean](Farey/Sobolev.lean) takes the continuous representatives of H¹(0,1) to be the absolutely continuous functions on [0, 1] (`SobolevBall` asks for ∫₀¹ f′² ≤ 1). Integration by parts and Abel summation over the nodes give I_n(f) − ∫₀¹ f = −∫₀¹ f′ K with K = N/m − x (`quadError_eq`). Cauchy–Schwarz bounds the error by ‖K‖₂, the function with derivative −K/‖K‖₂ attains the bound, and ∫₀¹ K² = E/m + 1/(3m²) follows from B2 and ∫₀¹ D = 0.

B7 in [Mellin.lean](Farey/Mellin.lean) defines b(v) = ∫₁² 1_{tv≤1} dt and W(s) = ∫₁² t^(−s) dt as in Section 2. It proves 0 ≤ b ≤ 1, b = 1 for v ≤ 1/2, b = 1/v − 1 on [1/2, 1] and b = 0 for v ≥ 1, and computes Mathlib's Mellin transform ∫₀^∞ b(v) v^(s−1) dv = W(s)/s for Re s > 0 by Fubini over (0, ∞) × (1, 2], as in the paper. It also proves W(s) = (2^(1−s) − 1)/(1 − s) for s ≠ 1, W(1) = log 2, |W(s)| ≤ 1 for Re s ≥ 0 and that every zero of W has real part 1. The signed sum V and the Mellin identity (2.3) are not yet formalized (B9), nor is the statement that the transform has a pole at every zeta zero in the critical strip (B4).

B8, also in [Mellin.lean](Farey/Mellin.lean), proves f = μ ⍟ (1/j) as complex sequences (`fareyf_eq_convolution`, with Mathlib's Dirichlet convolution of sequences) and multiplies the absolutely convergent L-series of μ (sum 1/ζ(s)) and of 1/j (sum ζ(s+1)) for Re s > 1. This gives `lseries_fareyf` and `hasSum_fareyf_div_cpow`: ∑ f(j) j^(−s) = ζ(s+1)/ζ(s) for Re s > 1, with Mathlib's `riemannZeta`; `summable_norm_fareyf_div_cpow` states the absolute convergence and `abscissaOfAbsConv_fareyf_le` bounds the abscissa of absolute convergence by 1. Nothing is claimed for Re s ≤ 1.

B9, also in [Mellin.lean](Farey/Mellin.lean), defines the signed sum V(X) = ∑_{1 ≤ j ≤ ⌊X⌋} f(j) b(j/X) (`signedV`); `hasSum_signedV` shows that for X > 0 this is the full series ∑_{j ≥ 1} f(j) b(j/X), since b(j/X) = 0 for j ≥ X. It proves V(X) = ∫₁² F(⌊X/t⌋) dt for every real X (`signedV_eq_integral`), V(X) = 0 for X < 1 and |V(X)| ≤ X for X ≥ 0. For Re s > 1 the integral ∫₀^∞ V(X) X^(−s−1) dX converges absolutely (`mellinConvergent_signedV`) and equals W(s)ζ(s+1)/(sζ(s)) (`mellin_signedV` in Mathlib's `mellin` form, `integral_signedV_mul_cpow` as written in (2.3)). The proof integrates term by term: ∫₀^∞ b(j/X) X^(−s−1) dX = j^(−s) W(s)/s by the substitutions X ↦ 1/X and X ↦ jX in the Mellin transform of b, and the interchange of sum and integral uses ∑ |f(j)| j^(−Re s) < ∞ from B8. Nothing is claimed for Re s ≤ 1; the continuation and the poles at zeta zeros are B4.

B10 in [Positivity.lean](Farey/Positivity.lean) proves Lemma 2.2 for Mathlib's `LSeries` of a sequence a with a(n) ≥ 0, using Mathlib's abscissa of absolute convergence; for nonnegative terms, convergence at a real point is absolute. The proof follows the paper: expand a holomorphic extension f in a Taylor series at x₀ = c + ε/4, where its derivatives are (−1)^m ∑ a(n)(log n)^m n^(−x₀), evaluate at c − ε/4, and resum the nonnegative double series (Tonelli) to get absolute convergence at c − ε/4. `lseries_abscissa_le_of_regular` assumes that the series converges absolutely somewhere and that a function f, holomorphic on an open set U containing every real y > θ, equals the series at the points of U right of the abscissa; a meromorphic continuation to Re s > θ that is regular on the real axis is the case where U is that half-plane minus the poles. The generalized Dirichlet series ∑ wₙ e^(−s uₙ) and Mellin transforms of nonnegative functions, which are the forms the paper applies, are not yet formalized (B11, B12).

D5 in [Subpower.lean](Farey/Subpower.lean) assumes X(n) > 1 and X(n) → ∞. The negative-part exponent tends to zero exactly when every ε > 0 admits a constant C ≥ 0 with J(n) ≥ −C X(n)^ε for all n ≥ 1. The real-valued limsup formulation includes eventual upper boundedness. Applying this criterion to the paper’s sampled expression still requires the analytic reconstruction and exact exponent theorem.

D6 in [Criterion.lean](Farey/Criterion.lean) uses the functional equation for completed ζ to prove `rh_iff_zero_upper_bound` for Mathlib’s `RiemannHypothesis`. For a > 0, `sampleScale` agrees with exp(a n^(2/3)) at every n ≥ 1 and repeats the first scale at index 0. The theorem `rh_iff_subpower_of_exact_exponent` takes an arbitrary sequence J. It requires Θ to be the least upper bound of the real parts of nontrivial zeros, eventual upper boundedness of the exponent, and its limsup identity Θ − 1/2.

`rh_iff_sparse_of_exact_exponent` sets Θ to the supremum of those real parts and discharges the least-upper-bound hypothesis. Nonvanishing on Re s ≥ 1 bounds the set above. If the set were empty, its real supremum would be zero, contradicting the nonnegative limsup under the exponent identity. With the same two analytic inputs, `frequent_violations_of_not_rh` shows that failure of RH gives a single ε > 0 for which every constant C fails at arbitrarily large indices. Eventual upper boundedness and the exponent formula still need proofs for J(n) = J_K(Xₙ) in the range of Theorem 4.3.

The [exact arithmetic tests](verification/check.py) compare all three expressions in (2.1) and the squared transport formula for orders 1–100. They use positive Farey nodes, including 1 and omitting 0. The tests also compare adjusted costs at both ends of each cell against all targets through order 15, then against neighboring and extreme targets through order 100. Finite tests cannot establish a general theorem.

The paper's conditional estimates require explicit inputs. Keep RH, Dirichlet GRH, simplicity and the negative-moment assumption (7.6) separate. The interactive map adapts the [Stealth roadmap](https://github.com/JosiahPark/stealth-non-lattice/blob/main/stealth-lean/docs/roadmap.html).

## Build and audit

Use Graphviz (dot), Python 3.10+ and Elan from this directory. Lean and Mathlib target v4.35.0.

```sh
python3 verification/check.py
lake update
lake exe cache get
lake build
bash verification/audit.sh
```

CI runs on pushes, pull requests and manual dispatch. After a passing main build it refreshes the checklist, diagram, interactive page and [machine-readable report](verification/STATUS.json) if their contents changed.

Declare each public theorem at column one in namespace `Farey` in `Farey/*.lean` and import the module in `Farey.lean`. The audit allows only propext, Classical.choice and Quot.sound. Edit [the roadmap data](docs/roadmap_config.json) and [roadmap template](tools/stealth.html), [result mappings](tools/results.json) and [explorer template](tools/template.html) instead of generated pages. Run `python3 tools/build_roadmap.py` to preview using the last audit.

Manuscript SHA-256 at project initialization is `bcbdad7fd59c3a7352ccf4d40d3fd15d976fd0a200102503a7477cb25f69df2a`.
