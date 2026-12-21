# Farey discrepancy and sparse sampling

Josiah Park, [*Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary*](https://arxiv.org/abs/2612.25953v1), arXiv:2612.25953v1 [math.NT], 16 December 2026. Result and equation numbers in this repository follow the arXiv version.

## Lean verification status

[![Verify Farey on main](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain)
**[Interactive roadmap](https://josiahpark.github.io/farey-lean-formalization/)** · [Paper results](ROADMAP.md#paper-results) · [Axiom audit](verification/STATUS.md)

As of 21 December 2026, the [Lean audit](verification/STATUS.md) covers **168 public theorems** across sixteen modules. They use only `propext`, `Classical.choice` and `Quot.sound`. The [roadmap](ROADMAP.md) records **25 of 43 work items verified** (A1–A6, B1–B12, C1, C4, C6, C8, D1, D2 and D5). The truncation step C2 is split into C4 (smoothed Perron formula, verified), C5 (omitted square and linear term), C6 (ζ in the strip, verified) and C7 (contour shift). C5 is split further into C8 (linear term, verified), C9 (three-term splitting of V∗) and C10 (omitted-square bound (3.6)). Of 17 paper results, four have all their mapped items verified, eight have partial support and five remain open.

| Result | What Lean establishes | What remains |
| --- | --- | --- |
| [Equation 1.1](https://josiahpark.github.io/farey-lean-formalization/#P11) | The diagonal plan attains the minimum squared cost E(n)/m + 1/(3m²) over split Borel plans. | All listed steps are complete. The identification with the paper’s joint measures is outside the Lean proof. |
| [Lemma 2.1](https://josiahpark.github.io/farey-lean-formalization/#L21) | `lemma_2_1`: 12 m E(n) + 1 = vᵀGv = ∑_{d ≤ n} w(d) F(n/d)², with F = ∑ f, \|f(j)\| ≤ 1 and 6/π² ≤ w(d) ≤ 1. | All listed steps are complete. |
| [Equation 1.2](https://josiahpark.github.io/farey-lean-formalization/#P12) | `sobolev_eq_transport`: over absolutely continuous f on [0, 1] with ∫₀¹ f′² ≤ 1, the largest equal-weight quadrature error is the square root of the least transport cost in (1.1), and it is attained. | All listed steps are complete. |
| [Lemma 2.2](https://josiahpark.github.io/farey-lean-formalization/#L22) | [Positivity.lean](Farey/Positivity.lean) covers ordinary Dirichlet series. [Landau.lean](Farey/Landau.lean) proves singularity at a finite real abscissa c and the bound c ≤ θ under regular continuation along the real ray y > θ for positive measures, weighted samples and Mellin transforms. | All listed steps are complete. |
| [Theorem 3.1](https://josiahpark.github.io/farey-lean-formalization/#T31) | C1 gives the Gaussian expectation, its smoothed cutoff series and the absolutely convergent contour integral on Re s > 1. C4 proves the smoothed Perron formula: for an absolutely convergent Dirichlet series on Re s = c > 0, ∑ a(n) b∗(n/X) equals the Gaussian contour integral. C8 bounds 2∑_{a≤H} μ(a) B_X(a) by 2(log X + 2) max_{n≤H} \|M(n)\| for X ≥ 1. C6 proves ζ(s) = s/(s−1) − s∫₁^∞ {x} x^(−s−1) dx on Re s > 0, \|ζ(s)/s\| ≤ \|s−1\|⁻¹ + 2 ≤ 4 and \|ζ(s+1)\| ≤ 3 on Re s = 1/2, and \|ζ(s)\| ≤ 3\|s\| for Re s ≥ 1/2, \|Im s\| ≥ 1. | Split V∗ ([C9](https://josiahpark.github.io/farey-lean-formalization/#C9)) and bound the omitted square ([C10](https://josiahpark.github.io/farey-lean-formalization/#C10)), completing [C5](https://josiahpark.github.io/farey-lean-formalization/#C5); shift the quadratic contour ([C7](https://josiahpark.github.io/farey-lean-formalization/#C7)), combine them in [C2](https://josiahpark.github.io/farey-lean-formalization/#C2), then derive the normalized error in [C3](https://josiahpark.github.io/farey-lean-formalization/#C3). |
| [Theorem 4.3](https://josiahpark.github.io/farey-lean-formalization/#T43) | B7–B9 establish the cutoff, Dirichlet series and integral formula (2.3) for Re s > 1. [B4](Farey/Poles.lean) continues the transform to Re s > 0 and identifies all poles with multiplicity. B5 supplies the positivity principle for the sampled series. | Complete Gaussian reconstruction C2–C3, quadrature D3 and the reciprocal estimate E2. Combine them in D4. |
| [Corollary 4.4](https://josiahpark.github.io/farey-lean-formalization/#C44) | D1, D2 and D5 give the abstract criterion. [Criterion.lean](Farey/Criterion.lean) proves zero reflection and the conditional deduction for the paper’s scale. | Prove [Theorem 4.3](https://josiahpark.github.io/farey-lean-formalization/#T43) (D4), then instantiate the deduction for the actual sampled values (D6). |
| [Corollary 5.3](https://josiahpark.github.io/farey-lean-formalization/#C53) | C4, the smoothed Perron formula used to return the linear term and omitted square to sums over b∗, C6, the bounds for ζ on the shifted line, and C8, the Abel bound for the linear term. | The truncation steps C9, C10, C5, C7 and C2, then E3 and E4 under RH. |
| Theorems [5.1](https://josiahpark.github.io/farey-lean-formalization/#T51), [7.1](https://josiahpark.github.io/farey-lean-formalization/#T71), [7.3](https://josiahpark.github.io/farey-lean-formalization/#T73) and Corollary [7.4](https://josiahpark.github.io/farey-lean-formalization/#C74) | B3 supplies the divisor-square form of Lemma 2.1 used in each. | C3 and E1 for Theorem 5.1; [F1 · Weak Mertens](https://josiahpark.github.io/farey-lean-formalization/#F1) (ready) for Theorem 7.1; F2–F4 for Sections 7.2–7.4. |

**Theorem 4.3 remains open.** The pole calculation identifies where the signed transform is singular. To apply it to the sampled values, the proof still needs to relate their growth to a holomorphic extension. The conditional deduction in D6 requires eventual upper boundedness and the exact limsup identity. It does not prove RH.

### Next proofs

The [checklist by result](ROADMAP.md#paper-results) traces each unfinished result back to the items that can start now. “Ready” means all listed prerequisites have audited proofs.

| Goal | Ready now | Next steps |
| --- | --- | --- |
| Sampled exponent and RH criterion | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7) contour shift, [C9](https://josiahpark.github.io/farey-lean-formalization/#C9) three-term splitting, D3 holomorphic quadrature, E2 reciprocal zeta | C4, C6 and C8 are done. Prove C9 and C10 to complete C5, prove the contour shift C7 with the bounds of C6, combine them in C2 and derive reconstruction C3. Combine these with B5, D3 and E2 in D4. Apply the conditional deduction in D6. |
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

B7 in [Mellin.lean](Farey/Mellin.lean) defines b(v) = ∫₁² 1_{tv≤1} dt and W(s) = ∫₁² t^(−s) dt as in Section 2. It proves 0 ≤ b ≤ 1, b = 1 for v ≤ 1/2, b = 1/v − 1 on [1/2, 1] and b = 0 for v ≥ 1, and computes Mathlib's Mellin transform ∫₀^∞ b(v) v^(s−1) dv = W(s)/s for Re s > 0 by Fubini over (0, ∞) × (1, 2], as in the paper. It also proves W(s) = (2^(1−s) − 1)/(1 − s) for s ≠ 1, W(1) = log 2, |W(s)| ≤ 1 for Re s ≥ 0 and that every zero of W has real part 1.

B8, also in [Mellin.lean](Farey/Mellin.lean), proves f = μ ⍟ (1/j) as complex sequences (`fareyf_eq_convolution`, with Mathlib's Dirichlet convolution of sequences) and multiplies the absolutely convergent L-series of μ (sum 1/ζ(s)) and of 1/j (sum ζ(s+1)) for Re s > 1. This gives `lseries_fareyf` and `hasSum_fareyf_div_cpow`: ∑ f(j) j^(−s) = ζ(s+1)/ζ(s) for Re s > 1, with Mathlib's `riemannZeta`; `summable_norm_fareyf_div_cpow` states the absolute convergence and `abscissaOfAbsConv_fareyf_le` bounds the abscissa of absolute convergence by 1. Nothing is claimed for Re s ≤ 1.

B9, also in [Mellin.lean](Farey/Mellin.lean), defines the signed sum V(X) = ∑_{1 ≤ j ≤ ⌊X⌋} f(j) b(j/X) (`signedV`); `hasSum_signedV` shows that for X > 0 this is the full series ∑_{j ≥ 1} f(j) b(j/X), since b(j/X) = 0 for j ≥ X. It proves V(X) = ∫₁² F(⌊X/t⌋) dt for every real X (`signedV_eq_integral`), V(X) = 0 for X < 1 and |V(X)| ≤ X for X ≥ 0. For Re s > 1 the integral ∫₀^∞ V(X) X^(−s−1) dX converges absolutely (`mellinConvergent_signedV`) and equals W(s)ζ(s+1)/(sζ(s)) (`mellin_signedV` in Mathlib's `mellin` form, `integral_signedV_mul_cpow` as written in (2.3)). The proof integrates term by term: ∫₀^∞ b(j/X) X^(−s−1) dX = j^(−s) W(s)/s by the substitutions X ↦ 1/X and X ↦ jX in the Mellin transform of b, and the interchange of sum and integral uses ∑ |f(j)| j^(−Re s) < ∞ from B8.

B4 in [Poles.lean](Farey/Poles.lean) continues the function defined by the convergent integral in B9. It writes the continuation as

$$
  \frac{(1-2^{1-s})\,\zeta(s+1)}{s\,Z(s)},\qquad
  Z(s)=(s-1)\zeta(s)\ (s\ne1),\qquad Z(1)=1.
$$

The residue of ζ at one makes Z holomorphic there and the continued transform vanishes there. At each zero ρ with Re ρ > 0, nonvanishing of ζ on Re s ≥ 1 gives Re ρ < 1 and ζ(ρ+1) ≠ 0. B7 gives W(ρ) ≠ 0. Thus `signedTransform_order` gives the negative of the order of ζ, and `signedTransform_pole_iff` proves the exact pole criterion. The integral itself is only asserted to converge for Re s > 1.

B10 in [Positivity.lean](Farey/Positivity.lean) proves Lemma 2.2 for Mathlib's `LSeries` of a sequence a with a(n) ≥ 0, using Mathlib's abscissa of absolute convergence; for nonnegative terms, convergence at a real point is absolute. The proof follows the paper: expand a holomorphic extension f in a Taylor series at x₀ = c + ε/4, where its derivatives are (−1)^m ∑ a(n)(log n)^m n^(−x₀), evaluate at c − ε/4, and resum the nonnegative double series (Tonelli) to get absolute convergence at c − ε/4. `lseries_abscissa_le_of_regular` assumes that the series converges absolutely somewhere and that a function f, holomorphic on an open set U containing every real y > θ, equals the series at the points of U right of the abscissa; a meromorphic continuation to Re s > θ that is regular on the real axis is the case where U is that half-plane minus the poles.

B5, B11 and B12 in [Landau.lean](Farey/Landau.lean) use the same Taylor argument for ∫ exp(sX) dμ with X ≤ 0 almost everywhere. `IsAbscissa` requires convergence for every real t > c and divergence for t < c. It allows either behavior at c. The sampled series uses point masses wₙ ≥ 0 and X(n) = −uₙ with uₙ ≥ 0. The Mellin transform uses the measure g(x) dx/x on [1, ∞) and X(x) = −log x. In both cases Lean proves the equality of the complex transforms on the convergence half-plane and matches the real convergence conditions. Applying these results to a specific sequence still requires proving the sign and continuation hypotheses.

C1 in [Gaussian.lean](Farey/Gaussian.lean) defines V∗(X) as the expectation of V(X exp Z) for a standard normal Z. The bound |V∗(X)| ≤ X^A exp(A²/2) holds for X > 0 and A ≥ 1. On writing X = exp u and y = exp v, the double integral on s = c + it has an integrable majorant proportional to exp(−t²/2) exp((1−c)v) on v ≥ 0. Integrating first in v gives (2.3). Integrating first in t gives the Gaussian density. This proves the contour identity on c > 1 without a contour shift.

C2 has three supporting proofs in the same file. Lean bounds |b∗(v)| by v^(−A) exp(A²/2) for v > 0 and A ≥ 0, splits ζ(s+1)/ζ(s) into the three terms of the reconstruction proof for Re s > 1, and checks the exponent at the canonical cutoff. C2 is split into C4–C7.

C4, also in [Gaussian.lean](Farey/Gaussian.lean), proves the smoothed Perron formula. For v > 0 and c > 0, `smoothB_eq_contour` gives b∗(v) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · v^(−s) dt on s = c + it, by the Fubini argument of C1 with b in place of V: in logarithmic coordinates the w-integral is the Mellin transform W(s)/s of b and the t-integral is Gaussian. `norm_perronWeight_le` bounds the weight by e^(c²/2) c⁻¹ e^(−t²/2). For X > 0 and coefficients with ∑ |a(n)| n^(−c) < ∞ (Mathlib's `LSeriesSummable`), `smoothB_series_eq_contour` proves that ∑_{n ≥ 1} a(n) b∗(n/X) converges to (2π)⁻¹ ∫ e^(s²/2) W(s)/s · L(a, s) X^s dt. The three-term splitting of V∗(X) (C9), the omitted-square bound (3.6) (C10), the bounds for ζ on Re s = 1/2 (C6), and the contour shift, residue and vertical tail of the quadratic term (C7) remain open.

C8, also in [Gaussian.lean](Farey/Gaussian.lean), treats the linear term 2∑_{a≤H} μ(a) B_X(a) with B_X(a) = ∑_{j ≥ 1} b∗(aj/X)/j (`linearB`; Lean sums over all j ≥ 0, and the j = 0 term is b∗(0)/0 = 0). It proves that b and b∗ are decreasing and b∗ ≥ 0, that the series converges for X > 0 and a ≥ 1 (`summable_linearB`, from b∗(v) ≤ e^(1/2)/v), that B_X is nonnegative and decreasing in a ≥ 1, and that B_X(a) ≤ log X + 2 for X ≥ 1 (`linearB_le`). The last bound averages the harmonic bound ∑_{j ≤ Y} 1/j ≤ 1 + log Y over Y = X e^Z, with log Y ≤ log X + e^(Z−1), so the expectation is at most 1 + log X + e^(−1/2). Abel summation then gives `abs_linear_term_le`: if |M(n)| ≤ K for every n ≤ H, then |2∑_{a≤H} μ(a) B_X(a)| ≤ 2(log X + 2)K. That this sum is the linear term of V∗(X) is C9. The Vinogradov–Korobov bound for M(t) is not formalized; it enters only in C3.

C6 in [Strip.lean](Farey/Strip.lean) defines `fractIntegral s` = ∫₁^∞ {x} x^(−s−1) dx and proves `zeta_eq_fractIntegral`: ζ(s) = s/(s−1) − s · fractIntegral s for Re s > 0 and s ≠ 1. For Re s > 1 this is Abel summation with coefficients 1 (Mathlib's `LSeries_eq_mul_integral`, ⌊t⌋ = t − {t}). The continuation uses the identity theorem on the half-plane Re s > 0 for Mathlib's entire function `riemannZeta₁` = (s−1)ζ(s) and s − s(s−1) · fractIntegral s; the latter is holomorphic because fractIntegral is the Mellin transform at −s of the bounded function 1_{x>1}{x} (`differentiableAt_fractIntegral`). From |fractIntegral s| ≤ 1/Re s (`norm_fractIntegral_le`) it derives |ζ(s)/s| ≤ |s−1|⁻¹ + 1/Re s (`norm_zeta_div_le`), hence |ζ(s)/s| ≤ |s−1|⁻¹ + 2 ≤ 4 on Re s = 1/2 (`norm_zeta_div_le_of_re_eq_half`, `norm_zeta_div_le_four`). Comparing the Dirichlet series with the formula at the real point gives |ζ(s)| ≤ Re s/(Re s − 1) for Re s > 1 (`norm_zeta_le_of_one_lt_re`), so |ζ(s+1)| ≤ 3 for every Re s ≥ 1/2 (`norm_zeta_add_one_le_three`). The linear growth is `norm_zeta_le_mul`, |ζ(s)| ≤ |s|(|s−1|⁻¹ + 1/Re s), and `norm_zeta_le_three_mul`, |ζ(s)| ≤ 3|s| for Re s ≥ 1/2 and |Im s| ≥ 1; it holds on the whole half-plane, not only on 1/2 ≤ Re s ≤ 2. The contour shift that uses these bounds is C7.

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
