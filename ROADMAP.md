# Farey verification roadmap

[Map](docs/roadmap.svg) · [Interactive dependency graph](https://josiahpark.github.io/farey-lean-formalization/?view=graph) · [Full SVG](docs/dependencies.svg) · [Paper · arXiv:2612.25953v1](https://arxiv.org/abs/2612.25953v1)

**168 public theorems audited** across 16 modules · [Axiom report](verification/STATUS.md)

**25 of 43 work items verified** · 7 ready · 11 waiting

**4 of 17 paper results verified** · 8 partial · 5 open · [Paper results](#paper-results)

**Next in checklist order** · [C7 · Contour shift](https://josiahpark.github.io/farey-lean-formalization/#C7)

**Also ready** · [C9 · Three-term splitting](https://josiahpark.github.io/farey-lean-formalization/#C9), [D3 · Quadrature](https://josiahpark.github.io/farey-lean-formalization/#D3), [E2 · Local reciprocal](https://josiahpark.github.io/farey-lean-formalization/#E2), [E5 · Inert primes](https://josiahpark.github.io/farey-lean-formalization/#E5), [F1 · Weak Mertens](https://josiahpark.github.io/farey-lean-formalization/#F1), [F2 · Spectral input](https://josiahpark.github.io/farey-lean-formalization/#F2)

## A · Discrepancy and transport (§1)

- [x] **A1 · Energy positivity** — For any positive-node list, the sum of squared deviations from k/m is nonnegative.
  - Needs no earlier item · [energy_nonneg](Farey/Discrepancy.lean#L10)
- [x] **A2 · Rank error** — For m > 0, the mean squared error of predicting k by m aₖ equals m E.
  - Needs A1 · [rank_error](Farey/Discrepancy.lean#L14)
- [x] **A3 · Cell integration** — Expand the difference of endpoint cubes divided by three as the quadratic cell error plus its linear and constant terms for m ≠ 0.
  - Needs no earlier item · [cell_error](Farey/Discrepancy.lean#L26)
- [x] **A4 · Cancellation** — Assuming both node sums equal (m+1)/2, the sum of aₖ − k/m vanishes.
  - Needs no earlier item · [reflection_sum](Farey/Discrepancy.lean#L33)
- [x] **A5 · Farey reflection** — Construct the ordered reduced nodes of order n, omit zero and retain one. Prove the two sum hypotheses of A4 from reflection and the arithmetic series.
  - Needs no earlier item · [positiveNodes_sum](Farey/Nodes.lean#L76), [node_sum](Farey/Nodes.lean#L114), [grid_sum](Farey/Nodes.lean#L137), [farey_reflection_sum](Farey/Nodes.lean#L160)
- [x] **A6 · Transport formula** — Equation (1.1). The monotone plan attains the least squared cost E(n)/m + 1/(3m²) over split Borel couplings with the prescribed marginals.
  - Needs A3 A4 A5 · [integrate_cell](Farey/Transport.lean#L11), [farey_cell_cost](Farey/Transport.lean#L23), [price_step](Farey/Transport.lean#L46), [cell_minimum](Farey/Transport.lean#L53), [node_strict](Farey/Transport.lean#L90), [diagonal_eval](Farey/Transport.lean#L120), [diagonal_admissible](Farey/Transport.lean#L131), [monotone_optimal](Farey/Transport.lean#L141), [transport_formula](Farey/Transport.lean#L163)

## B · Quadratic form and Mellin transform (§2)

- [x] **B1 · Ramanujan sums** — For every positive h, the sum of exp(2πihq) over the ordered positive Farey nodes q equals ∑_{d∣h, d≤n} d M(⌊n/d⌋). The grid decomposition holds for every complex test function.
  - Needs A5 · [sum_multiples](Farey/Quadratic.lean#L12), [mobius_mass](Farey/Quadratic.lean#L32), [denominator_weight](Farey/Quadratic.lean#L59), [grid_reindex](Farey/Quadratic.lean#L67), [farey_grid_decomposition](Farey/Quadratic.lean#L102), [grid_root_one](Farey/Quadratic.lean#L128), [grid_root_pow](Farey/Quadratic.lean#L144), [phase_grid](Farey/Quadratic.lean#L151), [full_grid_sum](Farey/Quadratic.lean#L157), [ramanujan_sum](Farey/Quadratic.lean#L182), [node_ramanujan_sum](Farey/Quadratic.lean#L204)
- [x] **B2 · Parseval step** — Compute ∫₀¹ D² by intervals (m E + 1/12) and through D(x) = −∑ M(n/d) ψ(dx) with Franel's integral ∫₀¹ ψ(ax)ψ(bx) = gcd(a,b)²/(12ab), giving 12mE + 1 = vᵀGv.
  - Needs B1 · [sum_saw_add_div](Farey/Parseval.lean#L48), [sum_saw_coprime](Farey/Parseval.lean#L95), [franel_step](Farey/Parseval.lean#L128), [franel_coprime](Farey/Parseval.lean#L179), [franel_integral](Farey/Parseval.lean#L197), [farey_grid_decomposition_real](Farey/Parseval.lean#L246), [countBelow_grid](Farey/Parseval.lean#L282), [discrepancy_eq](Farey/Parseval.lean#L315), [integral_discrepancy_sq_eq_gcdForm](Farey/Parseval.lean#L335), [node_card](Farey/Parseval.lean#L379), [integral_discrepancy_sq](Farey/Parseval.lean#L473), [parseval_step](Farey/Parseval.lean#L533)
- [x] **B3 · Divisor squares** — Factor gcd(a,b)² by Jordan's totient J₂ = μ * (·)² and obtain vᵀGv = ∑ w(d) F(n/d)², F = ∑ f with f = μ * (1/j), |f(j)| ≤ 1 and 6/π² ≤ w(d) ≤ 1. With B2 this completes Lemma 2.1.
  - Needs B2 · [sum_moebius_mul_eq_prod](Farey/Divisor.lean#L44), [sum_divisors_jordanTwo](Farey/Divisor.lean#L81), [jordanTwo_apply](Farey/Divisor.lean#L103), [sum_divisors_sq_weight](Farey/Divisor.lean#L119), [gcdForm_eq_weighted](Farey/Divisor.lean#L150), [fareyF_eq_sum](Farey/Divisor.lean#L204), [abs_fareyf_le](Farey/Divisor.lean#L228), [weight_le_one](Farey/Divisor.lean#L245), [inv_zeta_two_le_weight](Farey/Divisor.lean#L263)
- [x] **B4 · Signed transform** — Continue the signed Mellin transform (2.3) meromorphically to Re s > 0. Its value at one is zero. Its poles are exactly the zeta zeros in this half-plane, with matching multiplicities. A holomorphic extension through a point excludes a zero there.
  - Needs B3 B7 B8 B9 · [analyticAt_regularZeta](Farey/Poles.lean#L33), [signedTransform_eq](Farey/Poles.lean#L65), [signedTransform_one](Farey/Poles.lean#L76), [meromorphicAt_signedTransform](Farey/Poles.lean#L79), [analyticAt_signedTransform](Farey/Poles.lean#L83), [signedTransform_order](Farey/Poles.lean#L92), [signedTransform_pole_iff](Farey/Poles.lean#L110), [zeta_ne_zero_of_signedTransform_extension](Farey/Poles.lean#L134), [signedTransform_eq_mellin](Farey/Poles.lean#L142)
- [x] **B5 · Positivity** — Lemma 2.2. For a positive measure and X ≤ 0 almost everywhere, ∫ exp(sX) dμ is singular at its finite real abscissa c. If it extends holomorphically to an open set containing every real y > θ, then c ≤ θ.
  - Needs B10 B11 B12 · [laplace_singular_at_abscissa](Farey/Landau.lean#L52), [laplace_abscissa_le_of_regular](Farey/Landau.lean#L121)
- [x] **B6 · Sobolev error** — Equation (1.2). For absolutely continuous f on [0, 1] with ∫₀¹ f'² ≤ 1, integration by parts gives I_n(f) − ∫₀¹ f = −∫₀¹ f′K with K = N/m − x; Cauchy–Schwarz and the extremal f′ ∝ −K show the worst case equals W₂(νₙ, λ).
  - Needs A5 A6 B2 · [integral_discrepancy](Farey/Sobolev.lean#L93), [integral_kernel_sq](Farey/Sobolev.lean#L163), [quadError_eq](Farey/Sobolev.lean#L221), [abs_integral_deriv_mul_kernel_le](Farey/Sobolev.lean#L319), [sobolev_worst_case](Farey/Sobolev.lean#L395), [sobolev_eq_transport](Farey/Sobolev.lean#L446)
- [x] **B7 · Cutoff transform** — For b(v) = ∫₁² 1_{tv≤1} dt and W(s) = ∫₁² t^(−s) dt: 0 ≤ b ≤ 1, b = 1 on (0, 1/2], b = 1/v − 1 on [1/2, 1], b = 0 on [1, ∞); ∫₀^∞ b(v) v^(s−1) dv = W(s)/s for Re s > 0; W(s) = (2^(1−s) − 1)/(1 − s) for s ≠ 1, W(1) = log 2, |W(s)| ≤ 1 for Re s ≥ 0, and every zero of W has real part 1.
  - Needs no earlier item · [cutoffB_nonneg](Farey/Mellin.lean#L56), [cutoffB_eq_one](Farey/Mellin.lean#L63), [cutoffB_eq_zero](Farey/Mellin.lean#L75), [cutoffB_eq_of_mem](Farey/Mellin.lean#L88), [cutoffB_le_one](Farey/Mellin.lean#L107), [mellin_cutoffB](Farey/Mellin.lean#L196), [multiplierW_eq](Farey/Mellin.lean#L214), [multiplierW_one](Farey/Mellin.lean#L222), [re_eq_one_of_multiplierW_eq_zero](Farey/Mellin.lean#L228), [norm_multiplierW_le](Farey/Mellin.lean#L245)
- [x] **B8 · Dirichlet series** — For Re s > 1, the series ∑ f(j) j^(−s) with f = μ * (1/j) converges absolutely and equals ζ(s+1)/ζ(s).
  - Needs B3 · [fareyf_eq_convolution](Farey/Mellin.lean#L304), [abscissaOfAbsConv_fareyf_le](Farey/Mellin.lean#L317), [lseriesSummable_fareyf](Farey/Mellin.lean#L322), [lseries_fareyf](Farey/Mellin.lean#L363), [lseriesHasSum_fareyf](Farey/Mellin.lean#L375), [hasSum_fareyf_div_cpow](Farey/Mellin.lean#L386), [summable_norm_fareyf_div_cpow](Farey/Mellin.lean#L397)
- [x] **B9 · Mellin identity** — Equation (2.3). V(X) = ∑ f(j) b(j/X) = ∫₁² F(X/t) dt vanishes for X < 1 and satisfies |V(X)| ≤ X; for Re s > 1, ∫₀^∞ V(X) X^(−s−1) dX = W(s)ζ(s+1)/(sζ(s)).
  - Needs B7 B8 · [hasSum_signedV](Farey/Mellin.lean#L442), [signedV_eq_integral](Farey/Mellin.lean#L509), [signedV_eq_zero](Farey/Mellin.lean#L454), [abs_signedV_le](Farey/Mellin.lean#L459), [measurable_cutoffB](Farey/Mellin.lean#L547), [mellinConvergent_cutoffB](Farey/Mellin.lean#L556), [measurable_signedV](Farey/Mellin.lean#L583), [mellinConvergent_signedV](Farey/Mellin.lean#L601), [mellin_signedV](Farey/Mellin.lean#L742), [integral_signedV_mul_cpow](Farey/Mellin.lean#L762)
- [x] **B10 · Dirichlet series positivity** — Lemma 2.2 for ordinary Dirichlet series. For a(n) ≥ 0 with real abscissa of absolute convergence c, no function holomorphic on a disk around c agrees with ∑ a(n) n^(−s) on its part right of c; if the series continues holomorphically to an open set containing every real y > θ, then c ≤ θ.
  - Needs no earlier item · [lseries_singular_at_abscissa](Farey/Positivity.lean#L77), [lseries_abscissa_le_of_regular](Farey/Positivity.lean#L196)
- [x] **B11 · Generalized Dirichlet positivity** — Lemma 2.2 for generalized Dirichlet series ∑ wₙ e^(−s uₙ) with wₙ ≥ 0 and uₙ ≥ 0: a singularity at the real abscissa of absolute convergence c, and c ≤ θ when the series continues holomorphically to an open set containing every real y > θ. This is the form used for the sampled transform in the proof of Theorem 4.3.
  - Needs no earlier item · [sampled_singular_at_abscissa](Farey/Landau.lean#L161), [sampled_abscissa_le_of_regular](Farey/Landau.lean#L171)
- [x] **B12 · Mellin positivity** — Lemma 2.2 for Mellin transforms ∫₁^∞ g(X) X^(−s−1) dX of nonnegative locally integrable g: a singularity at the real abscissa of convergence c, and c ≤ θ when the transform continues holomorphically to an open set containing every real y > θ. This is the form applied to C X^θ − V(X) after (2.3).
  - Needs no earlier item · [mellin_singular_at_abscissa](Farey/Landau.lean#L241), [mellin_abscissa_le_of_regular](Farey/Landau.lean#L253)

## C · Gaussian reconstruction (§3)

- [x] **C1 · Gaussian integral** — For X > 0, prove the absolutely convergent smoothed cutoff series and Mellin contour formula on every line Re s = c > 1. For A ≥ 1, bound |V*(X)| by X^A exp(A²/2).
  - Needs B4 · [smoothV_majorant](Farey/Gaussian.lean#L22), [smoothV_hasSum](Farey/Gaussian.lean#L71), [integrable_smoothIntegrand](Farey/Gaussian.lean#L204), [smoothV_eq_contour](Farey/Gaussian.lean#L210)
- [ ] **C2 · Truncation error** — Lean proves the Gaussian cutoff bound, the three-term decomposition of ζ(s+1)/ζ(s) and the exponent identity for the omitted square. Bound the omitted sum and linear term, shift the quadratic contour with its residue and estimate its vertical tail.
  - Needs C1 C4 C5 C6 C7 · Supporting lemmas only · [smoothB_majorant](Farey/Gaussian.lean#L224), [zeta_reciprocal_split](Farey/Gaussian.lean#L246), [omitted_square_exponent](Farey/Gaussian.lean#L255)
- [ ] **C3 · Theorem 3.1** — For each fixed K ≥ 1, prove J_K(X) + V*(X)/√X = O_K((log X)^(−K−1/2)).
  - Needs C2 · Target `Farey/Gaussian.lean`
- [x] **C4 · Smoothed Perron formula** — For v > 0 and c > 0, b*(v) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s · v^(−s) dt on s = c + it. For X > 0 and coefficients a with ∑ |a(n)| n^(−c) < ∞, the series ∑ a(n) b*(n/X) converges to (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ∑ a(n) n^(−s) · X^s dt.
  - Needs C1 · [norm_perronWeight_le](Farey/Gaussian.lean#L296), [smoothB_eq_contour](Farey/Gaussian.lean#L428), [integrable_perronIntegrand](Farey/Gaussian.lean#L446), [smoothB_series_eq_contour](Farey/Gaussian.lean#L474)
- [ ] **C5 · Omitted square and linear term** — Split V*(X) by the three-term identity into 2∑_{a≤H} μ(a) B_X(a) with B_X(a) = ∑_j b*(aj/X)/j, minus the quadratic contour integral on Re s = c > 1, plus the omitted square R_H(X). Prove (3.6): |R_H(X)| ≤ ζ(A)ζ(A+1) e^(A²/2) X^A H^(2(1−A))/(A−1)² for A > 1. Show B_X is nonnegative, decreasing and at most L + 2 for X ≥ 1, so Abel summation bounds the linear term by 2(L+2) max_{t≤H} |M(t)|.
  - Needs C4 C8 C9 C10 · Target `Farey/Gaussian.lean`
- [x] **C6 · Zeta in the strip** — For Re s > 0 and s ≠ 1, ζ(s) = s/(s−1) − s ∫₁^∞ {x} x^(−s−1) dx. Hence |ζ(s)/s| ≤ |s−1|⁻¹ + 2 ≤ 4 and |ζ(s+1)| ≤ 3 on Re s = 1/2, and |ζ(s)| grows at most linearly in |s| on 1/2 ≤ Re s ≤ 2 away from s = 1.
  - Needs no earlier item · [integrableOn_fractIntegrand](Farey/Strip.lean#L59), [differentiableAt_fractIntegral](Farey/Strip.lean#L155), [zeta_eq_fractIntegral](Farey/Strip.lean#L164), [norm_fractIntegral_le](Farey/Strip.lean#L208), [norm_zeta_div_le](Farey/Strip.lean#L220), [norm_zeta_div_le_of_re_eq_half](Farey/Strip.lean#L232), [norm_zeta_div_le_four](Farey/Strip.lean#L241), [norm_zeta_le_of_one_lt_re](Farey/Strip.lean#L256), [norm_zeta_add_one_le_three](Farey/Strip.lean#L306), [norm_zeta_le_mul](Farey/Strip.lean#L317), [norm_zeta_le_three_mul](Farey/Strip.lean#L328)
- [ ] **C7 · Contour shift** — For integers H ≥ 1 and T ≥ 1, shift the quadratic contour integral of e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s from Re s = c > 1 to Re s = 1/2. The only crossed pole is s = 1, with residue C_* X D_H(1)². The horizontal sides vanish by Gaussian decay. Pairing conjugate halves of the new line gives √X I_{X;H,T}, with a vertical tail of at most 20 H e^(−T²/2)/T after division by √X.
  - Needs C1 C6 · Target `Farey/Gaussian.lean`
- [x] **C8 · Linear term** — Let B_X(a) = ∑_{j≥1} b*(aj/X)/j. For X > 0 and a ≥ 1 the series converges, B_X is nonnegative and decreasing in a, and B_X(a) ≤ L + 2 for X ≥ 1 with L = log X, by averaging ∑_{j≤Y} 1/j ≤ 1 + log Y over Y = Xe^Z. Abel summation bounds the linear term: |2∑_{a≤H} μ(a) B_X(a)| ≤ 2(L+2) max_{n≤H} |M(n)|.
  - Needs C1 · [cutoffB_anti](Farey/Gaussian.lean#L558), [smoothB_nonneg](Farey/Gaussian.lean#L570), [smoothB_anti](Farey/Gaussian.lean#L584), [summable_linearB](Farey/Gaussian.lean#L592), [linearB_nonneg](Farey/Gaussian.lean#L616), [linearB_anti](Farey/Gaussian.lean#L620), [linearB_le](Farey/Gaussian.lean#L733), [abs_linear_term_le](Farey/Gaussian.lean#L788)
- [ ] **C9 · Three-term splitting** — For X > 0, integer H ≥ 1 and c > 1, V*(X) = 2∑_{a≤H} μ(a) B_X(a) − (2π)⁻¹ ∫ e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s dt + R_H(X) on s = c + it, with R_H(X) = ∑ r_H(n) b*(n/X), where r_H is the Dirichlet convolution of 1/j, 1 and two copies of μ·1_{a>H}. Apply the three-term identity for ζ(s+1)/ζ(s) inside (3.1) and the smoothed Perron formula C4 to the linear and omitted terms.
  - Needs C4 C8 · Target `Farey/Gaussian.lean`
- [ ] **C10 · Omitted-square bound** — Equation (3.6). For A > 1, |R_H(X)| ≤ ζ(A)ζ(A+1) e^(A²/2) X^A H^(2(1−A))/(A−1)², from b*(v) ≤ e^(A²/2) v^(−A), |r_H| ≤ the convolution of the absolute values and ∑_{a>H} a^(−A) ≤ H^(1−A)/(A−1).
  - Needs C9 · Target `Farey/Gaussian.lean`

## D · Sparse sampling and the RH criterion (§4)

- [x] **D1 · Negative part** — For nonnegative B, the lower bound −B(n) ≤ J(n) for n ≥ 1 is equivalent to max(0,−J(n)) ≤ B(n).
  - Needs no earlier item · [one_sided_iff](Farey/Sampling.lean#L7)
- [x] **D2 · Finite prefix** — For strictly positive W, extend a tail bound J(n) ≥ −C W(n) to n ≥ 1 by increasing the constant.
  - Needs no earlier item · [absorb_prefix](Farey/Sampling.lean#L18)
- [ ] **D3 · Quadrature** — Lemma 4.1. Prove the holomorphic continuation of the sampled Gaussian quadrature error with weights (2a/3)n^(−1/3).
  - Needs no earlier item · Target `Farey/Quadrature.lean`
- [ ] **D4 · Exact exponent** — Theorem 4.3. For 0 < a ≤ (9π²)^(1/3), show the limsup of log(1 + max(0,−J_K(Xₙ))) / log Xₙ equals Θ − 1/2, including the subpower reconstruction variant.
  - Needs B4 B5 C3 D3 E2 · Target `Farey/Exponent.lean`
- [x] **D5 · Limsup criterion** — Show that vanishing of this nonnegative exponent is equivalent to the family of lower bounds for every ε > 0. Lean proves the convergence form and the real-limsup form with upper boundedness.
  - Needs D1 D2 · [tendsto_negativePartExponent_iff_subpower](Farey/Subpower.lean#L93), [limsup_negativePartExponent_iff_subpower](Farey/Subpower.lean#L104), [bounded_limsup_negativePartExponent_iff_subpower](Farey/Subpower.lean#L123)
- [ ] **D6 · Corollary 4.4** — For Xₙ = exp(a n^(2/3)), a > 0, Lean derives RH iff each ε > 0 admits C ≥ 0 with J(n) ≥ −C Xₙ^ε for all n ≥ 1. If RH fails, a fixed ε gives arbitrarily late violations for every C. Both deductions require eventual upper boundedness of the exponent and its limsup formula Θ − 1/2. Prove these for J(n) = J_K(Xₙ) in Theorem 4.3.
  - Needs D4 D5 · Supporting lemmas only · [reflect_zero_left](Farey/Criterion.lean#L23), [rh_iff_zero_upper_bound](Farey/Criterion.lean#L48), [sampleScale_eq](Farey/Criterion.lean#L65), [one_lt_sampleScale](Farey/Criterion.lean#L69), [tendsto_sampleScale](Farey/Criterion.lean#L74), [rh_iff_subpower_of_exact_exponent](Farey/Criterion.lean#L85), [zeroRealParts_lub](Farey/Criterion.lean#L103), [rh_iff_sparse_of_exact_exponent](Farey/Criterion.lean#L113), [frequent_violations_of_not_rh](Farey/Criterion.lean#L133)

## E · Conditional estimates (§§5–6)

- [ ] **E1 · Mertens transfer** — Theorem 5.1. Under RH and the cited Mertens inputs, transfer each envelope to the Farey quantities.
  - Needs B3 C3 · Target `Farey/Bounds.lean`
- [ ] **E2 · Local reciprocal** — Lemma 4.2. Assuming ζ has no zeros with Re s > β (1/2 ≤ β ≤ 1), bound 1/ζ(σ+it) for β + 1/L ≤ σ ≤ 2 as in (4.2). With β = Θ the bound is unconditional.
  - Needs no earlier item · Target `Farey/Reciprocal.lean`
- [ ] **E3 · Smoothed bound** — Theorem 5.2. Under RH and for log X ≥ 1, prove the explicit bound (5.5) for V*(X)/√X and deduce (5.6) for J_K.
  - Needs E2 C3 · Target `Farey/Bounds.lean`
- [ ] **E4 · Explicit cutoff** — Corollary 5.3. Under RH, for L = log X ≥ 2 × 10⁷ with H = ⌈√X e^(2√L)⌉ and T = 4√L, verify (5.7): |J_{H,T}(X)| ≤ e^(3√L).
  - Needs E3 C2 · Target `Farey/Bounds.lean`
- [ ] **E5 · Inert primes** — Theorem 6.1. Assuming Dirichlet GRH, prove (6.4) and (6.5), including removal of higher prime powers.
  - Needs no earlier item · Target `Farey/InertPrimes.lean`

## F · Mean squares and applications (§7)

- [ ] **F1 · Weak Mertens** — Theorem 7.1. Prove the equivalence of (7.1), (7.2) and the logarithmic dyadic Farey sum (7.3) without assuming RH.
  - Needs B3 · Target `Farey/MeanSquare.lean`
- [ ] **F2 · Spectral input** — Lemma 7.2. Under RH, simplicity and (7.6), establish the spectral approximation needed for the mean square.
  - Needs no earlier item · Target `Farey/Spectrum.lean`
- [ ] **F3 · Density limit** — Theorem 7.3. Under the same hypotheses, obtain the natural-density asymptotic with the specified spectral constant.
  - Needs F2 B3 F1 · Target `Farey/Density.lean`
- [ ] **F4 · Consequences** — Corollary 7.4. Prove the pointwise estimate and track the resulting transport, quadrature, rank and counting bounds.
  - Needs F3 A2 A6 B6 B3 · Target `Farey/Applications.lean`

## Paper results

Verified means all listed items have audited proofs in the stated formulation. Partial means only some do. Open means none of the listed items has a proof yet. The last column traces unfinished items back to all ready prerequisites, including indirect ones.

| Paper result | Status | Verified items | Remaining items | Ready to start |
| --- | --- | --- | --- | --- |
| [Equation 1.1](https://josiahpark.github.io/farey-lean-formalization/#P11) · Optimal transport | Verified | [A3](https://josiahpark.github.io/farey-lean-formalization/#A3), [A4](https://josiahpark.github.io/farey-lean-formalization/#A4), [A5](https://josiahpark.github.io/farey-lean-formalization/#A5), [A6](https://josiahpark.github.io/farey-lean-formalization/#A6) | — | — |
| [Equation 1.2](https://josiahpark.github.io/farey-lean-formalization/#P12) · Sobolev quadrature | Verified | [A6](https://josiahpark.github.io/farey-lean-formalization/#A6), [B2](https://josiahpark.github.io/farey-lean-formalization/#B2), [B6](https://josiahpark.github.io/farey-lean-formalization/#B6) | — | — |
| [Lemma 2.1](https://josiahpark.github.io/farey-lean-formalization/#L21) · Quadratic identity | Verified | [B1](https://josiahpark.github.io/farey-lean-formalization/#B1), [B2](https://josiahpark.github.io/farey-lean-formalization/#B2), [B3](https://josiahpark.github.io/farey-lean-formalization/#B3) | — | — |
| [Lemma 2.2](https://josiahpark.github.io/farey-lean-formalization/#L22) · Positivity principle | Verified | [B5](https://josiahpark.github.io/farey-lean-formalization/#B5), [B10](https://josiahpark.github.io/farey-lean-formalization/#B10), [B11](https://josiahpark.github.io/farey-lean-formalization/#B11), [B12](https://josiahpark.github.io/farey-lean-formalization/#B12) | — | — |
| [Theorem 3.1](https://josiahpark.github.io/farey-lean-formalization/#T31) · Gaussian reconstruction | Partial | [C1](https://josiahpark.github.io/farey-lean-formalization/#C1), [C4](https://josiahpark.github.io/farey-lean-formalization/#C4), [C6](https://josiahpark.github.io/farey-lean-formalization/#C6), [C8](https://josiahpark.github.io/farey-lean-formalization/#C8) | [C2](https://josiahpark.github.io/farey-lean-formalization/#C2), [C5](https://josiahpark.github.io/farey-lean-formalization/#C5), [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9), [C10](https://josiahpark.github.io/farey-lean-formalization/#C10), [C3](https://josiahpark.github.io/farey-lean-formalization/#C3) | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9) |
| [Lemma 4.1](https://josiahpark.github.io/farey-lean-formalization/#L41) · Holomorphic quadrature | Open | — | [D3](https://josiahpark.github.io/farey-lean-formalization/#D3) | [D3](https://josiahpark.github.io/farey-lean-formalization/#D3) |
| [Lemma 4.2](https://josiahpark.github.io/farey-lean-formalization/#L42) · Reciprocal zeta estimate | Open | — | [E2](https://josiahpark.github.io/farey-lean-formalization/#E2) | [E2](https://josiahpark.github.io/farey-lean-formalization/#E2) |
| [Theorem 4.3](https://josiahpark.github.io/farey-lean-formalization/#T43) · Exact sampled exponent | Partial | [B4](https://josiahpark.github.io/farey-lean-formalization/#B4), [B7](https://josiahpark.github.io/farey-lean-formalization/#B7), [B8](https://josiahpark.github.io/farey-lean-formalization/#B8), [B9](https://josiahpark.github.io/farey-lean-formalization/#B9), [B5](https://josiahpark.github.io/farey-lean-formalization/#B5), [B10](https://josiahpark.github.io/farey-lean-formalization/#B10), [B11](https://josiahpark.github.io/farey-lean-formalization/#B11), [B12](https://josiahpark.github.io/farey-lean-formalization/#B12) | [C3](https://josiahpark.github.io/farey-lean-formalization/#C3), [D3](https://josiahpark.github.io/farey-lean-formalization/#D3), [E2](https://josiahpark.github.io/farey-lean-formalization/#E2), [D4](https://josiahpark.github.io/farey-lean-formalization/#D4) | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9), [D3](https://josiahpark.github.io/farey-lean-formalization/#D3), [E2](https://josiahpark.github.io/farey-lean-formalization/#E2) |
| [Corollary 4.4](https://josiahpark.github.io/farey-lean-formalization/#C44) · One-sided RH criterion | Partial | [D1](https://josiahpark.github.io/farey-lean-formalization/#D1), [D2](https://josiahpark.github.io/farey-lean-formalization/#D2), [D5](https://josiahpark.github.io/farey-lean-formalization/#D5) | [D4](https://josiahpark.github.io/farey-lean-formalization/#D4), [D6](https://josiahpark.github.io/farey-lean-formalization/#D6) | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9), [D3](https://josiahpark.github.io/farey-lean-formalization/#D3), [E2](https://josiahpark.github.io/farey-lean-formalization/#E2) |
| [Theorem 5.1](https://josiahpark.github.io/farey-lean-formalization/#T51) · Mertens transfer under RH | Partial | [B3](https://josiahpark.github.io/farey-lean-formalization/#B3) | [C3](https://josiahpark.github.io/farey-lean-formalization/#C3), [E1](https://josiahpark.github.io/farey-lean-formalization/#E1) | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9) |
| [Theorem 5.2](https://josiahpark.github.io/farey-lean-formalization/#T52) · Smoothed bound under RH | Open | — | [C3](https://josiahpark.github.io/farey-lean-formalization/#C3), [E2](https://josiahpark.github.io/farey-lean-formalization/#E2), [E3](https://josiahpark.github.io/farey-lean-formalization/#E3) | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9), [E2](https://josiahpark.github.io/farey-lean-formalization/#E2) |
| [Corollary 5.3](https://josiahpark.github.io/farey-lean-formalization/#C53) · Explicit cutoff under RH | Partial | [C4](https://josiahpark.github.io/farey-lean-formalization/#C4), [C6](https://josiahpark.github.io/farey-lean-formalization/#C6), [C8](https://josiahpark.github.io/farey-lean-formalization/#C8) | [C2](https://josiahpark.github.io/farey-lean-formalization/#C2), [C5](https://josiahpark.github.io/farey-lean-formalization/#C5), [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9), [C10](https://josiahpark.github.io/farey-lean-formalization/#C10), [E3](https://josiahpark.github.io/farey-lean-formalization/#E3), [E4](https://josiahpark.github.io/farey-lean-formalization/#E4) | [C7](https://josiahpark.github.io/farey-lean-formalization/#C7), [C9](https://josiahpark.github.io/farey-lean-formalization/#C9), [E2](https://josiahpark.github.io/farey-lean-formalization/#E2) |
| [Theorem 6.1](https://josiahpark.github.io/farey-lean-formalization/#T61) · Inert primes under Dirichlet GRH | Open | — | [E5](https://josiahpark.github.io/farey-lean-formalization/#E5) | [E5](https://josiahpark.github.io/farey-lean-formalization/#E5) |
| [Theorem 7.1](https://josiahpark.github.io/farey-lean-formalization/#T71) · Weak Mertens equivalence | Partial | [B3](https://josiahpark.github.io/farey-lean-formalization/#B3) | [F1](https://josiahpark.github.io/farey-lean-formalization/#F1) | [F1](https://josiahpark.github.io/farey-lean-formalization/#F1) |
| [Lemma 7.2](https://josiahpark.github.io/farey-lean-formalization/#L72) · Spectral approximation | Open | — | [F2](https://josiahpark.github.io/farey-lean-formalization/#F2) | [F2](https://josiahpark.github.io/farey-lean-formalization/#F2) |
| [Theorem 7.3](https://josiahpark.github.io/farey-lean-formalization/#T73) · Conditional density limit | Partial | [B3](https://josiahpark.github.io/farey-lean-formalization/#B3) | [F1](https://josiahpark.github.io/farey-lean-formalization/#F1), [F2](https://josiahpark.github.io/farey-lean-formalization/#F2), [F3](https://josiahpark.github.io/farey-lean-formalization/#F3) | [F1](https://josiahpark.github.io/farey-lean-formalization/#F1), [F2](https://josiahpark.github.io/farey-lean-formalization/#F2) |
| [Corollary 7.4](https://josiahpark.github.io/farey-lean-formalization/#C74) · Bounds and applications | Partial | [B3](https://josiahpark.github.io/farey-lean-formalization/#B3) | [F3](https://josiahpark.github.io/farey-lean-formalization/#F3), [F4](https://josiahpark.github.io/farey-lean-formalization/#F4) | [F1](https://josiahpark.github.io/farey-lean-formalization/#F1), [F2](https://josiahpark.github.io/farey-lean-formalization/#F2) |

## Updating the roadmap

Choose a ready item and read its hypotheses in the paper. Add its proof to the indicated module, import it in `Farey.lean` and list its theorem names in [the roadmap data](docs/roadmap_config.json) once the item is complete. For an incomplete item, use a final object such as `{"support": ["lemma_name"]}` in place of theorem names. These links do not count toward completion. CI audits the declarations and regenerates the reports using the [paper result mappings](tools/results.json).
