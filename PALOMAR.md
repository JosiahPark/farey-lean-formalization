# Farey comparison map

The [Palomar package](https://github.com/JosiahPark/farey-palomar) compares 30 declarations for 17 labels in [the paper](https://arxiv.org/abs/2612.25953v1). The development audit checks each name against its assigned roadmap items and [axiom report](verification/STATUS.md). See [the checklist](ROADMAP.md#paper-results) for exact source lines.

Each development theorem `Farey.n` has a corresponding target `FareyStatement.n` in the package. The latter restates the full type in the Mathlib context of the Challenge. Its proof applies the original theorem. The finiteness of the set of ordinates up to T is compared explicitly because the negative-moment and spectral inputs depend on that set.

| Source | Declarations in `Farey` | Scope and premises |
| --- | --- | --- |
| Equation 1.1 | [`transport_formula`](Farey/Transport.lean) | Minimum quadratic cost over split Borel plans on the uniform cells, for positive order. The proof does not identify every joint-measure formulation with this encoding. |
| Equation 1.2 | [`sobolev_eq_transport`](Farey/Sobolev.lean) | Attained worst-case error for absolutely continuous functions with derivative energy at most one, using the same transport plans. |
| Lemma 2.1 | [`lemma_2_1`](Farey/Parseval.lean) | The two finite identities for positive order, with the endpoint 1 included and 0 omitted. |
| Lemma 2.2 | [`laplace_singular_at_abscissa`](Farey/Landau.lean), [`laplace_abscissa_le_of_regular`](Farey/Landau.lean), [`sampled_singular_at_abscissa`](Farey/Landau.lean), [`mellin_singular_at_abscissa`](Farey/Landau.lean) | Singularity at a finite abscissa for nonpositive exponents and a positive measure, the regular-continuation bound, and the weighted-series and Mellin singularity forms. |
| Theorem 3.1 | [`theorem_3_1`](Farey/GrowthNearOne.lean) | Reconstruction for K ≥ 0 and log X ≥ 1 via the proved Mertens decay. The stronger Vinogradov–Korobov estimate is unnecessary here. |
| Lemma 4.1 | [`lemma_4_1`](Farey/Quadrature.lean), [`lemma_4_1_unique`](Farey/Quadrature.lean) | Existence and uniqueness of the holomorphic continuation with the stated measurability, growth and mesh hypotheses. |
| Lemma 4.2 | [`local_reciprocal`](Farey/Reciprocal.lean), [`local_reciprocal_theta_unconditional`](Farey/Zeros.lean) | The general reciprocal estimate assumes a zero-free half-plane. Its specialization at Θ uses the proved nonemptiness of the zero set. |
| Theorem 4.3 | [`theorem_4_3`](Farey/SampledExponent.lean) | Exact limsup for K ≥ 0 and 0 < a ≤ (9π²)^(1/3). It does not determine Θ. |
| Corollary 4.4 | [`corollary_4_4`](Farey/SampledExponent.lean), [`corollary_4_4_violations`](Farey/SampledExponent.lean) | RH equivalence and arbitrarily late violations if RH fails. Neither direction decides RH. |
| Theorem 5.1 | [`mertens_transfer_of_profile`](Farey/Bounds.lean), [`mertens_transfer_balazard`](Farey/Bounds.lean), [`mertens_transfer_bfh`](Farey/Bounds.lean) | RH plus the displayed Mertens inequality and profile conditions. Each specialized transfer retains its own Mertens inequality. The precise powers are those in `balazardEnvelope` and `bfhEnvelope`. |
| Theorem 5.2 | [`abs_smoothV_div_sqrt_le_of_rh`](Farey/Bounds.lean), [`abs_quadJ_le_exp_of_rh`](Farey/Bounds.lean) | RH implies the normalized smoothed bound and the exponential estimate for J. |
| Corollary 5.3 | [`abs_quadJ_explicit_cutoff_of_rh`](Farey/Bounds.lean) | RH implies the explicit cutoff bound for log X ≥ 2 × 10⁷. |
| Theorem 6.1 | [`inertSmooth_le_exp_of_grh`](Farey/InertZeros.lean), [`inert_family_average_le_exp_of_grh`](Farey/InertZeros.lean) | Dirichlet GRH implies the individual and finite-family estimates for prime powers and primes, with the stated modulus and prime restrictions. |
| Theorem 7.1 | [`weak_mertens_iff_farey_integral`](Farey/MeanSquare.lean), [`weak_farey_integral_iff_dyadic`](Farey/MeanSquare.lean) | Two equivalences link the weak Mertens integral, the Farey integral and the dyadic bound. No estimate is established in isolation. |
| Lemma 7.2 | [`finite_ordinates`](Farey/Spectrum.lean), [`lemma_7_2`](Farey/Spectrum.lean) | `NegativeMoment C`, `SimpleZeros`, `WeakMeanSquare mertensReal` and `SpectralApprox uMertens ngPoly` imply the limit and its positivity. |
| Theorem 7.3 | [`theorem_7_3`](Farey/Density.lean), [`theorem_7_3_exceptional`](Farey/Density.lean) | The same four premises give positivity and the dyadic, density and sum limits. The exceptional-set statement omits simplicity. |
| Corollary 7.4 | [`corollary_7_4`](Farey/Applications.lean) | `NegativeMoment C`, `WeakMeanSquare mertensReal`, `MertensPointwise` and `SpectralApprox uMertens ngPoly` give the two pointwise bounds and the eventual lower bound. |

## Maintaining the two trees

Update [the target list](tools/palomar.json) together with [the paper mapping](tools/results.json) and run `python3 tools/build_roadmap.py`. The development audit checks coverage and axiom dependencies. To compare a separate checkout, run `python3 verification/check_submission.py ../farey-palomar`. This checks source alignment. The submission also needs its own Lean build, Comparator and full Palomar preflight on the same commit.
