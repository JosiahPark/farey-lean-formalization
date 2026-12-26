# Work log

Runs of the scheduled task "Farey Lean: formalize", newest first. Each entry records the item, the
theorems added, the CI run on the `claude/farey-work` branch and anything left for the next run.

## Reserved items (read before choosing an item)

- None. Josiah lifted the reservation on E3, E4, F2 and F3 on 2026-12-23 (17:10 UTC). This replaces
  every earlier note below that says those items belong to his other session.

## 2026-12-26 · F4 · Corollary 7.4 and the Section 1 applications (live session)

- Item: F4. Branch `claude/farey-f4-corollary`, on top of `claude/farey-f3-density`, opened as
  a pull request.
- Done: new `Farey/Applications.lean`: `MertensPointwise` (the pointwise half of Ng's (7.7)),
  `corollary_7_4_F` and `corollary_7_4_E` ((7.20)), the weight count (7.17)
  (`abs_weightSum_sub_le`), the lower bound from ⌊n/d⌋ ≤ ℓ (`divisorMoment_ge`), I_F as a sum
  over unit cells (`squareIntegral_eq_sum`), `corollary_7_4_liminf` ((7.21)), `corollary_7_4`,
  `fareyW2` with `fareyW2_isGreatest`, `fareyW2_pointwise`, `fareyW2_density` ((1.3) and the
  rank asymptotic), `rank_error_pointwise` and `interval_count_sq_le` ((1.4)).
- (7.21) uses ℓ = ⌊√n/(1 + log n)⌋ and bounds ∑_{j≤ℓ} F(j)² by Theorem 7.1, so it needs only
  Theorem 7.3's hypotheses. (7.20) needs `MertensPointwise`.
- Next: C29, C22 and C18 (Josiah asked for them on 2026-12-26).

## 2026-12-26 · F3 · Theorem 7.3 (live session)

- Item: F3. Branch `claude/farey-f3-density`, opened as a pull request.
- Done: new `Farey/WeightSums.lean`: ζ(k) and ∑ μ(a)/a^k as real series (`zetaReal`,
  `moebiusSum`, `moebiusSum_eq`), w(d) = ∑_{a|d} μ(a)/a² (`weight_eq_sum`), the twisted sums
  ∑ w(d) d^(−1−iδ) and their bound for δ ≠ 0 (`norm_weightTwist_le`), ∑ w(d)/d ~ log n/ζ(3)
  (`tendsto_weightLog_div_log`), the finite energy (7.18) (`tendsto_energyT`) and
  m_n/n² → 3/π² (`tendsto_card_positiveNodes`).
  New `Farey/Density.lean`: the residual bound (7.19) (`discreteMoment_resid_le`,
  `dyMean_R_le`), the norm inequality (`abs_Q_sub_QT_le`), dyadic means, `tendsto_dyMean_Q`,
  `fareyConst` with `fareyConst_pos`, `theorem_7_3_dyadic` (7.14), the density statement (7.15),
  `theorem_7_3_exceptional`, `theorem_7_3_sum` (7.16) and `theorem_7_3`.
- C_F is stated as π²κ_F/(36ζ(3)). The paper's sum over γ > 0 also needs ζ(1/2) ≠ 0.
- Next: F4. Its bound (7.20) uses Ng's pointwise estimate (7.7) for M(x), a new hypothesis.

## 2026-12-26 · G13 · G12 iterated (live session)

- Item: G13, new in group G and added to C36's deps. Branch `claude/farey-c36-iterate`.
- Done (appended to `Farey/Karatsuba.lean`): `vinoD`, `one_le_vinoK`, `one_le_vinoD`,
  `vinogradovJ_iter_le`: J_((r+1)k,k)(P) ≤ D_r P^(E_(r+1)) for every r, with D₀ = k! and
  D_(r+1) = K_(r+1) D_r.
- D_r grows like exp(O(r k² log k + r² k)). C36 asks for exp(O(min(r, k) k² log k)), so r > k
  still needs an argument; C37 and C29 then follow.

## 2026-12-26 · H6, H7, H8 and C3 · Theorem 3.1 unconditionally (live session)

- Items: H6, H7, H8 and C3. Branch `claude/farey-h6-dyadic`, opened as a pull request.
- Done: new `Farey/DyadicSaving.lean` (H6): `phaseSum_sq_le` (one van der Corput step),
  `exists_iterated_vdc` (j steps), `iterDiffR_bounds` (the mean value theorem j times),
  `logChain_derivChain`, `blockPhase_second_diff`, `norm_phaseSum_blockPhase_le` (H5 on a
  j-fold difference), `sum_Ioc_cpow_eq_phaseSum` and `dyadicSaving`. j is chosen with
  N^(j+1/2) ≤ |t| < N^(j+3/2) and the shifts are below N^(1/(8J+8)).
  New `Farey/GrowthNearOne.lean`: `abel_bound`, `norm_block_le`, `norm_short_sum_le`,
  `smallGrowthNearOne` (H7), `mertensDecay` (H8) and `theorem_3_1` (C3, for every K ≥ 0).
- Next: F3 and F4.

## 2026-12-25 · F7 and F2 · The transfer (7.11) and Lemma 7.2 (live session)

- Items: F7 and the assembly F2. Branch `claude/farey-f7-transfer`, opened as a pull request.
- Done (appended to `Farey/Spectrum.lean`): `uMertens`, `uFarey`, `ngCoeff`, `ngPoly`,
  `spectralPoly`, `meanSq`, `SpectralApprox`, `uFarey_eq_sum`, `uFarey_eq_sum_range`,
  `integral_sq_exp_floor`, `integral_uMertens_sq_le`, `spectralPoly_eq_tsum`,
  `farey_spectral_approx` ((7.11) from Ng's (7.7) and (7.8) as hypotheses),
  `tendsto_meanSq_uFarey`, `tendsto_fareyIntegral_div_log`, `lemma_7_2`.
- Lemma 7.2 is stated as I_F(X)/log X → κ_F with κ_F > 0, under (7.6), simplicity and Ng's
  (7.7) and (7.8); RH enters only through Ng's two estimates.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51866612203
  (passed, standard axioms only).
- Next: C3, which needs H6, H7 and H8.

## 2026-12-25 · F6 · The spectral constant (live session)

- Item: F6, the second part of Lemma 7.2. Branch `claude/farey-f6-spectral-constant`, opened as
  a pull request.
- Done (appended to `Farey/Spectrum.lean`, which now imports `Farey.Zeros`): `zetaOrdinates`,
  `spectralCoeff`, `finite_zeta_zeros`, `finite_ordinates`, `zerosUpTo`, `mem_zerosUpTo`,
  `SimpleZeros`, `NegativeMoment` (the hypothesis (7.6), stated for T ≥ 1),
  `norm_spectralCoeff_sq_le`, `spectral_tail_le` (36C/T), `neg_mem_zetaOrdinates`,
  `norm_spectralCoeff_neg`, `spectral_tail_abs_le`, `kappaFT`, `kappaF`, `sum_zerosUpTo_le`,
  `summable_spectralCoeff`, `kappaFT_le_kappaF`, `kappaF_le`, `tendsto_kappaFT`, `kappaF_pos`.
  The roadmap's tail bound for T ≥ 2 holds here for T ≥ 1; |ζ(1 + ρ)| ≤ 3 replaces ζ(3/2).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51839787173
  (passed, standard axioms only).
- Next: F7 ((7.11) from Ng's (7.7) and (7.8) as hypotheses) and the assembly (7.12).

## 2026-12-25 · H5 · The second derivative test (live session)

- Item: H5, at Josiah's request. Branch `claude/farey-h5-second-derivative`, opened as a pull
  request.
- Done (appended to `Farey/ExponentialSums.lean`): `second_derivative_test` (constant 10),
  `second_derivative_test_neg` and `exists_second_derivative_test` (the roadmap statement).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51835779823
  (passed, standard axioms only).
- Next: H6 (a power saving for ∑ n^(−it) on dyadic blocks) from H4 and H5.

## 2026-12-25 · H4 · Van der Corput's inequality (live session)

- Item: H4, at Josiah's request. Branch `claude/farey-h4-van-der-corput`, opened as a pull
  request.
- Done (new `Farey/ExponentialSums.lean`, imported in `Farey.lean`): `van_der_corput`. The
  hypothesis 1 ≤ H ≤ N of the roadmap item is not needed, so the theorem holds for all N, H.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51832803365
  (passed, standard axioms only).
- Next: H5 (second derivative test) on top of this branch.

## 2026-12-25 · F5 · Trigonometric mean values (live session)

- Item: F2 (Lemma 7.2), at Josiah's request, split into F5 (trigonometric mean values), F6 (the
  spectral constant), F7 (the transfer to F, (7.11)) and the assembly F2 ((7.12)); the config,
  `tools/results.json` and `tools/paper.json` list the new items. Branch
  `claude/farey-f5-mean-values`, opened as a pull request.
- Done (new `Farey/Spectrum.lean`, imported in `Farey.lean`): `trigPoly`, `trigPolyBound`,
  `abs_integral_trigPoly_sq_sub_le`, `tendsto_mean_sq_trigPoly`.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51832805568
  (passed, standard axioms only).
- Next: F6 (finiteness of the zeros up to height T, the tail bound from (7.6), 0 < κ_F < ∞), then
  F7 and the assembly.

## 2026-12-25 · G12 · Induction on P (live session)

- Item: G12, at Josiah's request. Branch `claude/farey-g12-induction`, opened as a pull request.
- Done (appended to `Farey/Karatsuba.lean`): `vinoK`, `pow_le_vinoK` and `vinogradovJ_succ_le`
  (Ford's Lemma 6.7 with K_r = 4(2k)^(5k²) C((r+1)k, k)² k! 4^(rk), by strong induction on P from
  G10 below P₀ = (2k)^(9k) and G11 above it).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51831457723
  (passed, standard axioms only).
- Next: C36 by induction on r from G1, which gives Stechkin's constant for r ≤ k; r > k still
  needs an argument.

## 2026-12-25 · E1 · Theorem 5.1, the Mertens transfer (live session)

- Item: E1, the last E item, at Josiah's request. Branch `claude/farey-e1-theorem51` (on top of
  the E26 branch), opened as a pull request. `Farey/Bounds.lean` now imports `Farey.Transfer`
  (no cycle: Transfer's imports do not reach Bounds or Exponent).
- Done (appended to `Farey/Bounds.lean`): `mertens_transfer_of_profile` ((5.1)–(5.4) under RH for
  any envelope with the E24 and E25 hypotheses and |M(n)| ≤ C √n B(n)),
  `mertens_transfer_balazard` and `mertens_transfer_bfh` (the same for B_η and B_C, from
  E26, for every threshold U ≥ U₀). The cited Mertens bounds remain hypotheses. The remark
  |J_K(X)| ≪ X^ε is not stated separately (it follows from (5.4) and log B = o(log X)).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51821021355
  (passed; 125 of 140 items, standard axioms only).
- Next: the remaining open items are F2–F4 (Section 7) and the Vinogradov–Korobov chain.

## 2026-12-25 · E26 · The cited envelopes (live session)

- Item: E26, next after E25. Branch `claude/farey-e26-envelopes` (on top of the E25 branch),
  opened as a pull request.
- Done (appended to `Farey/Transfer.lean`): `envelopeProfile`, `envelopeOf`, `balazardEnvelope`,
  `bfhEnvelope`, `balazardEnvelope_eq`, `bfhEnvelope_eq` (B_C as the q = −1/2 profile for
  thresholds U > 1), `envelopeOf_hypotheses` (positivity, monotonicity, the E24 profile, the E25
  hypotheses with θ = 19/25 and c = 2^(−|q|)/4, and log B = o(log x), all for every threshold
  U ≥ U₀) and the two specializations `balazardEnvelope_hypotheses`, `bfhEnvelope_hypotheses`.
  The roadmap's u g′(u)/g(u) → 1/2 is used in the explicit form A(log u)^q/(4√u) ≤ g′(u) ≤
  A(log u)^q/√u for log u ≥ 4|q|.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51819456702
  (passed; 124 of 140 items, standard axioms only). The first run failed on a leftover `ring`
  and a `conv` rewrite that reached inside √L.
- Next: the assembly E1 (Theorem 5.1).

## 2026-12-25 · E25 · Energy transfer, (5.2) (live session)

- Item: E25, next in checklist order after E24 merged. Branch `claude/farey-e25-energy`, opened
  as a pull request. `Farey/Transfer.lean` now also imports `Farey.MeanSquare` (for
  `node_card_bounds`).
- Done: `energy_le_sum_of_envelope` (E(n) ≤ Z²C² n⁻¹ ∑_{d≤n} B(n/d)²/d), `energy_le_log_of_envelope`
  (E(n) ≤ Z²C² B(n)²(1 + log n)/n) and `energy_le_of_envelope_profile` ((5.2) under the profile
  hypotheses on g(u) = log B(e^u), with explicit A = Z²C²((1 + 1/(2c)) + (1 + 1/(2(1 − θ))))),
  with private `sum_one_div_rpow_le` (∑_{d≤n} d^(−σ) ≤ σ/(σ − 1) from the existing ζ bound).
  The profile hypotheses are taken for L ≥ L₀ with L₀ > 0, as the roadmap's "for large u".
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51815811146
  (passed; 123 of 140 items, standard axioms only). Two earlier runs failed on a renamed Mathlib
  lemma for ⌊n/d⌋, `le_or_lt` (now `le_or_gt`) and a slow `nlinarith`.
- Next: E26 (the cited envelopes B_η and B_C), then the assembly E1.

## 2026-12-25 · E24 · Transfer to V* and J_K (live session)

- Item: E24, next in checklist order, at Josiah's request to prove the next tasks. Branch
  `claude/farey-e24-transfer`, opened as a pull request. `Farey/Transfer.lean` now imports
  `Farey.PowerSaving` (for `smoothV`, `quadJ`, the cutoffs and H1); nothing imports
  `Farey.Transfer` except `Farey.lean`, so there is no cycle.
- Done (appended to `Farey/Transfer.lean`): `transferMoment` (E[e^(Z/2 + Z₊/4)] for a standard
  Gaussian, finite since the weight is at most e^(3z/4) + e^(z/2)), `transferMoment_nonneg`,
  `abs_smoothV_le_of_envelope` (|V*(X)| ≤ Z C E[e^(Z/2 + Z₊/4)] √X B(X) for X ≥ 1 under the
  1/4-Lipschitz profile) and `abs_quadJ_le_of_envelope_of_rh` (under RH with B(1) > 0, for every
  K ≥ 0 a constant C_K with |J_K(X)| ≤ C_K B(X) when log X ≥ 1; C_K = Z C E[…] + |C0|/B(1)
  with C0 from `reconstruction_of_rh`).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51810510077
  (passed; 122 of 140 items, standard axioms only).
- Next: E25 (the energy bound (5.2)), then E26.

## 2026-12-25 · E4 · Corollary 5.3, the original explicit cutoff (live session)

- Item: E4, at Josiah's request to prove the E3 explicit cutoff (Corollary 5.3, "Original explicit
  cutoff" in the TeX draft). Branch `claude/farey-e4-explicit-cutoff`, opened as a pull request.
- Done (appended to `Farey/Bounds.lean`): private `explicit_log_le` (9 p log p + 500 p + 1 ≤ 3√L
  for L ≥ 2·10⁷, p = log L, via e^(33/4) ≥ 3700), private `explicit_error_le`
  (8(r² + 2)e^(2r) + 28 ≤ e^(3r) for r ≥ 4000) and `abs_quadJ_explicit_cutoff_of_rh` ((5.7):
  under RH, |J_{H,T}(X)| ≤ e^(3√L) for L = log X ≥ 2·10⁷, H = ⌈√X e^(2√L)⌉, T = 4√L).
  The route differs from the paper's constants but not its statement: C2 with |M(n)| ≤ n ≤ H and
  A = 4√L gives the error 4(L + 2)e^(2√L) + 14, and (5.5) with `hundred_smoothMajor_le_exp`
  gives |V*(X)|/√X ≤ e^(3√L − 1) ≤ e^(3√L)/2.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51807465049
  (passed; 121 of 140 items, standard axioms only).
- Next: in checklist order, the remaining open items (E1's parts E24–E26, F2–F4).

## 2026-12-25 · E3 · (5.6) in the paper's asymptotic form (live session)

- Item: E3, after Josiah checked pull request 8 against the TeX draft
  (`Farey_Discrepancy_Mean_Sq.tex`, Theorem thm:quant). (5.5) matched the draft exactly; the
  draft states (5.6) as |J_K(X)| ≤ exp{9 log log X log log log X + O_K(log log X)}, which pull
  request 8 had only in explicit form. Branch `claude/farey-e3-asymptotic`, opened as a pull
  request.
- Done (appended to `Farey/Bounds.lean`): private `one_le_smoothMajor`,
  `hundred_smoothMajor_le_exp` (100 · `smoothMajor` L ≤ exp(9 p log p + 500 p) for p = log L,
  L ≥ e) and `abs_quadJ_le_exp_of_rh` (for K ≥ 0 there is C with |J_K(X)| ≤
  exp(9 log log X log log log X + C log log X) whenever log X ≥ e), added to E3's names.
  No statement was changed.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51727701780
  (passed; the first run, 51726288703, failed only on the step 1 ≤ 4L, now fixed).
- Next: E4 (Corollary 5.3) needs E3 and C2.

## 2026-12-25 · E3 · Smoothed bound, Theorem 5.2 (live session)

- Item: E3, first in checklist order, at Josiah's request to prove the next result. Branch
  `claude/farey-e3-smoothed`, opened as a pull request.
- Done (`Farey/Bounds.lean`, which now imports `Farey.PowerSaving` for H1):
  `abs_smoothV_le_of_rh` (|V*(X)| ≤ (6e³/√π) √X `smoothMajor` (log X) for log X ≥ 1; the C1 line
  Re s = 2 shifted to σ = 1/2 + 1/L with `integral_vertical_eq_of_differentiableOn`, the
  existing private `shifted_diff`, `shifted_bound`, X^σ = e√X and ∫ e^(−t²/4) = 2√π),
  `abs_smoothV_div_sqrt_le_of_rh` ((5.5) with the constant 100, from 6e³/√π ≤ 100) and
  `abs_quadJ_le_of_rh` ((5.6) via `reconstruction_of_rh`). `gaussian_power_bound` now counts as
  one of E3's names. The paper's wording of (5.5) and (5.6) could not be re-read in this session
  (arXiv fetches were rate-limited); the statements follow the handover note of 2026-12-23 and the
  existing `smoothMajor`. Worth a check against the paper.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51720080224
  (failed only because `field_simp` already closed the last goal; the extra `ring` was removed).
- Next: E4 (Corollary 5.3) needs E3 and C2.

## 2026-12-25 · E5 · Theorem 6.1 (live session)

- Item: E5, at Josiah's request to update Theorem 6.1 on the roadmap (it showed Partial because
  E5 was the only open item). Branch `claude/farey-e5-thm61` (an older `claude/farey-e5` branch
  exists and was left untouched), opened as a pull request.
- Done (appended to `Farey/InertZeros.lean`): `inertSmooth_le_exp_of_grh` ((6.4) for A_D with all
  prime powers and primes only, from E9, `abs_inertSmooth_le` and `abs_inertPrimeSmooth_le`) and
  `inert_family_average_le_exp_of_grh` ((6.5) for a finite set of odd primes D ∤ q, from
  `family_average_le_exp`). Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51710305243
  (passed; 119 of 140 items). A second push replaced a `haveI` the linter flagged and updated
  these notes and the README.
- Next: E3 is first in checklist order.

## 2026-12-25 · E22 and E9 · Shift for one character and the assembly (live session)

- Item: E22 (ready after E28/E29), then E9 (ready once E22 is), both at Josiah's request in chat.
  Branch `claude/farey-e22`, opened as a pull request.
- Done: E22 in `Farey/DirichletShift.lean`: `exists_shift_bound_of_grh`
  (|(2π)⁻¹ ∫ g(2 + it) dt − R(y)| ≤ C y^(−1/2), C = Z₀ + V₀) and `exists_shift_log_bound_of_grh`
  (the κ log y + c_χ form, c_χ = R(1)); the limit of E28 at good heights T₁(k) ∈ [−k − 4, −k − 3],
  T₂(k) ∈ [k + 4, k + 5], using `intervalIntegral_tendsto_integral` for the vertical integrals,
  E29 for the horizontal ones, and `le_of_tendsto` for the zero sums (no tsum needed). A private
  `tendsto_log_sq_div_sq_of_abs` generalizes E29's limit to any filter with |f| → ∞
  (`Real.cocompact_eq` does not exist in this Mathlib). E9 in the new module
  `Farey/InertZeros.lean`: `exists_inertSum_bound_of_grh`, `exists_inertRemainder_bound_of_grh`
  (via `abs_weightedRemainder_le_of_bound`) and `exists_inertSmooth_bound_of_grh` (via
  `abs_inertSmooth_le`). Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51696172703
  (failed: `Real.cocompact_eq` unknown, and `Σ` is a token, so `hΣ` is not an identifier),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51697915674 (passed, with
  E9; 118 of 140 items).
- Next: E5 (Theorem 6.1: (6.4) and (6.5) with the higher prime powers removed) needs only E6–E9
  and is ready: combine `exists_inertSmooth_bound_of_grh` with `abs_inertPrimeSmooth_le` and
  `family_average_le_exp` in `Farey/InertPrimes.lean`.

## 2026-12-24 · E28 and E29 · Rectangle identity and horizontal sides (live session)

- Item: started from a chat request while the scheduled runs are paused. E3 was first in checklist
  order; E28 and E29 (ready, both in `DirichletShift`, both under 250 lines) were taken together
  since they finish the pieces of E22. Branch `claude/farey-e28-e29`, opened as a pull request
  rather than pushed to main.
- Done (appended to `Farey/DirichletShift.lean`, which now imports `Farey.ResidueRect`):
  E28: `def shiftResidueOne χ y` (the residue R of g at 1: log y − 1 − L₁′/L₁(1) for χ₀,
  −L′/L(1, χ) otherwise), `rectIntegral_shiftIntegrand_of_grh` (under `DirichletGRH`, for y > 0,
  T₁ < 0 < T₂ with L ≠ 0 on both horizontal sides: S = zeros with 0 < Re ρ < 1, T₁ < Im ρ < T₂ is
  a finite set on Re ρ = 1/2 and `rectIntegral` g over [9/20, 2] × [T₁, T₂] is
  2πi (R − ∑_S m_ρ y^(ρ−1)/(ρ(ρ − 1)))) and `shiftIntegrand_vertical_sub_of_grh` (the paper's form
  of E28, divided by 2πi). E29: `norm_shiftIntegrand_le_of_logDeriv_le`,
  `norm_horizontal_integral_le` (≤ 4By log²(|T| + 2)/T² at a height of E19),
  `exists_good_height_horizontal_of_grh` (E19 and E29 together) and `tendsto_log_sq_div_sq`
  (log²(|T| + 2)/T² → 0 along `cocompact ℝ`). Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51686751118
  (passed on the first push, with the theorem names in the config; 6 new audited theorems, only
  propext, Classical.choice and Quot.sound). A second push removed deprecation warnings
  (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`)
  and added these notes.
- Next: E22 (the limit for one character) is now ready. Take T₁ = −T′ and T₂ = T′′ from
  `exists_good_height_horizontal_of_grh` at heights −k and k, apply
  `shiftIntegrand_vertical_sub_of_grh`, and let k → ∞: the Re s = 2 integral converges by E8
  (`integrable_logDeriv_contour_integrand`), the Re s = 9/20 integral by E21
  (`integrable_logDeriv_line_integrand_of_grh`), the horizontal terms vanish by
  `tendsto_log_sq_div_sq`, and the zero sums converge by E20 (`summable_zero_sum_of_grh`), with
  |∑| ≤ Z₀ y^(−1/2) (`exists_zero_sum_cpow_bound_of_grh`) and |line| ≤ V₀ y^(−11/20) (E21).

## 2026-12-23 · E27 · Residues of the integrand (split of E22)

- Item: ROADMAP.md named E3 first in checklist order. When this run read the work log (17:10 UTC)
  E3 was still reserved; Josiah lifted the reservation at 17:10 UTC, which this run only saw when
  landing. It therefore took the first ready unreserved item under the old note, E22 (contour
  shift for one character), which the E21 run had flagged to be split first (the poles at s = 1
  and at the zeros, the rectangle identity, the horizontal bounds and two limits are well over 250
  Lean lines). Split: E27 (the residues of the integrand), E28
  (the rectangle identity at finite height: E15 on [9/20, 2] × [T₁, T₂] for T₁ < 0 < T₂ with
  L ≠ 0 on the horizontal sides) and E29 (the horizontal sides at the good heights of E19:
  |∫_{9/20}^{2} g(x + iT′) dx| ≤ 4By log²(|T| + 2)/T² for y ≥ 1, and log²(|T| + 2)/T² → 0) were
  appended to group E, all in `DirichletShift`; E22 now also needs E27–E29 and is the limit
  T₁ → −∞, T₂ → ∞ along good heights. tools/results.json: the T61 row lists E27–E29.
- Done (appended to `Farey/DirichletShift.lean`, about 200 lines): `def shiftIntegrand χ y s`
  = −L′/L(s, χ) y^(s−1)/(s(s − 1)) (definitionally the integrand of E8 and E21 at s = c + it),
  and, all unconditional, `analyticAt_shiftIntegrand` / `differentiableAt_shiftIntegrand`
  (holomorphic at s ≠ 0, 1 with L(s, χ) ≠ 0), `shiftIntegrand_eq_residue_add` (at ρ ≠ 0, 1:
  g = r/(s − ρ) + G near ρ, r = −m_ρ y^(ρ−1)/(ρ(ρ − 1)), G differentiable at ρ),
  `shiftIntegrand_eq_residue_add_one_of_ne_one` (χ ≠ 1: r = −L′/L(1, χ) at s = 1) and
  `shiftIntegrand_eq_residue_add_one` (principal χ₀: g = r/(s − 1) + 1/(s − 1)² + G with
  r = log y − 1 − L₁′/L₁(1), L₁ = `LFunctionTrivChar₁`). The forms match the `hpole` hypothesis of
  `rectIntegral_eq_residues`. Tools: `dslope` and `HasFPowerSeriesAt.has_fpower_series_dslope_fslope`
  (dslope of an analytic function is analytic). Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51393636617
  (failed: the def lacked `[NeZero N]`, and `analyticAt_LFunction` needed `(s := 1)`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51396435361 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51399250459 (with the theorem
  names in the config). 624 theorems audited in 42 modules, 114 of 140 items, 9 of 17 paper results formalized (Theorem 6.1 stays partial).
  README: the Theorem 6.1 row, the inert-primes row of "Next proofs" (ready: E28, E29) and an E27
  paragraph in "Scope of the proofs".
- Next: E3 (smoothed bound) is first in checklist order and no longer reserved, so the next run
  should take it (see the handover entry below); E24–E26, E28, E29, F2, G12, H4 and H5 are also
  ready. For E28: apply `rectIntegral_eq_residues` with z = 9/20 + iT₁, w = 2 + iT₂, S = {1} ∪ (zeros of L(s, χ) in the
  closed rectangle; finite by `finite_zeros_LFunction`, the rectangle being compact), r from E27
  (zeros, and the residue at 1 by `by_cases χ = 1`), r′ = 1 only at s = 1 for χ₀. Off S,
  `differentiableAt_shiftIntegrand` applies (Re s ≥ 9/20 so s ≠ 0). No zero lies on the sides:
  Re s = 9/20 by `LFunction_ne_zero_line_of_grh`, Re s = 2 by `LFunction_ne_zero_of_one_le_re`,
  Im s = T_j by hypothesis; zeros inside have Re ρ = 1/2 (`zero_re_eq_half_of_grh`). Then
  rectIntegral = bottom − top + i(right − left) = 2πi ∑ r; the right side is ∫ g(contourPoint 2 t)
  up to the cast `(re w : ℂ)`. For E29 bound |y^(s−1)| ≤ y for y ≥ 1 and σ ≤ 2,
  |s(s − 1)| ≥ (Im s)², and use `intervalIntegral.norm_integral_le_of_norm_le_const`.

## 2026-12-23 · Reservation lifted: handover for E3, E4, F2 and F3 (live session)

- codex/farey-explicit-spectrum (last commit 2376a25, 22 December) is fully merged into main, so
  nothing is waiting there. Its E3 material is `Farey/Bounds.lean`.
- E3, (5.5): the private lemmas `shifted_diff`, `shifted_bound` and `shifted_integrable` already
  give, under RH and for 1/2 + 1/L ≤ σ ≤ 2, the bound 6e² X^σ `smoothMajor L` e^(−t²/4) for the
  integrand of (3.1). What remains is to shift the line from Re s = 2 to 1/2 + 1/L (C13; compare
  D17 in `Farey/Exponent.lean`) and integrate. With X^σ = e√X and ∫ e^(−t²/4) dt = 2√π the
  constant is 6e³/√π < 68.1, below the 100 of (5.5).
- E3, (5.6): combine (5.5) with `reconstruction_of_rh` (H1), which holds for log X ≥ 1.
- E4: (5.5) and the truncation bound C2, at H = ⌈√X e^(2√L)⌉ and T = 4√L with L ≥ 2 × 10⁷.
- F2, F3: RH, simplicity of zeros, (7.6) and Ng's estimates enter only as explicit named
  hypotheses, as before.

## 2026-12-23 · E23 · Transfer to F and V (split of E1)

- Item: ROADMAP.md named E1 (Mertens transfer, Theorem 5.1) first in checklist order; it is not
  reserved. Theorem 5.1 needs well over 250 Lean lines (four bounds plus the analysis of the two
  envelopes), so it was split: E23 (the transfer to F and V: (5.1) and the V half of (5.3)), E24
  (V* and J_K: the rest of (5.3) and (5.4), under RH via H1, for envelopes with a 1/4-Lipschitz
  profile), E25 (the energy bound (5.2): first E(n) ≪ n⁻¹ ∑_{d≤n} B(n/d)²/d from B3, E23 and F1,
  then the integral comparison under stated profile conditions) and E26 (the envelopes B_η and B_C
  satisfy those conditions) were appended to group E, all in the new module `Transfer`; E1 now
  needs E23–E26 too and is the assembly. tools/results.json: the T51 row lists E23–E26.
- Done (`Farey/Transfer.lean`, about 190 lines, new module): for any B nondecreasing on [1, ∞)
  with B(1) ≥ 0 and the Mertens input as the hypothesis |M(n)| ≤ C√n B(n) for n ≥ 1 (no RH),
  with Z = ∑_{a≥1} a^(−3/2) (`zetaThreeHalves`): `abs_fareyF_le_of_envelope` (|F(x)| ≤ ZC√x B(x)
  for real x ≥ 1), `mertens_add_fareyF_le_of_envelope` ((5.1): |M(x)| + |F(x)| ≤
  (1 + Z)C√x B(x)), `abs_signedV_le_of_envelope` (|V(X)| ≤ ZC√X B(X) for X ≥ 1, via
  `signedV_eq_integral` and `intervalIntegral.norm_integral_le_of_norm_le_const`),
  `zetaThreeHalves_nonneg` and `const_nonneg_of_envelope` (the hypothesis forces C ≥ 0 since
  M(1) = 1). The paper's envelope is positive; B(1) ≥ 0 suffices here. Nothing in the paper was
  contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51379472292
  (passed on the first push; one unused-`ring` lint, removed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51382476530 (with the
  theorem names in the config). 619 theorems audited in 42 modules, 113 of 137 items, 9 of 17
  paper results formalized (Theorem 5.1 stays partial). README: the Theorem 5.1 part of the
  "Theorems 5.1, 7.3 and Corollary 7.4" row, the conditional-bounds row of "Next proofs" and a new
  "Theorem 5.1 and the Mertens envelopes" section in "Scope of the proofs".
- Next: E3 is first in checklist order but reserved; E22 is the first ready unreserved item, and
  E24–E26 are ready. For E24: under the profile hypothesis B(xe^z) ≤ e^(z/4)B(x) (x ≥ 1, z ≥ 0)
  and B(1) > 0, bound |V(Xe^z)| by ZC√X B(X)(e^(3z/4) + e^(z/2)) (V = 0 below 1, E23), integrate
  against `gaussianReal 0 1` with `MeasureTheory.norm_integral_le_of_norm_le` (the exponentials
  are integrable, e.g. via the Gaussian mgf), then |J_K| ≤ C_K + |V*|/√X ≤ C′_K B(X) from
  `reconstruction_of_rh` for log X ≥ 1.

## 2026-12-23 · README counts written by CI (live session)

- tools/build_roadmap.py now writes the text between the `results` and `audit` markers in README.md:
  the proved paper results, and the theorem, module and item counts. The publish step of
  verify.yml commits README.md with the other reports. Do not edit between the markers by hand;
  the rest of README.md is still maintained by the runs.

## 2026-12-23 · E21 · The line Re s = 9/20

- Item: E21. At the start of the run ROADMAP.md (not yet refreshed after the H1–H3 merge) named
  E21 first in checklist order; the refresh that landed while main CI was running names E1
  (Mertens transfer) first, with E3, E21, F2, G12, H4 and H5 also ready. E21 was finished since it
  was ready and already in CI. Appended to `Farey/DirichletShift.lean` (about 340 lines with the
  docstring update); no split was needed.
- Done: `LFunction_ne_zero_line_of_grh` (L(9/20 + it, χ) ≠ 0 under GRH),
  `continuous_logDeriv_line_of_grh` (t ↦ L′/L(9/20 + it, χ) continuous),
  `exists_logDeriv_line_bound_of_grh` (A > 0 depending only on N: |L′/L(9/20 + it, χ)| ≤
  A log(|t| + 2) for |t| ≥ 3, from `exists_local_formula_of_grh` since every window zero has
  Re ρ = 1/2, so |s − ρ| ≥ 1/20; A = 21A₀), `exists_logDeriv_line_le_log_of_grh` (C ≥ 0
  depending on χ, the bound for every real t, compactness on |t| ≤ 3),
  `integrable_logDeriv_line_of_grh` (t ↦ L′/L(s, χ)/(s(s − 1)) integrable: majorant
  40C(1 + |t|)^(−3/2) via |s(s − 1)| ≥ (9/20)² + t² and `integrable_one_add_norm`),
  `integrable_logDeriv_line_integrand_of_grh` (the E8 integrand −L′/L(s, χ) y^(s−1)/(s(s − 1))
  integrable for y > 0) and `exists_line_integral_bound_of_grh` (V₀ = (2π)⁻¹ ∫ |L′/L/(s(s − 1))|:
  for every y > 0 the integrand is integrable and |(2π)⁻¹ ∫ …| ≤ V₀ y^(−11/20)). The first CI
  run flagged `hGRH` unused in the last theorem (the Bochner bound alone holds trivially), so its
  conclusion now also states integrability. Only the `DirichletGRH` hypothesis makes them
  conditional. Nothing in the paper was contradicted; the line Re s = 9/20 replaces the paper's
  Re s = 1/4, as the item already says.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51367213073
  (passed on the first push),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51370217304 (with the strengthened statement and the theorem names in the config). 614 theorems
  audited in 41 modules, 112 of 133 items, 9 of 17 paper results formalized (Theorem 6.1 stays
  partial). README: counts, the Theorem 6.1 row, the inert-primes row of "Next proofs" (ready:
  E22) and an E21 paragraph in "Scope of the proofs".
- Next: E1 (Mertens transfer, Theorem 5.1, deps B3 H1, module Bounds) is first in checklist
  order. E22 (the shift for one character) is now ready too: E15 `rectIntegral_eq_residues` on
  [9/20, 2] × [T₁, T₂] at good heights from E19, residues at the zeros (bounded by
  `exists_zero_sum_cpow_bound_of_grh`) and at s = 1, horizontal sides O(y log²|T|/T²), and the
  vertical side on Re s = 9/20 from `exists_line_integral_bound_of_grh` and
  `integrable_logDeriv_line_integrand_of_grh` (the interval integrals over [T₁, T₂] tend to the
  full integral, e.g. `intervalIntegral_tendsto_integral`). It is large; split it first.

## 2026-12-23 · Front page count and wording (live session)

- README.md opens with the number of paper results proved, their names, and the theorem and item
  counts (written by CI since the README counts entry above).
- The reports now say "formalized" where they said "verified" for work items and paper results
  (tools/build_roadmap.py, graph.py, stealth.html, template.html). The rule is unchanged: every
  listed item must have an audited proof. Paths, the CI workflow name and the axiom audit keep
  their names.
- Group H (below) merged with main up to E20.

## 2026-12-23 · E20 · Sum over zeros

- Item: E20 was first in checklist order (E21, F2 and G12 were also ready). Appended to
  `Farey/DirichletShift.lean` (about 270 lines with the docstring update); no split was needed.
- Done: `exists_zero_sum_bound_of_grh` (under `DirichletGRH`, for every χ modulo N ≥ 1 there is
  Z₀ ≥ 0 with ∑_{ρ∈S} m_ρ/|ρ(ρ − 1)| ≤ Z₀ for every finite set S of zeros with 0 < Re ρ < 1;
  the zeros with |Im ρ| ≤ 3 are zeros s ≠ 1 in the disc |s| ≤ 4, finite by E12, so Z₀ depends
  on χ; the rest split by k = round(Im ρ), |k| ≥ 3, each fiber in the E18 window at k with
  |ρ(ρ − 1)| ≥ (Im ρ)² ≥ k²/4, total ≤ 4A ∑_k log(|k| + 2)/k², summable via
  log(x + 2) ≤ 4x^(1/2) and `Real.summable_abs_int_rpow`), `summable_zero_sum_of_grh`
  (ρ ↦ m_ρ/|ρ(ρ − 1)| summable over the subtype of all such zeros, by `summable_of_sum_le`) and
  `exists_zero_sum_cpow_bound_of_grh` (|∑_{ρ∈S} m_ρ y^(ρ−1)/(ρ(ρ − 1))| ≤ Z₀ y^(−1/2) for y > 0,
  using Re ρ = 1/2). Only the `DirichletGRH` hypothesis makes them conditional. Nothing in the
  paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51354814059
  (passed on the first push, no warnings in the module),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51357793035 (with the
  theorem names in the config). 597 theorems audited in 39 modules, 108 of 125 items, 9 of 17 paper
  results verified (Theorem 6.1 stays partial). README: counts, the Theorem 6.1 row, the
  inert-primes row of "Next proofs" (ready: E21) and an E20 paragraph in "Scope of the proofs".
- Next: E21 (the line Re s = 9/20) is first in checklist order. For |t| ≥ 3 use
  `exists_local_formula_of_grh` at σ = 9/20: every window zero has Re ρ = 1/2, so
  |9/20 + it − ρ| ≥ 1/20 and the window sum is ≤ 20Aℓ, giving |L′/L(9/20 + it, χ)| ≤ 21Aℓ
  (L ≠ 0 there directly from `DirichletGRH`, since 0 < 9/20 < 1 and 9/20 ≠ 1/2). On |t| ≤ 3 the
  function is continuous on a compact segment (L analytic and nonzero on Re s = 9/20), hence
  bounded. Integrability on ℝ: dominate by C·log(|t| + 2)/(1 + t²) (or by C(1 + |t|)^(−3/2) via
  `Real.log_le_rpow_div`) and use `integrable_one_div_one_add_sq`-type lemmas; then
  |(2π)⁻¹ ∫ …| ≤ V₀ y^(−11/20) since |y^(s−1)| = y^(−11/20).

## 2026-12-23 · E19 · Good heights (split of E9)

- Item: E9 (zero sum under GRH, the contour shift) was first in checklist order (F2 and G12 were
  also ready). It needs far more than 250 Lean lines, so it was split: E19 (good heights), E20
  (a uniform bound for ∑ m_ρ/|ρ(ρ − 1)| over finite sets of zeros with 0 < Re ρ < 1), E21 (the
  line Re s = 9/20: L′/L = O(log) there and t ↦ L′/L(s, χ)/(s(s − 1)) integrable, vertical
  integral ≤ V₀ y^(−11/20)) and E22 (the shift for one character: E15 on [9/20, 2] × [T₁, T₂] at
  good heights, residues at the zeros and at s = 1, limits T₁ → −∞, T₂ → ∞, giving
  |I(χ, y) − κ log y − c_χ| ≤ C y^(−1/2) for y ≥ 1) were appended to group E, all in the new
  module `DirichletShift`; E9 now needs E19–E22 too and is the assembly over the characters ψ,
  ψχ_D of E8. tools/results.json: the T61 row lists E19–E22.
- Done (`Farey/DirichletShift.lean`, about 170 lines, new module): `exists_good_height_of_grh`
  (under `DirichletGRH`, B > 0 depending only on N: for every χ modulo N and every real T with
  |T| ≥ 4 some T′ ∈ [T, T + 1] has L(σ + iT′, χ) ≠ 0 and |L′/L(σ + iT′, χ)| ≤ B log²(|T| + 2) for
  9/20 ≤ σ ≤ 2; pigeonhole on the K + 2 points T + j/(K + 1) against the K ordinates of the E18
  windows at T and T + 1, then `exists_logDeriv_bound_of_grh` with δ = 1/(2K + 2);
  B = 4A(3A₃ + 1)). Only the `DirichletGRH` hypothesis makes it conditional. Nothing in the paper
  was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51342022219
  (passed on the first push, no warnings in the module),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51344386460 (with the
  theorem name in the config). 594 theorems audited in 39 modules, 107 of 125 items, 9 of 17
  paper results verified (Theorem 6.1 stays partial). README: counts, the Theorem 6.1 row, the
  inert-primes row of "Next proofs" (ready: E20, E21) and an E19 paragraph in "Scope of the
  proofs".
- Next: E20 (sum over zeros) is first in checklist order. For a finite set S of zeros with
  0 < Re ρ < 1: the part with |Im ρ| ≤ 3 is a subset of the finite set of zeros s ≠ 1 in a
  closed ball (E12 `finite_zeros_LFunction`; ρ = 1 is not a zero with Re ρ < 1), so bounded by
  that set's sum; for |Im ρ| > 3 put k = round(Im ρ), so |k| ≥ 3 and |Im ρ − k| ≤ 1/2, split S
  by k (`Finset.sum_fiberwise_of_maps_to` into a Finset of ℤ), bound each fiber by
  `exists_zero_count_window_of_grh` at t = k, and use |ρ(ρ − 1)| = 1/4 + (Im ρ)² ≥ k²/4 for
  Re ρ = 1/2. Summability of log(|k| + 2)/k² over ℤ: `Real.log_le_rpow_div` (log x ≤ x^ε/ε)
  with ε = 1/2 and `Real.summable_nat_rpow`/`summable_int_of_summable_nat`-type lemmas, or bound
  the finite sum over |k| ≥ 3 by twice a sum over ℕ. E21 is also ready.

## 2026-12-23 · E14 · Logarithmic derivatives near the critical line (assembly)

- Item: E14 was first in checklist order (F2 and G12 were also ready); its parts E16–E18 were
  done in earlier runs. Appended to `Farey/DirichletLogDeriv.lean` (about 175 lines with the
  docstring update); no split was needed.
- Done: `exists_local_formula_of_grh` (under `DirichletGRH`, A > 0 depending only on N: for every
  χ modulo N and |t| ≥ 3 the window Z of E18 lies on Re ρ = 1/2, ∑_{ρ∈Z} m_ρ ≤ Aℓ, and for
  9/20 ≤ σ ≤ 2 with L(σ + it, χ) ≠ 0, |L′/L(σ + it, χ) − ∑_{ρ∈Z} m_ρ/(σ + it − ρ)| ≤ Aℓ; for
  σ ≤ 13/20 from E17 at height t plus the zeros of Z outside the 1/5-disc, each at distance
  ≥ 1/10; for σ > 13/20 from E16 and |σ + it − ρ| ≥ 3/20; A = A₁ + A₂ + 10A₃) and
  `exists_logDeriv_bound_of_grh` (the E9 form: if 0 < δ ≤ 1 and every zero of the window has
  |Im ρ − t| ≥ δ, then L(σ + it, χ) ≠ 0 and |L′/L(σ + it, χ)| ≤ Aℓ/δ for 9/20 ≤ σ ≤ 2). Only the
  statements with `DirichletGRH` as a hypothesis are conditional. As the item text already says,
  the paper's range 1/4 ≤ σ ≤ 2 (which needs the functional equation) is replaced by
  9/20 ≤ σ ≤ 2; nothing in the paper was contradicted.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51329573022
  (passed on the first push, no warnings in the module),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51332235808 (with the
  theorem names in the config). 593 theorems audited in 38 modules, 106 of 121 items, 9 of 17
  paper results verified (Theorem 6.1 stays partial). README: counts, the Theorem 6.1 row, the
  inert-primes row of "Next proofs" (ready: E9) and an E14 paragraph in "Scope of the proofs".
- Next: E9 (zero sum under GRH, the contour shift) is first in checklist order. It is large
  (rectangles from Re s = 2 to Re s = a with 9/20 ≤ a < 1/2, residues by E15
  `rectIntegral_eq_residues_of_simple`/`rectIntegral_eq_residues`, horizontal segments by
  `exists_logDeriv_bound_of_grh` at heights T with gap ≫ 1/log T found by pigeonhole from
  `exists_zeros_window_of_grh`, the vertical integral on Re s = a, and convergence of the zero
  sum (6.8)), so split it first: e.g. E19 (good heights: for every T ≥ 3 some T′ ∈ [T, T + 1]
  has |Im ρ − T′| ≥ c/log T for all window zeros, and |L′/L(σ + iT′, χ)| ≤ A log² T′ on
  9/20 ≤ σ ≤ 2), E20 (one L-function: shift the contour integral I(χ) of E8 to Re s = a and
  express it by residues at the zeros and at s = 1, with the horizontal integrals → 0), E21
  (absolute convergence of the zero sum and the O(y^(a−1)) vertical bound), then E9 assembles.

## 2026-12-23 · E18 · Zeros in windows of unit height

- Item: E18 was first in checklist order (F2 and G12 were also ready). Appended to
  `Farey/DirichletLogDeriv.lean` (about 190 lines with the docstring update); no split was needed.
- Done: `finite_zeros_window` (unconditional, every real t: the zeros with 0 < Re ρ < 1 and
  |Im ρ − t| ≤ 1 are, apart from ρ = 1, zeros s ≠ 1 in the compact disc |s − (11/20 + it)| ≤ 2,
  finite by E12 `finite_zeros_LFunction`), `exists_zero_count_window_of_grh` (under
  `DirichletGRH`, for |t| ≥ 3 every finite set S of such zeros has ∑_{ρ∈S} m_ρ ≤ Aℓ with
  A = 42A₁, A₁ from `exists_landau_of_grh`: each ρ has Re ρ = 1/2, k = round(10(Im ρ − t)) has
  |k| ≤ 10 and |Im ρ − (t + k/10)| ≤ 1/20, so ρ is in the 1/5-disc of E17 at height t + k/10;
  split S by k with `Finset.sum_fiberwise_of_maps_to`, and log(|t + k/10| + 2) ≤ 2ℓ) and
  `exists_zeros_window_of_grh` (the window as a Finset Z with the exact membership, all
  Re ρ = 1/2, ∑_{ρ∈Z} m_ρ ≤ Aℓ and #Z ≤ Aℓ since m_ρ ≥ 1). Only the statements with
  `DirichletGRH` as a hypothesis are conditional. Nothing in the paper was contradicted or
  weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51318741581
  (passed on the first push; only unused-tactic warnings from `first` fallbacks and a deprecation
  of `Set.mem_setOf_eq`, now `Set.mem_ofPred_eq`; both fixed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51321437027 (with the
  theorem names in the config). 591 theorems audited in 38 modules, 105 of 121 items, 9 of 17
  paper results verified (Theorem 6.1 stays partial). README: counts, the Theorem 6.1 row, the
  inert-primes row of "Next proofs" (ready: E14) and an E18 paragraph in "Scope of the proofs".
- Next: E14 (the local formula for L′/L on 9/20 ≤ Re s ≤ 2) is first in checklist order. For
  9/20 ≤ σ ≤ 13/20 the point σ + it lies in the 1/10-disc of E17 at height t itself, so
  `exists_landau_of_grh` gives L′/L = ∑_{ρ∈Z} m_ρ/(s − ρ) + O(ℓ) with Z the zeros in the 1/5-disc;
  Z is contained in the window |Im ρ − t| ≤ 1 (`exists_zeros_window_of_grh`), and a window zero
  outside the 1/5-disc has |s − ρ| ≥ 1/10, so it adds at most 10 m_ρ, O(ℓ) in total. For
  13/20 ≤ σ ≤ 2 use `exists_bounds_right_of_grh` (|L′/L| ≤ Aℓ) and bound the window sum there:
  |s − ρ| ≥ σ − 1/2 ≥ 3/20, so it is O(ℓ) too. Expect a split if it passes ~250 lines.

## 2026-12-23 · E17 · Landau's lemma at 11/20 + it

- Item: E17 was first in checklist order (F2 and G12 were also ready). Appended to
  `Farey/DirichletLogDeriv.lean` (about 230 lines with the docstring update); no split was needed.
- Done: `norm_LFunction_le_of_mem_closedBall_landau` (unconditional: on |s − (11/20 + it)| ≤ 2/5
  with |t| ≥ 2, Re s ≥ 3/20, |s| ≤ |t| + 2 and |s − 1| ≥ 8/5, so |L(s, χ)| ≤ 2B by E13),
  `landau_LFunction_of_grh` (C27 `landau_zeros` with r = 2/5 and exponent 60M, using 2B ≤ e^M
  from π > 3 and |L(11/20 + it, χ)| ≥ e^(−59M) from E16: the zeros in |s − s₁| ≤ 1/5 listed with
  multiplicity, n ≤ 120M, and |L′/L − ∑ 1/(s − zᵢ)| ≤ 7200M on |s − s₁| ≤ 1/10 off the zeros),
  `landau_LFunction_finset_of_grh` (the zeros as a Finset Z equal to the zero set of L in the
  1/5-disc, orders finite by E12; the sum as ∑_{ρ∈Z} m_ρ/(s − ρ) with m_ρ = `analyticOrderNatAt`;
  every finite subset S of the 1/5-disc has ∑_{ρ∈S} m_ρ ≤ 120M) and `exists_landau_of_grh`
  (A = 7200(K + 1) depending only on N, both bounds ≤ Aℓ for every χ mod N and |t| ≥ 2). Only
  the statements with `DirichletGRH` as a hypothesis are conditional. Nothing in the paper was
  contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51307225820
  (passed on the first push; only unused-tactic warnings from `first` fallbacks, removed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51309460024 (with the
  theorem names in the config). 588 theorems audited in 38 modules, 104 of 121 items, 9 of 17
  paper results verified (Theorem 6.1 stays partial). README: counts, the Theorem 6.1 row, the
  inert-primes row of "Next proofs" (ready: E18) and an E17 paragraph in "Scope of the proofs".
  Note: `lake build` now takes about 10–12 minutes in CI, so a branch iteration is ~13 minutes.
- Next: E18 (zeros in windows of unit height) is first in checklist order. Use the S-form of
  `exists_landau_of_grh` (or `landau_LFunction_finset_of_grh`) on the 21 discs centred at
  11/20 + i(t + k/10), |k| ≤ 10 (|t + k/10| ≥ 2 needs |t| ≥ 3): a zero ρ = 1/2 + iγ with
  |γ − t| ≤ 1 lies within 1/20 + 1/20 of some 11/20 + i(t + k/10), well inside radius 1/5; split
  the finite window set (E12 `finite_zeros_LFunction`) by the nearest k, bound each piece by
  Aℓ(t + k/10) ≤ A′ℓ(t), and sum the 21 pieces.

## 2026-12-23 · E15 · Residues in rectangles

- Item: E15 was first in checklist order (E17, F2 and G12 were also ready). New module
  `Farey/ResidueRect.lean` (about 400 lines with the docstring, Mathlib imports only); no split
  was needed.
- Done: definitions `rectIntegral f z w` (the integral over the positively oriented boundary of
  the rectangle with lower left corner z and upper right corner w, in the exact form of Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) and `principalPart r r' ρ s`
  (r/(s − ρ) + r′/(s − ρ)²); theorems `rectIntegral_eq_zero_of_differentiableOn` (Cauchy),
  `differentiableAt_principalPart`, `rectIntegral_principalPart` (2πi r for ρ in the open
  rectangle), `rectIntegral_eq_residues` (the item: S a finite set of interior points, f complex
  differentiable at every other point of the closed rectangle, and at each ρ ∈ S
  f(s) − r(ρ)/(s − ρ) − r′(ρ)/(s − ρ)² agrees on 𝓝[≠] ρ with a function differentiable at ρ;
  then the boundary integral is 2πi ∑_{ρ∈S} r(ρ)), `rectIntegral_eq_residues_of_isOpen` (the
  roadmap wording: holomorphic on an open set containing the rectangle except at S) and
  `rectIntegral_eq_residues_of_simple` (r′ = 0, the shape of E12's
  `neg_logDeriv_LFunction_eq_residue_add`). All unconditional. Proof: explicit primitives
  r log(s − ρ) − r′/(s − ρ) on the bottom, top and right sides and r log(ρ − s) − r′/(s − ρ) on the
  left side (fundamental theorem of calculus on each side; the corners telescope to
  r(log v − log(−v)) = ±πi r), and the regular part f − ∑ principal parts with the removable
  singularities filled in for Cauchy's theorem. The Gaussian route of the item text (C13, C14)
  was not needed; the config keeps C13 and C14 as deps. Nothing in the paper was contradicted or
  weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51297892154
  (failed: one `▸` whose equation type was not yet known; fixed by naming the implicit
  arguments), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51301122786
  (passed, with the theorem names in the config). A docstring line beginning with the word
  "theorem" was reworded before that run, since audit.sh reads every line starting `theorem `.
  584 theorems audited in 38 modules, 103 of 121 items, 9 of 17 paper results verified (Theorem
  6.1 stays partial). README: counts, the Theorem 6.1 row, the inert-primes row of "Next proofs"
  (ready: E17) and an E15 paragraph in "Scope of the proofs".
- For E9: `rectIntegral f z w` = bottom − top + i·right − i·left with the vertical integrals in dy,
  so with z = a + iT₁ and w = 2 + iT₂ the right side is i∫_{T₁}^{T₂} f(2 + iy) dy. The double pole
  at s = 1 of L_D(s) y^(s−1)/(s(s−1)) fits `rectIntegral_eq_residues` with r′(1) ≠ 0; the zeros
  fit the simple-pole form.
- Next: E17 (Landau's lemma at 11/20 + it) is first in checklist order; see the design note in
  the E16 entry below.

## 2026-12-23 · E16 · Bounds right of the critical line (split of E14)

- Item: E14 (logarithmic derivatives near the critical line) was first in checklist order (E15,
  F2 and G12 were also ready). It needs far more than 250 Lean lines (C26 bounds, Landau's lemma,
  a covering argument and the local formula), so it was split: E16 (bounds from C26 on the disc
  |s − (2 + it)| < 3/2), E17 (Landau's lemma C27 at 11/20 + it with r = 2/5), E18 (zeros with
  0 < Re ρ < 1 and |Im ρ − t| ≤ 1 number O(ℓ), by 21 discs of E17, for |t| ≥ 3) were appended to
  group E, all in module `DirichletLogDeriv`; E14 now needs E12, E13, C26, C27 and E16–E18 and
  remains the assembly (the local formula on 9/20 ≤ σ ≤ 2). tools/results.json: the T61 row lists
  E16–E18.
- Done (`Farey/DirichletLogDeriv.lean`, about 300 lines, new module): definitions
  `dirichletBound` (B = 2^ω(N) N (4|t| + 20)) and `dirichletExponent` (M = log(B/(2 − π²/6)));
  theorems `norm_LFunction_le_of_mem_ball` (|L(s, χ)| ≤ B on |s − (2 + it)| < 3/2 for |t| ≥ 2,
  unconditional), `LFunction_ne_zero_of_mem_ball_of_grh`, `dirichletExponent_nonneg`,
  `norm_LFunction_ge_of_grh` (|L(σ + it, χ)| ≥ e^(−59M) for 11/20 ≤ σ ≤ 2),
  `norm_logDeriv_LFunction_le_of_grh` (|L′/L(σ + it, χ)| ≤ 507M for 13/20 ≤ σ ≤ 2),
  `dirichletExponent_le` (M ≤ log(10 · 2^ω(N) N/(2 − π²/6)) + log(|t| + 2)) and
  `exists_bounds_right_of_grh` (A > 0 depending only on N with e^(−Aℓ) ≤ |L| and |L′/L| ≤ Aℓ).
  Only the statements with `DirichletGRH` as a hypothesis are conditional. Nothing in the paper
  was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51285023487
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51287344222
  (with the theorem names in the config). 578 theorems audited in 37 modules, 102 of 121 items,
  9 of 17 paper results verified (Theorem 6.1 stays partial). README: counts, the Theorem 6.1
  row, the inert-primes row of "Next proofs" (ready: E15, E17) and an E16 paragraph in "Scope of
  the proofs".
- Next: E15 (residues in rectangles) is first in checklist order; E17 is also ready. For E17:
  centre s₁ = 11/20 + it, closed disc of radius 2/5 (Re s ≥ 3/20, s ≠ 1 for |t| ≥ 2), upper bound
  from `norm_LFunction_le` (|s| ≤ |t| + 1, |s − 1| ≥ |t| − 2/5, Re s ≥ 3/20), lower bound
  |L(s₁, χ)| ≥ e^(−59M) from `norm_LFunction_ge_of_grh` (σ = 11/20), then `landau_zeros` in
  `Farey/ZeroFree.lean` with r = 2/5 (48M′/r = 120M′ on |s − s₁| ≤ 1/10).

## 2026-12-23 · E13 · Growth of Dirichlet L-functions

- Item: E13 was first in checklist order (E15, F2 and G12 were also ready). New module
  `Farey/DirichletGrowth.lean` (about 400 lines, imports `Farey.Strip` for C6); no split was
  needed.
- Done: definitions `charPartialSum` (A(x) = ∑_{1≤k≤x} χ(k)) and `charIntegral`
  (∫₁^∞ A(x) x^(−s−1) dx); theorems `norm_sum_Icc_le_of_ne_one` (|A(n)| ≤ N for nonprincipal χ
  modulo N), `norm_charPartialSum_le`, `measurable_charPartialSum`, `integrableOn_charIntegrand`,
  `norm_charIntegral_le` (≤ N/Re s), `differentiableAt_charIntegral` (holomorphic on Re s > 0, as
  a Mellin transform, the method of C6), `LFunction_eq_mul_charIntegral` (L(s, χ) = s ∫₁^∞ A(x)
  x^(−s−1) dx for Re s > 0: Abel summation for Re s > 1, then the identity theorem),
  `norm_LFunction_le_of_ne_one` (|L(s, χ)| ≤ N|s|/Re s), `norm_LFunction_one_le` (principal χ:
  ≤ 2^ω(N) (|s|/|s − 1| + |s|/Re s), ω(N) = `N.primeFactors.card`), `norm_LFunction_le` (one bound
  2^ω(N) N (|s|/|s − 1| + |s|/Re s) for every χ, Re s > 0, s ≠ 1), `norm_LFunction_le_of_two_le_re`
  and `two_sub_le_norm_LFunction_of_two_le_re` (2 − π²/6 ≤ |L(s, χ)| ≤ π²/6 on Re s ≥ 2, ζ(2)
  written as π²/6) and `zero_lt_two_sub_pi_sq_div_six`. All unconditional. Nothing in the paper
  was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51274899892
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51277221507
  (with the theorem names in the config; one `<;>` linter warning removed). 571 theorems audited in
  36 modules, 101 of 118 items, 9 of 17 paper results verified (Theorem 6.1 stays partial: E14,
  E15, E9, E5 remain). README: counts, the Theorem 6.1 row, the inert-primes row of "Next proofs"
  (ready: E14, E15) and an E13 paragraph in "Scope of the proofs".
- Next: E14 (logarithmic derivatives near the critical line, under `DirichletGRH`) is first in
  checklist order. Inputs: `norm_LFunction_le` (growth on Re s > 0 away from s = 1),
  `norm_LFunction_le_of_two_le_re`, `two_sub_le_norm_LFunction_of_two_le_re` and
  `zero_lt_two_sub_pi_sq_div_six` (|L(2 + it, χ)| ≥ 2 − π²/6 > 0 at the Borel–Carathéodory
  centre), C26 and C27 in `Farey/ZeroFree.lean` (`exists_log_of_zeroFree`, `card_mul_log_two_le`
  and their neighbours), and E12's `LFunction_ne_zero_of_grh`. E14 is large (lower bound, L′/L
  bound, zero count and local formula) and should probably be split before work starts. E15
  (residues in rectangles) is also ready.

## 2026-12-23 · E12 · Dirichlet GRH and the poles of −L′/L (split of E9)

- Item: E9 (zero sum under GRH) was first in checklist order (F2 and G12 were also ready). It
  needs far more than 250 Lean lines, so it was split: E12 (Dirichlet GRH and the poles of −L′/L,
  module `DirichletGRH`), E13 (growth of Dirichlet L-functions on Re s > 0, unconditional, module
  `DirichletGrowth`), E14 (under GRH, the local formula for L′/L and the zero count near the
  critical line from C26, C27 and E13, module `DirichletLogDeriv`) and E15 (residues in
  rectangles, module `ResidueRect`) were appended to group E; E9 now needs E8 and E12–E15 and
  remains the assembly. E9's statement now allows any left line Re s = a with 0 < a < 1/2 (the
  paper takes 1/4) and requires D odd. tools/results.json: the T61 row lists E12–E15.
- Design note for E14: Landau's lemma (C27) centred at 11/20 + it with radius 2/5 stays inside
  Re s > 0, where E13's partial-summation bounds hold, and the lower bound for |L(11/20 + it)|
  comes from C26 on the zero-free disc |s − (2 + it)| < 3/2 under GRH. This covers
  9/20 ≤ Re s ≤ 2 without the functional equation; a left line at 9/20 gives O(y^(−11/20)).
- Done (`Farey/DirichletGRH.lean`, about 290 lines, new module): definition `DirichletGRH`
  (every zero of `DirichletCharacter.LFunction χ` with 0 < Re s < 1, any modulus N ≥ 1, has
  Re s = 1/2); theorems `inertTwist_ne_one`, `analyticAt_LFunction`, `LFunction_ne_zero_of_grh`,
  `zero_re_eq_half_of_grh`, `analyticAt_neg_logDeriv_LFunction_of_grh`,
  `neg_logDeriv_LFunction_one_eq`, `analyticAt_neg_logDeriv_LFunctionTrivChar₁`,
  `analyticAt_neg_logDeriv_LFunctionTrivChar₁_of_grh`, `logDeriv_eq_order_div_add`,
  `analyticOrderAt_LFunction_ne_top`, `neg_logDeriv_LFunction_eq_residue_add`,
  `finite_zeros_LFunction`. Only the statements with `DirichletGRH` as a hypothesis are
  conditional. Nothing in the paper was contradicted or weakened; one precision: the paper's
  "every twisted character is nonprincipal since D ∤ q" needs D odd for a general q (χ_2 is the
  principal character modulo 2), which holds for the paper's even q = 18480.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51265688758
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51268022567
  (with the theorem names in the config). 558 theorems audited in 35 modules, 100 of 118 items,
  9 of 17 paper results verified (Theorem 6.1 stays partial: E13, E14, E15, E9, E5 remain).
  README: counts, the Theorem 6.1 row of the result table, the inert-primes row of the "Next
  proofs" table (ready: E13, E15) and an E12 paragraph in "Scope of the proofs" (Josiah asked
  during the run that the front-page table be kept up to date).
- Next: E13 (growth of Dirichlet L-functions) is first in checklist order. Mathlib's
  `LSeries_eq_mul_integral` (NumberTheory/LSeries/SumCoeff.lean) gives Abel summation for
  Re s > 1 with bounded partial sums; continue to Re s > 0 by the identity theorem as C6 did in
  `Farey/Strip.lean` (`differentiableAt_fractIntegral`), and use
  `DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta` for the principal character. E15 is
  also ready (Gaussian poles via C13 and C14).

## 2026-12-23 · E8 · Perron identity

- Item: E8 was first in checklist order (F2 and G12 were also ready). About 170 lines appended to
  `Farey/InertPerron.lean`, the module E8 names; no new imports.
- Done: theorems `integrable_LSeries_contour_integrand` (for complex coefficients f with
  ∑ |f(m)| m^(−c) < ∞, c > 1 and y > 0, t ↦ L(f, s) y^(s−1)/(s(s−1)) is integrable on s = c + it),
  `neg_logDeriv_LFunction_eq` (−L′/L(s, χ) = L(χΛ, s) for χ modulo N ≥ 1 and Re s > 1, with
  `DirichletCharacter.LFunction`), `integrable_logDeriv_contour_integrand`,
  `inertSum_eq_contour_logDeriv` ((6.7) with L_D written by (6.6): for q ≥ 1, a prime D and y > 0,
  S_D(y) = (2π)⁻¹ ∫ φ(q)⁻¹ ∑_ψ [−L′/L(s, ψ) + L′/L(s, ψχ_D)] y^(s−1)/(s(s−1)) dt on s = 2 + it),
  `integrable_inertSum_logDeriv_integrand` and `inertSum_eq_sum_character_contours`
  (S_D(y) = φ(q)⁻¹ ∑_ψ [I(ψ) − I(ψχ_D)], one absolutely convergent contour integral
  I(χ) = (2π)⁻¹ ∫ −L′/L(s, χ) y^(s−1)/(s(s−1)) dt per L-function, the form E9 shifts).
  Unconditional; every y > 0 (the paper takes y ≥ 1); D ∤ q is not used. Nothing in the paper was
  contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51254479351
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51256420148
  (with the theorem names in the config). 546 theorems audited in 34 modules, 99 of 114 items,
  9 of 17 paper results verified (Theorem 6.1 stays partial: E9 and E5 remain).
- Next: E9 (zero sum under GRH) is now first in checklist order and must be split before any work
  on it: Dirichlet GRH as a named hypothesis (Mathlib has `DirichletCharacter.LFunction` but no GRH
  predicate), the local formula for L′/L(s, χ) as a sum over zeros with |Im ρ − t| ≤ 1 plus
  O(log(2 + |t|)) on 1/4 ≤ σ ≤ 2, the unit-height zero count, and the contour shift of each
  integral I(χ) of `inertSum_eq_sum_character_contours` to Re s = 1/4 (pole at s = 1 only for the
  principal ψ, since every ψχ_D is nonprincipal when D ∤ q).

## 2026-12-23 · E11 · Character expansion (6.6)

- Item: E11 was first in checklist order (F2 and G12 were also ready). About 130 lines appended to
  `Farey/InertPerron.lean`, the module E11 names (new imports: Mathlib's `DirichletContinuation`,
  `Linearity`, `PrimesInAP`, `DirichletCharacter.Orthogonality`,
  `RootsOfUnity.AlgebraicallyClosed`, `Complex.Polynomial.Basic`).
- Done: definitions `inertChar D` (χ_D, the quadratic character of ZMod D with complex values,
  for `[Fact D.Prime]`) and `inertTwist D ψ` (ψχ_D: ψ and χ_D both lifted to the modulus qD by
  `changeLevel` and multiplied; imprimitive in general), and an instance `NeZero (q * D)`;
  theorems `inertChar_apply` (χ_D(m) = `jacobiSym m D`, via `jacobiSym.legendreSym.to_jacobiSym`),
  `inertTwist_apply` (ψχ_D(m) = ψ(m)χ_D(m) for every natural m),
  `inertCoeff_eq_sum_characters` (a(m) = φ(q)⁻¹ ∑_ψ (ψ(m) − ψχ_D(m)) Λ(m), by
  `DirichletCharacter.sum_characters_eq`) and `inertLSeries_eq_logDeriv` ((6.6) for q ≥ 1, a
  prime D and Re s > 1, with `DirichletCharacter.LFunction`, by
  `DirichletCharacter.LSeries_twist_vonMangoldt_eq`). Unconditional; D ∤ q is not used. Nothing
  in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51245817016
  (failed only on the name `legendreSym.to_jacobiSym`, which is `jacobiSym.legendreSym.to_jacobiSym`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51247531915 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51249632320 (with the theorem
  names in the config). 540 theorems audited in 34 modules, 98 of 114 items, 9 of 17 paper results
  verified (Theorem 6.1 stays partial: E8, E9, E5 remain).
- Next: E8 (Perron identity) is now ready and only combines `inertSum_eq_contour` (E10) with
  `inertLSeries_eq_logDeriv` (E11) pointwise on s = 2 + it (`contourPoint 2 t` has real part 2);
  it needs `[NeZero q] [Fact D.Prime]`. Then E9 must be split before any work on it (Dirichlet GRH
  as a named hypothesis, the local formula for L′/L, the unit-height zero count).

## 2026-12-23 · E10 · Smoothed Perron identity (split of E8)

- Item: E8 (Perron identity) was first in checklist order (F2 and G12 were also ready). As the
  previous run noted, it needs well over 250 Lean lines (character orthogonality for (6.6), Mellin
  inversion and termwise integration for (6.7)), so it was split: E10 (the smoothed Perron identity
  (6.7)) and E11 (the character expansion (6.6), deps E10), both in module `InertPerron`, were
  appended to group E; E8 now needs E6, E10 and E11 and only combines them. tools/results.json: the
  T61 row lists E10 and E11.
- Done (`Farey/InertPerron.lean`, about 450 lines, new module): definitions `inertCut`
  (max(0, v⁻¹ − 1), Mellin transform 1/(s(s−1))) and `inertLSeries` (L_D); theorems
  `mellin_inertCut`, `integrable_cpow_div_mul_sub_one`, `inertCut_eq_contour` (Mellin inversion),
  `max_sub_one_eq_contour` ((x − 1)_+ = (2π)⁻¹ ∫ x^s/(s(s−1)) dt, c > 1),
  `integrable_weightedSum_integrand`, `weightedSum_eq_contour` (any real coefficients with
  ∑ |a(m)| m^(−c) < ∞, termwise integration), `lseriesSummable_inertCoeff`,
  `inertSum_eq_contour` ((6.7) on Re s = 2) and `integrable_inertSum_integrand`. Unconditional.
  The identity holds for every y > 0 (the paper takes y ≥ 1) and every q and D; the integral is
  written (2π)⁻¹ ∫ … dt on s = 2 + it instead of (2πi)⁻¹ ∫ … ds. Nothing in the paper was
  contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51237178941
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51239222471
  (with the theorem names in the config). 536 theorems audited in 34 modules, 97 of 114 items,
  9 of 17 paper results verified (Theorem 6.1 stays partial: E11, E8, E9, E5 remain).
- Next: E11 (the character expansion (6.6)). Mathlib has what it needs:
  `DirichletCharacter.sum_characters_eq` (∑_ψ ψ(m) = φ(q)·1_{m ≡ 1 (mod q)}, exactly the test in
  `inertCoeff`), `LSeries_twist_vonMangoldt_eq` and `LSeriesSummable_vonMangoldt`. Take χ_D as
  `(quadraticChar (ZMod D)).ringHomComp (Int.castRingHom ℂ)` (its values are `legendreSym D m`,
  equal to `jacobiSym m D` for prime D) and ψχ_D as the product of the two `changeLevel`s at level
  q·D (imprimitive, so the identity is exact at the powers of D). Then E8 is the combination with
  `inertSum_eq_contour`.

## 2026-12-23 · Group H · Mertens decay without Vinogradov's method: H1–H3 (live session)

- Item: Josiah asked for two shorter routes to the Mertens input of C17 to be added to the
  roadmap. New group H, placed before G so that its ready items come first in checklist order.
- Done: `Farey/PowerSaving.lean` (H1): `mertens_bound_of_large`, `mertens_power_saving`,
  `mertens_rpow_saving`, `mertensDecay_of_upperBound`, `mertensDecay_of_rh`,
  `reconstruction_of_rh`. `Farey/WideRegion.lean` (H2, H3): definitions `WideZeroFreeRegion` and
  `SmallGrowthNearOne`; `mertensDecay_of_wideRegion`, `reconstruction_of_wideRegion`,
  `wideZeroFreeRegion_of_growth`, `mertensDecay_of_growth`. H2 and H3 are implications; neither
  hypothesis is proved.
- Dependencies changed: E1 and E3 need H1 in place of C3, since both assume RH, and are now
  ready. C3 needs H8 in place of C18. C18, C22, C29, C36, C37 and group G stay as the
  formalization of the bound cited in the paper, but no paper result waits on them.
  tools/results.json (T31, T51, T52) and tools/paper.json follow.
- Checked against the TeX draft: Theorems 5.1 and 5.2 (draft 5.1 and 5.3) assume RH, and their
  proofs use Theorem 3.1 only through (3.5), to pass from V* to J_K. H1 proves (3.5) under RH, so
  E1 and E3 do not need C3. In the proof of Theorem 3.1 the Vinogradov–Korobov estimate enters
  only in the linear term, where `MertensDecay` suffices (C17).
- Not proved: H4 and H5 were tested numerically only; H6 and H7 are proof plans.
- Branch CI (`claude/farey-mertens-decay`):
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51234417027 (passed, with
  the theorem names in the config, before main was merged) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51272485189 (after merging
  main up to E12).
- Next: H4 (van der Corput's inequality) and H5 (second derivative test, from C38) are ready;
  then H6, H7 and H8 give C3. The earlier note that E3, E4, F2 and F3 belong to Josiah's other
  session still applies.

## 2026-12-23 · E7 · Higher prime powers

- Item: E7 was first in checklist order (E8, F2 and G12 were also ready). About 410 lines appended
  to `Farey/InertPrimes.lean`, the module E7 names (new import `Mathlib.NumberTheory.Chebyshev`).
- Done: definitions `higherVonMangoldt` (Λ on non-primes), `inertHigherCoeff`,
  `inertHigherConstant`, `inertPrimeSum`, `inertPrimeConstant`, `inertPrimeRemainder`,
  `inertPrimeSmooth`; theorems `higherVonMangoldt_nonneg`, `higherVonMangoldt_prime_pow`,
  `exists_prime_pow_of_higherVonMangoldt_ne_zero`, `sum_higherVonMangoldt_eq` (= ψ − θ),
  `sum_higherVonMangoldt_le` (≤ 3(log 4 + 4)√x), `summable_higherVonMangoldt_div`,
  `tsum_higherVonMangoldt_tail_le` (tail ≤ 6(log 4 + 4)/√(M+1), by discrete partial summation),
  `summable_div_of_abs_le_higher`, `abs_weightedSum_sub_tsum_le` (≤ 18(log 4 + 4) y^(−1/2) for
  y > 0), `inertHigherCoeff_eq`, `inertHigherCoeff_nonneg`, `inertHigherCoeff_le`,
  `abs_inertHigherCoeff_le`, `summable_inertHigherCoeff_div`,
  `abs_weightedSum_inertHigher_sub_le`, `inertSum_eq_add`, `abs_inertPrimeSum_sub_le`,
  `inertPrimeConstant_eq` (c'_D = c_D − P_D), `abs_inertPrimeRemainder_le`,
  `abs_inertPrimeSmooth_le`. Unconditional; the constant 18(log 4 + 4) is absolute, so uniform in
  q and D. The √x bound for ψ − θ uses Mathlib's ψ − θ ≤ ψ(x^(1/2)) + ψ(x^(1/3)) + ψ(x^(1/5)) and
  ψ(x) ≤ (log 4 + 4)x rather than θ(x) ≤ x log 4 alone; it absorbs the paper's y^(1/3) log(2y)
  term. Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51228046235
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51230278511
  (with the theorem names in the config). 527 theorems audited in 33 modules, 96 of 112 items,
  9 of 17 paper results verified (Theorem 6.1 stays partial: E8, E9, E5 remain).
- Next: E8 (Perron identity) is first in checklist order. It likely needs more than 250 lines
  (character orthogonality for (6.6) with Mathlib's `LSeries_twist_vonMangoldt_eq`, then Mellin
  inversion of (1 − x)_+ and termwise integration on Re s = 2 for (6.7)), so split it first. A
  full `lake build` on CI now takes about 10 minutes.

## 2026-12-23 · E6 · Inert sums and smoothing (split of E5, Theorem 6.1)

- Item: E5 (Theorem 6.1) was first in checklist order. It clearly needs far more than 250 Lean
  lines (Dirichlet L-functions, a contour shift under GRH), so it was split: E6 (definitions,
  Gaussian smoothing and family averages), E7 (higher prime powers), E8 (the Dirichlet series (6.6)
  and Perron identity (6.7), module `InertPerron`) and E9 (the contour shift to (6.8) under
  Dirichlet GRH, module `InertZeros`) were appended to group E; E5 now needs E6–E9 and its module
  is `InertZeros` (the assembly must import the zero sum). tools/results.json: the T61 row lists
  E6–E9.
- Done (`Farey/InertPrimes.lean`, about 290 lines): definitions `inertCoeff`, `inertPrimeCoeff`,
  `weightedSum`, `weightedConstant` (a `limUnder`), `weightedRemainder`, `logGaussSmooth`,
  `inertSum`, `inertConstant`, `inertRemainder`, `inertSmooth`; theorems `inertCoeff_nonneg`,
  `inertCoeff_le`, `inertPrimeCoeff_eq`, `weightedSum_eq_zero_of_lt_one`,
  `tendsto_weightedSum_sub_log`, `weightedConstant_eq_of_bound`,
  `abs_weightedRemainder_le_of_bound`, `abs_logGaussSmooth_le`, `abs_inertSmooth_le`,
  `abs_family_average_le`, `family_average_le_exp`. Unconditional. χ_D is the Jacobi symbol (m/D),
  the Legendre symbol for prime D. Nothing in the paper was contradicted or weakened; the bound
  |A(u)| ≤ C e^(1/8) e^(u/2) holds for every real u, not only u ≥ 0.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51217333148
  (passed on the first push), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51219712312
  (passed with the theorem names in the config). 507 theorems audited in 33 modules, 95 of 112
  items, 9 of 17 paper results verified (Theorem 6.1 is now partial).
- Next: E7 (higher prime powers: Chebyshev via `Nat.primorial_le_4_pow`, then the tail
  ∑_{p^k > y, k ≥ 2} log p/p^k ≪ y^(−1/2)); E8 (orthogonality, Mathlib's
  `LSeries_twist_vonMangoldt_eq` and `mellin_inversion` for (1 − x)_+). E9 must be split again: the
  local formula for L′/L and the unit-height zero count for Dirichlet L-functions are not in
  Mathlib, and Mathlib has no GRH, so E9 must define it as a named hypothesis.

## 2026-12-23 · G11 · One step in real exponents (live session)

- Item: continuing Josiah's live request; G11 was the only ready item on the Vinogradov–Korobov
  path (E5 and F2 are the other ready items). About 410 lines appended to
  `Farey/Karatsuba.lean` (new imports `Mathlib.NumberTheory.Bertrand` and
  `Mathlib.Analysis.SpecialFunctions.Pow.Real`).
- Done: definitions `vinoEta k r` (η_r = k²(1 − 1/k)^r/2) and `vinoExp k r`
  (E_r = 2rk − k(k+1)/2 + η_r); `vinoEta_nonneg`, `vinoEta_le`, `vinoEta_succ`, `vinoEta_div_le`,
  `vinoExp_one`, `vinoExp_succ`, `vinoExp_excess`, `le_vinoExp`, `vinoGap_ge`;
  `exists_step_prime` (Bertrand), `step_quotient_bounds`, `step_second_term_le`,
  `step_first_term_le` and `vinogradovJ_step_real` (both terms of G10's step with s = rk in powers
  of P). Unconditional; nothing in the roadmap item was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51204929899
  (failed only because `vinoEta` and `vinoExp` must be `noncomputable`), run 51207259146 (cancelled
  by the next push's fetch check), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51207345912
  (with the theorem names in the config). 496 theorems audited, 94 of 108 items.
- Next: G12 (the induction on P, Ford's Lemma 6.7). Then C36 still needs an argument for r > k
  (Stechkin's uniform constant), which the roadmap has not planned yet.

## 2026-12-22 · Theorem 4.3 and Corollary 4.4: D21–D25, D4, D6 (live session)

- Item: continuing Josiah's live request. D4 (Theorem 4.3) was listed as waiting on C3, the full
  rate (3.5) of Theorem 3.1, which waits on the Vinogradov–Korobov chain. The paper's proof only
  uses J(X) + V*(X)/√X = O_η(X^η) for every η > 0 (its stated variant), which C16 gives
  unconditionally, so D4 was proved without C3: D4's deps are now B4 B5 D3 E2 D17 B13 D21–D24 and
  its module is the new `Farey/SampledExponent.lean` (it was `Exponent`, which cannot import
  `Zeros`). New items appended to group D: D21 (zeta on the real axis), D22 (sampled transform,
  equation (4.4)), D23 (positivity step), D24 (exponent assembly), D25 (Corollary 4.4 for J_K).
  In tools/results.json the T43 row no longer lists C3, C17–C43 and G1–G12 (they do not feed the
  proof) and lists D21–D24; the C44 row adds D25. D6's supporting lemmas in `Criterion.lean`
  became its listed theorems, since D4 and D5 are verified.
- Done (`Farey/SampledExponent.lean`, about 1,130 lines): D21 `riemannZeta_re_neg_of_mem_Ioo`,
  `riemannZeta_ne_zero_of_mem_Ioo`, `regularZeta_ofReal_ne_zero`,
  `exists_strip_regularZeta_ne_zero`, `summable_sampledSeries`, `differentiableOn_sampledSeries`;
  D22 `integrableOn_negativeSample`, `differentiable_negativeSampleIntegral`,
  `integral_gaussConv_signedV_mul_exp`, `differentiableOn_sampledCorrection`,
  `sampled_transform_eq`; D23 `sSup_zeroRealParts_le_of_sampled_bound`; D24
  `abs_reconstruction_le_rpow`, `exact_exponent_of_subpower`; D4 `theorem_4_3`,
  `theorem_4_3_of_subpower`; D25 `corollary_4_4`, `corollary_4_4_violations`. New definitions
  `negativeSampleIntegral`, `sampledCorrection`, `sampledJ`. All unconditional (only propext,
  Classical.choice, Quot.sound). The paper fixes K ≥ 1; Lean allows K ≥ 0. Nothing in the paper
  was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51198284523
  (failed: an integral over u was parsed against the Gaussian measure in one calc line, and
  `Real.log_pow` takes the base first), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51200639617
  (passed), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51200844476
  (passed with D25 and the roadmap config): 482 theorems audited in 32 modules, 93 of 108 items,
  9 of 17 paper results (Theorem 4.3 and Corollary 4.4 now verified).
- Next: G11 (one step in real exponents) is the only ready item on the Vinogradov–Korobov path;
  E5 and F2 are ready conditional items.

## 2026-12-22 · D10 · Telescoped continuation and D3 · Lemma 4.1 (live session)

- Item: Josiah's live request (about 23:00 UTC) to finish remaining items. D10 was first in
  checklist order after D20; with D19 and D20 it is a short combination, and D3 (Lemma 4.1)
  follows from D10, so both went in one commit (about 170 lines appended to
  `Farey/Quadrature.lean`).
- Done: new definitions `quadratureError a g s` (∑_{n ≥ 1} wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su)
  du) and `quadratureContinuation a g s` (the contour expression of D20). D10:
  `differentiableOn_quadratureContinuation`, `quadratureError_eq_continuation`,
  `telescoped_continuation`. D3: `summable_quadrature`, `integrableOn_quadrature`, `lemma_4_1`
  (absolute convergence for Re s > 1 and a holomorphic extension G to Re s > 1 − 9π²/(2a³)) and
  `lemma_4_1_unique` (G is unique, by the identity theorem on the half-plane). Unconditional;
  nothing in the paper was contradicted or weakened. Lemma 4.1 is now a verified paper result.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51193301535
  (passed on the first push). The roadmap config was checked locally with
  `tools/build_roadmap.py` on that run's audit output: 464 theorems audited, 86 of 103 items,
  7 of 17 paper results.
- Next: Theorem 4.3 (D4). Its listed dependency C3 (the full rate of Theorem 3.1) waits on the
  Vinogradov–Korobov chain, but the paper's proof only needs a subpower reconstruction, which
  C16 gives unconditionally; the live session is planning D4 through new items D21–D24.

## 2026-12-22 · D20 · Real-axis identification (landed by the live session)

- Item: the 21:09 scheduled run proved D20 on `claude/farey-work` (commits ddc31b6, 9ac7326) and
  both branch CI runs passed, but it did not land on main or write this log. Josiah asked live
  (about 23:00 UTC) to "update and try to finish any remaining items", so the live session
  reviewed that work and landed it unchanged, adding D19 to D20's deps (the proof uses
  `summable_stairResidual`).
- Done (appended to `Farey/Quadrature.lean`, 280 lines): `stairIntegrand_ofReal`,
  `stairIntegrand_natCast` (F_s(n) = wₙ A(uₙ) e^(−s uₙ)), `integral_stairIntegrand_eq` (the
  substitution u = a x^(2/3)), `integrableOn_gaussConv_mul_exp` (Re s > 1),
  `summable_norm_stairIntegrand_nat`, `tendsto_sum_stairIntegrand` (D18 with N → ∞),
  `hasSum_quadrature_stair` and `quadrature_error_eq_stair` (for a > 0 and Re s > 1,
  ∑ wₙ A(uₙ) e^(−s uₙ) − ∫₀^∞ A(u) e^(−su) du = (2πi)⁻¹ (∑_{n ≥ 1} R_n(s) − i E(1/2, h₁)(s)) −
  ∫ from 0 to p(1/2) of A(u) e^(−su) du). Unconditional; nothing in the paper was contradicted or
  weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51173050002 and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51176234333 (both passed,
  the second with the theorem names in the config). 457 theorems audited, 84 of 103 items.
- Next: D10 (holomorphy of the right-hand side from D19, equality from D20) and then D3.
  The live session continues on `claude/farey-work`.

## 2026-12-22 · D19 · Holomorphic residual

- Item: scheduled run, 20:09 UTC. Main CI was green (run 51152043020 for a5c1d0c, B13) and the
  scratch branch had no commit outside main. D19 was first in checklist order and fitted in one
  run (325 lines appended to `Farey/Quadrature.lean`, of which about 90 are docstrings).
- Done: `hasDerivAt_integral_mul_exp` and `differentiable_integral_mul_exp` (s ↦ ∫ from α to β of
  k(y) e^(−s q(y)) dy is entire for k interval integrable and q continuous on [α, β], by
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` on the unit ball),
  `stairIntegrand_eq_mul_exp` (F_s = F_0 e^(−s p)), `differentiable_stairEdge` (E(n + 1/2, h)),
  `differentiable_stairEdge_left` (E(1/2, h)), `differentiable_stairHorizontal` and
  `differentiable_stairResidual` (n ≥ 1, h_n ≠ 0), `differentiable_integral_gaussConv_mul_exp`
  (∫ from α to β of A(u) e^(−su) du), `stairResidual_compact_majorant` (‖R_n(s)‖ ≤ 4 M_n from
  `stair_edge_compact_majorant`), `summable_stairResidual`, `tendstoUniformlyOn_stairResidual`
  and `differentiableOn_tsum_stairResidual` (s ↦ ∑' n, R_(n+1)(s) holomorphic on
  Re s > 1 − 9π²/(2a³)). The residual series is indexed from n = 1 as ∑' n : ℕ, R_(n+1).
  Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51160246913
  (passed on the first push; two unused-variable warnings in a private helper, removed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51163292958 (with the
  theorem names in the config). 449 theorems audited, 83 of 103 items.
- Next: D20 (real-axis identification) is first in checklist order. For F_s(n) use
  `samplePhase_ofReal` and `samplePhaseDeriv_ofReal`; for the substitution u = p(x) on [1/2, N + 1/2]
  use `intervalIntegral.integral_comp_mul_deriv` (or `integral_comp_smul_deriv`) with p real and
  increasing there; relate ∑_{n ∈ Icc 1 N} to ∑' via `stair_telescope_residual`, the D19 summability
  (`summable_stairResidual`, Re s > 1 implies Re s > 1 − 9π²/(2a³)) and `tendsto_stair_right_edge`.

## 2026-12-22 · B13 · A nontrivial zero (first outside dependency)

- Item: Josiah answered "yes. update main" (about 19:14 UTC) to the question whether outside Lean
  dependencies may be added, with kerr-zeta-lean's proof of a zeta zero as the first candidate.
  The lakefile change, `Vendor/` and the new lean_lib were made at his direct request; the
  scheduled runs still do not add dependencies or edit `lakefile.toml` themselves.
- Numbering: the 19:09 scheduled run was splitting D10 into new items D18–D20 on
  `claude/farey-work` at the same time, so this item went to the end of group B as B13 (ids are
  positional) and the work used the branch `claude/farey-zeros`. B13 is in the T43 and C44 rows of
  tools/results.json, and D4 now needs B13. That run landed D18 (0011f58) first; this commit was
  rebuilt on top of it from the final files, keeping its D18–D20 entries.
- Done: `lakefile.toml` requires QuantQJ/kerr-zeta-lean (package `kerr-lean`) at commit
  eb8068849a949065904ad43adb88532ca9bd9e76 (Lean and Mathlib v4.35.0), for
  `Kerr.Zeta.ClassicalResults`, `Conjugation`, `FunctionalEquation` and
  `Kerr.Spectral.RiemannSiegelThetaRoot` (4 modules, about 5,100 lines, no Kerr/PNT). Two files
  exist only in that repository's `unconditional/` folder (Lean 4.33.1, built against a claimed
  proof of RH, which is not used): they are copied as `Vendor/FareyVendor/GammaArg.lean` (its body
  now line for line as sections B and E of the v4.35 `Kerr/Zeta/RiemannVonMangoldt.lean`) and
  `Vendor/FareyVendor/FirstZero.lean` (unchanged except one import), in a new lean_lib
  `FareyVendor`, with licence headers and `Vendor/README.md`. `Kerr.FirstZero.exists_zero`
  (ζ(1/2 + iγ) = 0 for some 14 ≤ γ < 15) uses two `decide +kernel` disc checks, no RH, and
  `#print axioms` in CI gives only propext, Classical.choice and Quot.sound.
- New module `Farey/Zeros.lean` (B13): `exists_zeta_zero_critical`, `half_mem_zeroRealParts`,
  `zeroRealParts_nonempty`, `half_le_sSup_zeroRealParts` (Θ ≥ 1/2),
  `local_reciprocal_theta_unconditional` (E2 without the hypothesis) and
  `smoothV_upper_exponent_unconditional` (D17 without the hypothesis).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51147236516 (the
  build passed, with ClassicalResults taking about 7 minutes; the audit failed because the copied
  modules were named `Kerr.Zeta.*` and Lean looked for their .olean files in the dependency, which
  also owns the top-level name `Kerr`; renamed to `FareyVendor.*`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51149588377 (passed, with the
  theorem names in the config). CI now takes about 12 minutes instead of 4. After main's D18: 437
  theorems audited, 82 of 103 items.

## 2026-12-22 · D10 split into D18–D20; D18 · Telescoped cell sum

- Item: scheduled run, 19:09 UTC. Main CI was green (run 51144652988 for a1c40f7, D17 from the
  live session) and the scratch branch's last commit (e7f4e66) was already on main. D10 was first
  in checklist order; it needs well over 250 lines (finite telescoping, holomorphy of parametric
  integrals and of the residual series, the substitution u = p(x) and the limit N → ∞), so it was
  split by rule (b) into D18 (telescoped cell sum; deps D8 D14 D15), D19 (holomorphic residual:
  R_n(s), the left edge and ∫ from 0 to p(1/2) of A(u) e^(−su) du entire, ∑ R_n(s) holomorphic on
  Re s > 1 − 9π²/(2a³); deps D9 D14 D18) and D20 (real-axis identification for Re s > 1; deps D7
  D9 D13 D16 D18), all in module Quadrature. D10 now needs D7 D8 D9 D18 D19 D20, and its text says
  what it combines. D18–D20 were added after D16 in the L41 and T43 rows of tools/results.json.
- Done: D18 appended to `Farey/Quadrature.lean` (about 225 lines, of which about 60 are
  docstrings; new imports `Mathlib.Algebra.BigOperators.Intervals` and
  `Mathlib.Algebra.Order.Interval.Finset.SuccPred`, both already transitive). New definitions
  `stairEdge F x h` (∫ from −h to h of ρF(x + iy) dy), `stairHorizontal h F n` (bottom minus top
  edge of the n-th cell) and `stairResidual h F n` (that minus i times the two vertical pieces at
  n + 1/2). Theorems: `stair_cell_identity` (D8 for the n-th cell in this notation),
  `stairEdge_succ` (the side of height h_(n+1) at n + 1/2 is the side of height h_n plus the two
  pieces), `stair_telescope` (∑_{n=1}^N F(n) = ∫ from 1/2 to N + 1/2 of F + (2πi)⁻¹ (∑_{n<N} R_n +
  H_N + i E(N + 1/2, h_N) − i E(1/2, h₁)) for F differentiable on Re z > 0, h_n > 0, N ≥ 1; the
  right edge has height h_N as in D16), `stair_telescope_residual` (all N residuals, right edge of
  height h_(N+1)) and `stairIntegrand_telescope` (F_s, h_n = `stairHeight a n`, every complex s).
  Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51147179725
  (failed: `simp only [rectBoundary, …]` already closed the goal, so a trailing `ring` had no goals),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51148142339 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51149084209 (passed with the
  theorem names in the config; 431 theorems audited, 81 of 102 items).
- Next: D19 is first in checklist order. For each edge integral use
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (or `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
  with derivative −p(z) ρ(z) F_s(z); the integrands are continuous in (y, s) on the compact edges
  except for the jump of sgn(Im z) at y = 0 on the left edge, so bound them via D14 rather than by
  continuity. For the series, `Complex.differentiableOn_tsum_of_summable_norm` on an open disc
  whose closure lies in Re s > 1 − 9π²/(2a³), with M_n from `stair_edge_compact_majorant` (each
  ‖R_n(s)‖ ≤ 4 M_n). D20 is also ready and independent of D19.

## 2026-12-22 · D16, D9 landed; D17 · Upper exponent; outside repositories checked

- Item: Josiah asked live (about 18:40 UTC) to "go ahead and update and adjust" for a pasted
  review that suggested importing other Lean repositories and an uncompiled `CellIntegral.lean`,
  then "go ahead with these suggestions where relevant". D16 was first in checklist order and its
  proof was already on `claude/farey-d16` (c91e2b2, see the previous entry).
- Done: `Farey/Quadrature.lean` from c91e2b2, unchanged (main had not touched the file since), with
  the theorem names in the config. D16: `stairMajorant_le_exp_of_one_lt`, `norm_stair_right_edge_le`,
  `tendsto_stair_right_edge`. D9: `stair_integrand_majorant`, `stair_integrand_compact_majorant`,
  `stair_edge_compact_majorant` (and the private `exists_box_of_isCompact`). The right-edge rate is
  weaker than the paper's (the y-decay is not kept inside the integral); the proof of Lemma 4.1
  uses only the limit. Nothing in the paper was contradicted.
- New item D17 (upper exponent, module Exponent, deps C1 C6 C13 E2; ready): for Θ < σ < 1,
  V*(X) = O_σ(X^σ), by the paper's contour shift with Lemma 4.2. D4 now needs D17 too, and D17 was
  added to the T43 and C44 rows of tools/results.json.
- The pasted review, checked against the repositories themselves (shallow clones, not built):
  * `CellIntegral.lean` imports `Farey.QuadraticAssembly` and uses `scaled_discrepancy_expand` and
    `discrepancy_eq_of_cell_and_parseval`, none of which exist; what it aims at is already verified
    (`integral_discrepancy_sq`, `integral_discrepancy_sq_eq_gcdForm`, `parseval_step`, `lemma_2_1`).
    Not added.
  * QuantQJ/palomar-powerful-numbers (v4.35.0, Apache-2.0): `Kerr.PowerfulNumbers.mertens_bound_quasi`
    (ζ ≠ 0 on Re s > σ₀, 1/2 ≤ σ₀ < 1 ⇒ M(x) = O(x^(σ₀+ε)), stated for ∑_{n ≤ ⌊x⌋} μ(n)) is an
    alternative route to D17, via F(x) = ∑ M(x/m)/m. Its import closure is 26 modules, 25,725 lines,
    and uses the module system. Not imported; noted in the D17 text.
  * QuantQJ/kerr-zeta-lean (v4.35.0): Littlewood's RH ⇒ M(x) = O(x^(1/2+ε)), Perron, the explicit
    formula for ψ, Hadamard for ξ, Riemann–von Mangoldt. Candidates for F2 later. Its
    `unconditional/` folder applies a claimed Lean proof of RH and must not be imported. Its README
    says no `sorry`; the seven textual hits are in comments and docstrings.
  * finndoolan-m/rh-lindelof (RH ⇒ Lindelöf, pinned to a PrimeNumberTheoremAnd commit) is not needed
    by any item; EricCoronel/mertens-quadrant-lean4 is on v4.38.0-rc1.
  * README has a new section "Outside Lean developments" with this table. Importing any of them
    needs a lakefile change, which scheduled runs may not make; that stays Josiah's decision.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51139576754
  (D16 and D9 with their theorem names; passed; 421 theorems audited, 79 of 98 items before D17,
  79 of 99 with it).
- D17 proved in the same live session, on the branch `claude/farey-d17` so as not to collide with
  the 19:09 scheduled run: new module `Farey/Exponent.lean` (about 330 lines, of which about 40 are
  docstrings). `upperIntegrand` is the integrand of (3.1) with 1/ζ replaced by `zetaReciprocal`,
  which is holomorphic and zero at s = 1. Theorems: `norm_upperIntegrand_le` (bound on
  β + 1/L ≤ Re s ≤ 2 from `local_reciprocal_polynomial`), `smoothV_le_rpow_of_upperBound`
  (|V*(X)| ≤ C X^σ for X > 0, 1/2 ≤ β < σ < 1, by `integral_vertical_eq_of_differentiableOn` from
  Re s = 2 to Re s = σ; the polynomial factor is absorbed into e^(−t²/4) by x^N/N! ≤ eˣ),
  `smoothV_le_rpow_of_theta` (β = Θ), `smoothV_le_rpow_of_one_le` (σ ≥ 1, from C1) and
  `smoothV_upper_exponent` (every σ > Θ). Nonemptiness of the set of nontrivial zeros is a
  hypothesis, as in E2. Unconditional otherwise; nothing in the paper was contradicted or weakened.
  Private copies of Contour.lean's private `differentiable_multiplierW` and its two helpers were
  needed (prefixed `exponent_`).
- D17 branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51142459892
  (failed: `rw [Real.exp_add]` hit the wrong occurrence; `ring` could not split (s ζ(s))⁻¹ once s
  was expanded, fixed by `generalize`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51143460729 (passed, with the
  theorem names in the config; 426 theorems audited, 80 of 99 items).
- Next: D10 (telescoped continuation) is first in checklist order. For D4 the remaining inputs are
  D3 (Lemma 4.1, after D10) and the lower bound by Landau's lemma (B5). A Lean proof that ζ has a
  nontrivial zero would remove the nonemptiness hypothesis from E2 and D17; kerr-zeta-lean lists
  one (`exists_zero`, 14 ≤ γ < 15), but in its `unconditional/` folder on Lean 4.33.1, so check
  how it is proved before relying on it.

## 2026-12-22 · C36 split into G10–G12; G10 · Adding variables

- Item: scheduled run, 18:09 UTC. Main CI was green (run 51115707939 for 432c151). C36 was first
  in checklist order and needs far more than 250 lines, so it was split by rule (b). Group C cannot
  grow past C43 (C44 is a result id), so, as for G1–G9, the new items are appended to group G:
  G10 (adding variables, monotonicity and the pattern count), G11 (one step in real exponents) and
  G12 (the induction on P, Ford's Lemma 6.7), all in module Karatsuba. C36 now needs C43 G1 G2 G3
  G10 G11 G12; G10–G12 were added after G9 in the T31, T43, T51 and T52 rows of tools/results.json.
- Found on `claude/farey-work`: c91e2b2 (16:53 UTC, session of the 16:09 run) proves D16 (right
  edge) and D9 (staircase estimates on compact sets) in `Farey/Quadrature.lean`, and its CI passed
  (https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51115371162), but it was never
  landed or logged. Before force-pushing the scratch branch this run saved that commit as the branch
  `claude/farey-d16`. D16 is now first in checklist order: the next run should start from
  `git checkout origin/claude/farey-d16 -- Farey/Quadrature.lean` on a branch from main, list the
  theorem names (D16: `stairMajorant_le_exp_of_one_lt`, `norm_stair_right_edge_le`,
  `tendsto_stair_right_edge`; D9: `stair_integrand_majorant`, `stair_integrand_compact_majorant`,
  `stair_edge_compact_majorant`) and land both.
- Done: G10 appended to `Farey/Karatsuba.lean` (about 145 lines, of which about 20 are docstrings):
  `vinogradovJ_add_le` (J_{s+t,k}(P) ≤ P^(2t) J_{s,k}(P), from `card_shift_le_fibreEnergy` for each
  fixed pair of last blocks), `vinogradovJ_mono` (J_{s,k}(P) nondecreasing in P),
  `card_fewPatterns_le_pow` (|B| ≤ p^(k−1)(k−1)^n, by `Nat.choose_le_pow`) and `karatsuba_step_pow`
  (G3 with 2(p^(k−1)(k−1)^(k+s))² for 2|B|²; needs k ≥ 1). Unconditional; nothing in the paper was
  contradicted or weakened.
- Constant in C36: Ford 2002, (1.6) cites Stechkin with D(rk, k) = exp(C min(r, k) k² log k) and
  η = k²(1 − 1/k)^r/2 (checked on ar5iv), as the C36 text says. G11–G12 as planned give the
  constants K_r = 4(2k)^(5k²) C((r+1)k, k)² k! 4^(rk) per step, hence exp(C r k² log k) for r ≤ k.
  For r > k each step still costs at least k!, so Stechkin's uniform exp(C k³ log k) needs a further
  argument; this is recorded in the C36 text and is not yet planned.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51135734300
  (passed on the first attempt, with the theorem names already in the config; 415 theorems
  audited, 77 of 98 items).
- Next: D16 (first in checklist order, see above). Then G11: for x = P^(1/k) ≥ k take m = ⌈x⌉₊ and
  a prime m < p ≤ 2m (`Nat.exists_prime_lt_and_le_two_mul`), so x < p ≤ 2(x + 1) ≤ 4x; Q = (P + p − 1)/p
  satisfies Q ≤ P/p + 1 ≤ 2P/p because p ≤ P. Work with `Real.rpow` and E_r as a real function
  of r, and prove E_(r+1) = E_r + 2k − η_r/k and η_r ≤ k(k − 1)/2 first.

## 2026-12-22 · Links from the checklist to the paper

- Item: Josiah asked live (16:40 UTC) for links from the checklist to the places in the PDF where
  the results are proved. This needed changes to `tools/build_roadmap.py`, `tools/stealth.html`
  and `tools/template.html`, made at his direct request; the scheduled runs still do not edit them.
- Done: `tools/paper.json` records, for every item, the numbered statement or equation of
  arXiv:2612.25953v1 that it belongs to and its role (the statement itself, a step of its proof, or
  support for a bound the paper only cites). The builder derives the links; they appear under each
  checklist item, in the table of paper results and on both pages. An item without an entry
  has no paper link, so new items do not break the build; new rows can be added when convenient.
- Checked: the HTML anchors (S2.Thmtheorem1, S3.E6, S1.SS3) follow the pattern shown in arXiv's
  HTML version. Not checked: the PDF names (theorem.2.1, equation.3.6, subsection.1.3) are the
  usual hyperref names for the same numbering, but the PDF itself could not be opened from here. If
  a link opens page 1, change the rule in `paper_place` or use page numbers.

## 2026-12-22 · G8, G6, G7, G9, G3 · Karatsuba's iteration step

- Item: Josiah asked live (16:18 UTC) to "go ahead and update". The scheduled run was on D15, so
  this run kept to group G on the branch `claude/farey-g6`. The shared counting facts became the
  new item G8 and the choice of k coordinates the new item G9, both appended to group G; G6 now
  needs C43 G2 G8, G7 needs C43 G5 G8 and G3 needs G5 G6 G7 G9. G8 and G9 were added after G7 in
  the T31, T43, T51 and T52 rows of tools/results.json.
- Done: `Farey/Karatsuba.lean` (about 865 lines, of which about 130 are docstrings). G8:
  `fibreEnergy`, `card_shift_le_fibreEnergy`, `fibreEnergy_le_of_cover`,
  `vinogradovJ_eq_fibreEnergy`, `vinoVec_shift_iff`. G6: `vinoCount_distinct_le`. G7:
  `card_fewPatterns_le`, `fibreEnergy_fewPatterns_le`. G9: `fibreEnergy_manyPatterns_le`. G3:
  `karatsuba_step`, for a prime p > k, s ≥ 1, P ≤ p^k and Q = (P + p − 1)/p: J_{k+s,k}(P) ≤
  2|B|² J_{k+s,k}(Q) + 2 C(k+s, k)² p^(2s) k! p^(k(k−1)/2) P^k J_{s,k}(Q). Unconditional;
  nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51108915579
  (failed: `by` inside a chain of `trans` has no expected type; use `calc`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51109770198 (G8, G6, G7 passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51111192389 (failed: the
  summation index was elaborated in ℤ), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51112147301
  (passed; 75 of 95 items, 76 with main's D15).
- Next for group G: C36, the iteration. Take a prime p with P^(1/k) ≤ p ≤ 2P^(1/k)
  (`Nat.exists_prime_lt_and_le_two_mul`), so that Q is about P^(1−1/k). Choose the constant so
  that the first term is absorbed by induction on P (Ford's Lemma 6.7): it carries
  |B|² ≤ (C(p, k−1)(k−1)^(k+s))², about p^(2k−2), against the saving p^(2(k+s) − k(k+1)/2 + η).
  The constants must stay explicit in k for C37.

## 2026-12-22 · D15 · Summable stair majorants

- Item: scheduled run, 16:09 UTC. Main CI was green (run 51096698207 for 86b5bc3) and the scratch
  branch's last commit (15:31) was already on main. D15 was first in checklist order.
- Done: D15 in `Farey/Quadrature.lean` (about 390 added lines, of which about 50 are docstrings;
  new imports `Mathlib.Analysis.PSeries` and `Mathlib.Analysis.MeanInequalitiesPow`). Definition
  `stairHeight a n` (h_n = c(n − 1/2)^(2/3)). Theorems: `stairHeight_pos`, `stairHeight_mono`,
  `stairHeight_succ` (h_(n+1) = c(n + 1/2)^(2/3)), `stairHeight_le_rpow` (h_n ≤ c x^(2/3) for
  x ≥ n − 1/2), `stairHeight_succ_sub_le` (|h_(n+1) − h_n| ≤ c, by `Real.rpow_add_le_add_rpow`),
  `stairMajorant_nonneg`, `stairMajorant_box_le` (for σ₁ > 1 − 9π²/(2a³): K ≥ 0, μ > 0 with
  M_s(x) e^(−πh_n) ≤ K exp(−μ(n − 1/2)^(2/3)) on the box and the cell, μ = (πc − max(a(1 − σ₁), 0))/2),
  `norm_stair_horizontal_le`, `norm_stair_vertical_le` (pointwise ρF_s bounds on the edges) and
  `stair_edge_majorant` (M_n ≥ 0, ∑ M_n < ∞, bounding the four edge integrals, written as in
  `rectBoundary`, for all s with σ₁ ≤ Re s ≤ σ₂, |Im s| ≤ T and all n ≥ 1). Summability from
  e^(−v) ≤ 6/v³ (`Real.pow_div_factorial_le_exp`) against ∑ 1/n². Unconditional; σ₂ ≥ σ₁ and
  T ≥ 0 are not needed. Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51109370276
  (failed: `Real.pow_div_factorial_le_exp` takes x explicitly),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51110258437 (passed; 402
  theorems audited),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51111344985 (theorem names
  in the config; 71 of 93 items).
- Next: D16 (right edge) is first in checklist order. For Re s = σ > 1 and x = N + 1/2,
  |y| ≤ h_N: `norm_cotKernel_mul_stairIntegrand_half_le` gives ‖ρF_s‖ ≤ 2π M_s(N + 1/2) e^(−π|y|) ≤
  2π M_s(N + 1/2), the edge has length 2h_N ≤ 2c(N + 1/2)^(2/3), and M_s(x) x^(2/3) =
  (2a/3) C x^(1/3) exp(−(σ − 1) a x^(2/3) + K + β x^(1/3)) → 0; the AM-GM step of
  `stair_box_exponent_le` (private, same file) handles β x^(1/3), and x^(1/3) e^(−κ x^(2/3)) → 0
  can use e^(−v) ≤ 6/v³ again (`exp_neg_le_six_div`, private). Then D9 (compact subsets of
  Re s > 1 − 9π²/(2a³) lie in boxes: `IsCompact.exists_isMinOn` for Re s gives σ₁ and
  `IsCompact.exists_bound_of_continuousOn` bounds Re s and Im s).

## 2026-12-22 · D14 · Stair integrand bound

- Item: scheduled run, 15:09 UTC. Main CI was green (run 51087840595 for 359252d) and the scratch
  branch's last commit (14:30) was already on main. D14 was first in checklist order.
- Done: D14 in `Farey/Quadrature.lean` (about 300 added lines, of which about 45 are docstrings;
  no new imports). Definitions `stairConst a` (c = 9π/(2a²)), `stairIntegrand a g s z`
  (F_s(z) = p′(z) A(p(z)) e^(−s p(z)) with A = `gaussConv g`) and `stairMajorant a C s x`
  ((2a/3) x^(−1/3) C exp((1 − σ) a x^(2/3) + |1 − σ| 2ac²/9 + 1/2 + (2ac/3)|τ| x^(1/3))).
  Theorems: `stairConst_pos`, `stairConst_eq_pi` (2a²c/9 = π), `differentiableAt_stairIntegrand`
  (slit plane) and `differentiableOn_stairIntegrand` (Re z > 0), `norm_stairIntegrand_le`
  (‖F_s(x+iy)‖ ≤ M_s(x) e^(π|y|) for x > 0, |y| ≤ c x^(2/3)),
  `norm_cotKernel_mul_stairIntegrand_le` (‖ρF_s‖ ≤ 2π/(1 − e^(−2πh)) M_s(x) e^(−π|y|) when
  0 < h ≤ |y|) and `norm_cotKernel_mul_stairIntegrand_half_le` (‖ρF_s‖ ≤ 2π M_s(x) e^(−π|y|) on
  x = n + 1/2). Private helpers prove the bound for arbitrary c (Gaussian factor (2a²c/9)|y|).
  Unconditional, for every x > 0 (the item asked for x ≥ 1/2, the paper uses x ≥ 1). Nothing in
  the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51094465664
  (passed on the first attempt; 392 theorems audited),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51095643294 (theorem names
  in the config; 70 of 93 items).
- Next: D15 (first in checklist order) and D16 are ready. For D15 the horizontal edge at height
  ±h_n, h_n = c(n − 1/2)^(2/3), has x ∈ [n − 1/2, n + 1/2], so |y| = h_n ≤ c x^(2/3) and
  `norm_cotKernel_mul_stairIntegrand_le` applies with h = h₁ = c 2^(−2/3); the vertical pieces at
  x = n + 1/2 between h_n and h_(n+1) use `norm_cotKernel_mul_stairIntegrand_half_le`. A uniform
  bound over the box needs M_s(x) ≤ (2a/3) x^(−1/3) C exp((1 − σ₁) a x^(2/3) + K + β x^(1/3)) with
  K = max(|1 − σ₁|, |1 − σ₂|) 2ac²/9 + 1/2 and β = (2ac/3)T, and e^(−π h_n) =
  exp(−(9π²/(2a²))(n − 1/2)^(2/3)); summability of exp(−κ n^(2/3) + β n^(1/3)) may be easiest via
  comparison with n^(−2) (exp(−κ t + β t^(1/2)) ≤ C_k t^(−k)). Integrability along the edges
  follows from continuity (`differentiableAt_stairIntegrand` and continuity of `cotKernel` off
  the real axis and on half-integer lines).

## 2026-12-22 · G3 split into G4–G7; G4 · Orthogonality; G5 · Hölder over residue classes

- Item: Josiah asked live (about 14:25 UTC) to "just go ahead and update". A scheduled run held
  `claude/farey-work` for D9/D13, so this run kept to group G on the branch `claude/farey-g4`.
  Working out the iteration step in detail gives exactly the shape of Ford's Lemma 6.6, including
  his constant: C(s+k, k)² k! ≤ (s+k)^(2k)/k!, so the 1/k! flagged in the previous entry is
  genuine and not a transcription error. G3 is now the assembly
  J_{s+k,k}(P) ≤ 2|B|² J_{s+k,k}(⌈P/p⌉) + 2 C(s+k, k)² k! p^(2s+k(k−1)/2) P^k J_{s,k}(⌈P/p⌉)
  (s ≥ 1, prime p > k, P ≤ p^k), split by rule into G4 (orthogonality), G5 (Hölder over residue
  classes), G6 (distinct residues) and G7 (few residue classes), appended at the end of group G.
  New modules: `VinogradovFourier` (G4, G5) and `Karatsuba` (G3, G6, G7, and now C36); C37 moved
  to a new `Korobov` module so that it can import C36 without a cycle. G4–G7 were added after G3
  in the T31, T43, T51 and T52 rows of tools/results.json.
- Done: `Farey/VinogradovFourier.lean` (about 360 lines, of which about 60 are docstrings).
  G4: `vinoExpSum` (F_A(θ) = ∑_{a∈A} e(θ·v(a)/M) on (ℤ/M)^k with `ZMod.stdAddChar`),
  `card_eq_sum_vinoExpSum` (M^k · #{v(a) = w(b)} = ∑_θ F_A(θ) F_B(−θ) when |v(a)_j − w(b)_j| < M,
  from `AddChar.sum_mulShift`), `vinoExpSum_neg` and `card_mul_pow_eq_sum_norm_sq`. G5: the
  definitions `monoVec`, `powVec`, `vinoVec`, `vinoCount` (N(Z; T₁, …, T_m)),
  `mul_vinoCount_le_sum` (m · N(Z; T₁, …, T_m) ≤ ∑ᵢ N(Z; Tᵢ, …, Tᵢ), by
  `Real.geom_mean_le_arith_mean_weighted`) and `vinoCount_biUnion_le` (N(Z; T, …, T) ≤
  r^(2m−1) ∑_c N(Z; T_c, …, T_c), by `pow_sum_div_card_le_sum_pow`). Unconditional; nothing in
  the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51082610752
  (failed: the character sum's zero case is a cast `((0 : ℕ) : ℂ)`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51083676283 (G4 passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51084622436 (failed: a
  rewrite split the wrong block's character sum),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51085486521 (G5 passed;
  385 theorems with main's D13, 69 of 93 items),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51086879778 (theorem names in
  the config; passed).
- Next: G6 and G7 are ready. Both need glue that may justify one more item (counts over integer
  intervals): translation of `vinoCount` by a constant through C43 (concatenate the blocks with
  `Fin.append`), monotonicity in the sets, and `vinoCount` over Icc 1 Q equal to
  `vinogradovJ s k Q`. G6 also needs #{(w, w′) : v(w) = v(w′) + d} ≤ #{(w, w′) : v(w) = v(w′)},
  by Cauchy–Schwarz over the fibres of v (or by G4 with w + d in place of w). Upper bounds only
  need injections (`Finset.card_le_card_of_injOn`), not bijections.

## 2026-12-22 · D9 split; D13 · Phase estimates

- Item: scheduled run, 14:09 UTC. Main CI was green and the scratch branch's last commit (13:27)
  was already on main as 6ae4570 (D8). D9 was first in checklist order; it needs well over 250
  lines (phase estimates, the bound for ρF_s, summable majorants on compact sets, the right edge),
  so it was split by rule (b) into D13 (phase estimates), D14 (stair integrand bound), D15
  (summable stair majorants on boxes σ₁ ≤ Re s ≤ σ₂, |Im s| ≤ T with σ₁ > 1 − 9π²/(2a³)) and
  D16 (right edge for Re s > 1), all in module Quadrature. D9 now needs D7 D8 D13 D14 D15 D16 and
  keeps only the passage from boxes to compact subsets. D13–D16 were added after D12 in the L41
  and T43 rows of tools/results.json.
- Done: D13 in `Farey/Quadrature.lean` (about 250 added lines, of which about 40 are docstrings;
  new imports Pow.Deriv, Calculus.MeanValue and Complex.Convex). Definitions `samplePhase a z`
  (p(z) = a z^(2/3)) and `samplePhaseDeriv a z` (p′(z) = (2a/3) z^(−1/3)), principal-branch
  `cpow`. Theorems: `hasDerivAt_samplePhase` (from `Complex.hasStrictDerivAt_cpow_const`),
  `samplePhase_ofReal`, `samplePhaseDeriv_ofReal` (via `Complex.ofReal_cpow`),
  `norm_samplePhaseDeriv_le` (‖p′(z)‖ ≤ (2a/3)(Re z)^(−1/3), by `Complex.norm_cpow_real` and
  `Real.rpow_le_rpow_of_nonpos`), `abs_im_samplePhase_le` (|Im p(x+iy)| ≤ (2a/3)x^(−1/3)|y|, by
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `convex_halfSpace_re_ge x`),
  `abs_re_samplePhase_sub_le` (|Re p(x+iy) − a x^(2/3)| ≤ (2a/9)x^(−4/3)y², by the same inequality
  on the vertical segment for p(w) − (w − x)p′(x), with p″ bounded on Re w ≥ x), and the stair
  forms `abs_re_samplePhase_sub_le_of_stair` (≤ 2ac²/9 when |y| ≤ c x^(2/3)) and
  `sq_im_samplePhase_le_of_stair` ((Im p)²/2 ≤ (2a²c/9)|y|, i.e. π|y| for c = 9π/(2a²)).
  Unconditional, for every x > 0 (the paper takes x ≥ 1); the Taylor constant 2a/9 is twice the
  sharp one, which only changes the O(1). Nothing in the paper was contradicted.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51080597689
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51081810147 (theorem names
  in the config; 380 theorems audited, 67 of 89 items).
- Next: D14 (now ready; first in checklist order). Define F_s(z) = p′(z) · gaussConv g (p(z)) ·
  e^(−s p(z)); differentiability on Re z > 0 from `hasDerivAt_samplePhase` and
  `differentiable_gaussConv`. For the bound use `norm_gaussConv_le` at w = p(z):
  ‖A(w)‖ ≤ C exp(Re w + 1/2 + (Im w)²/2), |e^(−s w)| = exp(−σ Re w + τ Im w), then
  (1 − σ) Re p ≤ (1 − σ) a x^(2/3) + |1 − σ| 2ac²/9 (`abs_re_samplePhase_sub_le_of_stair`),
  (Im p)²/2 ≤ π|y| (`sq_im_samplePhase_le_of_stair` with c = 9π/(2a²)) and
  |τ||Im p| ≤ (2ac/3)|τ| x^(1/3) (`abs_im_samplePhase_le` with |y| ≤ c x^(2/3)); for ρ use
  `norm_cotKernel_le` and `norm_cotKernel_half_le`. If D14 runs long, keep the ρ combination for
  D15.

## 2026-12-22 · G3 · statement tightened (no Lean)

- Item: Josiah asked live (about 13:25 UTC) to "go ahead and update". The scheduled run was
  landing D8 at the same time (`claude/farey-work`, main at 6ae4570), so this run took no Lean item.
  It tightened the statement of G3 instead, which was only a sketch, using Cook et al.
  (arXiv:2207.01097, §3) and Ford's Lemma 6.6 (arXiv:1910.08209), and used the branch
  `claude/farey-g3-plan`.
- Done: the G3 text in `docs/roadmap_config.json` now gives the shape of the iteration (the larger
  of a term c₁ J_{s+k,k}(P/p) from patterns with at most k − 1 residue classes and
  c₂ p^(2s+k(k−1)/2) P^k J_{s,k}(P/p)), the hypotheses on p (a prime in [P^(1/k), 2P^(1/k)]; Mathlib's
  Bertrand postulate suffices, so the prime number theorem is not needed), the three-step
  mechanism, and an instruction to split it before proving. Nothing in Lean changed.
- Open point: the constants. A machine-readable copy of Ford's paper gives c₂ = (32/k!)(s+k)^(2k),
  but the 1/k! looks garbled, because G2 contributes k!. The page I could read was 1.8 million
  characters long and I did not reach the lemma itself, so the constants are not verified. Whoever
  takes G3 should recount them before stating them in Lean; they set the constant in C36 and
  hence C37.
- Next: unchanged. D9 and D10 follow D8 in checklist order; G3 (after splitting) and E5 are also
  ready; F2 belongs to Josiah's other session.

## 2026-12-22 · D8 · Cotangent cell identity

- Item: scheduled run, 13:09 UTC. Main CI was green and the scratch branch's last commit (12:28)
  was already on main as 200101c (D12). D8 was first in checklist order and all its deps
  (D11, D12) were verified.
- Done: D8 in `Farey/Quadrature.lean` (about 260 added lines, of which about 35 are docstrings;
  no new imports). Theorems: `rectBoundary_cotKernel_mul` (for n : ℤ, h > 0 and F differentiable
  on [[n − 1/2, n + 1/2]] ×ℂ [[−h, h]], `rectBoundary` of ρF over the cell is
  2πi (F(n) − ∫ from n − 1/2 to n + 1/2 of F)) and `cotKernel_cell_quadrature` (the same identity
  solved for F(n)). The proof writes ρF = π cot(πz)(F − F(n)) + iπ sgn(Im z)(F − F(n)) + F(n)ρ and
  uses a private `rectBoundary_lin` (linearity for functions interval integrable along the four
  sides, packaged as a private predicate `SideIntegrable`); integrability of π cot(πz) on the sides
  comes from `sin_pi_ne_zero_of_re_mem` (the sides avoid n), of sgn(Im z) from constancy on the
  horizontal sides and `intervalIntegrable_sign_mul` on the vertical ones. Then
  `rectBoundary_cot_sub`, `rectBoundary_sign_mul` (with F − F(n), via `DifferentiableOn.sub_const`)
  and `rectBoundary_cotKernel` give 0, −2(∫F − F(n)) and 0. The section docstrings of D7, D11 and
  D12 were updated to say D8 is proved. Unconditional; the Lean hypothesis (differentiable on the
  closed cell) is weaker than the paper's (holomorphic on a neighbourhood), and nothing in the paper
  was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51067566927
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51068492828 (theorem names
  in the config; 372 theorems audited, 66 of 85 items).
- Next: D9 (now ready; first in checklist order). It is large (the principal-branch estimates for
  p(z) = a z^(2/3) on |y| ≤ c x^(2/3), |p′| and Re p bounds, then summable majorants for ρF_s on
  the stair rectangles uniformly on compacts, and decay of the right edge for Re s > 1), so it
  should be split by rule (b), e.g. into: the pointwise estimates for p and p′ on the region
  x ≥ 1/2, |y| ≤ c x^(2/3); the bound |ρ(z) F_s(z)| on the horizontal stair edges using
  `norm_cotKernel_le`; the vertical pieces between consecutive heights using
  `norm_cotKernel_half_le`; and the right-edge limit for Re s > 1. For D10, `cotKernel_cell_quadrature`
  gives F(n) = ∫ F + (2πi)⁻¹ ∮ ρF cell by cell.

## 2026-12-22 · D12 · Cauchy on the cotangent cell

- Item: scheduled run, 12:09 UTC. Main CI was green and the scratch branch's last commit (11:33)
  was already on main as 64c169d (D11). D12 was first in checklist order.
- Done: D12 in `Farey/Quadrature.lean` (about 260 added lines, of which about 40 are docstrings;
  new imports Complex.CauchyIntegral and Calculus.DSlope, both already transitive). Theorems:
  `rectBoundary_cot_sub` (for n : ℤ, h > 0 and F differentiable on
  [[n − 1/2, n + 1/2]] ×ℂ [[−h, h]], `rectBoundary` of π cot(πz)(F(z) − F(n)) is 0: the private
  `cotQuot F n z = π cos(πz) · dslope F n z / dslope sin(π·) n z` equals the integrand off n, is
  continuous on the cell by `continuousOn_dslope` and differentiable off n by
  `differentiableAt_dslope_of_ne`, so
  `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` applies with s = {n};
  sin(πz) ≠ 0 elsewhere on the cell by `Complex.sin_eq_zero_iff` and an integer squeeze),
  `rectBoundary_sign_mul` (for any a, b, h > 0 and F differentiable on [[a, b]] ×ℂ [[−h, h]],
  `rectBoundary` of sgn(Im z) F(z) is −2 ∫ from a to b of F, by Cauchy on the two halves and
  `linear_combination hU - hL`), `integral_sign_mul` (∫ from −h to h of sgn(y) g(y) dy =
  ∫₀ʰ g − ∫ from −h to 0 of g, via `integral_add_adjacent_intervals`, `Measure.ae_ne` at 0),
  `intervalIntegrable_sign_mul` (by `IntervalIntegrable.mono_fun`; `Real.sign` is measurable as a
  nested `ite`) and `rectBoundary_congr` (boundary integrals of functions agreeing on the four
  sides are equal). Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51056673790
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51057413084 (theorem names
  in the config; 370 theorems audited, 65 of 85 items).
- Next: D8 (now ready). Write ρF = π cot(πz)(F − F(n)) + iπ sgn(Im z)(F − F(n)) + F(n) ρ on the
  cell [n − 1/2, n + 1/2] × [−h, h]. A `rectBoundary_add`/`rectBoundary_const_mul` pair needs
  IntervalIntegrable of each piece on each of the four sides: the horizontal sides are continuous
  (Im z = ±h, use `cotKernel_of_im_pos/neg` for ρ and `sin_pi_ne_zero_of_re_mem`-style
  nonvanishing for cot); on the vertical sides Re z = n ± 1/2, π cot(πz) is continuous
  (sin ≠ 0 there) and the sgn pieces are handled by `intervalIntegrable_sign_mul`. Then
  `rectBoundary_cot_sub` gives 0, `rectBoundary_sign_mul` with F − F(n) gives
  −2(∫F − F(n)) (`intervalIntegral.integral_sub`, `integral_const`, b − a = 1), and
  `rectBoundary_cotKernel (by ring) hh` gives 0, so ∮ρF = 2πi (F(n) − ∫F). The paper's two kernel
  bounds are already `norm_cotKernel_le` and `norm_cotKernel_half_le` (D11).

## 2026-12-22 · D8 split; D11 · Residual cotangent kernel

- Item: scheduled run, 11:09 UTC. Main CI was green; the scratch branch's last commit (10:33) was
  already on main as 5ec23fd (D7). D8 was first in checklist order. Its proof (kernel algebra and
  bounds, ∮ρ = 0, the removable singularity at n, Cauchy on the two half-cells and the assembly)
  is well over 250 lines, so it was split by rule (b) into D11 (cotangent kernel) and D12 (Cauchy
  on the cotangent cell), both in module Quadrature. D8 now needs D11 D12 and keeps only the
  assembly; D12 needs D11 (for `rectBoundary`). D11 and D12 were added after D10 in the L41 and
  T43 rows of tools/results.json.
- Done: D11 in `Farey/Quadrature.lean` (about 330 added lines, of which about 45 are docstrings;
  new imports Cotangent, Complex.LogDeriv, Complex.RealDeriv, FundThmCalculus). Definitions
  `cotKernel` (ρ(z) = π cot(πz) + iπ sgn(Im z), with `Real.sign`, so ρ = π cot(πz) on the real
  axis) and `rectBoundary f a b c d` (the counterclockwise boundary integral, literally the
  expression of `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners a + ci,
  b + di). Theorems: `cotKernel_add_one` (ρ(z + 1) = ρ(z)), `cotKernel_of_im_pos`
  (ρ = −2πi q/(1 − q), q = e^(2πiz), Im z > 0) and `cotKernel_of_im_neg` (ρ = 2πi q̄/(1 − q̄),
  q̄ = e^(−2πiz), Im z < 0), both from Mathlib's `Complex.cot_pi_eq_exp_ratio` and
  `linear_combination` with I·I = −1; `norm_cotKernel_le` (|ρ(z)| ≤ 2π/(e^(2π|Im z|) − 1) for
  Im z ≠ 0); `norm_cotKernel_half_le` (|ρ(n + 1/2 + iy)| ≤ 2π/(e^(2π|y|) + 1) for all real y;
  q, q̄ are negative reals there); `integral_cotKernel_upper` and `integral_cotKernel_lower`
  (∫ from a to a + 1 of ρ(x + iy) dx = 0 for y > 0, y < 0, by FTC with the primitives
  log(1 − q), log(1 − q̄), via `HasDerivAt.clog` and `HasDerivAt.comp_ofReal`); and
  `rectBoundary_cotKernel` (`rectBoundary cotKernel a b (−h) h = 0` for b = a + 1, h > 0).
  Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51045944290
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51046869239 (theorem names
  in the config; 365 theorems audited, 64 of 85 items).
- Next: D12, then D8. For D12 take G(z) = π cos(πz) · dslope F n z / dslope (fun w => sin(πw)) n z
  (equal to π cot(πz)(F(z) − F(n)) off n; the denominator is π cos(πn) ≠ 0 at n and sin(πz) ≠ 0
  elsewhere on the cell) and `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`
  with s = {n}: G is continuous on the closed cell (`continuousAt_dslope_same` with F
  differentiable at the interior point n, `continuousWithinAt_dslope_of_ne` elsewhere) and
  differentiable off n. For sgn(Im z) F apply Cauchy on [n − 1/2, n + 1/2] × [0, h] and
  × [−h, 0], split the vertical integrals at 0 (`intervalIntegral.integral_add_adjacent_intervals`;
  sign = ±1 off the null point y = 0) and finish with `linear_combination`. D8 then writes
  ρF = π cot(πz)(F − F(n)) + iπ sgn(Im z)(F − F(n)) + F(n) ρ; linearity of `rectBoundary` needs
  IntervalIntegrable for each piece on each side (ρ is bounded and piecewise continuous on the
  vertical sides), and `rectBoundary_cotKernel (by ring) hh` with a = n − 1/2, b = n + 1/2.

## 2026-12-22 · G2 · Linnik's lemma

- Item: Josiah asked live (about 10:45 UTC) for "the next items", starting from Newton–Girard.
  G1 had just passed CI, so this run took G2, which builds on it. Branch `claude/farey-g1`.
- Done: G2 in `Farey/Vinogradov.lean` (about 230 added lines, of which about 35 are docstrings):
  the definition `linnikSystem`, `exists_perm_of_powerSum_modEq` (for a prime p > k, k-tuples in
  [0, p^k) with entries distinct modulo p and equal power sums modulo p^k are rearrangements of
  each other, from `prod_X_sub_C_eq_of_powerSum_eq` over `ZMod (p ^ k)` evaluated at yᵢ) and
  `linnik_lemma` (at most k! p^(k(k−1)/2) solutions, by `Finset.card_le_mul_card_image_of_maps_to`
  for x ↦ (∑ xᵢ^j mod p^k)_j). Private helpers count the lifts (`card_residue_lifts_le`,
  `card_lift_tuples_le`) and the rearrangements (`card_le_factorial_of_perm`). Unconditional;
  nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51037491126
  (failed: `Finset.prod_le_prod` now takes only the termwise bound; the version with
  nonnegativity is `Finset.prod_le_prod₀`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51038380103 (passed, theorem
  names in the config; 357 theorems audited, 63 of 83 items).
- Next: G3 is ready but its statement is only a sketch ("up to the contribution of tuples with
  fewer than k distinct residues modulo p"). Fix the exact inequality from Vaughan, The
  Hardy–Littlewood Method, Chapter 5, before any Lean, with constants explicit in k (C37 needs
  them), and split it: the reduction to tuples with k distinct residues, Hölder's inequality over
  residue classes, and the rescaling x = a + p y. In checklist order D8 comes first.

## 2026-12-22 · C36 split into group G; G1 · Newton–Girard

- Item: live session with Josiah, about 10:10 UTC. C36 was first in checklist order but could not
  be split inside group C: ids are positional and C44, C53 and C74 are paper-result ids. Josiah
  answered "go AHEAD" to the numbering question, so the remaining steps are in a new group G
  (Vinogradov's method, §3), appended after F: G1 (Newton–Girard), G2 (Linnik's lemma) and G3
  (Karatsuba's iteration step). C36 keeps the iteration itself and now needs C43 G1 G2 G3; G1–G3
  were added after C43 in the T31, T43, T51 and T52 rows of tools/results.json. No builder or
  page change was needed. A scheduled run was using `claude/farey-work` for D7 at the same time,
  so this work used the branch `claude/farey-g1`.
- Done: G1 in `Farey/Vinogradov.lean` (about 125 added lines, of which about 25 are docstrings):
  `prod_X_sub_C_eq_of_powerSum_eq` (over a commutative ring with 1, …, n invertible, equal power
  sums for 1 ≤ j ≤ n give ∏ (X − aᵢ) = ∏ (X − bᵢ); `MvPolynomial.mul_esymm_eq_sum` at a point,
  strong induction, `Multiset.prod_X_sub_X_eq_sum_esymm`), `map_univ_eq_of_powerSum_eq` (over a
  field, equal multisets of values, by `Polynomial.roots_multiset_prod_X_sub_C`),
  `exists_perm_of_map_univ_eq` (equal multisets give y = x ∘ σ, by `Tuple.sort`) and
  `vinogradovJ_self_le` (J_{k,k}(P) ≤ k! P^k). The ring version is for G2,
  which uses ℤ/p^k with p > k. Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51034429118
  (failed: `simpa` leaves ↑v = ↑w for `Fin`; wrap it in `Fin.ext`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51035527878 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51036900751 (ring version,
  merged with D7; 355 theorems audited, 62 of 83 items).
- Next: G2, by G1 over ℤ/p^k instead of a Hensel lift. There are p^(k(k−1)/2) ways to lift
  (H_j mod p^j) to residues h_j mod p^k. For fixed h, two solutions x, y satisfy
  ∏_l (y_i − x_l) ≡ 0 (mod p^k); at most one factor is divisible by p, so y_i = x_l for some l
  and y is a rearrangement of x, leaving at most k! solutions.

## 2026-12-22 · D3 split; D7 · Entire Gaussian convolution

- Item: scheduled run, 10:09 UTC. Main CI was green; the scratch branch's last commit (09:53) was
  already on main as e6f4203 (C35). C36 is still first in checklist order and still waits on the
  numbering decision (C43 entry); E3, E4, F2 and F3 belong to Josiah's other session, so this run
  took D3 (Lemma 4.1), the next ready item. Its proof (an entire Gaussian convolution, the contour
  integral of π cot(πz) F_s(z) between the curves x ± icx^(2/3), estimates for p(z) = a z^(2/3)
  and locally uniform convergence) is far beyond 250 lines, so it was split by rule (b) into D7
  (entire Gaussian convolution), D8 (cotangent cell identity), D9 (staircase estimates) and D10
  (telescoped continuation), all in module Quadrature. The ids D7–D10 do not collide with any
  result id. D3's deps are now D7 D8 D9 D10; the new ids were added before D3 in the L41 and T43
  rows of tools/results.json. Mathlib has Cauchy's theorem only for rectangles, so D8–D10 replace
  the paper's curved contour by stair rectangles [n − 1/2, n + 1/2] × [−c(n − 1/2)^(2/3),
  c(n − 1/2)^(2/3)], c = 9π/(2a²), whose shared vertical sides telescope; the leftover vertical
  pieces between consecutive heights carry the factor e^(−2π|y|) and are small.
- Done: D7 in the new module `Farey/Quadrature.lean` (about 250 lines, of which about 40 are
  docstrings): the definition `gaussConv` (A(z) = (2π)^(−1/2) ∫ g(v) e^(−(v−z)²/2) dv),
  `norm_gaussConv_le` (‖A(x + iy)‖ ≤ C exp(x + 1/2 + y²/2) when ‖g(v)‖ ≤ C eᵛ; no measurability
  needed), `integrable_gaussIntegrand`, `differentiable_gaussConv` (A is entire for a.e.-strongly
  measurable g, by `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with the majorant
  C(3 + R) exp(x₀ + 5/2 + R²/2) e^(−(v−x₀)²/16), R = |Im z₀| + 1, on the unit ball about z₀),
  `gaussConv_ofReal` (A(u) = ∫ g(u + z) dγ(z) for real u), and for g(v) = V(eᵛ):
  `norm_signedV_exp_le`, `measurable_signedV_exp` and `gaussConv_signedV` (A(u) = V*(eᵘ)).
  Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51033753062
  (failed: `gcongr` split the exponent inequality into its summands; replaced by
  `mul_le_mul_of_nonneg_left` with `Real.exp_le_exp`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51034473936 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51035316771 (theorem names
  in the config; 351 theorems audited, 61 of 80 items, Lemma 4.1 now partial).
- Next: D8 is ready and needs no new ids. Plan, with ρ(z) = π cot(πz) + iπ sgn(Im z) on the cell
  R = [n − 1/2, n + 1/2] × [−h, h]: (i) G = π cos(π·) · dslope F n / dslope (sin(π·)) n is
  differentiable on R (sin(πz) vanishes there only at n, and the dslope of sin(π·) at n is
  π cos(πn) ≠ 0) and equals π cot(πz)(F(z) − F(n)) off n, so its boundary integral vanishes by
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`; (ii) Cauchy on the upper and lower
  halves gives ∮ sgn(Im z) H = −2 ∫_{n−1/2}^{n+1/2} H for H holomorphic on R; (iii) ∮ ρ = 0: the
  vertical sides cancel by 1-periodicity, and on Im z = ±h, ρ has the primitives
  log(1 − e^(2πiz)) and log(1 − e^(−2πiz)), whose arguments stay in the right half-plane, so the
  horizontal integrals vanish. Then ∮ ρF = ∮ ρ(F − F(n)) = 2πi (F(n) − ∫ F). The kernel bounds
  follow from ρ = 2πi/(1 − e^(−2πiz)) for Im z > 0 and 2πi/(e^(2πiz) − 1) for Im z < 0.

## 2026-12-22 · C35 · ζ as a sum over n ≤ |t|

- Item: C35 became ready and first among the items that need no new ids once C39 landed (same
  live session, 09:50 UTC). About 45 added lines in `Farey/ZetaGrowth.lean`.
- Done: `norm_zeta_sub_short_sum_le` (|ζ(s) − ∑_{n≤⌊|t|⌋} n^(−s)| ≤ 16π + 5 for σ ≥ 1/2 and
  |t| ≥ 3): N with t² ≤ N ≤ 2t² from `exists_norm_zeta_sub_partialSum_le` (C34), the split
  Icc 1 N = Icc 1 ⌊|t|⌋ ∪ Ioc ⌊|t|⌋ N by `Finset.sum_Ioc_consecutive`, and
  `norm_sum_long_range_le` (C39). Unconditional; nothing in the paper was contradicted or
  weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51026417443
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51027299388 (theorem name
  in the config; 344 theorems audited, 60 of 76 items).
- Next: C36 is first in checklist order and still waits on the numbering decision (C43 entry).
  The other ready items are D3, E5 and F2 (F2 belongs to Josiah's other session). C29 now waits
  only on C36 and C37.

## 2026-12-22 · C39 · Long range by partial summation

- Item: Josiah asked live (09:20 UTC) to "go ahead". C36 is first in checklist order but still
  waits on his numbering decision (see the C43 entry), and E3, E4, F2 and F3 belong to his other
  session, so this run took C39, the next ready item. About 300 added lines in
  `Farey/ZetaGrowth.lean`, of which about 25 are docstrings; it now also imports
  `Mathlib.Algebra.Order.Interval.Finset.SuccPred`, `Mathlib.Analysis.SumIntegralComparisons`
  and `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`. No split was possible (group C cannot
  grow past C43), and none was needed.
- Done: `norm_sum_long_range_le` (|∑_{⌊|t|⌋<n≤N} n^(−s)| ≤ 16π for σ ≥ 1/2, |t| ≥ 3,
  N ≤ 2t²), with private lemmas: `log_succ_sub_bounds` (1/(n+1) ≤ log(n+1) − log n ≤ 1/n),
  `klPhase`, `lgap` and their bounds and monotonicity, `norm_sum_exp_block_pos` and
  `norm_sum_exp_block` (every partial sum of n^(−it) over a block starting at ⌊|t|⌋ + 1 and
  ending at u is at most 4πu/|t|, from `kusmin_landau` with k = −1 and θ = t/(2πu), and by
  conjugation for t < 0), `abel_identity`, `abel_telescope`, `norm_weighted_sum_le` (summation by
  parts against decreasing weights when the partial sums grow linearly) and
  `natCast_cpow_neg_eq_mul_exp`. The bound ∑ n^(−σ) ≤ 3|t| uses `AntitoneOn.sum_le_integral` and
  `integral_rpow` for x^(−1/2). Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51022786165
  (failed: `Real.pi_gt_three` needs `Mathlib.Analysis.Real.Pi.Bounds`; `Real.two_le_pi` is
  enough), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51023615405
  (failed: `ring` cannot split the inverse of a product with a sum factor; use
  `div_mul_div_comm`), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51024432845
  (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51025331891 (theorem name
  in the config; 343 theorems audited, 59 of 76 items).
- Next: C35 is now ready and first in checklist order. It is short: with
  `exists_norm_zeta_sub_partialSum_le` (C34) pick t² ≤ N ≤ 2t², split ∑_{n≤N} at ⌊|t|⌋ and
  apply `norm_sum_long_range_le`, giving |ζ(s) − ∑_{n≤⌊|t|⌋} n^(−s)| ≤ 16π + 5 for σ ≥ 1/2,
  |t| ≥ 3.

## 2026-12-22 · C28 · Region from a growth bound

- Item: scheduled run, 08:09 UTC. Main CI was green; the scratch branch's last commit (07:39)
  was already on main as 9334063. C28 was first in checklist order and ready (C41 and C42 landed
  in the two previous runs).
- Done: C28 in `Farey/ZetaRegion.lean` (about 95 added lines, of which about 25 are
  docstrings): `vinogradovKorobovRegion_of_growth` (`VinogradovKorobovGrowth A B` with A > 0,
  B ≥ 0 implies `VinogradovKorobovRegion`, the statement of C22). T₀, c₀′, A₀′ come from C42
  and δ, A₁ from C41 with T = T₀; since λ = log(|t| + 3) ≥ log 3 and log λ ≥ m = log log 3 > 0
  at every height, c₀ = min(c₀′, δ m^(1/3)) and A₀ = max(A₀′, max(A₁, 0) m^(−1/3)) cover both
  ranges. The constants are not explicit. C28's row now lists `vinogradovKorobovRegion_of_growth`
  with its former supporting lemmas `zeta_gap_of_nearby_discs` and `zeta_local_region_of_growth`.
  Nothing in the paper was contradicted or weakened. C22 now waits only on C29.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51008002434
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51008680106 (theorem name
  in the config; 342 theorems audited, 58 of 76 items, paper-result statuses unchanged).
- Next: C36 (Vinogradov's mean value theorem) is now first in checklist order but still waits on
  Josiah's numbering decision for new group C items (see the C43 entry). C39 (long range by
  partial summation) is ready and needs no new ids; the C38 entry has the plan. E3, E4, F2 and
  F3 belong to his other session.

## 2026-12-22 · C42 · Large heights

- Item: scheduled run, 07:09 UTC. Main CI was green; the scratch branch's last commit (06:16)
  was already on main as 836ac43, and the codex branches had been quiet since 05:36. C36 is
  still first in checklist order but still waits on the numbering decision (see the C43 entry),
  so this run took C42, the last input of C28, as the C41 entry suggested.
- Done: C42 in `Farey/ZetaRegion.lean` (about 230 added lines, of which about 40 are
  docstrings): `zeta_large_heights` (under `VinogradovKorobovGrowth A B` with A > 0, B ≥ 0 there
  are T₀, c₀ > 0 and A₀ > 0 with ζ(σ + it) ≠ 0 and |1/ζ(σ + it)| ≤ A₀ λ^(2/3)(log λ)^(1/3)
  for |t| ≥ T₀ and σ ≥ 1 − c₀ λ^(−2/3)(log λ)^(−1/3), λ = log(|t| + 3); c₀ = 1/(3200K),
  A₀ = 3200e⁷K, K = B + 4), with private lemmas `log_le_half_self`, `vk_disc_of_growth`,
  `vk_params`, `vk_main_disc` and `vk_side_disc`. The parameters follow the item: ℓ = log λ,
  r = (ℓ/λ)^(2/3) = exp((2/3)(log ℓ − ℓ)), M = Kℓ, η = r/(1600M), and T₀ = exp(exp ℓ₀) + 4
  with ℓ₀ = max(3, a + 1, |log A| + B + 1 + log(3200K)), a the constant of
  `zeta_local_region_of_growth`. The statement has the shape of `VinogradovKorobovRegionWith`
  restricted to |t| ≥ T₀, so C28 only has to merge it with C41. Nothing in the paper was
  contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50999551015
  (failed: the single 150-line proof hit the 200000-heartbeat limit, mostly through `nlinarith`
  and `linarith` over a context of about 40 hypotheses; fixed by splitting it into the private
  lemmas above and using `linarith only` in the main proof, not by raising the limit),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51000908688 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/51001592710 (theorem name
  in the config; 341 theorems audited, 57 of 76 items).
- Next: C28 is now first in checklist order and ready. Take δ, A₁ from `zeta_bounded_heights`
  with T = T₀ of `zeta_large_heights`; for |t| ≤ T₀ use λ ≥ log 3 > 1 and
  log λ ≥ log log 3 > 0, so (log λ)^(−1/3) and λ^(−2/3) are bounded and c = min(c₀, δ·κ) works for
  a suitable explicit κ > 0, and A = max(A₀, A₁/m) with m a lower bound of
  λ^(2/3)(log λ)^(1/3) on |t| ≥ 0 (for example (log 3)^(2/3)(log log 3)^(1/3)). C36 still waits
  on the numbering decision; C39 is also ready.

## 2026-12-22 · C41 · Bounded heights

- Item: scheduled run, 06:09 UTC. Main CI was green; the scratch branch's last commit was 32
  minutes old and already on main (as 8bf5f04). C36 is still first in checklist order but
  cannot be split until Josiah decides how to number new group C items (see the C43 entry), and
  E3, E4, F2 and F3 belong to his other session, so this run took C41 from the ready items the
  C43 entry named (C39, C41, C42): it is unconditional and, with C42, finishes the inputs of C28.
- Done: C41 in `Farey/ZetaRegion.lean` (about 90 added lines, of which about 20 are
  docstrings): `regularZeta_ne_zero_of_one_le_re` ((s − 1)ζ(s) has no zeros on Re s ≥ 1) and
  `zeta_bounded_heights` (for every real T there are δ > 0 and A₁ with ζ(σ + it) ≠ 0 and
  ‖1/ζ(σ + it)‖ ≤ A₁ for |t| ≤ T, σ ≥ 1 − δ, σ + it ≠ 1). Proof: the rectangle
  [1, 2] ×ℂ [−T, T] is compact (`IsCompact.reProdIm`) inside the open set where `regularZeta`
  is nonzero, so `IsCompact.exists_cthickening_subset_open` gives a closed δ-neighbourhood
  there, compact by `IsCompact.cthickening`, on which 1/`regularZeta` is bounded; σ ≥ 2 uses
  the C23 bound via `right_reciprocal_bound`. The statement holds for every real T (the item
  says T ≥ 0); δ and A₁ are not explicit. Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50988709813
  (passed on the first attempt, with the theorem names already in the config; 340 theorems
  audited, 56 of 76 items).
- Next: C36 stays first in checklist order and still waits on the numbering decision. C42 (large
  heights) is now the last input of C28; the C40 entry's plan for it still applies. C39 is also
  ready.

## 2026-12-22 · Merged codex/farey-explicit-spectrum (first E3 lemma)

- Josiah asked live (05:45 UTC) to "retrieve session and update": the other session working on
  E3, E4, F2 and F3 had pushed commit 2376a25 to codex/farey-explicit-spectrum ("Bound the
  shifted smooth Farey integrand under RH for Theorem 5.2"), which passed CI
  (https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50982569242). It was
  merged into main with a merge commit, so the branch can keep going from 2376a25 and later
  merge or rebase without duplicating it.
- It adds the module `Farey/Bounds.lean` (definitions `smoothBexp`, `smoothMexp`,
  `smoothMajor`; the public theorem `gaussian_power_bound`:
  e^(−t²/2)(|t| + 5)^m ≤ (5 + √(2m))^m e^(−t²/4) for m ≥ 0; private lemmas on the shifted
  integrand e^(s²/2)·signedTransform(s)·X^s under RH, which are work in progress for (5.5)).
  `gaussian_power_bound` is listed as a supporting lemma of E3, so E3 shows as partly proved;
  E3 itself is not claimed. 338 theorems audited, 55 of 76 items verified, 3 partly proved.
- The coordination note below still holds: E3, E4, F2 and F3 belong to the other session.

## 2026-12-22 · Roadmap display: completed theorems shown in green

- Josiah asked live (05:30 UTC) to "adjust roadmap so that any theorems done are marked green".
  This touches tools/, which the scheduled task otherwise leaves alone; it was done at his
  direct request. No Lean file and no item status changed.
- Unfinished items whose supporting lemmas are audited (`{"support": [...]}` in the config,
  currently C28 and D6) now get a `partial` flag and are drawn green with a dashed border and
  the label PARTIAL in docs/roadmap.svg and docs/dependencies.svg, "partial" on the interactive
  map (with a "Partly proved" filter, a count in the header and a "Partly proved" list in
  result panels) and "◐ Partly proved" in the work-item explorer. Their state stays Waiting or
  Ready, so they still block their dependents and the verified count is unchanged.
- Verified items are now filled green on the interactive map and on the explorer cards (before,
  only a thin bar or the status text was green).
- The 24 audited helper theorems that were not listed under any item were added to the verified
  items of their modules: A5 (Nodes, 6), B2 (Parseval, 6, including `lemma_2_1`), B6 (Sobolev,
  9) and D5 (Subpower, 3). Every audited theorem is now listed under a green or partly green
  item.
- ROADMAP.md's header now reads "55 of 76 work items verified · 2 partly proved · 7 ready ·
  12 waiting"; "ready" and "waiting" no longer count the partly proved items. The page tests
  (`?test` on docs/index.html and docs/explorer.html at the three CI viewport sizes) passed
  locally in Chromium before pushing. Branch CI:
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50982701891 (passed).
- Coordination: from about 05:35 UTC another session of Josiah's is working on E3, E4, F2 and F3
  (branch codex/farey-explicit-spectrum: a contour estimate shared by E3 and E4 under RH, and
  F2/F3 with Ng's mean-square estimates as explicit external inputs). Scheduled runs should not
  take E3, E4, F2 or F3 until that work is on main; take C39, C41 or C42 instead.

## 2026-12-22 · C43 · Vinogradov systems (first step of C36)

- Item: Josiah asked live (04:47 UTC) to "go ahead and update"; C36 (Vinogradov's mean value
  theorem) was first in checklist order, after the 04:09 run's C40. It needs Karatsuba's p-adic
  argument, far beyond 250 lines, so it was to be split by rule (b) into C43 (Vinogradov
  systems), C44 (Newton–Girard and Linnik's lemma) and C45 (Karatsuba's iteration step).
  ROADMAP LIMIT: tools/build_roadmap.py rejects an item whose id equals a paper-result id in
  tools/results.json, and the result ids include C44 (Corollary 4.4), C53 (Corollary 5.3) and
  C74 (Corollary 7.4). So group C cannot grow past C43 without a new group or a change to the
  result ids, which this task may not make on its own (tools/*.py is off limits, and renaming
  result ids changes the site's anchors). This run added only C43; C36's deps are now C43, and
  its statement lists what remains (Newton–Girard, Linnik's lemma, the iteration step, the
  iteration). C43 was added after C42 in the T31, T43, T51 and T52 rows of tools/results.json.
- Done: C43 in the new module `Farey/Vinogradov.lean` (about 110 lines, of which about 35 are
  docstrings): the predicate `vinogradovSystem` (decidable) and the count `vinogradovJ s k P`
  (tuples as maps `Fin s → Fin P`, xᵢ = value + 1), `vinogradovJ_le` (J ≤ P^(2s)),
  `pow_le_vinogradovJ` (P^s ≤ J, diagonal) and `vinogradov_system_shift`,
  `vinogradov_system_shift_iff` (translation invariance in any commutative ring, by `add_pow`).
  Nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50975560545
  (failed: the filter's `DecidablePred` was not found before the numerals' default instances
  were resolved), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50976187330
  (failed: a `Classical.decPred` instance clashed with the synthesized one in
  `Finset.card_filter_le`), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50976755676
  (failed: same as the first), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50977430830
  (build passed with the named predicate `vinogradovSystem` and its `Decidable` instance; audit
  failed on the C44 id clash),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50978123557 (C43 only,
  theorem names in the config; 337 theorems audited, 55 of 76 items).
- Next: C36 stays first in checklist order but can only be split further once Josiah decides how
  to number new group C items (for example a new group for the Vinogradov method, or result ids
  that cannot collide with item ids). Until then the next run should take C39, C41 or C42, which
  are ready and need no new ids.

## 2026-12-22 · C28 split; C40 · Disc bounds from the growth hypothesis

- Item: C28 (region from a growth bound) was first in checklist order (scheduled run, 04:09 UTC;
  the scratch branch's last commit was 30 minutes old and already squashed into main, and
  Josiah's codex branches had been quiet for an hour, their C28 work already on main). C28
  needs the disc bounds from the C29 hypothesis, the parameter choice at the
  Vinogradov–Korobov scale and a compactness argument for bounded heights, well over 250
  lines, so it was split by rule (b) into C40 (disc bounds from the growth hypothesis, module
  ZetaRegion), C41 (bounded heights: ζ ≠ 0 and |1/ζ| ≤ A₁ on |t| ≤ T, σ ≥ 1 − δ; module
  ZetaRegion, unconditional) and C42 (large heights: the region and reciprocal bound for
  |t| ≥ T₀ under the growth hypothesis, with r = (log λ/λ)^(2/3), M = (B + 4) log λ and
  η = r/(1600M) in `zeta_local_region_of_growth`; module ZetaRegion). C28's deps are now B4 C6
  C23 C26 C27 C30 C31 C32 C33 C40 C41 C42; C40–C42 were added after C39 in the T31, T43, T51 and
  T52 rows of tools/results.json. C28 itself then only combines C41 and C42 into
  `VinogradovKorobovRegion`.
- Done: C40 in `Farey/ZetaRegion.lean` (about 110 added lines, of which about 30 are
  docstrings): the definition `VinogradovKorobovGrowth A B` (the C29 bound with named
  constants, used only as a hypothesis), `zetaDiscBound_mono`, `norm_zeta_ge_of_one_lt_re`
  ((σ − 1)/σ ≤ |ζ(s)| for σ = Re s > 1) and `zetaDiscBound_of_growth` (for A > 0, B ≥ 0,
  σ₀ > 1, 0 < ρ ≤ σ₀ − 1/2 and |τ| ≥ 3 + ρ: `ZetaDiscBound (σ₀ + iτ) ρ M` with
  M = log A + Bρ^(3/2) log(|τ| + ρ) + (2/3) log log(|τ| + ρ) + log(σ₀/(σ₀ − 1))). Nothing in the
  paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50970559805
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50971262336 (theorem names
  in the config; 333 theorems audited, 54 of 75 items).
- Next: C36 (Vinogradov's mean value theorem) is now first in checklist order and should be
  split by rule (b). C42 and C41 are ready and finish C28 together. For C42, set ℓ = log λ ≥ ℓ₀,
  bound each C40 exponent by (B + 5/3)ℓ + log A + B + 1 + log(3200K) (use r^(3/2) = ℓ/λ,
  log(|t| + r) ≤ λ, log(2|t| + 2) ≤ λ + log 2 and log(2/η) ≤ log(3200K) + ℓ) and apply
  `zetaDiscBound_mono`. For C41, use `analyticAt_regularZeta` and uniform continuity of
  regularZeta on a compact rectangle.

## 2026-12-22 · C35 split; C38 · Kusmin–Landau inequality

- Item: Josiah asked live (03:19 UTC) to "go ahead". Main then had his commit 9d00166 (C33 and
  supporting theorems for C28 in `Farey/ZetaRegion.lean`), so C28 was first in checklist
  order; his branch codex/farey-zeta-region had worked on C28 ten minutes earlier, so to avoid
  a collision this run took the next ready item, C35, and told him. C35 needs the
  Kusmin–Landau inequality, partial summation over |t| < n ≤ 2t² and the combination with C34,
  more than 250 lines, so it was split by rule (b) into C38 (Kusmin–Landau inequality, module
  ZetaGrowth) and C39 (the long range by partial summation, module ZetaGrowth). C35's deps are
  now C34 C38 C39; C38 and C39 were added after C37 in the T31, T43, T51 and T52 rows of
  tools/results.json.
- Done: C38 in `Farey/ZetaGrowth.lean` (about 230 added lines, of which about 35 are
  docstrings): `kusmin_landau` (nondecreasing differences in [k + θ, k + 1 − θ], 0 < θ ≤ 1/2:
  |∑_{n≤N} exp(2πi f(n))| ≤ 2/θ) and `kusmin_landau_antitone` (nonincreasing differences, by
  conjugation). Proved by the identity (−1/2 − (i/2)cot(πd))(e(d) − 1) = 1, summation by parts
  by induction, monotonicity of cot on (0, π) from sin(x′ − x) ≥ 0, and sin(πd) ≥ 2θ (Mathlib's
  `Real.mul_le_sin`). Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50963741316
  (failed: in this Mathlib `add_le_add_right h a : a + b ≤ a + c` adds on the left; use
  `add_le_add h le_rfl`), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50964338797
  (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50965034578 (theorem names
  in the config; 330 theorems audited, 53 of 72 items).
- Next: C28 is first in checklist order (check Josiah's codex branches before starting it), then
  C36 and C39. For C39 with t > 0, apply `kusmin_landau` with k = −1 and
  θ = t/(4πu) to f(n) = −(t/2π) log(m + n) after shifting the index; for t < 0 use
  `kusmin_landau_antitone` with k = 0. C36 and C37 are large and should be split when reached.

## 2026-12-22 · C32 · Zero exclusion at one height

- Item: C32 was first in checklist order. Josiah asked live (03:00 UTC) to "go ahead and
  update", read as the next roadmap step; the scratch branch held only this session's own
  commits, already on main. About 115 added lines in `Farey/ZeroFree.lean`, of which about 25
  are docstrings; it now also imports `Farey.ZetaLogDeriv` (no name clashes arose).
- Done: `neg_re_logDeriv_zeta_le_of_zero` (C27 applied to ζ on a disc about s₀ with Re s₀ > 1
  avoiding 1, under |ζ| ≤ e^M |ζ(s₀)|: −Re ζ′/ζ(s₀) ≤ 4M/r, and ≤ 4M/r − Re 1/(s₀ − ρ) for a
  zero ρ with |s₀ − ρ| ≤ r/2; the zero is found among the zᵢ because g(ρ) ≠ 0, so no
  multiplicity argument was needed) and `zero_exclusion_at_height`
  (4/(σ₀ − β) ≤ 3/(σ₀ − 1) + 3A + 20M/r exactly as stated in the item). The growth bound on the
  two discs is an explicit hypothesis; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50959411219
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50960029899 (theorem names
  in the config; 322 theorems audited, 51 of 70 items).
- Next: C33 (logarithmic derivative near the boundary) is first in checklist order, then C35
  and C36. For C33, `neg_re_logDeriv_zeta_le_of_zero` already gives the nonnegativity of each
  Re 1/(s₁ − zᵢ); compare `norm_logDeriv_sub_sum_le` at σ + it with the centre s₁.

## 2026-12-22 · C31 · Pole of ζ′/ζ at one

- Item: after C34 landed in the same scheduled run, Josiah asked live to "go ahead and prove the
  next section"; this was read as the next item in checklist order, C31. About 75 added lines
  in `Farey/ZetaLogDeriv.lean`, which now also imports `Farey.Poles` (for `regularZeta`).
- Done: `logDeriv_zeta_eq_regularZeta` (ζ′/ζ(s) = R′(s)/R(s) − 1/(s − 1) for s ≠ 1 with
  ζ(s) ≠ 0, R = regularZeta = (s − 1)ζ(s)) and `neg_logDeriv_zeta_le_inv_sub_one`
  (∃ A, Re(−ζ′/ζ(σ)) ≤ 1/(σ − 1) + A for 1 < σ ≤ 2, by compactness of [1, 2]; A is not
  explicit). Unconditional; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50955614291
  (failed: dot notation `hasDerivAt_id'.sub_const` is not resolved, use
  `(hasDerivAt_id s).sub_const 1`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50956218168 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50956829371 (theorem names
  in the config; 320 theorems audited, 50 of 70 items).
- Next: C32 (zero exclusion at one height) is first in checklist order. ZeroFree.lean will have
  to import Farey.ZetaLogDeriv (see the C30 entry for the plan).

## 2026-12-22 · C29 split; C34 · Dirichlet polynomial for ζ

- Item: C29 (Vinogradov–Korobov growth bound) was first in checklist order (scheduled run,
  02:09 UTC; the scratch branch's last commit was 45 minutes old and already squashed into
  main). It needs Vinogradov's mean value theorem and Korobov's exponential-sum estimates, far
  beyond 250 lines, so it was split by rule (b) into C34 (Dirichlet polynomial for ζ, new module
  `Farey/ZetaGrowth.lean`), C35 (Kusmin–Landau and the long range |t| < n ≤ 2t², module
  ZetaGrowth), C36 (Vinogradov's mean value theorem in Stechkin's form, as cited in Ford 2002,
  (1.6); module Vinogradov) and C37 (Korobov's bound |∑_{N<n≤R} n^(−it)| ≤ A N^(1 − c/λ²),
  λ = log|t|/log N, Ford 2002, Theorem 2; module Vinogradov). C29's deps are now C34 C35 C36
  C37; C34–C37 were added after C33 in the T31, T43, T51 and T52 rows of tools/results.json.
  What remains in C29 itself is the dyadic decomposition with partial summation, using the
  trivial bound for n ≤ exp((log|t|)^(2/3)).
- Done: C34 in `Farey/ZetaGrowth.lean` (about 230 lines, of which about 35 are docstrings; it
  imports only `Farey.Strip`): `zeta_eq_partialSum_add` (ζ(s) = ∑_{n≤N} n^(−s) +
  N^(1−s)/(s − 1) − s∫_N^∞ {x} x^(−s−1) dx for Re s > 0, s ≠ 1, N ≥ 1, by induction on N from
  C6), `norm_integral_fract_Ioi_le` (the integral is at most N^(−σ)/σ),
  `norm_zeta_sub_partialSum_le` (|ζ(s) − ∑_{n≤N} n^(−s)| ≤ 5 for σ ≥ 1/2, |t| ≥ 1,
  t² ≤ N ≤ 2t²) and `exists_norm_zeta_sub_partialSum_le` (N = ⌈t²⌉). Unconditional; nothing in
  the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50953406696
  (failed: the `[[a, b]]` notation needs `open scoped Interval`; `intervalIntegrable_cpow` lives
  in the `intervalIntegral` namespace; the exponent of `integral_cpow` must be given explicitly
  when its side condition is a tactic block; `simp` left `1 ≤ 0` open, use `norm_num`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50954051191 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50954711856 (theorem names
  in the config; 318 theorems audited, 49 of 70 items).
- Next: C31 (pole of ζ′/ζ at one) is first in checklist order, then C32, C33, C35 and C36. C36
  and C37 are large and should be split by rule (b) when reached. For C35, prove the discrete
  Kusmin–Landau inequality by Abel summation with c_n = 1/(e(d_n) − 1) (|c_n| ≤ 1/(2 sin πθ),
  and the differences of cot(π d_n) telescope by monotonicity), then the long range with
  f(n) = −(t/2π) log n.

## 2026-12-22 · C28 split; C30 · 3–4–1 inequality

- Item: C28 (region from a growth bound) was first in checklist order (scheduled run, 01:09 UTC;
  the scratch branch's last commit was 28 minutes old and already squashed into main). It
  combines Titchmarsh §§3.10–3.11 with the parameter choice for the Vinogradov–Korobov shape,
  well over 250 lines, so it was split by rule (b) into C30 (3–4–1 inequality, new module
  `Farey/ZetaLogDeriv.lean`), C31 (−ζ′/ζ(σ) ≤ 1/(σ − 1) + A on (1, 2], module ZetaLogDeriv),
  C32 (zero exclusion at one height: 4/(σ₀ − β) ≤ 3/(σ₀ − 1) + 3A + 20M/r, module ZeroFree) and
  C33 (|ζ′/ζ| ≤ 4(−ζ′/ζ(1 + η)) + 64M/r and the 1/ζ bound on 1 − η/2 ≤ σ ≤ 1 + η at one
  height, module ZeroFree). C28's deps are now B4 C26 C27 C30 C31 C32 C33; C30–C33 were added
  after C29 in the T31, T43, T51 and T52 rows of tools/results.json. What remains in C28 itself
  is the parameter choice (r ≍ (log λ/λ)^(2/3), M ≍ log λ, σ₀ − 1 and η of order r/M) under the
  C29-shaped hypothesis, bounded |t| by compactness, and the conclusion `VinogradovKorobovRegion`.
- Done: C30 in the new module `Farey/ZetaLogDeriv.lean` (about 150 lines, of which about 35 are
  docstrings; it imports only `Mathlib.NumberTheory.LSeries.Dirichlet`):
  `three_four_one_logDeriv_zeta` (3 Re(−ζ′/ζ(σ)) + 4 Re(−ζ′/ζ(σ + it)) + Re(−ζ′/ζ(σ + 2it)) ≥ 0
  for σ > 1, termwise from Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`),
  `neg_logDeriv_zeta_ofReal` (−ζ′/ζ(σ) real and ≥ 0) and `norm_logDeriv_zeta_le`
  (|ζ′/ζ(σ + it)| ≤ −ζ′/ζ(σ)). Unconditional, Re s > 1 only; nothing in the paper was
  contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50943636051
  (passed on the first attempt),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50944375891 (theorem names
  in the config; 314 theorems audited, 48 of 66 items).
- Next: by position C29 (Vinogradov–Korobov growth bound) is now first in checklist order. It
  needs Vinogradov's mean value theorem and Korobov's exponential-sum estimates and must be split
  by rule (b) before any proof. C31–C33 are ready and short: C31 from `analyticAt_regularZeta`
  (Poles.lean) — regularZeta is nonzero on [1, 2], ζ′/ζ = regularZeta′/regularZeta − 1/(s − 1)
  for s ≠ 1, and a continuous function is bounded on the compact segment; C32 from
  `landau_zeros_re` at σ₀ + iγ and σ₀ + 2iγ plus C30 (zeros zᵢ of the factorization satisfy
  ζ(zᵢ) = 0, so Re zᵢ < 1 by `riemannZeta_ne_zero_of_one_le_re`, and every Re 1/(s₀ − zᵢ) ≥ 0;
  the zero β + iγ appears among the zᵢ because its order of vanishing is positive and finite —
  finiteness from the identity theorem on ℂ ∖ {1}); C33 as stated in the config. For C32/C33,
  ZeroFree.lean will have to import Farey.ZetaLogDeriv; watch for name ambiguities from the new
  imports under `open Complex Metric Set Filter`.

## 2026-12-22 · C27 · Landau's lemma with zeros

- Item: C27 was first in checklist order (scheduled run, 00:09 UTC; the previous run's branch
  commits were 38 minutes old and already squashed into main). About 390 added lines in
  `Farey/ZeroFree.lean`, of which about 70 are docstrings; it now also imports
  `Mathlib.Analysis.Complex.AbsMax`, `Mathlib.Analysis.Complex.RemovableSingularity` and
  `Mathlib.Analysis.Analytic.Order`. No split: Mathlib's canonical decomposition was not needed,
  because zeros are removed one at a time with `dslope` and Jensen's bound stops the extraction.
- Done: for f differentiable on the closed disc |s − s₀| ≤ r with f(s₀) ≠ 0 and
  |f| ≤ e^M |f(s₀)| there: `card_mul_log_two_le` (n log 2 ≤ M for any factorization
  f = ∏ (s − zᵢ) g with zᵢ in the half disc, by maximum modulus for
  g ∏ (r² − conj(zᵢ − s₀)(s − s₀))), `exists_zeros_factor` (such a factorization with g zero-free
  on |s − s₀| ≤ r/2), `analyticOrderNatAt_eq_card_of_factor` (#{i : zᵢ = ρ} is Mathlib's order
  of vanishing), `norm_logDeriv_sub_sum_le` (|f′/f(s) − ∑ 1/(s − zᵢ)| ≤ 48M/r on
  |s − s₀| ≤ r/4, f(s) ≠ 0), `norm_logDeriv_sub_sum_le_center` (4M/r at s₀), `landau_zeros`
  (bundled) and `landau_zeros_re` (one-sided real-part forms). The constant A of the item is 48.
  Nothing about ζ is proved, and nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50934093648
  (failed: `Finset.prod_le_prod` is the monoid version here, use `prod_le_prod₀`;
  `HasDerivAt.mul` states the product as a Pi product, so `.deriv` needs an explicit function),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50934688060 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50935434747 (theorem names
  in the config; 311 theorems audited, 47 of 62 items).
- Next: C28 (region from a growth bound) is first in checklist order. It is long (3–4–1
  inequality for −ζ′/ζ, −ζ′/ζ(σ) ≤ 1/(σ − 1) + O(1), C27 at 1 + δ + it and 1 + δ + 2it, then
  the bound for 1/ζ), so it should probably be split by rule (b): e.g. (i) the 3–4–1 inequality
  Re(−3ζ′/ζ(σ) − 4ζ′/ζ(σ+it) − ζ′/ζ(σ+2it)) ≥ 0 for σ > 1 from the von Mangoldt series
  (Mathlib has `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` and the 3–4–1 trigonometric
  inequality appears as `norm_LSeries_product_ge_one` in `Mathlib/NumberTheory/LSeries/Nonvanishing.lean`); (ii) −Re ζ′/ζ(σ) ≤ 1/(σ − 1) + A
  for 1 < σ ≤ 2; (iii) the zero-free region from (i), (ii), `landau_zeros_re` and the C29
  growth bound as an explicit hypothesis; (iv) the bound for 1/ζ in the region.

## 2026-12-21 · C22 split; C26 · Logarithmic derivative in a zero-free disc

- Item: C22 (Vinogradov–Korobov zero-free region) was next in checklist order. It needs the
  Vinogradov–Korobov growth bound for ζ and Landau's zero-free-region argument, far beyond
  250 lines, so it was split by rule (b) into C26 (logarithmic derivative in a zero-free disc),
  C27 (Landau's lemma with zeros, Titchmarsh Lemma 3.9 α), C28 (region and 1/ζ bound from a
  growth bound by Landau's method, Titchmarsh §§3.10–3.11, with C29 as an explicit hypothesis)
  and C29 (Vinogradov–Korobov growth bound |ζ(σ+it)| ≤ A|t|^(B max(0,1−σ)^(3/2))(log|t|)^(2/3)).
  C22's deps are now C26 C27 C28 C29; C26–C29 were added after C25 in the T31, T43, T51 and T52
  rows of tools/results.json. Scheduled run (23:09 UTC).
- Done: C26 in the new module `Farey/ZeroFree.lean` (about 250 lines, of which about 45 are
  docstrings), using Mathlib's `Complex.borelCaratheodory_zero`, `DifferentiableOn.isExactOn_ball`
  and Cauchy's estimate: `norm_le_of_re_le` (Borel–Carathéodory at a centre c, M ≥ 0 allowed),
  `norm_deriv_le_of_re_le` (|g′(c)| ≤ 2M/R), `norm_deriv_le_of_re_le_of_mem_ball`
  (|g′(s)| ≤ 4M(R+ρ)/(R−ρ)²), `exists_log_of_zeroFree` (f = f(s₀) exp L, L(s₀) = 0, L′ = f′/f),
  `norm_logDeriv_le_of_zeroFree` (|f′(s₀)/f(s₀)| ≤ 2M/R when |f| ≤ e^M|f(s₀)|),
  `norm_logDeriv_le_of_zeroFree_of_mem_ball` and `norm_ge_of_zeroFree`
  (|f(s)| ≥ |f(s₀)| exp(−2Mρ/(R−ρ))). These concern arbitrary holomorphic functions; nothing
  about ζ is proved, and nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50924359950
  (failed: implicit point not determined in two calls of the Cauchy-estimate helper;
  `HasDerivAt.neg` produces the Pi negation `(-L) w`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50924744210 (failed, same
  errors), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50924952364
  (passed), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50925842537
  (theorem names in the config; 291 theorems audited, 45 of 62 items).
- Next: C27 (Landau's lemma with zeros) is first in checklist order. Mathlib v4.35 has the tools:
  `MeromorphicOn.exists_canonicalDecomp` / `exists_ecanonicalDecomp` in
  `Mathlib/Analysis/Complex/CanonicalDecomposition.lean` (f = Blaschke product of the zeros in
  the disc times a zero-free g, with |canonical factor| = 1 on the circle), Jensen's formula and
  `AnalyticOnNhd.sum_divisor_le` in `JensenFormula.lean` (zero count ≤ M/log 2), and C26 for g.
  For a Blaschke factor b with zero w (centred at 0), b′/b(z) = 1/(z − w) + w̄/(R² − w̄z), so
  Re b′/b(0) = Re(−w)(1/|w|² − 1/R²) ≥ 0 when Re w ≤ 0. If the full two-sided estimate is too
  long, first prove the one-sided form −Re f′/f(s₀) ≤ 2M/R − ∑_ρ Re(s₀−ρ)(|s₀−ρ|⁻² − R⁻²)
  (all zeros in the open disc with Re ρ ≤ Re s₀), which suffices for the 3–4–1 step of C28.
  C29 is also ready but needs Vinogradov's mean value theorem and should stay last.

## 2026-12-21 · C21 · Mertens bound from a zero-free region

- Item: at the start of this scheduled run (22:09 UTC), C21 was being split and proved on
  `codex/farey-perron-bounds` (commits up to 22:08 UTC, not yet in main), so this run waited.
  Josiah landed that work on main at 22:11 UTC (C23–C25 verified; C21 restated as the
  deduction from C25 with deps C17 C19 C25), and C21 was then first in checklist order with
  no other work pending outside main. About 330 added lines in `Farey/Mertens.lean`, of which
  about 60 are docstrings; it now also imports `Mathlib.Analysis.Complex.ExponentialBounds`
  (for e < 3). No split.
- Done: definitions `VinogradovKorobovRegionWith c₀ A₀` and `VinogradovKorobovRegion` (the
  statement of C22 as a hypothesis: with λ(t) = log(|t| + 3), ζ(σ+it) ≠ 0 and
  |1/ζ| ≤ A₀ λ^(2/3)(log λ)^(1/3) for σ+it ≠ 1, σ ≥ 1 − c₀ λ^(−2/3)(log λ)^(−1/3)); theorems
  `perronRectangle_of_region` (the region gives `PerronRectangle (1 − u/ℓ) c (e^u) (e^(u/2))`
  once u Λ^(2/3)(log Λ)^(1/3) ≤ c₀ℓ and A Λ² ≤ e^(u/2), Λ = u + 2, using λ(t) ≤ u + 2 on
  |t| ≤ e^u), `abs_mertens_le_of_region` (for 0 < c₀ ≤ 1, A ≥ 1, κ = c₀/2 and
  log x ≥ max(e, 11520/κ⁵, (192A)⁵/κ⁵): |M(x)| ≤ (7 + 12e/π) x exp(−(κ/4) ℓ^(3/5)(log ℓ)^(−1/5))
  with u = κ ℓ^(3/5)(log ℓ)^(−1/5), so u⁵ = κ⁵ℓ³/log ℓ), `vinogradovKorobovMertens_of_region`
  (`VinogradovKorobovRegion` → `VinogradovKorobovMertens`, c = min(c₀,1)/8; small orders via
  |M(n)| ≤ n and a finite sum in the constant), `mertensDecay_of_region` and
  `reconstruction_of_region` (with C17, (3.5) under the region hypothesis).
- The statement matches the item; nothing in the paper was contradicted or weakened. C18 and
  Theorem 3.1 stay conditional on the region (C22) in Lean.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50914393403
  (failed: `Real.pow_div_factorial_le_exp` takes x explicitly),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50915125133 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50915911598 (passed with
  the theorem names in the config; 284 theorems audited, 44 of 58 items).
- Next: C22 (the Vinogradov–Korobov zero-free region) is first in checklist order. It needs the
  Vinogradov–Korobov exponential-sum estimates and is far beyond 250 lines, so the next run should
  split it by rule (b), for example: (i) a zero-free region from a growth bound
  |ζ(σ+it)| ≤ exp(B(t)) near σ = 1 via the 3–4–1 inequality and Borel–Carathéodory (the classical
  Landau argument, with B(t) as a hypothesis); (ii) the bound for 1/ζ in the region from the same
  growth hypothesis; (iii) the Vinogradov–Korobov growth bound |ζ(σ+it)| ≪ log^(2/3)|t| near σ = 1
  (Richert's form, via Vinogradov's mean value theorem), which may stay open. The other ready
  items (D3, E2, E5, F2) do not depend on C22.

## 2026-12-21 · C20 · Perron formula for M₁

- Item: C20 was next in checklist order (dep C19 verified). Scheduled run (21:09 UTC). Proved in
  `Farey/Mertens.lean` (about 290 added lines, of which about 35 are docstrings), which now also
  imports `Farey.Gaussian` (for `contourPoint`), `Mathlib.Analysis.MellinInversion` and
  `Mathlib.NumberTheory.LSeries.Dirichlet`. No split.
- Done: definition `logCut u = max(0, −log u)`; theorems `logCut_div` (logCut(y/x) =
  max(0, log(x/y))), `mellin_logCut` (for Re s > 0, ∫₀¹ u^(s−1) log(1/u) du converges
  absolutely and equals 1/s²; obtained by differentiating `hasMellin_one_Ioc` in s with
  `mellin_hasDerivAt_of_isBigO_rpow`), `integrable_cpow_div_sq` (t ↦ v^(−s)/s² integrable for
  v, c > 0), `logCut_eq_contour` (logCut(v) = (2π)⁻¹ ∫ v^(−s)/s² dt, by `mellinInv_mellin_eq`),
  `max_log_eq_contour` (max(0, log y) = (2π)⁻¹ ∫ y^s/s² dt for y, c > 0) and
  `mertensLog_eq_contour` (M₁(x) = (2π)⁻¹ ∫ x^s/(s² ζ(s)) dt for x > 0, c > 1, by
  `hasSum_integral_of_summable_integral_norm` with the majorant x^c|μ(n)|n^(−c)/(c² + t²)).
  The statement matches the item exactly; nothing in the paper was contradicted or weakened.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50903958607
  (failed: `norm_indicator_le_norm_self` takes explicit arguments),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50904754481 (passed),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50905503767 (passed with
  the theorem names in the config; 269 theorems audited, 40 of 55 items).
- Next: C21 (Mertens bound from a zero-free region) is first in checklist order. It clearly
  needs more than 250 lines, so the next run should split it by rule (b), for example:
  (i) the tails: for c > 1, |1/ζ(s)| ≤ ∑ |μ(n)| n^(−c) on Re s = c, so the part of the C20
  integral with |t| > T is at most 2 x^c ζ(c)/T; (ii) the rectangle shift on
  [σ₁, c] × [−T, T] with σ₁ < 1 inside the hypothesised region (Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`; `riemannZeta_ne_zero_of_one_le_re`
  covers Re s ≥ 1). Caution: Lean's `riemannZeta 1` is a finite junk value, so x^s/(s² ζ(s)) as
  written is discontinuous at s = 1; write 1/ζ(s) = (s − 1)/((s − 1)ζ(s)) with
  `regularZeta` from Poles.lean (nonzero at 1) to get a function holomorphic across s = 1;
  (iii) bounds on the left side and the horizontal sides under the hypothesis
  |1/ζ| ≤ A₀ λ^(2/3)(log λ)^(1/3), and the choice of T; (iv) the deduction of
  `VinogradovKorobovMertens` from the bound for M₁ through `abs_mertens_le_mertensLog`.
  The other ready items (C22, D3, E2, E5, F2) do not depend on C21.

## 2026-12-21 · C18 split; C19 · Logarithmic smoothing

- Item: C18 (Vinogradov–Korobov bound) was next in checklist order. It clearly needs far more than
  250 lines (Mathlib v4.35 has no zero-free region beyond Re s = 1 and no Perron formula for
  1/ζ), so it was split by rule (b) into C19 (logarithmic smoothing), C20 (Perron formula for
  M₁(x) = ∑_{n≤x} μ(n) log(x/n), deps C19), C21 (contour shift into a zero-free region taken as
  an explicit hypothesis, giving `VinogradovKorobovMertens`; deps C17 C19 C20) and C22 (the
  Vinogradov–Korobov zero-free region with |1/ζ| ≤ A₀ λ^(2/3)(log λ)^(1/3), λ = log(|t| + 3)).
  C18 now needs C19 C20 C21 C22; the new ids were added to the tools/results.json rows that
  contain C18 (T31, T43, T51, T52). Scheduled run (20:09 UTC). C19 was proved in the new module
  `Farey/Mertens.lean` (about 140 lines, of which about 40 are the docstring).
- Done (C19): definition `mertensLog` (M₁); theorems `mertensLog_sub_eq` (for 0 < x ≤ y,
  M₁(y) − M₁(x) = M(x) log(y/x) + ∑_{x<n≤y} μ(n) log(y/n)), `abs_mertensLog_window_le` (the
  window sum is at most log(y/x)(y − x + 1)) and `abs_mertens_le_mertensLog` (|M(x)| ≤
  (|M₁(xe^h)| + |M₁(x)|)/h + x(e^h − 1) + 1 for x > 0, h > 0). Nothing needed weakening.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50889716141
  (passed on the first attempt), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50890396670
  (with the theorem names in the config, passed; 258 theorems audited, 39 of 55 items).
- Next: C20 (Perron formula for M₁) is first in checklist order. Plan: f(u) = max(0, −log u) has
  Mellin transform 1/s² for Re s > 0 (substitute u = e^(−v): ∫₀^∞ v e^(−sv) dv = 1/s² for
  complex s; Mathlib's `Complex.integral_cpow_mul_exp_neg_mul_Ioi` only takes real r, so this
  needs its own short proof), so Mathlib's `mellinInv_mellin_eq` (MellinInversion.lean) gives
  (2π)⁻¹ ∫ y^(c+it)/(c+it)² dt = max(0, log y) for y > 0, c > 0. Then sum over n with
  μ(n) n^(−s) (absolutely summable for c > 1, integrable majorant 1/|s|²), as C4/C9 do for b*,
  and identify ∑ μ(n) n^(−s) = 1/ζ(s) with `LSeries_one_mul_Lseries_moebius` /
  `LSeriesSummable_moebius_iff` (NumberTheory/LSeries/Dirichlet.lean). C21 will likely need its
  own split (rectangle shift; bounds on the sides; the choice of T and the deduction).

## 2026-12-21 · C17 · Linear term at the cutoffs

- Item: C17 was next in checklist order (dep C16 verified). Scheduled run (19:09 UTC). It started
  from the C17 work left on `claude/farey-work` by the earlier session (commits 51993be, c9cd0ba,
  21645c3; branch CI https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50859174962
  passed, but nothing was landed or logged). This run extracted the item's literal statement, the
  linear-term bound, as its own theorem and derived the reconstruction from it and C16. About 420
  added lines in `Farey/Gaussian.lean`, of which about 45 are docstrings; no split.
- Done: definitions `MertensDecay` (for every B > 0 some C has |M(n)| ≤ C n e^(−B√(log n)), n ≥ 1)
  and `VinogradovKorobovMertens` (|M(n)| ≤ C n exp(−c(log n)^(3/5)(log log n)^(−1/5)) for n ≥ 3,
  some c > 0); theorems `linear_at_cutoff_of_mertensDecay` (under `MertensDecay`, for K ≥ 0 some C
  has 2(L+2)|M(n)|/√X ≤ C e^(−K log L)/√L for all n ≤ H_K and all X with L = log X ≥ 1),
  `reconstruction_of_mertensDecay` ((3.5): |J_K(X) + V*(X)/√X| ≤ C e^(−K log L)/√L for all
  L ≥ 1), `mertensDecay_of_vinogradovKorobov` and `reconstruction_of_vinogradovKorobov`.
- Differences from the paper: the split is at X^(1/4) instead of √H; K ≥ 0 and every L ≥ 1
  instead of K ≥ 1 and L large. Nothing in the paper was contradicted. Theorem 3.1 stays
  conditional on the Vinogradov–Korobov estimate in Lean (C18).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50878016430
  (failed: `linarith` in the X^(1/4) split after an unused-looking `x ≤ L` was removed; restored),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50878646236 (passed, with
  the theorem names in the config; 255 theorems audited, 38 of 51 items).
- Next: C18 (Vinogradov–Korobov bound) is now first in checklist order. It clearly needs far more
  than 250 lines (Mathlib v4.35 has no zero-free region beyond Re s = 1 and no Perron formula
  for 1/ζ), so the next run should split it by rule (b), for example: a truncated Perron formula
  for M(x) with explicit error; the deduction of `VinogradovKorobovMertens` from a zero-free
  region σ ≥ 1 − c(log t)^(−2/3)(log log t)^(−1/3) plus a bound for 1/ζ in that region, both
  taken as hypotheses; and the zero-free region itself (Vinogradov–Korobov exponential sums),
  which may stay open. The de la Vallée Poussin region alone does not give `MertensDecay`.
  The other ready items (D3, E2, E5, F2) do not depend on C18.

## 2026-12-21 · C3 split; C15 · Cutoff estimates; C16 · Reconstruction at the cutoffs

- Item: C3 (Theorem 3.1) was next in checklist order. It needs the Vinogradov–Korobov bound for
  M(t), which is not in Mathlib v4.35 (no prime number theorem with an error term), so C3 was
  split into C15 (cutoff estimates), C16 (reconstruction at the cutoffs from a Mertens bound),
  C17 (linear term at the cutoffs from a Vinogradov–Korobov hypothesis) and C18 (the
  Vinogradov–Korobov bound itself). C3 now needs C2 C15 C16 C17 C18; the new ids were added to
  the tools/results.json rows that contain C3 (T31, T43, T51, T52). C15 and C16 were proved in
  this run (live session, same day) in `Farey/Gaussian.lean`, about 300 added lines.
- Done (C15): definitions `cutoffD`, `cutoffA`, `cutoffH`, `cutoffT` (the cutoffs (3.4), any real
  K); theorems `two_le_cutoffA`, `one_le_cutoffH`, `sqrt_log_le_cutoffT`, `omitted_at_cutoff`
  (normalized omitted square ≤ 4e^(1/2)e^(−2K log L)/L) and `tail_at_cutoff` (normalized tail
  ≤ 40e^(−K log L)/√L), for X > 0, L = log X ≥ 1, K ≥ 0.
- Done (C16): `abs_reconstruction_le` (|J_K + V*/√X| ≤ 2(L+2)B/√X + 4e^(1/2)L^(−2K−1)
  + 40L^(−K−1/2) when |M(n)| ≤ B on n ≤ H_K), `abs_mertens_le` (|M(n)| ≤ n) and
  `abs_reconstruction_le_trivial` (B = H_K: error 2(L+2)(e^(d_K) + 1) + O(L^(−K−1/2)), which is
  subpower with no hypothesis).
- Observation: Theorem 4.3 (D4) only needs the subpower reconstruction (its final sentence), which
  `abs_reconstruction_le_trivial` gives unconditionally once d_K = O(√L) is written out. D4's
  listed dependency on C3 (hence on C18) is stronger than its proof needs; changing D4's deps is
  left to Josiah.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50854493225
  (failed: `L` is LSeries notation under `open scoped LSeries.notation`, renamed to `lg`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50855426045 (passed).
- Next: C17. Take as hypothesis "for every B > 0, |M(n)| ≤ C_B n e^(−B√(log n))" (implied by
  Vinogradov–Korobov, weaker than it), split max_{n≤H_K}|M(n)| at √H_K and show the normalized
  linear term is O_K(L^(−K−1/2)), using x^m/m! ≤ e^x (`Real.pow_div_factorial_le_exp`).

## 2026-12-21 · C2 · Truncation error

- Item: C2 was next in checklist order (deps C1, C4–C7 verified). Run started by Josiah live in
  the session after the C7 run ("go ahead and update proving remaining"). Proved in
  `Farey/Gaussian.lean` (about 110 added lines, of which about 35 are the docstring), no split.
  The three existing support lemmas (`smoothB_majorant`, `zeta_reciprocal_split`,
  `omitted_square_exponent`) are now listed as C2 theorems.
- Done: `smoothV_add_quadJ_eq` (V*(X) + √X J_{H,T}(X) = 2∑_{a≤H} μ(a) B_X(a) − √X E_T + R_H(X)
  in ℂ, from `smoothV_add_quad_eq` with c = 2 and `quad_contour_shift`),
  `norm_smoothV_add_quadJ_le` (for X ≥ 1, A > 1, H ≥ 1, T > 0, |M(n)| ≤ K on n ≤ H:
  |V* + √X J| ≤ 2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)² + √X·20H e^(−T²/2)/T)
  and `abs_quadJ_add_smoothV_div_le` (the same divided by √X). Nothing needed weakening; the
  Mertens bound is a hypothesis K, as in C5.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50851389770
  (failed: stuck typeclass instance in `add_le_add_right (norm_sub_le _ _) _`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50852257822 (passed).
- Next: C3 (Theorem 3.1) needs the Vinogradov–Korobov bound for M(t), which is not in Mathlib
  (no prime number theorem with error term in Mathlib v4.35). Split C3 into the elementary cutoff
  estimates at (3.4), the reconstruction at the cutoffs from an explicit Mertens bound, the
  linear-term deduction from a Vinogradov–Korobov hypothesis, and the Vinogradov–Korobov bound
  itself.

## 2026-12-21 · C7 · Contour shift

- Item: C7 was next in checklist order (deps C1, C6, C11–C14 verified). Proved in
  `Farey/Gaussian.lean` (about 220 added lines, of which about 40 are the docstring), no split.
  No new imports. The C5 docstring now points at the new section.
- Done: definitions `mobiusSum H` (the real number D_H(1) = ∑_{a≤H} μ(a)/a) and `quadJ X H T`
  (J_{H,T}(X) = I_{X;H,T} + C_* √X D_H(1)² of (3.3)); theorems `norm_quadIntegrand_le_of_pos`
  (the C12 strip bound for every X > 0, with X^(1/2) + X^c in place of X^c, via q at X = q at 1
  times X^s), `norm_quadRegular_le` (Gaussian decay of the remainder q − pole term),
  `mobiusPoly_one` (D_H(1) = `mobiusSum H`), `integral_quadIntegrand_shift` (for X > 0, c > 1:
  ∫ q(c + it) dt = ∫ q(1/2 + it) dt + 2π C_* X D_H(1)², from C13 applied to `quadRegular` on
  1/2 ≤ Re s ≤ c and C14 for the pole term), `quad_contour_shift` ((2π)⁻¹ ∫ q(c + it) dt =
  √X (J_{H,T}(X) + `criticalTail X H T`) for every real T), `norm_quad_contour_sub_le`
  (|Q − √X J| ≤ √X · 20 H e^(−T²/2)/T for T > 0) and `abs_quad_contour_sub_le`
  (|Re Q/√X − J| ≤ 20 H e^(−T²/2)/T). Nothing in the paper needed weakening (any natural H,
  real T > 0).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50844120388
  (passed on the first attempt; one `<;>` reported unnecessary) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50844841196 (with the
  theorem names in the config, passed).
- Next: C2 (truncation error) is now first in checklist order (deps C1, C4–C7 verified). Combine
  `smoothV_add_quad_eq`/`norm_smoothV_add_quad_le` (C5) with `quad_contour_shift` and
  `abs_criticalTail_le`: for X ≥ 1, c > 1, A > 1, H ≥ 1, T > 0 and |M(n)| ≤ K for n ≤ H,
  |V*(X) + √X J_{H,T}(X)| ≤ 2(log X + 2)K + ζ(A)ζ(A+1)e^(A²/2)X^A H^(2(1−A))/(A−1)² +
  √X · 20 H e^(−T²/2)/T. Note V*(X) is real, so the combination can be stated for real numbers.
  The Vinogradov–Korobov bound for M(t) is not in Mathlib; C2 should take the Mertens bound as
  a hypothesis K, and C3 may need a split (an explicit named hypothesis for the Mertens estimate).

## 2026-12-21 · C14 · Gaussian pole

- Item: C14 was next in checklist order (no deps). Proved in `Farey/Contour.lean` (about 230
  added lines, of which about 40 are the docstring), no split. Contour.lean now also imports
  `Mathlib.MeasureTheory.Integral.Prod`, `Mathlib.MeasureTheory.Integral.ExpDecay`,
  `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`,
  `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform` and `Mathlib.Basic.Real.Sign`;
  Gaussian.lean, which imports Contour, was unaffected. The "not proved here" sentences of the
  C11–C13 docstrings were updated to point at the new section.
- Done: definition `gaussPole a t` (e^(w²/2)/w at w = a + it); theorems `integrable_gaussPole`
  (a ≠ 0), `integral_gaussPole_of_pos` (a > 0: ∫ = π, via 1/w = ∫₀^∞ e^(−wy) dy,
  `integral_integral_swap`, `integral_cexp_quadratic` and `integral_gaussian_complex_Ioi`),
  `integral_gaussPole_of_neg` (a < 0: ∫ = −π, since the integrand at a is −conj of the integrand
  at −a), `integral_gaussPole` (π · `Real.sign a`), `integral_gaussPole_sub` (a < 0 < b: the two
  line integrals differ by 2π), `integral_gaussPole_shift` (σ₁ < 1 < σ₂: the integrals of
  e^((s−1)²/2)/(s−1) on Re s = σ₂ and Re s = σ₁ differ by 2π), `integrable_poleTerm` (the C12
  pole term is integrable on Re s = σ ≠ 1) and `integral_poleTerm_sub` (its integrals on
  Re s = σ₂ > 1 and Re s = σ₁ < 1 differ by 2π C_* X D_H(1)²). Nothing in the paper needed
  weakening.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50833100126
  (passed on the first attempt; fallback tactics reported unused) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50833990106 (fallbacks
  removed, theorem names in the config, passed).
- Next: C7 (contour shift) is now first in checklist order (deps C1, C6, C11–C14 verified). In
  `Farey/Gaussian.lean`, apply `integral_vertical_eq_of_differentiableOn` with a = 1/2, b = c to
  `quadRegular X H` (holomorphic on Re s > 0 by `differentiableOn_quadRegular`); decay from
  `strip_decay_of_gaussian` with T₀ = 1 using `quadIntegrand_eq_poleTerm_add`,
  `norm_quadIntegrand_le` and `norm_poleTerm_le`; integrability of the remainder on each line as
  q minus the pole term, with `integrable_quadIntegrand` (Re s = c), `integrable_criticalIntegrand`
  with `quadIntegrand_halfPoint` (Re s = 1/2) and `integrable_poleTerm`. Then
  ∫ q(c + it) dt = ∫ q(1/2 + it) dt + 2π C_* X D_H(1)² from `integral_poleTerm_sub`
  (σ₁ = 1/2, σ₂ = c), and `critical_line_pairing` with `abs_criticalTail_le` give the
  normalized form.

## 2026-12-21 · C13 · Holomorphic strip shift

- Item: C13 was next in checklist order (no deps). Proved in `Farey/Contour.lean` (about 140
  added lines, of which about 30 are the docstring), no split. Contour.lean now also imports
  `Mathlib.Analysis.Complex.CauchyIntegral` and `Mathlib.MeasureTheory.Integral.IntegralEqImproper`.
- Done: theorems `integral_vertical_eq_of_strip` (for a ≤ b, f continuous on a ≤ Re s ≤ b,
  complex differentiable on a < Re s < b, integrable on both lines t ↦ f(a + it), t ↦ f(b + it),
  and uniform decay "∀ ε > 0, ∃ U₀, ∀ σ ∈ [a, b], ∀ t, U₀ ≤ |t| → ‖f(σ + it)‖ ≤ ε":
  ∫ f(a + it) dt = ∫ f(b + it) dt), `integral_vertical_eq_of_differentiableOn` (same with f
  differentiable on the closed strip), `strip_decay_of_le` (decay from ‖f(σ + it)‖ ≤ g(|t|) for
  |t| ≥ T₀ with g → 0) and `strip_decay_of_gaussian` (decay from ‖f(σ + it)‖ ≤ K e^(−t²/2) for
  |t| ≥ T₀). Proof: Mathlib's `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`
  on [a, b] × [−U, U], horizontal sides bounded by `intervalIntegral.norm_integral_le_of_norm_le_const`,
  vertical sides by `MeasureTheory.intervalIntegral_tendsto_integral`, then `tendsto_nhds_unique`.
  Nothing in the paper needed weakening (a ≤ b replaces a < b).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50820181622
  (failed: implicit `T₀` not inferred in `strip_decay_of_gaussian`; everything else compiled),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50820824961 (passed) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50821468973 (with the theorem
  names in the config, passed).
- Next: C14 (Gaussian pole) is now first in checklist order; then C7. For C7 (in
  `Farey/Gaussian.lean`, where `contourPoint c t` is definitionally `(c : ℂ) + t * Complex.I`),
  apply `integral_vertical_eq_of_differentiableOn` with a = 1/2, b = c to `quadRegular X H`
  (holomorphic on Re s > 0 by `differentiableOn_quadRegular`); get the decay from
  `strip_decay_of_gaussian` with T₀ = 1, using `quadIntegrand_eq_poleTerm_add`,
  `norm_quadIntegrand_le` and `norm_poleTerm_le` (|Im s| ≥ 1 forces s ≠ 1, and
  e^((Re s−1)²/2) ≤ e^(c²/2) on the strip); integrability of the remainder on each line is
  q minus the pole term, with q integrable by `integrable_quadIntegrand` (Re s = c) and
  `integrable_criticalIntegrand` (Re s = 1/2), and the pole term integrable from C14.

## 2026-12-21 · C12 · Residue at one

- Item: C12 was next in checklist order (deps B4, B7, C6, C11 verified). Proved in
  `Farey/Contour.lean` (about 260 added lines, of which about 40 are the docstring), no split.
  Contour.lean now imports `Farey.Poles` (for `regularZeta`) and
  `Mathlib.NumberTheory.LSeries.HurwitzZetaValues` (for `riemannZeta_two`); Gaussian.lean,
  which imports Contour, was unaffected.
- Done: definitions `residueConst` (C_* = e^(1/2)(π²/6) log 2), `quadNumerator`
  (g(s) = e^(s²/2) W(s)/s · ζ(s+1) · regularZeta(s) · D_H(s)² X^s), `poleTerm`
  (C_* X D_H(1)² e^((s−1)²/2)/(s−1)) and `quadRegular` (`dslope` at 1 of g(s) − g(1)e^((s−1)²/2));
  theorems `differentiableAt_quadIntegrand` (q holomorphic at Re s > 0, s ≠ 1, for X > 0; W is
  shown entire as −`dslope` of 2^(1−s) at 1), `residueConst_eq` (C_* = e^(1/2) ζ(2) log 2),
  `residueConst_pos`, `quadNumerator_one` (g(1) = C_* X D_H(1)²), `differentiableOn_quadRegular`
  (remainder holomorphic on all of Re s > 0, via `Complex.differentiableOn_dslope`),
  `quadIntegrand_eq_poleTerm_add` (q = pole term + remainder for s ≠ 1), `quadIntegrand_residue`
  (existence form), `norm_quadIntegrand_le` (|q(s)| ≤ 36 H X^c e^(c²/2) e^(−(Im s)²/2) for X ≥ 1,
  1/2 ≤ Re s ≤ c, |Im s| ≥ 1) and `norm_poleTerm_le` (|pole term| ≤
  C_* X |D_H(1)|² e^((Re s−1)²/2) e^(−(Im s)²/2) for |Im s| ≥ 1). Nothing in the paper needed
  weakening; H may be any natural number.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50809824494
  (failed: `riemannZeta_two` needs `Mathlib.NumberTheory.LSeries.HurwitzZetaValues`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50810458380 (build passed;
  audit failed because a docstring line began with the word "theorem", which audit.sh reads as a
  declaration) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50811130646 (with the theorem
  names in the config, passed).
- Next: C13 (holomorphic strip shift) is now first in checklist order, then C14. For C13, apply
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on [a, b] × [−U, U], let U → ∞ along
  the vertical sides with `MeasureTheory.intervalIntegral_tendsto_integral`, and bound each
  horizontal side by (b − a) sup_{a≤σ≤b} |f(σ ± iU)|. For C7, apply C13 to `quadRegular X H` on
  1/2 ≤ Re s ≤ c (holomorphic on Re s > 0); its horizontal decay follows from
  `quadIntegrand_eq_poleTerm_add`, `norm_quadIntegrand_le` and `norm_poleTerm_le` (|Im s| ≥ 1
  forces s ≠ 1); its integrability on the two lines from `integrable_quadIntegrand`,
  `integrable_criticalIntegrand` and the pole-term integrals of C14.

## 2026-12-21 · C5 · Omitted square and linear term

- Item: C5 was next in checklist order (deps C4, C8, C9, C10 verified). It is the composite of
  C8–C10, so this run added a short combining section to `Farey/Gaussian.lean` (about 65 lines,
  of which about 30 are the docstring), no split, no new imports.
- Done: theorems `smoothV_add_quad_eq` (V*(X) + Q = 2∑_{a≤H} μ(a)B_X(a) + R_H(X) in ℂ for X > 0,
  c > 1, every H, with Q = (2π)⁻¹∫ quadIntegrand on Re s = c and the linear term cast from ℝ),
  `norm_smoothV_add_quad_le` (for X ≥ 1, c > 1, A > 1, H ≥ 1 and |M(n)| ≤ K for n ≤ H:
  ‖V*(X) + Q‖ ≤ 2(log X + 2)K + ‖ζ(A)‖‖ζ(A+1)‖e^(A²/2)X^A H^(2(1−A))/(A−1)², from
  `abs_linear_term_le` and `norm_omittedR_le`) and `norm_smoothV_add_quad_le_max` (K = the
  `Finset.sup'` of |M(n)| over n ∈ range (H+1)). Nothing in the paper needed weakening; no bound
  for M(t) (Vinogradov–Korobov) is formalized, so the max of |M| stays explicit.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50797956813
  (first build, passed) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50798595825 (with the theorem
  names in the config, passed).
- Next: C12 (residue at one) is now first in checklist order; C13, C14 are also ready (see the
  C11 entry for plans). C7 then needs C12–C14; C2 combines C5 and C7.

## 2026-12-21 · C10 · Omitted-square bound

- Item: C10 was next in checklist order (dep C9 verified). Proved in `Farey/Gaussian.lean`
  (about 250 added lines, of which about 35 are the docstring), no split, no new imports.
- Done: theorems `tsum_norm_term_convolution_le` (∑ ‖(f ⍟ g)(n) n^(−s)‖ ≤ product of the two
  weighted ℓ¹ norms, for any s, via Mathlib's `LSeriesHasSum.convolution` at s = 0 applied to the
  absolute values cast to ℂ), `tsum_norm_term_mobiusTail_le` (∑ |E_H(n)| n^(−A) ≤ H^(1−A)/(A−1)
  for A > 1, H ≥ 1, via `AntitoneOn.sum_le_integral` and `integral_rpow`),
  `riemannZeta_ofReal_eq_norm` (ζ(A) = ‖ζ(A)‖ for real A > 1), `tsum_norm_term_omittedCoeff_le`
  (∑ |r_H(n)| n^(−A) ≤ ζ(A+1)ζ(A)(H^(1−A)/(A−1))²) and `norm_omittedR_le` (equation (3.6):
  ‖R_H(X)‖ ≤ ζ(A)ζ(A+1) e^(A²/2) X^A H^(2(1−A))/(A−1)² for X > 0, A > 1, H ≥ 1; the ζ factors
  are written as norms, which `riemannZeta_ofReal_eq_norm` identifies with the real values).
  Nothing in the paper needed weakening; H ≥ 1 is necessary (at H = 0 the bound is false).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50790318922
  (failed: `fun n => ∑ p ∈ n.divisorsAntidiagonal, …` needs the binder type `n : ℕ`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50790904998 (passed) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50791579646 (with the theorem
  names in the config, passed).
- Next: C5 (omitted square and linear term) is now first in checklist order; all its deps
  (C4, C8, C9, C10) are verified. It is a composite item: a short combining theorem in
  `Farey/Gaussian.lean` would state, for X ≥ 1, c > 1, A > 1, H ≥ 1 and |M(n)| ≤ K for n ≤ H,
  that V*(X) + (2π)⁻¹ ∫ quadIntegrand = 2∑ μ(a)B_X(a) + R_H(X) with |2∑ μ(a)B_X(a)| ≤ 2(log X + 2)K
  and |R_H(X)| bounded by (3.6) (from `smoothV_three_term`, `abs_linear_term_le`,
  `norm_omittedR_le`). Otherwise C12–C14 are ready.

## 2026-12-21 · C9 · Three-term splitting

- Item: C9 was next in checklist order (deps C4, C8 verified). Proved in `Farey/Gaussian.lean`
  (about 390 added lines, of which about 50 are the docstring), no split. Gaussian.lean now imports
  `Farey.Contour` (for `mobiusPoly`, `quadIntegrand`) and `Mathlib.NumberTheory.LSeries.Linearity`
  (for `LSeries_sub`); the existing proofs were unaffected.
- Done: definitions `mobiusTail` (E_H = μ·1_{n>H}), `omittedCoeff` (r_H = (1/j) ⍟ 1 ⍟ E_H ⍟ E_H),
  `omittedR` (R_H(X) = ∑ r_H(n) b*(n/X), complex-valued), `linearIntegrand`, `omittedIntegrand`;
  theorems `integrable_perronSeries` (the C4 integrand is integrable whenever the L-series is
  absolutely summable at c > 0; continuity of t ↦ L(a, c+it) via `continuous_tsum`),
  `linearB_eq_contour` (B_X(a) = (2π)⁻¹ ∫ e^(s²/2) W(s)/s ζ(s+1) X^s a^(−s) dt, from C4 with X/a and
  coefficients 1/j, c > 0), `integrable_linearIntegrand`, `linear_term_eq_contour`,
  `lseriesSummable_mobiusTail`, `lseries_mobiusTail` (1/ζ(s) − D_H(s)), `lseriesSummable_omittedCoeff`,
  `lseries_omittedCoeff` (ζ(s+1)ζ(s)(1/ζ(s) − D_H(s))²), `integrable_omittedIntegrand`,
  `hasSum_omittedR`, `omittedR_eq_contour`, `integrable_quadIntegrand` (c > 1) and
  `smoothV_three_term` (V*(X) = 2∑_{a≤H} μ(a)B_X(a) − (2π)⁻¹∫ quadIntegrand + R_H(X) in ℂ, for
  X > 0, c > 1, every H : ℕ). Nothing in the paper needed weakening; H = 0 is allowed.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50779885423
  (failed: `LSeries_sub` needs `Mathlib.NumberTheory.LSeries.Linearity`),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50780410889 (passed) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50781013814 (with the theorem
  names in the config, passed).
- Next: C10 is now first in checklist order. For (3.6), bound ‖r_H(n)‖ by the convolution of the
  absolute values (|1/j|, 1, |E_H| ≤ 1_{n>H}) and sum ‖r_H(n)‖ n^(−A) ≤ ζ(A+1)ζ(A)(∑_{a>H} a^(−A))²
  (the same `LSeries_convolution'` argument with real nonnegative coefficients, or
  `LSeriesSummable` norms via `term_convolution`), then use `smoothB_majorant` with
  b*(n/X) ≤ e^(A²/2) X^A n^(−A) and ∑_{a>H} a^(−A) ≤ H^(1−A)/(A−1) (integral comparison, e.g.
  `sum_Ioo_inv_sq_le`-style or `AntitoneOn.sum_le_integral`). ζ(A), ζ(A+1) for real A > 1 can be
  taken as `riemannZeta` values or as real sums ∑ n^(−A).

## 2026-12-21 · C11 · Critical line (split from C7)

- Item: C7 · Contour shift was next in checklist order. It bundles the residue at s = 1,
  Cauchy's theorem on rectangles with the limit to vertical lines, the horizontal sides, the
  conjugate pairing and the tail bound, well over 250 Lean lines, so it was split: C11 (critical
  line: pairing and tail), C12 (residue at one and decay in the strip), C13 (contour shift for
  holomorphic functions on a strip) and C14 (line integrals of the Gaussian pole
  e^((s−1)²/2)/(s−1), ±π on either side of 1) were appended to group C, added to C7's deps and to
  the Theorem 3.1 and Corollary 5.3 rows of tools/results.json. All four target the new module
  `Farey/Contour.lean`, which imports Mellin and Strip but not Gaussian, so that C7 in
  `Farey/Gaussian.lean` can later import it.
- Done: C11 in `Farey/Contour.lean` (imported in `Farey.lean`). Definitions `mobiusPoly` (D_H),
  `quadWeight`, `quadIntegrand`, `halfPoint` (s_t = 1/2 + it, definitionally
  `contourPoint (1/2) t`), `criticalIntegrand`, `criticalI` (I_{X;H,T} of (3.2)) and
  `criticalTail`; theorems `norm_mobiusPoly_le` (|D_H(s)| ≤ 2√H for Re s ≥ 1/2),
  `norm_quadWeight_half_le` (≤ 48 e^(1/8) H e^(−t²/2) on the line), `norm_criticalIntegrand_le`,
  `quadIntegrand_halfPoint` (q(s_t) = √X · integrand of (3.2)), `criticalIntegrand_neg`
  (conjugate symmetry, via Mathlib's `riemannZeta_conj`), `integrable_criticalIntegrand`,
  `critical_line_pairing` ((2π)⁻¹ ∫ q(s_t) dt = √X (I_{X;H,T} + E_T) for X > 0, any T) and
  `abs_criticalTail_le` (|E_T| ≤ 20 H e^(−T²/2)/T for T > 0). Nothing in the paper needed
  weakening; H may be 0 and T need only be positive.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50769346711
  (first build, passed; one deprecation warning for `continuous_finset_sum`) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50769938815 (renamed to
  `continuous_finsetSum`, with the theorem names in the config, passed).
- Next: C9 is now first in checklist order (see the C8 entry for a plan). For C12, write
  q(s) = g(s)/(s−1) with g(s) = e^(s²/2) W(s)/s · ζ(s+1) `regularZeta`(s) D_H(s)² X^s (Poles.lean),
  so g(1) = e^(1/2) log 2 · ζ(2) D_H(1)² X; take the holomorphic remainder as
  `dslope (fun s => g s − g 1 · e^((s−1)²/2)) 1`. W is entire: (s−1)W(s) = 1 − 2^(1−s), so use
  a removable-singularity argument as in `analyticAt_regularZeta`. For C13, use
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` and
  `intervalIntegral_tendsto_integral`. For C14, for a > 0 write 1/w = ∫₀^∞ e^(−wy) dy, swap by
  Fubini and use `integral_cexp_quadratic` (as in `gauss_line` in Gaussian.lean); the case a < 0
  follows from t ↦ −t (the integrand is odd in a).

## 2026-12-21 · C6 · Zeta in the strip

- Item: C6 was next in checklist order. Proved in the new module `Farey/Strip.lean` (imported
  in `Farey.lean`), no split needed (about 350 lines).
- Done: definition `fractIntegral s` = ∫₁^∞ {x} x^(−s−1) dx and theorems
  `integrableOn_fractIntegrand`, `differentiableAt_fractIntegral` (Re s > 0, via
  `mellin_differentiableAt_of_isBigO_rpow` for the bounded function 1_{x>1}{x} at −s),
  `zeta_eq_fractIntegral` (ζ(s) = s/(s−1) − s·fractIntegral s for Re s > 0, s ≠ 1: Abel summation
  `LSeries_eq_mul_integral` with coefficients 1 for Re s > 1, then the identity theorem on the
  half-plane for `riemannZeta₁` = (s−1)ζ(s)), `norm_fractIntegral_le` (≤ 1/Re s),
  `norm_zeta_div_le` (|ζ(s)/s| ≤ |s−1|⁻¹ + 1/Re s), `norm_zeta_div_le_of_re_eq_half` (|s−1|⁻¹ + 2
  on Re s = 1/2), `norm_zeta_div_le_four`, `norm_zeta_le_of_one_lt_re` (|ζ(s)| ≤ σ/(σ−1) for
  σ = Re s > 1, from the Dirichlet series and the formula at the real point σ),
  `norm_zeta_add_one_le_three` (|ζ(s+1)| ≤ 3 for Re s ≥ 1/2), `norm_zeta_le_mul`
  (|ζ(s)| ≤ |s|(|s−1|⁻¹ + 1/Re s)) and `norm_zeta_le_three_mul` (|ζ(s)| ≤ 3|s| for Re s ≥ 1/2 and
  |Im s| ≥ 1). The growth bound holds on the whole half-plane Re s ≥ 1/2, which is stronger than
  the strip 1/2 ≤ Re s ≤ 2 in the item. Nothing in the paper needed weakening.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50742869294
  (failed: `DifferentiableAt.fun_comp'` takes the point explicitly),
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50743350403 (passed) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50743927904 (with the
  theorem names in the config).
- Next: C7 (contour shift) is now first in checklist order, then C9. For C7, the integrand
  e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)² X^s is holomorphic on 1/2 ≤ Re s ≤ c except at s = 1; use
  `regularZeta` (Poles.lean) to write ζ(s) = regularZeta(s)/(s−1) near 1 for the residue, the
  bounds `norm_zeta_add_one_le_three`, `norm_zeta_le_three_mul` and `norm_multiplierW_le` with
  |e^(s²/2)| = e^((σ²−t²)/2) for the horizontal sides, and `norm_zeta_div_le_four` for the
  vertical tail. If the rectangle-to-strip limit exceeds ~250 lines, split C7 at the end of
  group C (e.g. residue at 1; horizontal sides; tail bound).

## 2026-12-21 · C8 · Linear term (split from C5)

- Item: C5 · Omitted square and linear term was next in checklist order. It bundles the
  three-term splitting of V*(X), the omitted-square bound (3.6) and the linear-term bound, well
  over 250 Lean lines, so it was split: C8 (linear term), C9 (three-term splitting, deps C4 C8)
  and C10 (omitted-square bound (3.6), dep C9) were appended to group C, added to C5's deps and
  to the Theorem 3.1 and Corollary 5.3 rows of tools/results.json.
- Done: C8 appended to `Farey/Gaussian.lean` (new import `Mathlib.NumberTheory.Harmonic.Bounds`):
  definition `linearB X a` (B_X(a) = ∑_j b*(aj/X)/j over all j : ℕ; the j = 0 term is 0) and
  theorems `cutoffB_anti`, `smoothB_nonneg`, `smoothB_anti`, `summable_linearB` (X > 0, a ≥ 1,
  from b*(v) ≤ e^{1/2}/v), `linearB_nonneg`, `linearB_anti` (decreasing on a ≥ 1),
  `linearB_le` (B_X(a) ≤ log X + 2 for X ≥ 1, a ≥ 1) and `abs_linear_term_le` (for X ≥ 1 and
  |M(n)| ≤ K for all n ≤ H: |2∑_{a≤H} μ(a)B_X(a)| ≤ 2(log X + 2)K). Proof of the L + 2 bound:
  exchange sum and Gaussian expectation (`hasSum_integral_of_summable_integral_norm`), bound
  ∑_j b(j/Y)/j ≤ harmonic ⌊Y⌋ ≤ 1 + log Y with log Y = log X + z ≤ log X + e^{z−1}, and
  𝔼[e^{Z−1}] = e^{−1/2} by `mgf_id_gaussianReal`. Abel summation is proved by induction on the
  remainder ∑ x(a)B(a) − S(n)B(n). Nothing in the paper needed weakening; the Vinogradov–Korobov
  bound for M(t) is not formalized (it enters only in C3).
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50734695669
  (first build, passed) and https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50735218300
  (with the theorem names in the config, passed).
- Next: C6 is first in checklist order, then C9. For C9, let D_H = μ·1_{a≤H} and
  E_H = μ·1_{a>H} as sequences; apply `smoothB_series_eq_contour` to the coefficients of
  ζ(s+1)D_H(s) (D_H ⍟ (1/j); show its series equals ∑_{a≤H} μ(a)B_X(a) by splitting the finite
  sum over a, i.e. ∑_n (D_H ⍟ 1/j)(n) b*(n/X) = ∑_{a≤H} μ(a) ∑_j b*(aj/X)/j) and of
  ζ(s+1)ζ(s)E_H(s)² (1/j ⍟ 1 ⍟ E_H ⍟ E_H, summable on Re s = c > 1), use `LSeries_convolution'`
  for the L-series products, then subtract from `smoothV_eq_contour` with `zeta_reciprocal_split`
  (D = LSeries D_H s). Define R_H(X) as that series so that C10 bounds it with
  `smoothB_majorant`.

## 2026-12-21 · C4 · Smoothed Perron formula (split from C2)

- Item: C2 · Truncation error was next in checklist order. It needs the three-term splitting of
  V*(X), the omitted-square bound (3.6), the Abel bound for the linear term, bounds for ζ on
  Re s = 1/2 and a residue contour shift, well over 250 Lean lines, so it was split: C4 (smoothed
  Perron formula), C5 (omitted square and linear term), C6 (zeta in the strip, new module
  `Farey/Strip.lean`) and C7 (contour shift and vertical tail) were appended to group C, added to
  C2's deps and to the Theorem 3.1 and Corollary 5.3 rows of tools/results.json.
- Done: C4 appended to `Farey/Gaussian.lean`: definition `perronWeight c t` (e^{s²/2} W(s)/s at
  s = c + it) and theorems `norm_perronWeight_le` (≤ e^{c²/2} c⁻¹ e^{−t²/2} for c > 0),
  `smoothB_eq_contour` (b*(v) = (2π)⁻¹ ∫ perronWeight c t · v^(−s) dt for v > 0, c > 0),
  `integrable_perronIntegrand` and `smoothB_series_eq_contour` (for X > 0, c > 0 and
  `LSeriesSummable a c`: HasSum of a(n) b*(n/X) over n ≥ 1 to (2π)⁻¹ ∫ perronWeight · LSeries a s ·
  X^s dt). Proof: Fubini over (t, w) as in C1 with `cutoffB (exp w)` in place of `signedV`; the
  w-integral is `mellin_cutoffB` in logarithmic coordinates, the t-integral is
  `integral_cexp_quadratic`, and the sum is exchanged by `hasSum_integral_of_summable_integral_norm`.
  Nothing in the paper needed weakening.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50727820726
  (first build, passed) and https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50728275723
  (with the theorem names in the config).
- Next: C5 and C6 are ready. For C5, apply `smoothB_series_eq_contour` to the coefficients of
  ζ(s+1)D_H(s) (μ(a)·1_{a≤H} convolved with 1/j) and of ζ(s+1)ζ(s)E_H(s)² (E_H = μ·1_{a>H}), using
  Mathlib's `LSeries_convolution'`, and subtract from `smoothV_eq_contour` with
  `zeta_reciprocal_split`; |coefficients| ≤ the convolution of absolute values gives (3.6) with
  `smoothB_majorant`. For C6, this Mathlib has ζ(s) = s/(s−1) − s∫₁^∞{x}x^(−s−1)dx only
  in the real form of `Harmonic/ZetaAsymp.lean` (s > 1): prove it for Re s > 1 by Abel summation and continue by the identity theorem (both sides
  analytic on Re s > 0 minus 1). If either exceeds ~250 lines, split it at the end of group C.

## 2026-12-21 · B11 · Generalized Dirichlet positivity (superseded, not landed)

- Item: B11 was next in checklist order when this run started (03:15 UTC). While it ran, main
  received af0cff2 (B5, B11 and B12 in `Farey/Landau.lean`, via Mathlib's `complexMGF` of a
  positive measure: `sampled_singular_at_abscissa`, `sampled_abscissa_le_of_regular`) and a699ad3
  (C1, C2 lemmas). This run's B11 therefore duplicates a verified item and was not merged.
- What was built (kept on `claude/farey-work`, commit 2b2f6e2, appended to
  `Farey/Positivity.lean`): `gdSeries w u s = ∑ wₙ e^(−s uₙ)` over ℕ with `gdAbscissa`
  (Mathlib-style abscissa of absolute convergence), `hasDerivAt_gdSeries` and
  `iteratedDeriv_gdSeries` (holomorphy and F⁽ᵐ⁾ = (−1)^m ∑ uₙ^m wₙ e^(−s uₙ) right of a point
  of absolute convergence), `gdSeries_singular_at_abscissa` and `gdAbscissa_le_of_regular`.
  All four built and audited with only propext, Classical.choice and Quot.sound:
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50721144388 (the first
  run, 50720707287, failed because `Real.pow_div_factorial_le_exp` takes `x` explicitly) and
  https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50721541941 (with the
  names in the config). If an explicit derivative formula for the sampled series is wanted
  later (for example in D4), these can be cherry-picked from that commit.
- Next: take the first ready item in checklist order from ROADMAP.md once the CI run for
  a699ad3 has refreshed it (D3, E2, E5, F1 and F2 were ready; C1 was just added by a699ad3).

## 2026-12-21 · B9 · Mellin identity

- Item: B9 · Mellin identity was next in checklist order (needs B7 and B8, both verified).
- Done: appended to `Farey/Mellin.lean` (new imports: `ImproperIntegrals`,
  `MeasureTheory.Function.Floor`, `Integral.DominatedConvergence`). New definition `signedV`
  (V(X) = ∑_{1 ≤ j ≤ ⌊X⌋} f(j) b(j/X)) and theorems `hasSum_signedV` (for X > 0 this is the full
  series ∑_{j ≥ 1} f(j) b(j/X)), `signedV_eq_integral` (V(X) = ∫₁² F(⌊X/t⌋) dt for every real X),
  `signedV_eq_zero` (X < 1), `abs_signedV_le` (|V(X)| ≤ X for X ≥ 0), `measurable_cutoffB`,
  `mellinConvergent_cutoffB` (Re s > 0), `measurable_signedV`, `mellinConvergent_signedV`
  (absolute convergence of ∫₀^∞ V(X) X^(−s−1) dX for Re s > 1), `mellin_signedV` and
  `integral_signedV_mul_cpow` (equation (2.3): the integral equals W(s)ζ(s+1)/(sζ(s)) for
  Re s > 1). Proof: termwise, ∫₀^∞ b(j/X) X^(−s−1) dX = j^(−s) W(s)/s from `mellin_cutoffB` with
  `mellin_comp_inv` and `mellin_comp_mul_left`; the interchange uses
  `hasSum_integral_of_summable_integral_norm`, with the norm integrals computed exactly at the
  real point Re s and summed by `summable_norm_fareyf_div_cpow` (B8). Nothing in the paper needed
  weakening; nothing is claimed for Re s ≤ 1.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50707630190
  (first build, failed: a `whnf` timeout when unifying `signedV` with a composite function in
  `measurable_signedV`, fixed by an explicit `funext`/`simp only` equation; `integral_ofReal` does
  not match `Complex.ofReal`, use `integral_complex_ofReal`; the lemma is
  `Complex.norm_natCast_cpow_of_pos`), https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50708240856
  (passed) and https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50708663829
  (with the theorem names in the config, passed).
- Next: B4 · Signed transform is first in checklist order. It asks for the poles of
  W(s)ζ(s+1)/(sζ(s)) at zeta zeros in 0 < Re s < 1, i.e. the meromorphic continuation of (2.3)
  past Re s = 1, which needs Mathlib's `riemannZeta` (differentiable away from 1,
  `riemannZeta_ne_zero_of_one_le_re`) and the order of a zero. A reasonable split: (i) W(s)/s is
  holomorphic on Re s > 0 and nonzero at every zeta zero ρ with 0 < Re ρ < 1 (`re_eq_one_of_multiplierW_eq_zero`
  covers W; s ≠ 0), and ζ(ρ+1) ≠ 0 since Re(ρ+1) > 1; (ii) the right side is meromorphic on
  Re s > 0 with a pole at ρ of the same order as the zero of ζ (use `meromorphicOrderAt`); (iii)
  the statement in the form used by Theorem 4.3: if V(X) ≤ C X^θ then ζ has no zero with
  Re ρ > θ, which also needs B12. If over ~250 lines, split B4 accordingly.

## 2026-12-21 · B8 · Dirichlet series

- Item: B8 · Dirichlet series was next in checklist order (needs only B3).
- Done: appended to `Farey/Mellin.lean` (which now also imports `Farey.Divisor` and
  `Mathlib.NumberTheory.LSeries.Dirichlet`): `fareyf_eq_convolution` (f(n) = ∑_{ab=n} μ(a)/b for
  n ≥ 1, i.e. f = μ ⍟ (1/j) with Mathlib's `LSeries.convolution`), `abscissaOfAbsConv_fareyf_le`
  (abscissa of absolute convergence ≤ 1), `lseriesSummable_fareyf`,
  `summable_norm_fareyf_div_cpow` (absolute convergence for Re s > 1), `lseries_fareyf`,
  `lseriesHasSum_fareyf` and `hasSum_fareyf_div_cpow` (sum ζ(s+1)/ζ(s) for Re s > 1, Mathlib's
  `riemannZeta`). Proof: `sum_moebius_mul_eq_prod` with g = id gives the convolution identity;
  `LSeries_convolution'` multiplies the L-series of μ (1/ζ(s), from
  `LSeries_one_mul_Lseries_moebius`) and of 1/j (ζ(s+1), termwise equal to the L-series of 1 at
  s + 1). Nothing in the paper needed weakening; nothing is claimed for Re s ≤ 1.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50699752457
  (first build, passed) and https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50700142946
  (with the theorem names in the config, passed).
- Next: B9 · Mellin identity is first in checklist order. Define V(X) = ∑_{j ≥ 1} f(j) b(j/X)
  (a finite sum, since b(j/X) = 0 for j ≥ X); prove V(X) = ∫₁² F(X/t) dt, V(X) = 0 for X < 1 and
  |V(X)| ≤ X (from |f| ≤ 1 and 0 ≤ b ≤ 1, b(j/X) = 0 for j ≥ X). For (2.3), write
  ∫₀^∞ V(X) X^(−s−1) dX = ∑ f(j) ∫₀^∞ b(j/X) X^(−s−1) dX; substituting X = j/v gives
  j^(−s) ∫₀^∞ b(v) v^(s−1) dv = j^(−s) W(s)/s (`mellin_cutoffB`), and the interchange is justified
  by `summable_norm_fareyf_div_cpow` with `integral_tsum`/`hasSum_integral_of_summable_integral_norm`
  as in Mathlib's `NumberTheory/LSeries/MellinEqDirichlet.lean`. If over ~250 lines, split B9
  into V's elementary properties and the Mellin identity.

## 2026-12-20 · B10 · Dirichlet series positivity (split from B5)

- Item: B5 · Positivity (Lemma 2.2) was next in checklist order. The paper states it for Mellin
  and generalized Dirichlet transforms of nonnegative measures; covering ordinary Dirichlet
  series, generalized series ∑ wₙ e^(−s uₙ) and Mellin transforms of nonnegative functions is
  well over 250 Lean lines, so it was split: B10 (ordinary Dirichlet series), B11 (generalized
  Dirichlet series, the form used for the sampled transform in Theorem 4.3) and B12 (Mellin
  transforms of nonnegative g, the form applied to C X^θ − V(X) after (2.3)) were appended to
  group B, added to B5's deps and to the Lemma 2.2 and Theorem 4.3 rows of tools/results.json.
- Done: B10 in the new `Farey/Positivity.lean`: `lseries_singular_at_abscissa` (for a ≥ 0 with
  `LSeries.abscissaOfAbsConv a = c`, no function holomorphic on a disk around c agrees with
  `LSeries a` on the part of the disk right of c) and `lseries_abscissa_le_of_regular` (abscissa
  < ⊤ and a holomorphic continuation on an open set containing every real y > θ give abscissa
  ≤ θ). Proof as in the paper: Mathlib's `LSeries_iteratedDeriv` gives the Taylor coefficients
  at c + ε/4, `Complex.hasSum_taylorSeries_on_ball` evaluates at c − ε/4, and
  `summable_prod_of_nonneg` (Tonelli) resums. Nothing in the paper needed weakening; the Lean
  statement uses absolute convergence, which for nonnegative terms is convergence.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50694090118
  (first build, passed) and https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50694438325
  (with the theorem names in the config, passed).
- Next: B8 · Dirichlet series is first in checklist order. For B11, Mathlib has no generalized
  Dirichlet series; one route is to prove that ∑ wₙ e^(−s uₙ) has the power series
  ∑ₘ (s − x₀)^m/m! ∑ₙ wₙ (−uₙ)^m e^(−x₀ uₙ) on a disk (Fubini for absolutely convergent double
  series), match it with the Taylor series of the continuation by uniqueness
  (`HasFPowerSeriesAt.eq_formalMultilinearSeries`), and reuse the Tonelli step of B10. B12 can
  follow the same plan with `MeasureTheory.integral_tsum`/`lintegral_tsum` in place of sums.

## 2026-12-20 · B7 · Cutoff transform (split from B4)

- Item: B4 · Signed transform was next in checklist order. It needs the cutoff b, the multiplier
  W, the Dirichlet series of f, the signed sum V, a sum–integral interchange and the pole
  statement, well over 250 Lean lines, so it was split: B7 (cutoff transform), B8 (Dirichlet
  series ∑ f(j) j^(−s) = ζ(s+1)/ζ(s)) and B9 (Mellin identity (2.3)) were appended to group B,
  added to B4's deps and to the Theorem 4.3 row of tools/results.json. B4 keeps the statement
  about poles at zeta zeros.
- Done: B7 in `Farey/Mellin.lean`: `cutoffB_nonneg`, `cutoffB_eq_one`, `cutoffB_eq_zero`,
  `cutoffB_eq_of_mem`, `cutoffB_le_one`, `mellin_cutoffB`, `multiplierW_eq`, `multiplierW_one`,
  `re_eq_one_of_multiplierW_eq_zero`, `norm_multiplierW_le`. Nothing in the paper needed
  weakening; the Mellin transform is Mathlib's `mellin` of `b` coerced to ℂ.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50689099103
  (on top of 2da524f; the first build of the file, run 50688269813, already passed).
- Incident: main moved during the run (e0950ba..5fe0c25, D6 support in Criterion.lean). The
  first landing, f117d5c, was squashed from a tree based on the older main and undid those
  commits. It was reverted at once in 2da524f, which restores the tree of 5fe0c25 exactly, and
  B7 was reapplied on top. Future runs: before `git reset --soft origin/main`, check that
  origin/main is still the branch's base; if it moved, rebase first.
- Next: B5 · Positivity is now first in checklist order; B8 is ready. For B8, Mathlib's
  `LSeries` API (convolution `LSeries_convolution'`, `LSeries_moebius`, `riemannZeta` as an
  L-series for Re s > 1) should give ζ(s+1)/ζ(s); B9 can follow
  `hasSum_integral_of_summable_integral_norm` as in Mathlib's
  `NumberTheory/LSeries/MellinEqDirichlet.lean`.
