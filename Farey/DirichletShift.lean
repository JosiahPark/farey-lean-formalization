import Farey.DirichletLogDeriv
import Farey.ResidueRect
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# E19–E21, E27 · Good heights, zero sum, the line Re s = 9/20 and the residues for E9

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The proof moves each
contour integral of (6.7) from Re s = 2 to a line left of Re s = 1/2 along heights T_j that stay
≫ 1/log T_j away from the ordinates of the zeros, so that L′/L(s, χ) = O(log² T_j) on the
horizontal segments and the horizontal integrals tend to zero; the residues at the zeros form the
absolutely convergent sum (6.8). Item E9 is split into E19 (these heights), E20 (the sum over
zeros), E21 (the line Re s = 9/20), E22 (the shift for one character) and the assembly E9; E22 is
split further into E27 (the residues of the integrand), E28 (the rectangle identity), E29 (the
horizontal sides) and the limit E22. E19–E22 and E27–E29 are planned for this file and
proved here.

## Proved here (E19)

Let χ be a Dirichlet character modulo N ≥ 1 and ℓ = log(|T| + 2).

* `exists_good_height_of_grh`: under `DirichletGRH` (E12) there is B > 0, depending only on N,
  such that for every χ modulo N and every real T with |T| ≥ 4 some T′ ∈ [T, T + 1] has
  L(σ + iT′, χ) ≠ 0 and |L′/L(σ + iT′, χ)| ≤ Bℓ² for 9/20 ≤ σ ≤ 2.

Proof. The zeros ρ with 0 < Re ρ < 1 and |Im ρ − T′| ≤ 1 lie in the windows of E18
(`exists_zeros_window_of_grh`) at heights T and T + 1, whose union Z has K ≤ 3A₃ℓ points
(log(|T + 1| + 2) ≤ 2ℓ). Each ordinate Im ρ is within distance less than 1/(2K + 2) of at most
one of the K + 2 points T + j/(K + 1), 0 ≤ j ≤ K + 1, namely the one with
j = round((Im ρ − T)(K + 1)); these K values of j miss some j, and T′ = T + j/(K + 1) keeps
distance at least δ = 1/(2K + 2) from every ordinate. E14 (`exists_logDeriv_bound_of_grh`) at
height T′ (|T′| ≥ 3) with this δ gives |L′/L(σ + iT′, χ)| ≤ A log(|T′| + 2)/δ
≤ 2Aℓ · 2(3A₃ + 1)ℓ, using ℓ ≥ 1; so B = 4A(3A₃ + 1).

## Proved here (E20)

Let m_ρ = `analyticOrderNatAt` (L(·, χ)) ρ be the multiplicity of a zero ρ.

* `exists_zero_sum_bound_of_grh`: under `DirichletGRH`, for every χ modulo N ≥ 1 there is
  Z₀ ≥ 0 with ∑_{ρ ∈ S} m_ρ/|ρ(ρ − 1)| ≤ Z₀ for every finite set S of zeros of L(s, χ) with
  0 < Re ρ < 1. Z₀ depends on χ (through the finitely many zeros with |Im ρ| ≤ 3).
* `summable_zero_sum_of_grh`: hence ρ ↦ m_ρ/|ρ(ρ − 1)| is summable over the subtype of all such
  zeros, i.e. the zero sum (6.8) converges absolutely.
* `exists_zero_sum_cpow_bound_of_grh`: for every such finite S and every y > 0,
  |∑_{ρ ∈ S} m_ρ y^(ρ−1)/(ρ(ρ − 1))| ≤ Z₀ y^(−1/2), since |y^(ρ−1)| = y^(−1/2) on Re ρ = 1/2.

Proof. The zeros with |Im ρ| ≤ 3 are zeros s ≠ 1 in the disc |s| ≤ 4, finitely many by E12
(`finite_zeros_LFunction`); their part of the sum is at most the sum over that finite set. For
|Im ρ| > 3 put k = round(Im ρ), so |k| ≥ 3 and |Im ρ − k| ≤ 1/2: ρ lies in the window of E18 at
height k, and |ρ(ρ − 1)| = |ρ||ρ − 1| ≥ (Im ρ)² ≥ k²/4. Splitting S by k and bounding each fiber by
E18 (`exists_zero_count_window_of_grh`, ∑ m_ρ ≤ A log(|k| + 2)) gives at most
4A ∑_{k ∈ ℤ} log(|k| + 2)/k², a convergent series since log(|k| + 2) ≤ 4|k|^(1/2)
(`Real.log_le_rpow_div`) and ∑ |k|^(−3/2) converges (`Real.summable_abs_int_rpow`).

## Proved here (E21)

Let χ be a Dirichlet character modulo N ≥ 1 and s = 9/20 + it (`contourPoint (9 / 20) t`).

* `LFunction_ne_zero_line_of_grh`: under `DirichletGRH`, L(s, χ) ≠ 0 on the line.
* `continuous_logDeriv_line_of_grh`: t ↦ L′/L(s, χ) is continuous on ℝ.
* `exists_logDeriv_line_bound_of_grh`: there is A > 0, depending only on N, with
  |L′/L(s, χ)| ≤ A log(|t| + 2) for every χ modulo N and |t| ≥ 3.
* `exists_logDeriv_line_le_log_of_grh`: for every χ there is C ≥ 0 (depending on χ) with
  |L′/L(s, χ)| ≤ C log(|t| + 2) for every real t.
* `integrable_logDeriv_line_of_grh`: t ↦ L′/L(s, χ)/(s(s − 1)) is integrable on ℝ.
* `integrable_logDeriv_line_integrand_of_grh`: for y > 0, the integrand
  −L′/L(s, χ) y^(s−1)/(s(s − 1)) of E8 is integrable on the line.
* `exists_line_integral_bound_of_grh`: there is V₀ ≥ 0, namely (2π)⁻¹ ∫ |L′/L(s, χ)/(s(s − 1))| dt,
  such that for every y > 0 that integrand is integrable and
  |(2π)⁻¹ ∫ −L′/L(s, χ) y^(s−1)/(s(s − 1)) dt| ≤ V₀ y^(−11/20).

Proof. A zero on the line would have 0 < Re s < 1 and so Re s = 1/2 under GRH. L(·, χ) and its
derivative are holomorphic at s ≠ 1 (E12), so L′/L is continuous on the line. For |t| ≥ 3 the
local formula of E14 (`exists_local_formula_of_grh`, constant A₀) applies at σ = 9/20: every zero
ρ of its window has Re ρ = 1/2, hence |s − ρ| ≥ 1/20 and |∑_{ρ} m_ρ/(s − ρ)| ≤ 20A₀ log(|t| + 2),
so A = 21A₀. On |t| ≤ 3 continuity bounds L′/L on a compact segment, and log(|t| + 2) ≥ log 2.
Since |s − 1| ≥ |s|, |s(s − 1)| ≥ (9/20)² + t², and log(|t| + 2) ≤ 4(1 + |t|)^(1/2) with
(1 + |t|)² ≤ 10((9/20)² + t²) give the integrable majorant 40C(1 + |t|)^(−3/2)
(`integrable_one_add_norm`). Finally |y^(s−1)| = y^(−11/20).

## Proved here (E27)

Let χ be a Dirichlet character modulo N ≥ 1, y > 0 and
g(s) = −L′/L(s, χ) y^(s−1)/(s(s − 1)) (`shiftIntegrand χ y`, the integrand of E8 and E21). Nothing
in E27 assumes GRH.

* `analyticAt_shiftIntegrand`, `differentiableAt_shiftIntegrand`: g is holomorphic at every
  s ≠ 0, 1 with L(s, χ) ≠ 0.
* `shiftIntegrand_eq_residue_add`: at every ρ ≠ 0, 1, with m the order of L(s, χ) at ρ
  (`analyticOrderNatAt`), g(s) = r/(s − ρ) + G(s) for s ≠ ρ near ρ, with
  r = −m y^(ρ−1)/(ρ(ρ − 1)) and G complex differentiable at ρ.
* `shiftIntegrand_eq_residue_add_one_of_ne_one`: for nonprincipal χ, g(s) = r/(s − 1) + G(s) near
  1 with r = −L′/L(1, χ).
* `shiftIntegrand_eq_residue_add_one`: for the principal character χ₀,
  g(s) = r/(s − 1) + 1/(s − 1)² + G(s) near 1 with r = log y − 1 − L₁′/L₁(1), where
  L₁(s) = (s − 1)L(s, χ₀) is Mathlib's `DirichletCharacter.LFunctionTrivChar₁`.

These are the hypotheses of E15 (`rectIntegral_eq_residues`) at the poles of g, in its form
f(s) = r/(s − ρ) + r′/(s − ρ)² + G(s).

Proof. Write v(s) = v(ρ) + (s − ρ) dslope v ρ s; dslope v ρ is analytic at ρ when v is
(`HasFPowerSeriesAt.has_fpower_series_dslope_fslope`). At a zero, −L′/L(s, χ) = −m/(s − ρ) + h(s)
with h holomorphic at ρ (E12, `neg_logDeriv_LFunction_eq_residue_add`) and the kernel
v(s) = y^(s−1)/(s(s − 1)) is holomorphic at ρ, so g = −m v(ρ)/(s − ρ) + (−m dslope v ρ + hv). At
s = 1 put u(s) = y^(s−1)/s, so g(s) = −L′/L(s, χ) u(s)/(s − 1). For nonprincipal χ,
w = −(L′/L) u is holomorphic at 1 (L(1, χ) ≠ 0) and w(1) = r. For χ₀, near 1 L(s, χ₀) ≠ 0 and
−L′/L(s, χ₀) = 1/(s − 1) + h(s) with h = −L₁′/L₁ holomorphic at 1 (E12), u(1) = 1 and
u′(1) = log y − 1, so u(s) = 1 + (s − 1)(log y − 1) + (s − 1)² dslope (dslope u 1) 1 s and
g(s) = u(s)/(s − 1)² + h(s)u(s)/(s − 1).

## Proved here (E28)

Assume `DirichletGRH`, let χ be a Dirichlet character modulo N ≥ 1, y > 0 and g as in E27, and let
T₁ < 0 < T₂ be heights with L(σ + iT_j, χ) ≠ 0 for 9/20 ≤ σ ≤ 2 (as at the good heights of E19).
Let R = `shiftResidueOne χ y` be the residue of g at 1 (E27): log y − 1 − L₁′/L₁(1) for the
principal character and −L′/L(1, χ) otherwise.

* `rectIntegral_shiftIntegrand_of_grh`: the zeros ρ of L(s, χ) with 0 < Re ρ < 1 and
  T₁ < Im ρ < T₂ form a finite set S, all on Re ρ = 1/2, and the boundary integral of g over the
  rectangle [9/20, 2] × [T₁, T₂] (`rectIntegral`) equals 2πi (R − ∑_{ρ∈S} m_ρ y^(ρ−1)/(ρ(ρ − 1))).
* `shiftIntegrand_vertical_sub_of_grh`: equivalently, (2π)⁻¹ ∫_{T₁}^{T₂} g(2 + it) dt −
  (2π)⁻¹ ∫_{T₁}^{T₂} g(9/20 + it) dt = R − ∑_{ρ∈S} m_ρ y^(ρ−1)/(ρ(ρ − 1)) +
  (2πi)⁻¹ (∫_{9/20}^{2} g(x + iT₂) dx − ∫_{9/20}^{2} g(x + iT₁) dx).

Proof. S is finite by E12 (`finite_zeros_LFunction`, the zeros lie in the compact rectangle
[0, 1] × [T₁, T₂]) and lies on Re ρ = 1/2 by GRH, so inside the open rectangle. In the closed
rectangle g is complex differentiable off S ∪ {1} (E27; s ≠ 0 since Re s ≥ 9/20): a zero s there
has 0 < Re s < 1 (no zeros on Re s ≥ 1), hence Re s = 1/2, and Im s ≠ T₁, T₂ by hypothesis, so
s ∈ S. E15 (`rectIntegral_eq_residues`) with the poles of E27 (`shiftIntegrand_eq_residue_add` at
ρ ∈ S; at 1 a simple pole for χ ≠ 1 and a double pole with 1/(s − 1)² for χ₀) gives the identity;
dividing by 2πi gives the second form.

## Proved here (E29)

* `norm_shiftIntegrand_le_of_logDeriv_le`: for y ≥ 1, σ ≤ 2 and T′ ≠ 0, if
  |L′/L(σ + iT′, χ)| ≤ K then |g(σ + iT′)| ≤ K y/T′², since |y^(s−1)| = y^(σ−1) ≤ y and
  |s(s − 1)| ≥ |s||s − 1| ≥ T′².
* `norm_horizontal_integral_le`: for y ≥ 1, |T| ≥ 4 and T′ ∈ [T, T + 1] with
  |L′/L(σ + iT′, χ)| ≤ B log²(|T| + 2) for 9/20 ≤ σ ≤ 2 (as in E19),
  |∫_{9/20}^{2} g(x + iT′) dx| ≤ 4By log²(|T| + 2)/T², using T² ≤ 2T′² and 2 − 9/20 < 2.
* `exists_good_height_horizontal_of_grh`: combined with E19, under `DirichletGRH` there is B > 0,
  depending only on N, such that for every χ modulo N and |T| ≥ 4 some T′ ∈ [T, T + 1] has
  L(σ + iT′, χ) ≠ 0 for 9/20 ≤ σ ≤ 2 and that bound on the horizontal integral for every y ≥ 1.
* `tendsto_log_sq_div_sq`: log²(|T| + 2)/T² → 0 as |T| → ∞ (along `cocompact ℝ`), since
  log(|T| + 2) ≤ 4|T|^(1/2) for |T| ≥ 1; so the horizontal integrals tend to zero along good
  heights.

## Proved here (E22)

* `exists_shift_bound_of_grh`: under `DirichletGRH`, for every character χ modulo N ≥ 1 there is
  C ≥ 0 with |(2π)⁻¹ ∫ g(2 + it) dt − R(y)| ≤ C y^(−1/2) for every y ≥ 1, where g is the
  integrand of E8 and R(y) = `shiftResidueOne χ y` (E28).
* `exists_shift_log_bound_of_grh`: equivalently there are c_χ and C with
  |(2π)⁻¹ ∫ g(2 + it) dt − κ log y − c_χ| ≤ C y^(−1/2) for y ≥ 1, κ = 1 for the principal
  character and 0 otherwise (c_χ = R(1)).

Proof. At good heights T₁(k) ∈ [−k − 4, −k − 3] and T₂(k) ∈ [k + 4, k + 5] (E19, E29), E28 gives
(2π)⁻¹ ∫_{T₁}^{T₂} g(2 + it) dt − (2π)⁻¹ ∫_{T₁}^{T₂} g(9/20 + it) dt = R − Σ_k + H_k with Σ_k the
sum over the zeros between the heights and H_k the horizontal sides. As k → ∞ the vertical
integrals converge (E8, E21; `intervalIntegral_tendsto_integral`) and H_k → 0 (E29), so Σ_k
converges, to a limit of norm at most Z₀ y^(−1/2) because every |Σ_k| is (E20). With
|(2π)⁻¹ ∫ g(9/20 + it) dt| ≤ V₀ y^(−11/20) ≤ V₀ y^(−1/2) (E21), C = Z₀ + V₀.

## Not proved here

E9 (the assembly over the characters of E8) and Theorem 6.1 remain open. Only the statements with `DirichletGRH` as a hypothesis are
conditional. The paper shifts to Re s = 1/4 (or any a < 1/2);
the line Re s = 9/20 is used here because the local formula of E14 is proved for 9/20 ≤ σ ≤ 2.
-/

namespace Farey
noncomputable section
open Complex Set

/-- For |T| ≥ 4 and u ∈ [T, T + 1], |u| ≥ 3. -/
private lemma three_le_abs_of_mem_Icc {T u : ℝ} (hT : 4 ≤ |T|) (hu : u ∈ Icc T (T + 1)) :
    3 ≤ |u| := by
  obtain ⟨h1, h2⟩ := hu
  rcases abs_cases T with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at hT
    linarith [le_abs_self u]
  · rw [h] at hT
    linarith [neg_le_abs u]

/-- For u ∈ [T, T + 1], log(|u| + 2) ≤ 2 log(|T| + 2). -/
private lemma log_abs_add_two_le {T u : ℝ} (hu : u ∈ Icc T (T + 1)) :
    Real.log (|u| + 2) ≤ 2 * Real.log (|T| + 2) := by
  obtain ⟨h1, h2⟩ := hu
  have hT0 := abs_nonneg T
  have hu' : |u| ≤ |T| + 1 :=
    abs_le.mpr ⟨by linarith [neg_abs_le T], by linarith [le_abs_self T]⟩
  have hpos : 0 < |u| + 2 := by positivity
  have hle : |u| + 2 ≤ (|T| + 2) ^ 2 := by nlinarith
  calc Real.log (|u| + 2) ≤ Real.log ((|T| + 2) ^ 2) := Real.log_le_log hpos hle
    _ = 2 * Real.log (|T| + 2) := by rw [Real.log_pow, Nat.cast_ofNat]

/-- 1 ≤ log(|T| + 2) for |T| ≥ 1, since e < 3. -/
private lemma one_le_log_abs_add_two {T : ℝ} (hT : 1 ≤ |T|) : 1 ≤ Real.log (|T| + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_three]

/-- Pigeonhole. For a finite set Z and h : ℂ → ℝ, one of the #Z + 2 points T + j/(#Z + 1),
0 ≤ j ≤ #Z + 1, of [T, T + 1] has distance at least 1/(2(#Z + 1)) from every h(ρ), ρ ∈ Z:
a value h(ρ) closer than that to T + j/(#Z + 1) forces j = round((h(ρ) − T)(#Z + 1)), and these
values of j number at most #Z. -/
private lemma exists_far_point (Z : Finset ℂ) (h : ℂ → ℝ) (T : ℝ) :
    ∃ u ∈ Icc T (T + 1), ∀ ρ ∈ Z, 1 / (2 * ((Z.card : ℝ) + 1)) ≤ |h ρ - u| := by
  have hK : (0 : ℝ) < (Z.card : ℝ) + 1 := by positivity
  have hK0 : (Z.card : ℝ) + 1 ≠ 0 := hK.ne'
  let f : ℂ → ℤ := fun ρ => round ((h ρ - T) * ((Z.card : ℝ) + 1))
  have hcard : (Z.image f).card <
      ((Finset.range (Z.card + 2)).image (fun j : ℕ => (j : ℤ))).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have := Finset.card_image_le (s := Z) (f := f)
    omega
  obtain ⟨e, he, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
  have hjK : (j : ℝ) ≤ (Z.card : ℝ) + 1 := by
    have := Finset.mem_range.mp hj
    have h' : j ≤ Z.card + 1 := by omega
    exact_mod_cast h'
  refine ⟨T + (j : ℝ) / ((Z.card : ℝ) + 1), ⟨?_, ?_⟩, fun ρ hρ => ?_⟩
  · have : 0 ≤ (j : ℝ) / ((Z.card : ℝ) + 1) := by positivity
    linarith
  · have : (j : ℝ) / ((Z.card : ℝ) + 1) ≤ 1 := (div_le_one hK).mpr hjK
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    apply hnot
    refine Finset.mem_image.mpr ⟨ρ, hρ, ?_⟩
    show round ((h ρ - T) * ((Z.card : ℝ) + 1)) = ((j : ℕ) : ℤ)
    have key : (h ρ - T) * ((Z.card : ℝ) + 1) - (j : ℝ) =
        (h ρ - (T + (j : ℝ) / ((Z.card : ℝ) + 1))) * ((Z.card : ℝ) + 1) := by
      rw [show (h ρ - (T + (j : ℝ) / ((Z.card : ℝ) + 1))) * ((Z.card : ℝ) + 1) =
          (h ρ - T) * ((Z.card : ℝ) + 1) - (j : ℝ) / ((Z.card : ℝ) + 1) * ((Z.card : ℝ) + 1)
          by ring, div_mul_cancel₀ _ hK0]
    have hlt' : |h ρ - (T + (j : ℝ) / ((Z.card : ℝ) + 1))| * ((Z.card : ℝ) + 1) < 1 / 2 := by
      have h1 := mul_lt_mul_of_pos_right hlt hK
      have h2 : 1 / (2 * ((Z.card : ℝ) + 1)) * ((Z.card : ℝ) + 1) = 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        ring
      linarith
    have habs : |(h ρ - T) * ((Z.card : ℝ) + 1) - (j : ℝ)| < 1 / 2 := by
      rw [key, abs_mul, abs_of_pos hK]
      exact hlt'
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    rw [round_eq_iff, Set.mem_Ico]
    push_cast
    constructor <;> linarith

/-- E19. Good heights under Dirichlet GRH. There is B > 0, depending only on N, such that for
every character χ modulo N and every real T with |T| ≥ 4 some T′ ∈ [T, T + 1] has
L(σ + iT′, χ) ≠ 0 and |L′/L(σ + iT′, χ)| ≤ B log²(|T| + 2) for 9/20 ≤ σ ≤ 2: T′ keeps distance
at least 1/(2K + 2) from the ordinates of the K = O(log(|T| + 2)) zeros of the windows of E18 at
T and T + 1, and E14 (`exists_logDeriv_bound_of_grh`) applies at height T′. -/
theorem exists_good_height_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ B : ℝ, 0 < B ∧ ∀ (χ : DirichletCharacter ℂ N) (T : ℝ), 4 ≤ |T| →
      ∃ T' ∈ Icc T (T + 1), ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 →
        DirichletCharacter.LFunction χ ((σ : ℂ) + T' * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T' * I) /
            DirichletCharacter.LFunction χ ((σ : ℂ) + T' * I)‖ ≤
          B * Real.log (|T| + 2) ^ 2 := by
  classical
  obtain ⟨A, hA, hD⟩ := exists_logDeriv_bound_of_grh hGRH N
  obtain ⟨A₃, hA₃, hW⟩ := exists_zeros_window_of_grh hGRH N
  refine ⟨4 * A * (3 * A₃ + 1), mul_pos (mul_pos (by norm_num) hA) (by linarith),
    fun χ T hT => ?_⟩
  have hT1 : T + 1 ∈ Icc T (T + 1) := ⟨by linarith, le_refl _⟩
  obtain ⟨Z₀, hZ₀, -, -, hc₀⟩ := hW χ T (by linarith)
  obtain ⟨Z₁, hZ₁, -, -, hc₁⟩ := hW χ (T + 1) (three_le_abs_of_mem_Icc hT hT1)
  have hℓ1 : 1 ≤ Real.log (|T| + 2) := one_le_log_abs_add_two (by linarith)
  have hℓ₁ : Real.log (|T + 1| + 2) ≤ 2 * Real.log (|T| + 2) := log_abs_add_two_le hT1
  have hK : ((Z₀ ∪ Z₁).card : ℝ) ≤ 3 * A₃ * Real.log (|T| + 2) := by
    have h1 : ((Z₀ ∪ Z₁).card : ℝ) ≤ (Z₀.card : ℝ) + Z₁.card := by
      exact_mod_cast Finset.card_union_le Z₀ Z₁
    nlinarith [mul_le_mul_of_nonneg_left hℓ₁ hA₃.le]
  obtain ⟨T', hT', hfar⟩ := exists_far_point (Z₀ ∪ Z₁) Complex.im T
  have hK0 : (0 : ℝ) ≤ ((Z₀ ∪ Z₁).card : ℝ) := Nat.cast_nonneg _
  have hδ : (0 : ℝ) < 1 / (2 * (((Z₀ ∪ Z₁).card : ℝ) + 1)) := by positivity
  have hδ1 : 1 / (2 * (((Z₀ ∪ Z₁).card : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hgap : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im - T'| ≤ 1 →
      DirichletCharacter.LFunction χ ρ = 0 →
        1 / (2 * (((Z₀ ∪ Z₁).card : ℝ) + 1)) ≤ |ρ.im - T'| := by
    intro ρ h0 h1 him hz
    obtain ⟨hT'1, hT'2⟩ := hT'
    obtain ⟨him1, him2⟩ := abs_le.mp him
    refine hfar ρ ?_
    rcases le_or_gt ρ.im (T + 1) with hle | hgt
    · exact Finset.mem_union_left _
        ((hZ₀ ρ).mpr ⟨h0, h1, abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩)
    · exact Finset.mem_union_right _
        ((hZ₁ ρ).mpr ⟨h0, h1, abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩)
  refine ⟨T', hT', fun σ hσ1 hσ2 => ?_⟩
  obtain ⟨hne, hbound⟩ :=
    hD χ T' (three_le_abs_of_mem_Icc hT hT') _ hδ hδ1 hgap σ hσ1 hσ2
  refine ⟨hne, hbound.trans ?_⟩
  have hℓ' : Real.log (|T'| + 2) ≤ 2 * Real.log (|T| + 2) := log_abs_add_two_le hT'
  rw [div_div_eq_mul_div, div_one]
  have h1 : A * Real.log (|T'| + 2) ≤ A * (2 * Real.log (|T| + 2)) :=
    mul_le_mul_of_nonneg_left hℓ' hA.le
  have h2 : 2 * (((Z₀ ∪ Z₁).card : ℝ) + 1) ≤
      2 * ((3 * A₃ + 1) * Real.log (|T| + 2)) := by
    nlinarith
  calc A * Real.log (|T'| + 2) * (2 * (((Z₀ ∪ Z₁).card : ℝ) + 1))
      ≤ A * (2 * Real.log (|T| + 2)) * (2 * ((3 * A₃ + 1) * Real.log (|T| + 2))) :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg hA.le (by linarith))
    _ = 4 * A * (3 * A₃ + 1) * Real.log (|T| + 2) ^ 2 := by ring

/-! ## E20 · The sum over zeros -/

/-- log(x + 2) ≤ 4 x^(1/2) for x ≥ 1: log(x + 2) ≤ log 3 + log x, log 3 ≤ 2, and
log x ≤ 2 x^(1/2) (`Real.log_le_rpow_div`). -/
private lemma log_add_two_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log (x + 2) ≤ 4 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x + 2) ≤ Real.log (3 * x) := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (3 * x) = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hx0.le (by norm_num)
  have h5 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h6 : x ^ (1 / 2 : ℝ) / (1 / 2) = 2 * x ^ (1 / 2 : ℝ) := by ring
  linarith

/-- The weights log(|k| + 2)/k², k ∈ ℤ, are nonnegative. -/
private lemma log_div_sq_nonneg (k : ℤ) : 0 ≤ Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2 :=
  div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (k : ℝ)])) (sq_nonneg _)

/-- The weights log(|k| + 2)/k² are summable over ℤ (the term k = 0 is 0): for k ≠ 0 they are at
most 4|k|^(−3/2). -/
private lemma summable_log_div_sq :
    Summable fun k : ℤ => Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => log_div_sq_nonneg k) (fun k => ?_)
    ((Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)).mul_left 4)
  show Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2 ≤ 4 * |(k : ℝ)| ^ (-(3 / 2 : ℝ))
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : ((0 : ℤ) : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, div_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hx : (1 : ℝ) ≤ |(k : ℝ)| := by
      have h := Int.one_le_abs hk
      exact_mod_cast h
    have hx0 : 0 < |(k : ℝ)| := by linarith
    have hpow : |(k : ℝ)| ^ (-(3 / 2 : ℝ)) = |(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2 := by
      rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub hx0, Real.rpow_two]
    rw [← sq_abs (k : ℝ), hpow, ← mul_div_assoc]
    gcongr
    exact log_add_two_le_rpow hx

/-- If |γ| > 3, the nearest integer k = round γ has |k| ≥ 3. -/
private lemma three_le_abs_round {γ : ℝ} (h : 3 < |γ|) : (3 : ℝ) ≤ |((round γ : ℤ) : ℝ)| := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_sub_round γ)
  rcases lt_abs.mp h with h' | h'
  · have hk : (2 : ℝ) < ((round γ : ℤ) : ℝ) := by linarith
    have hk' : (2 : ℤ) < round γ := by exact_mod_cast hk
    have hk'' : (3 : ℝ) ≤ ((round γ : ℤ) : ℝ) := by
      have h3 : (3 : ℤ) ≤ round γ := by omega
      exact_mod_cast h3
    exact hk''.trans (le_abs_self _)
  · have hk : ((round γ : ℤ) : ℝ) < -2 := by linarith
    have hk' : round γ < (-2 : ℤ) := by exact_mod_cast hk
    have hk'' : ((round γ : ℤ) : ℝ) ≤ -3 := by
      have h3 : round γ ≤ (-3 : ℤ) := by omega
      exact_mod_cast h3
    linarith [neg_le_abs ((round γ : ℤ) : ℝ)]

/-- The zeros above height 3. Suppose every finite set of zeros ρ with 0 < Re ρ < 1 and
|Im ρ − t| ≤ 1, |t| ≥ 3, carries at most A log(|t| + 2) zeros counted with multiplicity (E18).
Then a finite set T of zeros with 0 < Re ρ < 1 and |Im ρ| > 3 has
∑_{ρ ∈ T} m_ρ/|ρ(ρ − 1)| ≤ 4A ∑_{k ∈ ℤ} log(|k| + 2)/k²: split T by k = round(Im ρ), so
|k| ≥ 3, every ρ with this k lies in the window at k, and |ρ(ρ − 1)| ≥ (Im ρ)² ≥ k²/4. -/
private lemma sum_high_zeros_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {A : ℝ}
    (hA : 0 < A)
    (hcount : ∀ t : ℝ, 3 ≤ |t| → ∀ S : Finset ℂ, (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im - t| ≤ 1 ∧ DirichletCharacter.LFunction χ ρ = 0) →
      (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        A * Real.log (|t| + 2))
    (T : Finset ℂ) (hT : ∀ ρ ∈ T, 0 < ρ.re ∧ ρ.re < 1 ∧ 3 < |ρ.im| ∧
      DirichletCharacter.LFunction χ ρ = 0) :
    (∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖) ≤
      4 * A * ∑' k : ℤ, Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2 := by
  have hmaps : ∀ ρ ∈ T, round ρ.im ∈ T.image (fun ρ : ℂ => round ρ.im) :=
    fun ρ hρ => Finset.mem_image_of_mem _ hρ
  calc (∑ ρ ∈ T, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖)
      = ∑ j ∈ T.image (fun ρ : ℂ => round ρ.im), ∑ ρ ∈ T.filter (fun ρ => round ρ.im = j),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ T.image (fun ρ : ℂ => round ρ.im),
          4 * A * (Real.log (|(j : ℝ)| + 2) / (j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨ρ₀, hρ₀, hj₀⟩ := Finset.mem_image.mp hj
        have hj₀' : round ρ₀.im = j := hj₀
        have hj3 : (3 : ℝ) ≤ |(j : ℝ)| := by
          have h := three_le_abs_round (hT ρ₀ hρ₀).2.2.1
          rwa [hj₀'] at h
        have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := by
          have h : (0 : ℝ) < |(j : ℝ)| := by linarith
          rw [← sq_abs]
          exact pow_pos h 2
        have hnear : ∀ ρ ∈ T.filter (fun ρ => round ρ.im = j), |ρ.im - j| ≤ 1 / 2 := by
          intro ρ hρ
          have hρj : round ρ.im = j := (Finset.mem_filter.mp hρ).2
          rw [← hρj]
          exact abs_sub_round ρ.im
        have hwin := hcount j hj3 (T.filter (fun ρ => round ρ.im = j)) fun ρ hρ => by
          obtain ⟨h0, h1, -, hz⟩ := hT ρ (Finset.mem_filter.mp hρ).1
          exact ⟨h0, h1, (hnear ρ hρ).trans (by norm_num), hz⟩
        have hterm : ∀ ρ ∈ T.filter (fun ρ => round ρ.im = j),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖ ≤
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (4 / (j : ℝ) ^ 2) := by
          intro ρ hρ
          have h1 := Complex.abs_im_le_norm ρ
          have h2 := Complex.abs_im_le_norm (ρ - 1)
          rw [Complex.sub_im, Complex.one_im, sub_zero] at h2
          have h3 := hnear ρ hρ
          have h4 : |(j : ℝ)| / 2 ≤ |ρ.im| := by
            have h := abs_sub_abs_le_abs_sub (j : ℝ) ρ.im
            rw [abs_sub_comm] at h
            linarith
          have h5 : (j : ℝ) ^ 2 / 4 ≤ ‖ρ * (ρ - 1)‖ := by
            rw [norm_mul]
            calc (j : ℝ) ^ 2 / 4 = |(j : ℝ)| / 2 * (|(j : ℝ)| / 2) := by
                  rw [← sq_abs (j : ℝ)]
                  ring
              _ ≤ |ρ.im| * |ρ.im| := mul_le_mul h4 h4 (by positivity) (abs_nonneg _)
              _ ≤ ‖ρ‖ * ‖ρ - 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖
              ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) /
                  ((j : ℝ) ^ 2 / 4) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (div_pos hj2 (by norm_num)) h5
            _ = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                  (4 / (j : ℝ) ^ 2) := by
                rw [div_div_eq_mul_div, mul_div_assoc]
        calc (∑ ρ ∈ T.filter (fun ρ => round ρ.im = j),
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖)
            ≤ ∑ ρ ∈ T.filter (fun ρ => round ρ.im = j),
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) *
                (4 / (j : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = (∑ ρ ∈ T.filter (fun ρ => round ρ.im = j),
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) *
                (4 / (j : ℝ) ^ 2) := by
              rw [Finset.sum_mul]
          _ ≤ A * Real.log (|(j : ℝ)| + 2) * (4 / (j : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hwin (div_nonneg (by norm_num) (sq_nonneg _))
          _ = 4 * A * (Real.log (|(j : ℝ)| + 2) / (j : ℝ) ^ 2) := by ring
    _ = 4 * A * ∑ j ∈ T.image (fun ρ : ℂ => round ρ.im),
          Real.log (|(j : ℝ)| + 2) / (j : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 4 * A * ∑' k : ℤ, Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum _ (fun k _ => log_div_sq_nonneg k) summable_log_div_sq)
          (by linarith)

/-- E20. The sum over zeros under Dirichlet GRH. For every character χ modulo N ≥ 1 there is
Z₀ ≥ 0 such that ∑_{ρ ∈ S} m_ρ/|ρ(ρ − 1)| ≤ Z₀, m_ρ = `analyticOrderNatAt`, for every finite set
S of zeros ρ of L(s, χ) with 0 < Re ρ < 1. The zeros with |Im ρ| ≤ 3 form a finite set (E12); a
zero with |Im ρ| > 3 lies in the window of E18 at k = round(Im ρ), |k| ≥ 3, where
|ρ(ρ − 1)| ≥ k²/4, and ∑_k log(|k| + 2)/k² converges. -/
theorem exists_zero_sum_bound_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ Z₀ : ℝ, 0 ≤ Z₀ ∧ ∀ S : Finset ℂ, (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧
        DirichletCharacter.LFunction χ ρ = 0) →
      (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) /
          ‖ρ * (ρ - 1)‖) ≤ Z₀ := by
  classical
  obtain ⟨A, hA, hcount⟩ := exists_zero_count_window_of_grh hGRH N
  have hfin : {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 3 ∧
      DirichletCharacter.LFunction χ ρ = 0}.Finite := by
    refine (finite_zeros_LFunction χ (isCompact_closedBall (0 : ℂ) 4)).subset ?_
    intro ρ hρ
    obtain ⟨h0, h1, him, hz⟩ := hρ
    refine ⟨?_, fun h => ?_, hz⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_
      have h2 : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [h, Complex.one_re] at h1
      exact lt_irrefl _ h1
  have hterm : ∀ ρ : ℂ,
      0 ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖ :=
    fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hC : 0 ≤ ∑' k : ℤ, Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2 :=
    tsum_nonneg log_div_sq_nonneg
  refine ⟨(∑ ρ ∈ hfin.toFinset,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖) +
      4 * A * ∑' k : ℤ, Real.log (|(k : ℝ)| + 2) / (k : ℝ) ^ 2,
    add_nonneg (Finset.sum_nonneg fun ρ _ => hterm ρ) (mul_nonneg (by linarith) hC),
    fun S hS => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => |ρ.im| ≤ 3)]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_)
    (fun ρ _ _ => hterm ρ)) (sum_high_zeros_le χ hA (hcount χ) _ fun ρ hρ => ?_)
  · obtain ⟨hρS, hle⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h0, h1, hz⟩ := hS ρ hρS
    exact hfin.mem_toFinset.mpr ⟨h0, h1, hle, hz⟩
  · obtain ⟨hρS, hlt⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h0, h1, hz⟩ := hS ρ hρS
    exact ⟨h0, h1, not_le.mp hlt, hz⟩

/-- E20. Under Dirichlet GRH the zero sum (6.8) converges absolutely: for every character χ
modulo N ≥ 1, ρ ↦ m_ρ/|ρ(ρ − 1)| is summable over the zeros ρ of L(s, χ) with 0 < Re ρ < 1,
since its finite partial sums are bounded (`exists_zero_sum_bound_of_grh`). -/
theorem summable_zero_sum_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    Summable fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction χ ρ = 0} =>
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) (ρ : ℂ) : ℝ) /
        ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ := by
  obtain ⟨Z₀, -, hb⟩ := exists_zero_sum_bound_of_grh hGRH χ
  refine summable_of_sum_le (c := Z₀)
    (fun ρ => div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun u => ?_
  have h := hb (u.map (Function.Embedding.subtype _)) fun ρ hρ => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hρ
    exact x.2
  rw [Finset.sum_map] at h
  exact h

/-- E20. Under Dirichlet GRH, for every character χ modulo N ≥ 1 there is Z₀ ≥ 0 such that for
every finite set S of zeros ρ of L(s, χ) with 0 < Re ρ < 1 and every y > 0,
|∑_{ρ ∈ S} m_ρ y^(ρ−1)/(ρ(ρ − 1))| ≤ Z₀ y^(−1/2): each such zero has Re ρ = 1/2, so
|y^(ρ−1)| = y^(−1/2), and `exists_zero_sum_bound_of_grh` bounds the rest. -/
theorem exists_zero_sum_cpow_bound_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ Z₀ : ℝ, 0 ≤ Z₀ ∧ ∀ S : Finset ℂ, (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧
        DirichletCharacter.LFunction χ ρ = 0) → ∀ y : ℝ, 0 < y →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (y : ℂ) ^ (ρ - 1) / (ρ * (ρ - 1))‖ ≤ Z₀ * y ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Z₀, hZ₀, hb⟩ := exists_zero_sum_bound_of_grh hGRH χ
  refine ⟨Z₀, hZ₀, fun S hS y hy => ?_⟩
  have hterm : ∀ ρ ∈ S, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
      (y : ℂ) ^ (ρ - 1) / (ρ * (ρ - 1))‖ =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ * (ρ - 1)‖ *
        y ^ (-(1 / 2 : ℝ)) := by
    intro ρ hρ
    obtain ⟨h0, h1, hz⟩ := hS ρ hρ
    have hre : (ρ - 1).re = -(1 / 2 : ℝ) := by
      rw [Complex.sub_re, Complex.one_re, hGRH N χ ρ h0 h1 hz]
      norm_num
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hy, hre]
    ring
  calc ‖∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (y : ℂ) ^ (ρ - 1) / (ρ * (ρ - 1))‖
      ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
          (y : ℂ) ^ (ρ - 1) / (ρ * (ρ - 1))‖ := norm_sum_le _ _
    _ = (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) /
          ‖ρ * (ρ - 1)‖) * y ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_mul]
    _ ≤ Z₀ * y ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hb S hS) (Real.rpow_nonneg hy.le _)

/-! ## E21 · The line Re s = 9/20 -/

open MeasureTheory

/-- The real part of c + it. -/
private lemma line_re' (c t : ℝ) : (contourPoint c t).re = c := by
  simp [contourPoint]

/-- The real part of 9/20 + it. -/
private lemma line_re (t : ℝ) : (contourPoint (9 / 20) t).re = 9 / 20 :=
  line_re' _ _

/-- 9/20 + it ≠ 1. -/
private lemma line_ne_one (t : ℝ) : contourPoint (9 / 20) t ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  rw [line_re, Complex.one_re] at h'
  norm_num at h'

/-- s(s − 1) ≠ 0 for s = 9/20 + it. -/
private lemma line_denom_ne_zero (t : ℝ) :
    contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1) ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have h' := congrArg Complex.re h
    rw [line_re, Complex.zero_re] at h'
    norm_num at h'
  · have h' := congrArg Complex.re h
    rw [Complex.sub_re, line_re, Complex.one_re, Complex.zero_re] at h'
    norm_num at h'

/-- t ↦ 9/20 + it is continuous. -/
private lemma continuous_line : Continuous (fun t : ℝ => contourPoint (9 / 20) t) := by
  unfold contourPoint
  fun_prop

/-- |s(s − 1)| ≥ |s|² = (9/20)² + t² for s = 9/20 + it, since |s − 1| ≥ |s| when Re s ≤ 1/2. -/
private lemma line_norm_mul_ge (t : ℝ) :
    (9 / 20 : ℝ) ^ 2 + t ^ 2 ≤ ‖contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)‖ := by
  have h1 : ‖contourPoint (9 / 20) t‖ ^ 2 = (9 / 20 : ℝ) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, contourPoint, Complex.normSq_add_mul_I]
  have h2 : ‖contourPoint (9 / 20) t - 1‖ ^ 2 = (-(11 / 20) : ℝ) ^ 2 + t ^ 2 := by
    have hw : contourPoint (9 / 20) t - 1 = ((-(11 / 20) : ℝ) : ℂ) + t * Complex.I := by
      rw [contourPoint]
      push_cast
      ring
    rw [Complex.sq_norm, hw, Complex.normSq_add_mul_I]
  have hle : ‖contourPoint (9 / 20) t‖ ≤ ‖contourPoint (9 / 20) t - 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by
      rw [h1, h2]
      nlinarith)
  rw [norm_mul, ← h1, sq]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- log(|t| + 2)/((9/20)² + t²) ≤ 40 (1 + |t|)^(−3/2) for every real t: log(|t| + 2) ≤
4 (1 + |t|)^(1/2) and (1 + |t|)² ≤ 10 ((9/20)² + t²). -/
private lemma log_div_line_le (t : ℝ) :
    Real.log (|t| + 2) / ((9 / 20 : ℝ) ^ 2 + t ^ 2) ≤ 40 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have hx : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hx0 : 0 < 1 + |t| := by linarith
  have hlog : Real.log (|t| + 2) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log (|t| + 2) ≤ Real.log (1 + |t| + 2) :=
      Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
    exact h1.trans (log_add_two_le_rpow hx)
  have hden : (1 + |t|) ^ 2 ≤ 10 * ((9 / 20 : ℝ) ^ 2 + t ^ 2) := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1), sq_nonneg t, abs_nonneg t]
  have hpos : 0 < (9 / 20 : ℝ) ^ 2 + t ^ 2 := by positivity
  have hsq : 0 < (1 + |t|) ^ 2 := by positivity
  have hpow : (1 + |t|) ^ (-(3 / 2 : ℝ)) = (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 := by
    rw [show (-(3 / 2 : ℝ)) = 1 / 2 - 2 by norm_num, Real.rpow_sub hx0, Real.rpow_two]
  rw [hpow, div_le_iff₀ hpos]
  have hr : 0 ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _)) hsq.le
  calc Real.log (|t| + 2) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := hlog
    _ = 4 * (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 * (1 + |t|) ^ 2 :=
        (div_mul_cancel₀ _ hsq.ne').symm
    _ ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 * (10 * ((9 / 20 : ℝ) ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left hden hr
    _ = 40 * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) * ((9 / 20 : ℝ) ^ 2 + t ^ 2) := by ring

/-- E21. Under Dirichlet GRH, L(s, χ) ≠ 0 on the line Re s = 9/20, for every character χ modulo
N ≥ 1: a zero s there has 0 < Re s < 1, so Re s = 1/2, which is false. -/
theorem LFunction_ne_zero_line_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (t : ℝ) :
    DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) ≠ 0 := by
  intro h
  have h1 := hGRH N χ _ (by rw [line_re]; norm_num) (by rw [line_re]; norm_num) h
  rw [line_re] at h1
  norm_num at h1

/-- E21. Under Dirichlet GRH, t ↦ L′/L(9/20 + it, χ) is continuous on ℝ for every character χ
modulo N ≥ 1: L(·, χ) is holomorphic at s ≠ 1 (E12), hence so is its derivative, and L does not
vanish on the line. -/
theorem continuous_logDeriv_line_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    Continuous (fun t : ℝ => deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
      DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hA := analyticAt_LFunction χ (Or.inr (line_ne_one t))
  have hc : ContinuousAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) (contourPoint (9 / 20) t) :=
    hA.deriv.continuousAt.div₀ hA.continuousAt (LFunction_ne_zero_line_of_grh hGRH χ t)
  exact hc.comp continuous_line.continuousAt

/-- E21. Under Dirichlet GRH there is A > 0, depending only on N, such that for every character
χ modulo N and every |t| ≥ 3, |L′/L(9/20 + it, χ)| ≤ A log(|t| + 2). In the local formula of E14
(`exists_local_formula_of_grh`, constant A₀) every zero ρ of the window has Re ρ = 1/2, so
|9/20 + it − ρ| ≥ 1/20 and the window sum is at most 20A₀ log(|t| + 2); A = 21A₀. -/
theorem exists_logDeriv_line_bound_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 3 ≤ |t| →
      ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)‖ ≤
        A * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hF⟩ := exists_local_formula_of_grh hGRH N
  refine ⟨21 * A, by linarith, fun χ t ht => ?_⟩
  obtain ⟨Z, -, hhalf, hsum, hloc⟩ := hF χ t ht
  have hne := LFunction_ne_zero_line_of_grh hGRH χ t
  have h1 : ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
        DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) -
      ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
        (contourPoint (9 / 20) t - ρ)‖ ≤ A * Real.log (|t| + 2) :=
    hloc (9 / 20) le_rfl (by norm_num) hne
  have habs : |(9 / 20 : ℝ) - 1 / 2| = 1 / 20 := by
    rw [abs_of_neg (by norm_num)]
    norm_num
  have hfar : ∀ ρ ∈ Z, (1 / 20 : ℝ) ≤ ‖contourPoint (9 / 20) t - ρ‖ := by
    intro ρ hρ
    have h := Complex.abs_re_le_norm (contourPoint (9 / 20) t - ρ)
    rw [Complex.sub_re, line_re, hhalf ρ hρ, habs] at h
    exact h
  have hsumZ : ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
      (contourPoint (9 / 20) t - ρ)‖ ≤ 20 * (A * Real.log (|t| + 2)) := by
    calc ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
          (contourPoint (9 / 20) t - ρ)‖
        ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
          (contourPoint (9 / 20) t - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, 20 * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hd := hfar ρ hρ
          have hm : (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
            Nat.cast_nonneg _
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
          nlinarith
      _ = 20 * ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 20 * (A * Real.log (|t| + 2)) := by linarith
  have htri := norm_le_norm_add_norm_sub'
    (deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
      DirichletCharacter.LFunction χ (contourPoint (9 / 20) t))
    (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
      (contourPoint (9 / 20) t - ρ))
  linarith

/-- E21. Under Dirichlet GRH, for every character χ modulo N ≥ 1 there is C ≥ 0 with
|L′/L(9/20 + it, χ)| ≤ C log(|t| + 2) for every real t: for |t| ≥ 3 by
`exists_logDeriv_line_bound_of_grh`, and on the compact segment |t| ≤ 3 by continuity
(`continuous_logDeriv_line_of_grh`), using log(|t| + 2) ≥ log 2 > 0. C depends on χ. -/
theorem exists_logDeriv_line_le_log_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)‖ ≤
        C * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hB⟩ := exists_logDeriv_line_bound_of_grh hGRH N
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (continuous_logDeriv_line_of_grh hGRH χ).continuousOn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ max M 0 / Real.log 2 := div_nonneg (le_max_right _ _) hlog2.le
  refine ⟨max A (max M 0 / Real.log 2), le_max_of_le_left hA.le, fun t => ?_⟩
  have hℓ2 : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hℓ : 0 ≤ Real.log (|t| + 2) := hlog2.le.trans hℓ2
  rcases le_or_gt 3 |t| with ht | ht
  · exact (hB χ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ)
  · have hmem : t ∈ Icc (-3 : ℝ) 3 := by
      obtain ⟨h1, h2⟩ := abs_lt.mp ht
      exact ⟨h1.le, h2.le⟩
    have h1 : ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
        DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)‖ ≤ max M 0 :=
      (hM t hmem).trans (le_max_left _ _)
    have h2 : max M 0 / Real.log 2 * Real.log 2 ≤
        max A (max M 0 / Real.log 2) * Real.log (|t| + 2) :=
      mul_le_mul (le_max_right _ _) hℓ2 hlog2.le (hK.trans (le_max_right _ _))
    rw [div_mul_cancel₀ _ hlog2.ne'] at h2
    exact h1.trans h2

/-- E21. Under Dirichlet GRH, for every character χ modulo N ≥ 1, t ↦ L′/L(s, χ)/(s(s − 1)) with
s = 9/20 + it is integrable on ℝ: it is continuous, and by `exists_logDeriv_line_le_log_of_grh`
and |s(s − 1)| ≥ |s|² = (9/20)² + t² its norm is at most 40C(1 + |t|)^(−3/2), which is
integrable (`integrable_one_add_norm`). -/
theorem integrable_logDeriv_line_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    Integrable (fun t : ℝ => deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
        DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) /
      (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1))) := by
  obtain ⟨C, hC, hb⟩ := exists_logDeriv_line_le_log_of_grh hGRH χ
  have hint : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
  have hcont : Continuous (fun t : ℝ =>
      deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) /
        (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1))) :=
    (continuous_logDeriv_line_of_grh hGRH χ).div₀
      (continuous_line.mul (continuous_line.sub continuous_const)) line_denom_ne_zero
  have hnorm : ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) /
        (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1))‖ ≤
      40 * C * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
    intro t
    have hpos : 0 < (9 / 20 : ℝ) ^ 2 + t ^ 2 := by positivity
    have hℓ : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    rw [norm_div, Real.norm_eq_abs]
    calc ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
            DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)‖ /
          ‖contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)‖
        ≤ C * Real.log (|t| + 2) / ((9 / 20 : ℝ) ^ 2 + t ^ 2) :=
          div_le_div₀ (mul_nonneg hC hℓ) (hb t) hpos (line_norm_mul_ge t)
      _ = C * (Real.log (|t| + 2) / ((9 / 20 : ℝ) ^ 2 + t ^ 2)) := by ring
      _ ≤ C * (40 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (log_div_line_le t) hC
      _ = 40 * C * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by ring
  exact (hint.const_mul (40 * C)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hnorm)

/-- On s = 9/20 + it, |−L′/L(s, χ) y^(s−1)/(s(s − 1))| = |L′/L(s, χ)/(s(s − 1))| y^(−11/20) for
y > 0. -/
private lemma line_integrand_norm_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {y : ℝ}
    (hy : 0 < y) (t : ℝ) :
    ‖-(deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) *
        ((y : ℂ) ^ (contourPoint (9 / 20) t - 1) /
          (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)))‖ =
      ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) /
        (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1))‖ * y ^ (-(11 / 20 : ℝ)) := by
  have hre : (contourPoint (9 / 20) t - 1).re = -(11 / 20 : ℝ) := by
    rw [Complex.sub_re, line_re, Complex.one_re]
    norm_num
  simp only [norm_mul, norm_neg, norm_div]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hre]
  ring

/-- E21. Under Dirichlet GRH, for every character χ modulo N ≥ 1 and every y > 0 the integrand
−L′/L(s, χ) y^(s−1)/(s(s − 1)) of the contour integrals of E8 is integrable on the line
s = 9/20 + it: its norm is y^(−11/20) times that of `integrable_logDeriv_line_of_grh`. -/
theorem integrable_logDeriv_line_integrand_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      -(deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) *
        ((y : ℂ) ^ (contourPoint (9 / 20) t - 1) /
          (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)))) := by
  have hcont : Continuous (fun t : ℝ =>
      -(deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) *
        ((y : ℂ) ^ (contourPoint (9 / 20) t - 1) /
          (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)))) :=
    (continuous_logDeriv_line_of_grh hGRH χ).neg.mul
      (((continuous_line.sub continuous_const).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).div₀
        (continuous_line.mul (continuous_line.sub continuous_const)) line_denom_ne_zero)
  have hnorm : ∀ t : ℝ,
      ‖-(deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) *
        ((y : ℂ) ^ (contourPoint (9 / 20) t - 1) /
          (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)))‖ ≤
      ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) /
        (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1))‖ * y ^ (-(11 / 20 : ℝ)) :=
    fun t => (line_integrand_norm_eq χ hy t).le
  exact ((integrable_logDeriv_line_of_grh hGRH χ).norm.mul_const _).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)

/-- E21. Under Dirichlet GRH, for every character χ modulo N ≥ 1 there is V₀ ≥ 0, namely (2π)⁻¹
times the integral of |L′/L(s, χ)/(s(s − 1))| over the line s = 9/20 + it, such that for every
y > 0 the integrand −L′/L(s, χ) y^(s−1)/(s(s − 1)) is integrable on the line and the vertical
integral on Re s = 9/20 satisfies |(2π)⁻¹ ∫ −L′/L(s, χ) y^(s−1)/(s(s − 1)) dt| ≤ V₀ y^(−11/20),
since |y^(s−1)| = y^(−11/20). -/
theorem exists_line_integral_bound_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ V₀ : ℝ, 0 ≤ V₀ ∧ ∀ y : ℝ, 0 < y →
      Integrable (fun t : ℝ =>
        -(deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
            DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) *
          ((y : ℂ) ^ (contourPoint (9 / 20) t - 1) /
            (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)))) ∧
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
          -(deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
              DirichletCharacter.LFunction χ (contourPoint (9 / 20) t)) *
            ((y : ℂ) ^ (contourPoint (9 / 20) t - 1) /
              (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1)))‖ ≤
        V₀ * y ^ (-(11 / 20 : ℝ)) := by
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ℝ, I₀ = ∫ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction χ) (contourPoint (9 / 20) t) /
          DirichletCharacter.LFunction χ (contourPoint (9 / 20) t) /
        (contourPoint (9 / 20) t * (contourPoint (9 / 20) t - 1))‖ := ⟨_, rfl⟩
  have hI₀0 : 0 ≤ I₀ := by
    rw [hI₀]
    exact integral_nonneg fun t => norm_nonneg _
  have hπ0 : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr Real.two_pi_pos.le
  have hπ : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  refine ⟨(2 * Real.pi)⁻¹ * I₀, mul_nonneg hπ0 hI₀0, fun y hy =>
    ⟨integrable_logDeriv_line_integrand_of_grh hGRH χ hy, ?_⟩⟩
  rw [norm_mul, hπ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) hπ0
  rw [hI₀, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun t => line_integrand_norm_eq χ hy t)

/-! ## E27 · Residues of the integrand -/

open Filter Topology

/-- E27. The integrand of the contour integrals of E8 for one character χ:
g(s) = −L′/L(s, χ) y^(s−1)/(s(s − 1)). On s = c + it it is the integrand of
`integrable_logDeriv_contour_integrand` (c = 2) and of `exists_line_integral_bound_of_grh`
(c = 9/20). -/
def shiftIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) (s : ℂ) : ℂ :=
  -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
    ((y : ℂ) ^ (s - 1) / (s * (s - 1)))

/-- w(s) = w(ρ) + (s − ρ) dslope w ρ s. -/
private lemma eq_add_mul_dslope (w : ℂ → ℂ) (ρ s : ℂ) :
    w s = w ρ + (s - ρ) * dslope w ρ s := by
  have h := sub_smul_dslope w ρ s
  rw [smul_eq_mul] at h
  rw [h]
  ring

/-- dslope w ρ is analytic at ρ when w is. -/
private lemma analyticAt_dslope_self {w : ℂ → ℂ} {ρ : ℂ} (hw : AnalyticAt ℂ w ρ) :
    AnalyticAt ℂ (dslope w ρ) ρ := by
  obtain ⟨p, hp⟩ := hw
  exact hp.has_fpower_series_dslope_fslope.analyticAt

/-- s ↦ y^(s−1) is analytic for y > 0. -/
private lemma analyticAt_cpow_sub_one {y : ℝ} (hy : 0 < y) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (y : ℂ) ^ (z - 1)) s :=
  analyticAt_const.cpow (by fun_prop) (Complex.ofReal_mem_slitPlane.mpr hy)

/-- The kernel y^(s−1)/(s(s − 1)) is analytic at every s ≠ 0, 1 for y > 0. -/
private lemma analyticAt_shiftKernel {y : ℝ} (hy : 0 < y) {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) : AnalyticAt ℂ (fun z : ℂ => (y : ℂ) ^ (z - 1) / (z * (z - 1))) s :=
  (analyticAt_cpow_sub_one hy s).fun_div (by fun_prop) (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))

/-- A simple pole times a holomorphic function: if F(s) = r/(s − ρ) + h(s) for s ≠ ρ near ρ with h
analytic at ρ, and v is analytic at ρ, then F(s)v(s) = r v(ρ)/(s − ρ) + g(s) near ρ, with
g = r · dslope v ρ + h v complex differentiable at ρ. -/
private lemma simple_pole_mul {F h v : ℂ → ℂ} {ρ r : ℂ} (hh : AnalyticAt ℂ h ρ)
    (hv : AnalyticAt ℂ v ρ) (hF : ∀ᶠ s in 𝓝[≠] ρ, F s = r / (s - ρ) + h s) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, F s * v s = r * v ρ / (s - ρ) + g s := by
  refine ⟨fun s => r * dslope v ρ s + h s * v s,
    ((analyticAt_dslope_self hv).differentiableAt.const_mul r).fun_add
      (hh.differentiableAt.fun_mul hv.differentiableAt), ?_⟩
  filter_upwards [hF, self_mem_nhdsWithin] with s hs hsρ
  have hsρ₀ : s ≠ ρ := hsρ
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ₀
  have hw := eq_add_mul_dslope v ρ s
  rw [hs]
  calc (r / (s - ρ) + h s) * v s
      = r / (s - ρ) * (v ρ + (s - ρ) * dslope v ρ s) + h s * v s := by rw [← hw]; ring
    _ = r * v ρ / (s - ρ) + (r * ((s - ρ) / (s - ρ)) * dslope v ρ s + h s * v s) := by ring
    _ = r * v ρ / (s - ρ) + (r * dslope v ρ s + h s * v s) := by rw [div_self hsρ', mul_one]

/-- E27. For a Dirichlet character χ modulo N ≥ 1 and y > 0, g(s) = −L′/L(s, χ) y^(s−1)/(s(s − 1))
is holomorphic at every s ≠ 0, 1 with L(s, χ) ≠ 0. -/
theorem analyticAt_shiftIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {y : ℝ}
    (hy : 0 < y) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hL : DirichletCharacter.LFunction χ s ≠ 0) : AnalyticAt ℂ (shiftIntegrand χ y) s := by
  have hA := analyticAt_LFunction χ (Or.inr hs1)
  exact (hA.deriv.fun_div hA hL).fun_neg.fun_mul (analyticAt_shiftKernel hy hs0 hs1)

/-- E27. g is complex differentiable at every s ≠ 0, 1 with L(s, χ) ≠ 0. -/
theorem differentiableAt_shiftIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {y : ℝ} (hy : 0 < y) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hL : DirichletCharacter.LFunction χ s ≠ 0) : DifferentiableAt ℂ (shiftIntegrand χ y) s :=
  (analyticAt_shiftIntegrand χ hy hs0 hs1 hL).differentiableAt

/-- E27. The poles at ρ ≠ 0, 1 (the zeros of L(s, χ)): for a Dirichlet character χ modulo N ≥ 1
and y > 0, with m the order of L(s, χ) at ρ, g(s) − r/(s − ρ) with
r = −m y^(ρ−1)/(ρ(ρ − 1)) agrees for s ≠ ρ near ρ with a function complex differentiable at ρ:
−L′/L(s, χ) = −m/(s − ρ) + h(s) with h holomorphic at ρ (E12), and the kernel
y^(s−1)/(s(s − 1)) is holomorphic at ρ. Where L(ρ, χ) ≠ 0, m = 0 and g is regular. -/
theorem shiftIntegrand_eq_residue_add {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {y : ℝ} (hy : 0 < y) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
      shiftIntegrand χ y s = -((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (y : ℂ) ^ (ρ - 1) / (ρ * (ρ - 1))) / (s - ρ) + g s := by
  obtain ⟨h, hh, hev⟩ := neg_logDeriv_LFunction_eq_residue_add χ (Or.inr hρ1)
  obtain ⟨g, hg, hgev⟩ := simple_pole_mul hh (analyticAt_shiftKernel hy hρ0 hρ1) hev
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgev] with s hs
  rw [shiftIntegrand, hs]
  ring

/-- E27. The simple pole at s = 1 for a nonprincipal character χ modulo N ≥ 1: for y > 0,
g(s) − r/(s − 1) with r = −L′/L(1, χ) agrees for s ≠ 1 near 1 with a function complex
differentiable at 1. Here g(s) = w(s)/(s − 1) with w(s) = −L′/L(s, χ) y^(s−1)/s holomorphic at 1
(L(·, χ) is entire and L(1, χ) ≠ 0) and w(1) = r. -/
theorem shiftIntegrand_eq_residue_add_one_of_ne_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {y : ℝ} (hy : 0 < y) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      shiftIntegrand χ y s = -(deriv (DirichletCharacter.LFunction χ) 1 /
        DirichletCharacter.LFunction χ 1) / (s - 1) + g s := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ → ℂ, w = fun z => -(deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z) * ((y : ℂ) ^ (z - 1) / z) := ⟨_, rfl⟩
  have hA := analyticAt_LFunction χ (s := 1) (Or.inl hχ)
  have hwA : AnalyticAt ℂ w 1 := by
    rw [hw]
    exact (hA.deriv.fun_div hA (DirichletCharacter.LFunction_apply_one_ne_zero hχ)).fun_neg.fun_mul
      ((analyticAt_cpow_sub_one hy 1).fun_div (by fun_prop) one_ne_zero)
  have hw1 : w 1 = -(deriv (DirichletCharacter.LFunction χ) 1 /
      DirichletCharacter.LFunction χ 1) := by
    rw [hw]
    simp
  refine ⟨dslope w 1, (analyticAt_dslope_self hwA).differentiableAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs1
  have hs1₀ : s ≠ 1 := hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1₀
  have hws : shiftIntegrand χ y s = w s / (s - 1) := by
    simp only [shiftIntegrand, hw]
    rw [mul_div_assoc, div_div]
  have he := eq_add_mul_dslope w 1 s
  rw [hws, ← hw1]
  calc w s / (s - 1) = (w 1 + (s - 1) * dslope w 1 s) / (s - 1) := by rw [← he]
    _ = w 1 / (s - 1) + (s - 1) / (s - 1) * dslope w 1 s := by ring
    _ = w 1 / (s - 1) + dslope w 1 s := by rw [div_self hs1', one_mul]

/-- E27. The double pole at s = 1 for the principal character χ₀ modulo N ≥ 1: for y > 0,
g(s) − r/(s − 1) − 1/(s − 1)² with r = log y − 1 − L₁′/L₁(1), L₁(s) = (s − 1)L(s, χ₀) (Mathlib's
`DirichletCharacter.LFunctionTrivChar₁`), agrees for s ≠ 1 near 1 with a function complex
differentiable at 1. Near 1, −L′/L(s, χ₀) = 1/(s − 1) + h(s) with h = −L₁′/L₁ holomorphic at 1
(E12), and u(s) = y^(s−1)/s = 1 + (log y − 1)(s − 1) + (s − 1)² u₂(s) with u₂ holomorphic at 1, so
g(s) = u(s)/(s − 1)² + h(s)u(s)/(s − 1). -/
theorem shiftIntegrand_eq_residue_add_one (N : ℕ) [NeZero N] {y : ℝ} (hy : 0 < y) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      shiftIntegrand (1 : DirichletCharacter ℂ N) y s =
        ((Real.log y : ℂ) - 1 - deriv (DirichletCharacter.LFunctionTrivChar₁ N) 1 /
            DirichletCharacter.LFunctionTrivChar₁ N 1) / (s - 1) + 1 / (s - 1) ^ 2 + g s := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ, u = fun z => (y : ℂ) ^ (z - 1) / z := ⟨_, rfl⟩
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℂ → ℂ, h₁ = fun z =>
      -(deriv (DirichletCharacter.LFunctionTrivChar₁ N) z /
        DirichletCharacter.LFunctionTrivChar₁ N z) := ⟨_, rfl⟩
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have huA : AnalyticAt ℂ u 1 := by
    rw [hu]
    exact (analyticAt_cpow_sub_one hy 1).fun_div (by fun_prop) one_ne_zero
  have hh₁A : AnalyticAt ℂ h₁ 1 := by
    rw [hh₁]
    exact analyticAt_neg_logDeriv_LFunctionTrivChar₁ N (Or.inl rfl)
  have hu1 : u 1 = 1 := by
    rw [hu]
    simp
  have hD : HasDerivAt u ((Real.log y : ℂ) - 1) 1 := by
    have h := (((hasDerivAt_id' (1 : ℂ)).sub_const 1).const_cpow (Or.inl hy0)).fun_div
      (hasDerivAt_id' (1 : ℂ)) one_ne_zero
    rw [hu, Complex.ofReal_log hy.le]
    convert h using 1
    simp
  have hd1 : dslope u 1 1 = (Real.log y : ℂ) - 1 := by
    rw [dslope_same, hD.deriv]
  have hd2A : AnalyticAt ℂ (dslope (dslope u 1) 1) 1 :=
    analyticAt_dslope_self (analyticAt_dslope_self huA)
  have heA : AnalyticAt ℂ (dslope (fun z => h₁ z * u z) 1) 1 :=
    analyticAt_dslope_self (hh₁A.fun_mul huA)
  have hL : ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝 (1 : ℂ), DirichletCharacter.LFunctionTrivChar₁ N s ≠ 0 :=
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).continuous.continuousAt.eventually_ne
        (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1, self_mem_nhdsWithin]
      with s hs hs1
    have hs1' : s ≠ 1 := hs1
    have heq : DirichletCharacter.LFunctionTrivChar₁ N s =
        (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s :=
      Function.update_of_ne hs1' _ _
    rw [heq] at hs
    exact right_ne_zero_of_mul hs
  refine ⟨fun s => dslope (dslope u 1) 1 s + dslope (fun z => h₁ z * u z) 1 s,
    (hd2A.fun_add heA).differentiableAt, ?_⟩
  filter_upwards [hL, self_mem_nhdsWithin] with s hLs hs1
  have hs1' : s ≠ 1 := hs1
  have ha : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have e1 : u s = 1 + (s - 1) * ((Real.log y : ℂ) - 1 + (s - 1) * dslope (dslope u 1) 1 s) := by
    have h1 := eq_add_mul_dslope u 1 s
    have h2 := eq_add_mul_dslope (dslope u 1) 1 s
    rw [hu1] at h1
    rw [hd1] at h2
    rw [h1, h2]
  have e2 : h₁ s * u s = h₁ 1 + (s - 1) * dslope (fun z => h₁ z * u z) 1 s := by
    have h3 := eq_add_mul_dslope (fun z => h₁ z * u z) 1 s
    simp only [hu1, mul_one] at h3
    exact h3
  have e3 : -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s) = 1 / (s - 1) + h₁ s := by
    rw [neg_logDeriv_LFunction_one_eq N hs1' hLs]
    simp only [hh₁]
    ring
  have e4 : (y : ℂ) ^ (s - 1) / (s * (s - 1)) = u s / (s - 1) := by
    simp only [hu, div_div]
  have e5 : deriv (DirichletCharacter.LFunctionTrivChar₁ N) 1 /
      DirichletCharacter.LFunctionTrivChar₁ N 1 = -h₁ 1 := by
    simp only [hh₁, neg_neg]
  have e6 : (1 / (s - 1) + h₁ s) * (u s / (s - 1)) =
      1 / (s - 1) * (u s / (s - 1)) + h₁ s * u s / (s - 1) := by
    ring
  rw [shiftIntegrand, e3, e4, e6, e2, e1, e5]
  generalize s - 1 = a at ha ⊢
  field_simp
  ring


/-! ## E28 · The rectangle identity -/

open scoped Interval

open scoped Classical in
/-- E28. The residue of g = `shiftIntegrand χ y` at s = 1 (E27): log y − 1 − L₁′/L₁(1) for the
principal character, with L₁(s) = (s − 1)L(s, χ₀) (`DirichletCharacter.LFunctionTrivChar₁`), and
−L′/L(1, χ) for every other character. -/
def shiftResidueOne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  if χ = 1 then (Real.log y : ℂ) - 1 - deriv (DirichletCharacter.LFunctionTrivChar₁ N) 1 /
      DirichletCharacter.LFunctionTrivChar₁ N 1
  else -(deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1)

open scoped Classical in
/-- The coefficient of 1/(s − 1)² in g at s = 1: 1 for the principal character, 0 otherwise. -/
private def shiftDoublePoleOne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  if χ = 1 then 1 else 0

/-- The pole of g at s = 1 in the form of E15, from E27. -/
private lemma shiftIntegrand_pole_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {y : ℝ}
    (hy : 0 < y) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 1 ∧ ∀ᶠ s in 𝓝[≠] (1 : ℂ),
      shiftIntegrand χ y s = shiftResidueOne χ y / (s - 1) +
        shiftDoublePoleOne χ / (s - 1) ^ 2 + g s := by
  by_cases hχ : χ = 1
  · subst hχ
    obtain ⟨g, hg, hev⟩ := shiftIntegrand_eq_residue_add_one N hy
    refine ⟨g, hg, hev.mono fun s hs => ?_⟩
    rw [hs, shiftResidueOne, shiftDoublePoleOne, ite_eq_left rfl, ite_eq_left rfl]
  · obtain ⟨g, hg, hev⟩ := shiftIntegrand_eq_residue_add_one_of_ne_one hχ hy
    refine ⟨g, hg, hev.mono fun s hs => ?_⟩
    rw [hs, shiftResidueOne, shiftDoublePoleOne, ite_eq_right hχ, ite_eq_right hχ, zero_div,
      add_zero]

/-- E28. The rectangle identity at finite height. Assume `DirichletGRH`, let χ be a Dirichlet
character modulo N ≥ 1, y > 0, and let T₁ < 0 < T₂ be heights with L(σ + iT_j, χ) ≠ 0 for
9/20 ≤ σ ≤ 2 (as at the good heights of E19). Let S be the finite set (E12) of zeros ρ of
L(s, χ) with 0 < Re ρ < 1 and T₁ < Im ρ < T₂; they lie on Re ρ = 1/2. Then E15
(`rectIntegral_eq_residues`) on the rectangle [9/20, 2] × [T₁, T₂] with the poles of E27 gives
∮ g = 2πi (R − ∑_{ρ∈S} m_ρ y^(ρ−1)/(ρ(ρ − 1))) with R = `shiftResidueOne χ y`. The only other
pole in the closed rectangle is s = 1 (s = 0 lies outside); a zero on the sides would have
Re s = 1/2 under GRH and Im s = T₁ or T₂, which the hypotheses exclude. -/
theorem rectIntegral_shiftIntegrand_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {y : ℝ} (hy : 0 < y) {T₁ T₂ : ℝ} (hT₁ : T₁ < 0) (hT₂ : 0 < T₂)
    (h₁ : ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 → DirichletCharacter.LFunction χ ((σ : ℂ) + T₁ * I) ≠ 0)
    (h₂ : ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 → DirichletCharacter.LFunction χ ((σ : ℂ) + T₂ * I) ≠ 0) :
    ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
        ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im < T₂) ∧ (∀ ρ ∈ S, ρ.re = 1 / 2) ∧
      rectIntegral (shiftIntegrand χ y) (((9 / 20 : ℝ) : ℂ) + T₁ * I) (((2 : ℝ) : ℂ) + T₂ * I) =
        2 * (Real.pi : ℂ) * I * (shiftResidueOne χ y - ∑ ρ ∈ S,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (y : ℂ) ^ (ρ - 1) /
            (ρ * (ρ - 1))) := by
  classical
  have hfin : {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      T₁ < ρ.im ∧ ρ.im < T₂}.Finite := by
    refine (finite_zeros_LFunction χ (K := Icc (0 : ℝ) 1 ×ℂ Icc T₁ T₂)
      (isCompact_Icc.reProdIm isCompact_Icc)).subset ?_
    intro ρ hρ
    rw [Set.mem_ofPred_eq] at hρ
    obtain ⟨hz, h0, h1, hlo, hhi⟩ := hρ
    rw [Set.mem_ofPred_eq]
    refine ⟨Complex.mem_reProdIm.mpr ⟨⟨h0.le, h1.le⟩, ⟨hlo.le, hhi.le⟩⟩, ?_, hz⟩
    rintro rfl
    simp at h1
  obtain ⟨S, hmemS⟩ : ∃ S : Finset ℂ, ∀ ρ : ℂ, ρ ∈ S ↔ DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im < T₂ :=
    ⟨hfin.toFinset, fun ρ => hfin.mem_toFinset⟩
  have hhalf : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ => by
    obtain ⟨hz, h0, h1, -, -⟩ := (hmemS ρ).mp hρ
    exact hGRH N χ ρ h0 h1 hz
  refine ⟨S, hmemS, hhalf, ?_⟩
  have h1S : (1 : ℂ) ∉ S := fun h => by
    have h' := ((hmemS 1).mp h).2.2.1
    simp at h'
  have hzre : (((9 / 20 : ℝ) : ℂ) + T₁ * I).re = 9 / 20 := by norm_num
  have hzim : (((9 / 20 : ℝ) : ℂ) + T₁ * I).im = T₁ := by norm_num
  have hwre : (((2 : ℝ) : ℂ) + T₂ * I).re = 2 := by norm_num
  have hwim : (((2 : ℝ) : ℂ) + T₂ * I).im = T₂ := by norm_num
  have hS' : ∀ ρ ∈ insert (1 : ℂ) S, (((9 / 20 : ℝ) : ℂ) + T₁ * I).re < ρ.re ∧
      ρ.re < (((2 : ℝ) : ℂ) + T₂ * I).re ∧ (((9 / 20 : ℝ) : ℂ) + T₁ * I).im < ρ.im ∧
      ρ.im < (((2 : ℝ) : ℂ) + T₂ * I).im := by
    rw [hzre, hwre, hzim, hwim]
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρ
    · refine ⟨by norm_num, by norm_num, by simpa using hT₁, by simpa using hT₂⟩
    · obtain ⟨-, -, -, hlo, hhi⟩ := (hmemS ρ).mp hρ
      have hre := hhalf ρ hρ
      exact ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, hlo, hhi⟩
  have hf' : ∀ s ∈ [[(((9 / 20 : ℝ) : ℂ) + T₁ * I).re, (((2 : ℝ) : ℂ) + T₂ * I).re]] ×ℂ
      [[(((9 / 20 : ℝ) : ℂ) + T₁ * I).im, (((2 : ℝ) : ℂ) + T₂ * I).im]],
      s ∉ insert (1 : ℂ) S → DifferentiableAt ℂ (shiftIntegrand χ y) s := by
    rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le (show (9 / 20 : ℝ) ≤ 2 by norm_num),
      Set.uIcc_of_le (show T₁ ≤ T₂ by linarith)]
    intro s hs hsS
    rw [Complex.mem_reProdIm] at hs
    obtain ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩ := hs
    have hs1 : s ≠ 1 := fun h => hsS (by rw [h]; exact Finset.mem_insert_self 1 S)
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hre1
    refine differentiableAt_shiftIntegrand χ hy hs0 hs1 fun hz => hsS ?_
    refine Finset.mem_insert_of_mem ((hmemS s).mpr ?_)
    have hre0 : 0 < s.re := by linarith
    have hs12 := zero_re_eq_half_of_grh hGRH χ hre0 (Or.inr hs1) hz
    refine ⟨hz, hre0, by rw [hs12]; norm_num, ?_, ?_⟩
    · rcases him1.lt_or_eq with h | h
      · exact h
      · exfalso
        refine h₁ s.re (by linarith) hre2 ?_
        have hs' : (s.re : ℂ) + T₁ * I = s := by rw [h]; exact Complex.re_add_im s
        rw [hs']
        exact hz
    · rcases him2.lt_or_eq with h | h
      · exact h
      · exfalso
        refine h₂ s.re (by linarith) hre2 ?_
        have hs' : (s.re : ℂ) + T₂ * I = s := by rw [← h]; exact Complex.re_add_im s
        rw [hs']
        exact hz
  have hpole' : ∀ ρ ∈ insert (1 : ℂ) S, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, shiftIntegrand χ y s =
        (if ρ = 1 then shiftResidueOne χ y else
          -((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (y : ℂ) ^ (ρ - 1) /
            (ρ * (ρ - 1)))) / (s - ρ) +
        (if ρ = 1 then shiftDoublePoleOne χ else 0) / (s - ρ) ^ 2 + g s := by
    intro ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρS
    · obtain ⟨g, hg, hev⟩ := shiftIntegrand_pole_one χ hy
      refine ⟨g, hg, hev.mono fun s hs => ?_⟩
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact hs
    · have hρ1 : ρ ≠ 1 := fun h => h1S (h ▸ hρS)
      have hρ0 : ρ ≠ 0 := by
        intro h
        have h' := hhalf ρ hρS
        rw [h] at h'
        norm_num at h'
      obtain ⟨g, hg, hev⟩ := shiftIntegrand_eq_residue_add χ hy hρ0 hρ1
      refine ⟨g, hg, hev.mono fun s hs => ?_⟩
      rw [ite_eq_right hρ1, ite_eq_right hρ1, hs, zero_div, add_zero]
  rw [rectIntegral_eq_residues (insert 1 S) hS' hf'
    (fun ρ => if ρ = 1 then shiftResidueOne χ y else
      -((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (y : ℂ) ^ (ρ - 1) /
        (ρ * (ρ - 1))))
    (fun ρ => if ρ = 1 then shiftDoublePoleOne χ else 0) hpole', Finset.sum_insert h1S]
  rw [ite_eq_left rfl, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ1 : ρ ≠ 1 := fun h => h1S (h ▸ hρ)
  rw [ite_eq_right hρ1]

/-- E28 in the form of the paper: with S and R as in `rectIntegral_shiftIntegrand_of_grh`,
(2π)⁻¹ ∫_{T₁}^{T₂} g(2 + it) dt − (2π)⁻¹ ∫_{T₁}^{T₂} g(9/20 + it) dt
= R − ∑_{ρ∈S} m_ρ y^(ρ−1)/(ρ(ρ − 1)) + (2πi)⁻¹ (∫_{9/20}^{2} g(x + iT₂) dx − ∫_{9/20}^{2} g(x + iT₁) dx). -/
theorem shiftIntegrand_vertical_sub_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {y : ℝ} (hy : 0 < y) {T₁ T₂ : ℝ} (hT₁ : T₁ < 0) (hT₂ : 0 < T₂)
    (h₁ : ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 → DirichletCharacter.LFunction χ ((σ : ℂ) + T₁ * I) ≠ 0)
    (h₂ : ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 → DirichletCharacter.LFunction χ ((σ : ℂ) + T₂ * I) ≠ 0) :
    ∃ S : Finset ℂ, (∀ ρ : ℂ, ρ ∈ S ↔ DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
        ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im < T₂) ∧ (∀ ρ ∈ S, ρ.re = 1 / 2) ∧
      (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ in T₁..T₂, shiftIntegrand χ y (((2 : ℝ) : ℂ) + t * I)) -
          (2 * (Real.pi : ℂ))⁻¹ *
            (∫ t : ℝ in T₁..T₂, shiftIntegrand χ y (((9 / 20 : ℝ) : ℂ) + t * I)) =
        shiftResidueOne χ y - (∑ ρ ∈ S,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (y : ℂ) ^ (ρ - 1) /
            (ρ * (ρ - 1))) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ x : ℝ in (9 / 20 : ℝ)..2, shiftIntegrand χ y ((x : ℂ) + T₂ * I)) -
            ∫ x : ℝ in (9 / 20 : ℝ)..2, shiftIntegrand χ y ((x : ℂ) + T₁ * I)) := by
  obtain ⟨S, hS, hhalf, h⟩ := rectIntegral_shiftIntegrand_of_grh hGRH χ hy hT₁ hT₂ h₁ h₂
  refine ⟨S, hS, hhalf, ?_⟩
  have hzre : (((9 / 20 : ℝ) : ℂ) + T₁ * I).re = 9 / 20 := by norm_num
  have hzim : (((9 / 20 : ℝ) : ℂ) + T₁ * I).im = T₁ := by norm_num
  have hwre : (((2 : ℝ) : ℂ) + T₂ * I).re = 2 := by norm_num
  have hwim : (((2 : ℝ) : ℂ) + T₂ * I).im = T₂ := by norm_num
  rw [rectIntegral, hzre, hzim, hwre, hwim, smul_eq_mul, smul_eq_mul] at h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : I ≠ 0 := Complex.I_ne_zero
  linear_combination (norm := (field_simp; ring)) (2 * (Real.pi : ℂ) * I)⁻¹ * h

/-! ## E29 · The horizontal sides -/

/-- (Im s)² ≤ |s(s − 1)|. -/
private lemma sq_im_le_norm_mul_sub_one (s : ℂ) : s.im ^ 2 ≤ ‖s * (s - 1)‖ := by
  have h1 := Complex.abs_im_le_norm s
  have h2 := Complex.abs_im_le_norm (s - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h2
  rw [norm_mul, ← sq_abs, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

/-- For |T| ≥ 4 and T′ ∈ [T, T + 1], T² ≤ 2T′². -/
private lemma sq_le_two_mul_sq_of_mem_Icc {T u : ℝ} (hT : 4 ≤ |T|) (hu : u ∈ Icc T (T + 1)) :
    T ^ 2 ≤ 2 * u ^ 2 := by
  obtain ⟨h1, h2⟩ := hu
  rcases le_or_gt 0 T with h | h
  · rw [abs_of_nonneg h] at hT
    nlinarith [mul_le_mul h1 h1 h (by linarith)]
  · rw [abs_of_neg h] at hT
    have hA : -T - 1 ≤ -u := by linarith
    have hB : 0 ≤ -T - 1 := by linarith
    have hC : (2 : ℝ) ≤ -T - 2 := by linarith
    nlinarith [mul_le_mul hA hA hB (by linarith), mul_le_mul hC hC (by norm_num) (by linarith)]

/-- E29. A pointwise bound on a horizontal segment: for y ≥ 1, σ ≤ 2 and T′ ≠ 0, if
|L′/L(σ + iT′, χ)| ≤ K then |g(σ + iT′)| ≤ K y/T′², since |y^(s−1)| = y^(σ−1) ≤ y and
|s(s − 1)| ≥ T′². -/
theorem norm_shiftIntegrand_le_of_logDeriv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {y σ T' K : ℝ} (hy : 1 ≤ y) (hσ : σ ≤ 2) (hT' : T' ≠ 0)
    (hK : ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T' * I) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + T' * I)‖ ≤ K) :
    ‖shiftIntegrand χ y ((σ : ℂ) + T' * I)‖ ≤ K * y / T' ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hT'2 : 0 < T' ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hT'))
  have him : ((σ : ℂ) + T' * I).im = T' := by simp
  have hre : ((σ : ℂ) + T' * I - 1).re = σ - 1 := by simp
  have hnum : ‖(y : ℂ) ^ ((σ : ℂ) + T' * I - 1)‖ ≤ y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hre]
    calc y ^ (σ - 1) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
      _ = y := Real.rpow_one y
  have hden : T' ^ 2 ≤ ‖((σ : ℂ) + T' * I) * ((σ : ℂ) + T' * I - 1)‖ := by
    have h := sq_im_le_norm_mul_sub_one ((σ : ℂ) + T' * I)
    rwa [him] at h
  have hq : ‖(y : ℂ) ^ ((σ : ℂ) + T' * I - 1) /
      (((σ : ℂ) + T' * I) * ((σ : ℂ) + T' * I - 1))‖ ≤ y / T' ^ 2 := by
    rw [norm_div]
    exact div_le_div₀ hy0.le hnum hT'2 hden
  rw [shiftIntegrand, norm_mul, norm_neg]
  refine (mul_le_mul hK hq (norm_nonneg _) hK0).trans (le_of_eq ?_)
  ring

/-- E29. The horizontal sides at a good height of E19: for y ≥ 1, |T| ≥ 4 and T′ ∈ [T, T + 1]
with |L′/L(σ + iT′, χ)| ≤ B log²(|T| + 2) for 9/20 ≤ σ ≤ 2,
|∫_{9/20}^{2} g(x + iT′) dx| ≤ 4By log²(|T| + 2)/T², using T′² ≥ T²/2 and 2 − 9/20 < 2. -/
theorem norm_horizontal_integral_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {B T T' y : ℝ} (hy : 1 ≤ y) (hT : 4 ≤ |T|) (hT' : T' ∈ Icc T (T + 1))
    (hB : ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T' * I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + T' * I)‖ ≤ B * Real.log (|T| + 2) ^ 2) :
    ‖∫ x : ℝ in (9 / 20 : ℝ)..2, shiftIntegrand χ y ((x : ℂ) + T' * I)‖ ≤
      4 * B * y * Real.log (|T| + 2) ^ 2 / T ^ 2 := by
  have hT'3 := three_le_abs_of_mem_Icc hT hT'
  have hT'0 : T' ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT'3
    norm_num at hT'3
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT
    norm_num at hT
  have hK0 : 0 ≤ B * Real.log (|T| + 2) ^ 2 :=
    (norm_nonneg _).trans (hB 2 (by norm_num) le_rfl)
  have hy0 : 0 ≤ y := by linarith
  have hT2 : 0 < T ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hT0))
  have hT'2 : 0 < T' ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hT'0))
  have hsq := sq_le_two_mul_sq_of_mem_Icc hT hT'
  have hpt : ∀ x ∈ Set.uIoc (9 / 20 : ℝ) 2, ‖shiftIntegrand χ y ((x : ℂ) + T' * I)‖ ≤
      B * Real.log (|T| + 2) ^ 2 * y / T' ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le (show (9 / 20 : ℝ) ≤ 2 by norm_num)] at hx
    exact norm_shiftIntegrand_le_of_logDeriv_le χ hy hx.2 hT'0 (hB x hx.1.le hx.2)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs : |(2 : ℝ) - 9 / 20| = 31 / 20 := by norm_num
  rw [habs] at hint
  refine hint.trans ?_
  have hP0 : 0 ≤ B * Real.log (|T| + 2) ^ 2 * y := mul_nonneg hK0 hy0
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hT'2 hT2]
  nlinarith [mul_le_mul_of_nonneg_left hsq hP0, mul_nonneg hP0 (sq_nonneg T')]

/-- E29 at the good heights of E19: under `DirichletGRH` there is B > 0, depending only on N, such
that for every χ modulo N and every T with |T| ≥ 4 some T′ ∈ [T, T + 1] has L(σ + iT′, χ) ≠ 0
for 9/20 ≤ σ ≤ 2 and |∫_{9/20}^{2} g(x + iT′) dx| ≤ 4By log²(|T| + 2)/T² for every y ≥ 1. -/
theorem exists_good_height_horizontal_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ B : ℝ, 0 < B ∧ ∀ (χ : DirichletCharacter ℂ N) (T : ℝ), 4 ≤ |T| →
      ∃ T' ∈ Icc T (T + 1), (∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 →
        DirichletCharacter.LFunction χ ((σ : ℂ) + T' * I) ≠ 0) ∧
        ∀ y : ℝ, 1 ≤ y →
          ‖∫ x : ℝ in (9 / 20 : ℝ)..2, shiftIntegrand χ y ((x : ℂ) + T' * I)‖ ≤
            4 * B * y * Real.log (|T| + 2) ^ 2 / T ^ 2 := by
  obtain ⟨B, hB, hgood⟩ := exists_good_height_of_grh hGRH N
  refine ⟨B, hB, fun χ T hT => ?_⟩
  obtain ⟨T', hT', h⟩ := hgood χ T hT
  exact ⟨T', hT', fun σ h1 h2 => (h σ h1 h2).1, fun y hy =>
    norm_horizontal_integral_le χ hy hT hT' fun σ h1 h2 => (h σ h1 h2).2⟩

/-- log²(|f| + 2)/f² → 0 along any filter on which |f| → ∞, since log(|T| + 2) ≤ 4|T|^(1/2) for
|T| ≥ 1. -/
private lemma tendsto_log_sq_div_sq_of_abs {α : Type*} {l : Filter α} {f : α → ℝ}
    (hnorm : Tendsto (fun a => |f a|) l atTop) :
    Tendsto (fun a => Real.log (|f a| + 2) ^ 2 / f a ^ 2) l (𝓝 0) := by
  have h16 : Tendsto (fun a => 16 * |f a|⁻¹) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hnorm).const_mul 16
    rw [mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h16
    (Filter.Eventually.of_forall fun a => by positivity) ?_
  filter_upwards [hnorm.eventually_ge_atTop 1] with a hT
  have hl := log_add_two_le_rpow hT
  have hl0 : 0 ≤ Real.log (|f a| + 2) := Real.log_nonneg (by linarith [abs_nonneg (f a)])
  have hsq : (|f a| ^ (1 / 2 : ℝ)) ^ 2 = |f a| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (f a))]
    norm_num
  have hl2 : Real.log (|f a| + 2) ^ 2 ≤ 16 * |f a| := by
    calc Real.log (|f a| + 2) ^ 2 ≤ (4 * |f a| ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
      _ = 16 * |f a| := by rw [mul_pow, hsq]; norm_num
  have hTpos : 0 < |f a| := by linarith
  rw [← sq_abs (f a), div_le_iff₀ (pow_pos hTpos 2)]
  calc Real.log (|f a| + 2) ^ 2 ≤ 16 * |f a| := hl2
    _ = 16 * |f a|⁻¹ * |f a| ^ 2 := by
      rw [show 16 * |f a|⁻¹ * |f a| ^ 2 = 16 * (|f a|⁻¹ * |f a|) * |f a| by ring,
        inv_mul_cancel₀ hTpos.ne', mul_one]

/-- E29. log²(|T| + 2)/T² → 0 as |T| → ∞, since log(|T| + 2) ≤ 4|T|^(1/2) for |T| ≥ 1: the
horizontal integrals tend to zero along good heights. -/
theorem tendsto_log_sq_div_sq :
    Tendsto (fun T : ℝ => Real.log (|T| + 2) ^ 2 / T ^ 2) (cocompact ℝ) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  exact tendsto_log_sq_div_sq_of_abs (f := fun T : ℝ => T) (by simpa only [Real.norm_eq_abs] using h0)

/-! ## E22 · The shift for one character -/

/-- E22. The contour shift for one character. Assume `DirichletGRH` and let χ be a Dirichlet
character modulo N ≥ 1. There is C ≥ 0 such that for every y ≥ 1
|(2π)⁻¹ ∫ g(2 + it) dt − R(y)| ≤ C y^(−1/2), with g = `shiftIntegrand χ y` (the integrand of E8)
and R(y) = `shiftResidueOne χ y` its residue at 1 (E28). Take good heights T₁(k) ∈ [−k − 4,
−k − 3] and T₂(k) ∈ [k + 4, k + 5] (E19, E29) and apply E28: as k → ∞ the vertical integrals on
Re s = 2 (E8) and Re s = 9/20 (E21) converge, and the horizontal sides tend to zero (E29). So the
zero sums ∑_{ρ∈S_k} m_ρ y^(ρ−1)/(ρ(ρ − 1)) converge, and their limit has norm at most Z₀ y^(−1/2)
since every partial sum does (E20). With the bound V₀ y^(−11/20) ≤ V₀ y^(−1/2) on Re s = 9/20
(E21), C = Z₀ + V₀. -/
theorem exists_shift_bound_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, shiftIntegrand χ y (contourPoint 2 t)) -
          shiftResidueOne χ y‖ ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨B, -, hgood⟩ := exists_good_height_horizontal_of_grh hGRH N
  obtain ⟨Z₀, hZ₀, hZ⟩ := exists_zero_sum_cpow_bound_of_grh hGRH χ
  obtain ⟨V₀, hV₀, hV⟩ := exists_line_integral_bound_of_grh hGRH χ
  refine ⟨Z₀ + V₀, add_nonneg hZ₀ hV₀, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hk4 : ∀ k : ℕ, (4 : ℝ) ≤ |(k : ℝ) + 4| := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_of_pos (by linarith)]
    linarith
  have hk4' : ∀ k : ℕ, (4 : ℝ) ≤ |-((k : ℝ) + 4)| := fun k => by
    rw [abs_neg]
    exact hk4 k
  choose T₂ hT₂ hL₂ hH₂ using fun k : ℕ => hgood χ ((k : ℝ) + 4) (hk4 k)
  choose T₁ hT₁ hL₁ hH₁ using fun k : ℕ => hgood χ (-((k : ℝ) + 4)) (hk4' k)
  have hT₁neg : ∀ k, T₁ k < 0 := fun k => by
    have h1 := (hT₁ k).2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hT₂pos : ∀ k, 0 < T₂ k := fun k => by
    have h1 := (hT₂ k).1
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  choose S hS hhalf hid using fun k : ℕ =>
    shiftIntegrand_vertical_sub_of_grh hGRH χ hy0 (hT₁neg k) (hT₂pos k) (hL₁ k) (hL₂ k)
  -- the heights tend to ±∞
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop
  have hnat' : Tendsto (fun k : ℕ => -((k : ℝ) + 4)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hnat
  have htop : Tendsto T₂ atTop atTop := tendsto_atTop_mono (fun k => (hT₂ k).1) hnat
  have hbot : Tendsto T₁ atTop atBot :=
    tendsto_atBot_mono (fun k => (hT₁ k).2) (tendsto_atBot_add_const_right _ 1 hnat')
  -- the vertical integrals
  have hint2 : Integrable (fun t : ℝ => shiftIntegrand χ y (((2 : ℝ) : ℂ) + t * I)) :=
    integrable_logDeriv_contour_integrand χ (c := 2) (by norm_num) hy0
  have hint920 : Integrable (fun t : ℝ => shiftIntegrand χ y (((9 / 20 : ℝ) : ℂ) + t * I)) :=
    (hV y hy0).1
  have hBb : ‖(2 * (Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, shiftIntegrand χ y (((9 / 20 : ℝ) : ℂ) + t * I))‖ ≤
        V₀ * y ^ (-(11 / 20 : ℝ)) :=
    (hV y hy0).2
  have hA := (intervalIntegral_tendsto_integral hint2 hbot htop).const_mul
    (2 * (Real.pi : ℂ))⁻¹
  have hB := (intervalIntegral_tendsto_integral hint920 hbot htop).const_mul
    (2 * (Real.pi : ℂ))⁻¹
  -- the horizontal sides tend to zero
  have hu₂ : Tendsto (fun k : ℕ => Real.log (|(k : ℝ) + 4| + 2) ^ 2 / ((k : ℝ) + 4) ^ 2)
      atTop (𝓝 0) :=
    tendsto_log_sq_div_sq_of_abs (f := fun k : ℕ => (k : ℝ) + 4) (tendsto_abs_atTop_atTop.comp hnat)
  have hu₁ : Tendsto (fun k : ℕ => Real.log (|-((k : ℝ) + 4)| + 2) ^ 2 / (-((k : ℝ) + 4)) ^ 2)
      atTop (𝓝 0) :=
    tendsto_log_sq_div_sq_of_abs (f := fun k : ℕ => -((k : ℝ) + 4))
      (tendsto_abs_atBot_atTop.comp hnat')
  have hH : Tendsto (fun k : ℕ => (2 * (Real.pi : ℂ) * I)⁻¹ *
      ((∫ x : ℝ in (9 / 20 : ℝ)..2, shiftIntegrand χ y ((x : ℂ) + T₂ k * I)) -
        ∫ x : ℝ in (9 / 20 : ℝ)..2, shiftIntegrand χ y ((x : ℂ) + T₁ k * I))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun k : ℕ => ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ *
      (4 * B * y * (Real.log (|(k : ℝ) + 4| + 2) ^ 2 / ((k : ℝ) + 4) ^ 2) +
        4 * B * y * (Real.log (|-((k : ℝ) + 4)| + 2) ^ 2 / (-((k : ℝ) + 4)) ^ 2)))
    · intro k
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _)
      · rw [← mul_div_assoc]
        exact hH₂ k y hy
      · rw [← mul_div_assoc]
        exact hH₁ k y hy
    · have h := ((hu₂.const_mul (4 * B * y)).add (hu₁.const_mul (4 * B * y))).const_mul
        ‖(2 * (Real.pi : ℂ) * I)⁻¹‖
      rw [mul_zero, add_zero, mul_zero] at h
      exact h
  -- the zero sums converge, to a limit of norm at most Z₀ y^(−1/2)
  have hsig : Tendsto (fun k : ℕ => ∑ ρ ∈ S k,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (y : ℂ) ^ (ρ - 1) /
        (ρ * (ρ - 1))) atTop _ :=
    Tendsto.congr (fun k => by
        try dsimp only
        linear_combination -(hid k))
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => shiftResidueOne χ y) atTop
        (𝓝 (shiftResidueOne χ y))).sub (hA.sub hB)).add hH)
  have hsigb : ∀ k : ℕ, ‖∑ ρ ∈ S k,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * (y : ℂ) ^ (ρ - 1) /
        (ρ * (ρ - 1))‖ ≤ Z₀ * y ^ (-(1 / 2 : ℝ)) := fun k =>
    hZ (S k) (fun ρ hρ => by
      obtain ⟨hz, h0, h1, -, -⟩ := (hS k ρ).mp hρ
      exact ⟨h0, h1, hz⟩) y hy0
  have hLb := le_of_tendsto hsig.norm (Filter.Eventually.of_forall hsigb)
  have hpow : y ^ (-(11 / 20 : ℝ)) ≤ y ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have hfin : ‖(2 * (Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, shiftIntegrand χ y (((2 : ℝ) : ℂ) + t * I)) - shiftResidueOne χ y‖ ≤
        (Z₀ + V₀) * y ^ (-(1 / 2 : ℝ)) := by
    generalize (2 * (Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, shiftIntegrand χ y (((2 : ℝ) : ℂ) + t * I)) = A at hLb ⊢
    generalize (2 * (Real.pi : ℂ))⁻¹ *
      (∫ t : ℝ, shiftIntegrand χ y (((9 / 20 : ℝ) : ℂ) + t * I)) = Bv at hLb hBb
    generalize shiftResidueOne χ y = R at hLb ⊢
    calc ‖A - R‖ = ‖Bv - (R - (A - Bv) + 0)‖ := by congr 1; ring
      _ ≤ ‖Bv‖ + ‖R - (A - Bv) + 0‖ := norm_sub_le _ _
      _ ≤ V₀ * y ^ (-(11 / 20 : ℝ)) + Z₀ * y ^ (-(1 / 2 : ℝ)) := add_le_add hBb hLb
      _ ≤ (Z₀ + V₀) * y ^ (-(1 / 2 : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow hV₀]
  exact hfin

open scoped Classical in
/-- E22 in the form of the paper: under `DirichletGRH`, for a Dirichlet character χ modulo
N ≥ 1 there are constants c_χ and C with
|(2π)⁻¹ ∫ g(2 + it) dt − κ log y − c_χ| ≤ C y^(−1/2) for y ≥ 1, where κ = 1 for the principal
character and κ = 0 otherwise. Here c_χ = R(1): R(y) = κ log y + R(1) (E28). -/
theorem exists_shift_log_bound_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    ∃ c : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, shiftIntegrand χ y (contourPoint 2 t)) -
          (if χ = 1 then (Real.log y : ℂ) else 0) - c‖ ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_shift_bound_of_grh hGRH χ
  refine ⟨shiftResidueOne χ 1, C, hC, fun y hy => ?_⟩
  have hR : shiftResidueOne χ y =
      (if χ = 1 then (Real.log y : ℂ) else 0) + shiftResidueOne χ 1 := by
    by_cases hχ : χ = 1
    · rw [shiftResidueOne, shiftResidueOne, ite_eq_left hχ, ite_eq_left hχ, ite_eq_left hχ,
        Real.log_one, Complex.ofReal_zero]
      ring
    · rw [shiftResidueOne, shiftResidueOne, ite_eq_right hχ, ite_eq_right hχ,
        ite_eq_right hχ, zero_add]
  have h' := h y hy
  rwa [hR, ← sub_sub] at h'

end

end Farey
