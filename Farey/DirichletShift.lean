import Farey.DirichletLogDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# E19–E21 · Good heights, the sum over zeros and the line Re s = 9/20 for the contour shift of E9

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The proof moves each
contour integral of (6.7) from Re s = 2 to a line left of Re s = 1/2 along heights T_j that stay
≫ 1/log T_j away from the ordinates of the zeros, so that L′/L(s, χ) = O(log² T_j) on the
horizontal segments and the horizontal integrals tend to zero; the residues at the zeros form the
absolutely convergent sum (6.8). Item E9 is split into E19 (these heights), E20 (the sum over
zeros), E21 (the line Re s = 9/20), E22 (the shift for one character) and the assembly E9;
E19–E22 are planned for this file, and E19–E21 are proved here.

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

## Not proved here

E22 (the shift for one character), E9 and Theorem 6.1 remain open. Only the statements with
`DirichletGRH` as a hypothesis are conditional. The paper shifts to Re s = 1/4 (or any a < 1/2);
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

end

end Farey
