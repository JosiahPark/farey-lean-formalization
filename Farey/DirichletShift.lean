import Farey.DirichletLogDeriv

/-!
# E19 · Good heights for the contour shift of E9

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The proof moves each
contour integral of (6.7) from Re s = 2 to a line left of Re s = 1/2 along heights T_j that stay
≫ 1/log T_j away from the ordinates of the zeros, so that L′/L(s, χ) = O(log² T_j) on the
horizontal segments and the horizontal integrals tend to zero. Item E9 is split into E19 (these
heights), E20 (the sum over zeros), E21 (the line Re s = 9/20), E22 (the shift for one character)
and the assembly E9; E19–E22 are planned for this file.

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

## Not proved here

E20 (the sum over zeros), E21 (the line Re s = 9/20), E22 (the shift for one character), E9 and
Theorem 6.1 remain open. Only the statement with `DirichletGRH` as a hypothesis is conditional.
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

end

end Farey
