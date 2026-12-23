import Farey.DirichletLogDeriv

/-!
# E19, E20 · Good heights and the sum over zeros for the contour shift of E9

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The proof moves each
contour integral of (6.7) from Re s = 2 to a line left of Re s = 1/2 along heights T_j that stay
≫ 1/log T_j away from the ordinates of the zeros, so that L′/L(s, χ) = O(log² T_j) on the
horizontal segments and the horizontal integrals tend to zero; the residues at the zeros form the
absolutely convergent sum (6.8). Item E9 is split into E19 (these heights), E20 (the sum over
zeros), E21 (the line Re s = 9/20), E22 (the shift for one character) and the assembly E9;
E19–E22 are planned for this file.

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

## Not proved here

E21 (the line Re s = 9/20), E22 (the shift for one character), E9 and Theorem 6.1 remain open.
Only the statements with `DirichletGRH` as a hypothesis are conditional.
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

end

end Farey
