import Farey.DirichletShift

/-!
# E9 and E5 · The contour shift for the inert-prime sum and Theorem 6.1

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. By (6.6) and (6.7)
(E8, `inertSum_eq_sum_character_contours`),
S_D(y) = φ(q)⁻¹ ∑_{ψ mod q} [I(ψ, y) − I(ψχ_D, y)], where I(χ, y) = (2π)⁻¹ ∫ g(2 + it) dt with
g(s) = −L′/L(s, χ) y^(s−1)/(s(s − 1)). Under Dirichlet GRH, E22 shifts each I(χ, y) to
κ_χ log y + c_χ + O(y^(−1/2)), with κ_χ = 1 for the principal character and 0 otherwise. Every twist
ψχ_D is nonprincipal for an odd prime D ∤ q (E12, `inertTwist_ne_one`), so only ψ = 1 contributes
a logarithm, and S_D(y) = log y/φ(q) + c + O(y^(−1/2)).

## Proved here

Assume `DirichletGRH`, let q ≥ 1 and let D be an odd prime with D ∤ q.

* `exists_inertSum_bound_of_grh`: there are constants c and C with
  |S_D(y) − log y/φ(q) − c| ≤ C y^(−1/2) for every y ≥ 1, with
  c = Re(φ(q)⁻¹ ∑_ψ (c_ψ − c_{ψχ_D})) and C = φ(q)⁻¹ ∑_ψ (C_ψ + C_{ψχ_D}) from E22.
* `exists_inertRemainder_bound_of_grh`: hence the limit c_D of (6.2) exists and equals c, and the
  remainder R_D(y) = S_D(y) − log y/φ(q) − c_D of (6.2) satisfies |R_D(y)| ≤ C y^(−1/2) for y ≥ 1
  (`abs_weightedRemainder_le_of_bound`).
* `exists_inertSmooth_bound_of_grh`: so A_D(u) of (6.3) satisfies |A_D(u)| ≤ C e^(1/8) e^(u/2)
  for every real u (`abs_inertSmooth_le`), the bound (6.4) for A_D.

## Theorem 6.1 (E5)

* `inertSmooth_le_exp_of_grh`: (6.4), |A_D(u)| ≤ C e^(u/2) for every real u, with all prime powers
  and with primes only (E7 removes the higher prime powers, `abs_inertPrimeSmooth_le`).
* `inert_family_average_le_exp_of_grh`: (6.5), for a finite set P of odd primes not dividing q the
  average of A_D over P at u = a n^(2/3) is at most K e^(a n^(2/3)/2) (`family_average_le_exp`).

## Not proved here

Nothing further in Section 6. Only the statements with `DirichletGRH` as a
hypothesis are conditional. Nothing in the paper was contradicted or weakened.
-/

namespace Farey
noncomputable section

open Complex

/-- The algebra of E9: if S = a ∑_i (I_i − I′_i) with a ≥ 0, ∑_i κ_i = L, and
|I_i − κ_i − c_i| ≤ C_i w and |I′_i − c′_i| ≤ C′_i w, then
|S − aL − Re(a ∑_i (c_i − c′_i))| ≤ a ∑_i (C_i + C′_i) w. -/
private lemma abs_sub_le_of_sum {ι : Type*} (s : Finset ι) (I I' κ c c' : ι → ℂ)
    (C C' : ι → ℝ) (a L S w : ℝ) (ha : 0 ≤ a)
    (hS : (S : ℂ) = (a : ℂ) * ∑ i ∈ s, (I i - I' i)) (hκ : ∑ i ∈ s, κ i = (L : ℂ))
    (h : ∀ i ∈ s, ‖I i - κ i - c i‖ ≤ C i * w) (h' : ∀ i ∈ s, ‖I' i - c' i‖ ≤ C' i * w) :
    |S - a * L - ((a : ℂ) * ∑ i ∈ s, (c i - c' i)).re| ≤ (a * ∑ i ∈ s, (C i + C' i)) * w := by
  have hid : (S : ℂ) - (a : ℂ) * (L : ℂ) - (a : ℂ) * ∑ i ∈ s, (c i - c' i) =
      (a : ℂ) * ∑ i ∈ s, ((I i - κ i - c i) - (I' i - c' i)) := by
    rw [hS, ← hκ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hre : S - a * L - ((a : ℂ) * ∑ i ∈ s, (c i - c' i)).re =
      ((S : ℂ) - (a : ℂ) * (L : ℂ) - (a : ℂ) * ∑ i ∈ s, (c i - c' i)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hid, norm_mul, Complex.norm_of_nonneg ha, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)) ha
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h i hi) (h' i hi))

/-- E9. Under `DirichletGRH`, for q ≥ 1 and an odd prime D ∤ q there are constants c and C with
|S_D(y) − log y/φ(q) − c| ≤ C y^(−1/2) for every y ≥ 1: E8 writes S_D(y) as
φ(q)⁻¹ ∑_ψ [I(ψ, y) − I(ψχ_D, y)], E22 gives each I(χ, y) = κ_χ log y + c_χ + O(y^(−1/2)), and
κ_ψ = 1 only for ψ = 1 while every twist ψχ_D is nonprincipal (E12). -/
theorem exists_inertSum_bound_of_grh (hGRH : DirichletGRH) {q D : ℕ} [NeZero q] [Fact D.Prime]
    (hD : D ≠ 2) (hDq : ¬ D ∣ q) :
    ∃ c C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |inertSum q D y - (Nat.totient q : ℝ)⁻¹ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  classical
  choose c C hC h using fun ψ : DirichletCharacter ℂ q => exists_shift_log_bound_of_grh hGRH ψ
  choose c' C' hC' h' using fun ψ : DirichletCharacter ℂ q =>
    exists_shift_log_bound_of_grh hGRH (inertTwist D ψ)
  refine ⟨((((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ) * ∑ ψ : DirichletCharacter ℂ q, (c ψ - c' ψ)).re,
    (Nat.totient q : ℝ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, (C ψ + C' ψ), fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hS : ((inertSum q D y : ℝ) : ℂ) = (((Nat.totient q : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ ψ : DirichletCharacter ℂ q,
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, shiftIntegrand ψ y (contourPoint 2 t)) -
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ t : ℝ, shiftIntegrand (inertTwist D ψ) y (contourPoint 2 t)) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inertSum_eq_sum_character_contours q D hy0
  have hκ : ∑ ψ : DirichletCharacter ℂ q, (if ψ = 1 then (Real.log y : ℂ) else 0) =
      (Real.log y : ℂ) := by
    simp
  have htw : ∀ ψ : DirichletCharacter ℂ q,
      ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, shiftIntegrand (inertTwist D ψ) y (contourPoint 2 t)) -
        c' ψ‖ ≤ C' ψ * y ^ (-(1 / 2 : ℝ)) := fun ψ => by
    have h2 := h' ψ y hy
    rw [ite_eq_right (inertTwist_ne_one hD hDq ψ), sub_zero] at h2
    exact h2
  exact abs_sub_le_of_sum Finset.univ
    (fun ψ => (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, shiftIntegrand ψ y (contourPoint 2 t))
    (fun ψ => (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, shiftIntegrand (inertTwist D ψ) y (contourPoint 2 t))
    (fun ψ => if ψ = 1 then (Real.log y : ℂ) else 0) c c' C C' _ _ _ _ (by positivity) hS hκ
    (fun ψ _ => h ψ y hy) (fun ψ _ => htw ψ)

/-- E9. Hence the limit c_D of (6.2) exists, and the remainder R_D(y) = S_D(y) − log y/φ(q) − c_D
satisfies |R_D(y)| ≤ C y^(−1/2) for y ≥ 1. -/
theorem exists_inertRemainder_bound_of_grh (hGRH : DirichletGRH) {q D : ℕ} [NeZero q]
    [Fact D.Prime] (hD : D ≠ 2) (hDq : ¬ D ∣ q) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c, C, h⟩ := exists_inertSum_bound_of_grh hGRH hD hDq
  exact ⟨C, fun y hy => abs_weightedRemainder_le_of_bound h hy⟩

/-- E9 with E6: under `DirichletGRH`, A_D(u) of (6.3) satisfies |A_D(u)| ≤ C e^(1/8) e^(u/2) for
every real u, the bound (6.4) for A_D. -/
theorem exists_inertSmooth_bound_of_grh (hGRH : DirichletGRH) {q D : ℕ} [NeZero q]
    [Fact D.Prime] (hD : D ≠ 2) (hDq : ¬ D ∣ q) :
    ∃ C : ℝ, ∀ u : ℝ, |inertSmooth q D u| ≤ C * Real.exp (1 / 8) * Real.exp (u / 2) := by
  obtain ⟨C, hC⟩ := exists_inertRemainder_bound_of_grh hGRH hD hDq
  exact ⟨C, fun u => abs_inertSmooth_le hC u⟩

/-! ## E5 · Theorem 6.1 -/

/-- E5, Theorem 6.1, (6.4). Under `DirichletGRH`, for q ≥ 1 and an odd prime D ∤ q there is C with
|A_D(u)| ≤ C e^(u/2) for every real u, for the sum over all prime powers (`inertSmooth`) and for
the sum over primes only (`inertPrimeSmooth`): E9 bounds R_D, E6 turns that into the bound on A_D,
and E7 removes the higher prime powers at a cost of 18(log 4 + 4) in the constant. -/
theorem inertSmooth_le_exp_of_grh (hGRH : DirichletGRH) {q D : ℕ} [NeZero q] [Fact D.Prime]
    (hD : D ≠ 2) (hDq : ¬ D ∣ q) :
    ∃ C : ℝ, ∀ u : ℝ, |inertSmooth q D u| ≤ C * Real.exp (u / 2) ∧
      |inertPrimeSmooth q D u| ≤ C * Real.exp (u / 2) := by
  obtain ⟨C, hC⟩ := exists_inertRemainder_bound_of_grh hGRH hD hDq
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨(C + 18 * (Real.log 4 + 4)) * Real.exp (1 / 8), fun u => ⟨?_, ?_⟩⟩
  · calc |inertSmooth q D u| ≤ C * Real.exp (1 / 8) * Real.exp (u / 2) := abs_inertSmooth_le hC u
      _ ≤ (C + 18 * (Real.log 4 + 4)) * Real.exp (1 / 8) * Real.exp (u / 2) := by
        have he : 0 ≤ Real.exp (1 / 8) * Real.exp (u / 2) := by positivity
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 18 * (Real.log 4 + 4)) he]
  · exact abs_inertPrimeSmooth_le hC u

/-- E5, Theorem 6.1, (6.5). Under `DirichletGRH`, for q ≥ 1 and a finite set P of odd primes not
dividing q there is K such that, for every real a and every n, the average over D ∈ P of A_D at
u = a n^(2/3) is at most K e^(a n^(2/3)/2), with all prime powers and with primes only. -/
theorem inert_family_average_le_exp_of_grh (hGRH : DirichletGRH) {q : ℕ} [NeZero q]
    {P : Finset ℕ} (hP : ∀ D ∈ P, D.Prime ∧ D ≠ 2 ∧ ¬ D ∣ q) :
    ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ),
      |(P.card : ℝ)⁻¹ * ∑ D ∈ P, inertSmooth q D (a * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
          K * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) ∧
        |(P.card : ℝ)⁻¹ * ∑ D ∈ P, inertPrimeSmooth q D (a * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
          K * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) := by
  have hR : ∀ D ∈ P, ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
    intro D hD
    obtain ⟨hp, h2, hq⟩ := hP D hD
    haveI : Fact D.Prime := ⟨hp⟩
    exact exists_inertRemainder_bound_of_grh hGRH h2 hq
  have hR' : ∀ D ∈ P, ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |inertPrimeRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
    intro D hD
    obtain ⟨C, hC⟩ := hR D hD
    exact ⟨_, fun y hy => abs_inertPrimeRemainder_le hC hy⟩
  obtain ⟨K₁, hK₁⟩ := family_average_le_exp (R := fun D => inertRemainder q D) hR
  obtain ⟨K₂, hK₂⟩ := family_average_le_exp (R := fun D => inertPrimeRemainder q D) hR'
  have hE : ∀ a : ℝ, ∀ n : ℕ, 0 ≤ Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) :=
    fun a n => (Real.exp_pos _).le
  refine ⟨max K₁ K₂, fun a n => ⟨(hK₁ a n).trans ?_, (hK₂ a n).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hE a n)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hE a n)

end

end Farey
