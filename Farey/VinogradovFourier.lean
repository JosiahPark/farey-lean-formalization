import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# G4 · Orthogonality for Vinogradov systems

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. Vinogradov's mean value theorem (C36) is
proved by Karatsuba's iteration (G3), which compares numbers of solutions of the system
∑ xᵢ^j = ∑ yᵢ^j (1 ≤ j ≤ k) restricted to residue classes. Those comparisons use the
representation of such a count as a mean of |F|², which is usually written as an integral over
the torus [0, 1)^k. Here it is a finite sum over (ℤ/M)^k, so no measure theory is needed.

## Proved here (G4)

* `vinoExpSum M v A θ`: F_A(θ) = ∑_{a ∈ A} e((θ₁ v(a)₁ + … + θ_k v(a)_k)/M) for θ ∈ (ℤ/M)^k,
  with e the standard additive character of ℤ/M.
* `card_eq_sum_vinoExpSum`: if |v(a)_j − w(b)_j| < M for all a ∈ A, b ∈ B and j, then
  M^k · #{(a, b) ∈ A × B : v(a) = w(b)} = ∑_θ F_A(θ) F_B(−θ).
* `vinoExpSum_neg`: F_A(−θ) is the complex conjugate of F_A(θ).
* `card_mul_pow_eq_sum_norm_sq`: M^k · #{(a, b) ∈ A × A : v(a) = v(b)} = ∑_θ |F_A(θ)|².

Not proved here: Hölder's inequality over residue classes (G5), the counts in Karatsuba's
iteration (G6, G7), the iteration itself (G3) and the mean value theorem (C36).
-/

open scoped ComplexConjugate

namespace Farey

/-- e(∑ f) = ∏ e(f) for the standard additive character of ℤ/M. -/
private lemma stdAddChar_sum {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (f : ι → ZMod M) :
    ZMod.stdAddChar (∑ j ∈ s, f j) = ∏ j ∈ s, ZMod.stdAddChar (f j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- ∑_{θ ∈ (ℤ/M)^k} e(θ · d) is M^k if every d_j ≡ 0 (mod M), and 0 otherwise. -/
private lemma sum_stdAddChar_dot {k M : ℕ} [NeZero M] (d : Fin k → ℤ) :
    ∑ θ : Fin k → ZMod M, ZMod.stdAddChar (∑ j, θ j * (d j : ZMod M)) =
      if ∀ j, (d j : ZMod M) = 0 then (M : ℂ) ^ k else 0 := by
  simp_rw [stdAddChar_sum]
  have h2 : ∑ θ : Fin k → ZMod M, ∏ j, ZMod.stdAddChar (θ j * (d j : ZMod M)) =
      ∏ j, ∑ t : ZMod M, ZMod.stdAddChar (t * (d j : ZMod M)) :=
    (Fintype.prod_sum fun j (t : ZMod M) => ZMod.stdAddChar (t * (d j : ZMod M))).symm
  rw [h2]
  by_cases h : ∀ j, (d j : ZMod M) = 0
  · rw [if_pos h]
    simp [h, ZMod.card]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), if_neg hj, Nat.cast_zero]

/-- G4. The exponential sum F_A(θ) = ∑_{a ∈ A} e((θ₁ v(a)₁ + … + θ_k v(a)_k)/M) for
θ ∈ (ℤ/M)^k. -/
noncomputable def vinoExpSum {α : Type*} {k : ℕ} (M : ℕ) [NeZero M] (v : α → Fin k → ℤ)
    (A : Finset α) (θ : Fin k → ZMod M) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (∑ j, θ j * (v a j : ZMod M))

/-- G4. Orthogonality: if |v(a)_j − w(b)_j| < M for all a ∈ A, b ∈ B and j, then
M^k · #{(a, b) ∈ A × B : v(a) = w(b)} = ∑_{θ ∈ (ℤ/M)^k} F_A(θ) F_B(−θ). -/
theorem card_eq_sum_vinoExpSum {α β : Type*} {k M : ℕ} [NeZero M]
    (v : α → Fin k → ℤ) (w : β → Fin k → ℤ) (A : Finset α) (B : Finset β)
    (hM : ∀ a ∈ A, ∀ b ∈ B, ∀ j, |v a j - w b j| < M) :
    (((A ×ˢ B).filter fun ab => v ab.1 = w ab.2).card : ℂ) * (M : ℂ) ^ k =
      ∑ θ, vinoExpSum M v A θ * vinoExpSum M w B (-θ) := by
  have key : ∀ a ∈ A, ∀ b ∈ B, ∑ θ : Fin k → ZMod M,
      ZMod.stdAddChar (∑ j, θ j * (v a j : ZMod M)) *
        ZMod.stdAddChar (∑ j, (-θ) j * (w b j : ZMod M)) =
      if v a = w b then (M : ℂ) ^ k else 0 := by
    intro a ha b hb
    have h1 : ∀ θ : Fin k → ZMod M, ZMod.stdAddChar (∑ j, θ j * (v a j : ZMod M)) *
        ZMod.stdAddChar (∑ j, (-θ) j * (w b j : ZMod M)) =
        ZMod.stdAddChar (∑ j, θ j * ((v a j - w b j : ℤ) : ZMod M)) := by
      intro θ
      rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.neg_apply, Int.cast_sub]
      ring
    simp_rw [h1]
    rw [sum_stdAddChar_dot]
    by_cases hab : v a = w b
    · rw [if_pos hab, if_pos]
      intro j
      rw [hab, sub_self, Int.cast_zero]
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      funext j
      have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h j)
      have := Int.eq_zero_of_abs_lt_dvd hj (hM a ha b hb j)
      linarith
  have hR : ∑ θ : Fin k → ZMod M,
      (∑ a ∈ A, ZMod.stdAddChar (∑ j, θ j * (v a j : ZMod M))) *
        (∑ b ∈ B, ZMod.stdAddChar (∑ j, (-θ) j * (w b j : ZMod M))) =
      ∑ a ∈ A, ∑ b ∈ B, if v a = w b then (M : ℂ) ^ k else 0 := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b hb => key a ha b hb
  unfold vinoExpSum
  rw [hR, Finset.natCast_card_filter, Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : v a = w b <;> simp [h]

/-- G4. F_A(−θ) is the complex conjugate of F_A(θ). -/
theorem vinoExpSum_neg {α : Type*} {k M : ℕ} [NeZero M] (v : α → Fin k → ℤ) (A : Finset α)
    (θ : Fin k → ZMod M) : vinoExpSum M v A (-θ) = conj (vinoExpSum M v A θ) := by
  unfold vinoExpSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : 0 < ringChar (ZMod M) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne M)
  rw [AddChar.starComp_apply hc, AddChar.inv_apply]
  congr 1
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- G4. M^k · #{(a, b) ∈ A × A : v(a) = v(b)} = ∑_{θ ∈ (ℤ/M)^k} |F_A(θ)|², when
|v(a)_j − v(b)_j| < M for all a, b ∈ A and j. -/
theorem card_mul_pow_eq_sum_norm_sq {α : Type*} {k M : ℕ} [NeZero M]
    (v : α → Fin k → ℤ) (A : Finset α) (hM : ∀ a ∈ A, ∀ b ∈ A, ∀ j, |v a j - v b j| < M) :
    (((A ×ˢ A).filter fun ab => v ab.1 = v ab.2).card : ℝ) * (M : ℝ) ^ k =
      ∑ θ, ‖vinoExpSum M v A θ‖ ^ 2 := by
  have h := card_eq_sum_vinoExpSum v v A A hM
  simp_rw [vinoExpSum_neg, Complex.mul_conj'] at h
  have h2 : (((((A ×ˢ A).filter fun ab => v ab.1 = v ab.2).card : ℝ) * (M : ℝ) ^ k : ℝ) : ℂ) =
      ((∑ θ, ‖vinoExpSum M v A θ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact h
  exact_mod_cast h2

end Farey
