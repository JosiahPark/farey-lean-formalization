import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# G4, G5 · Orthogonality and Hölder's inequality for Vinogradov systems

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

## Proved here (G5)

* `monoVec`, `powVec`, `vinoVec`: the power vectors (t, …, t^k), (∑ xᵢ, …, ∑ xᵢ^k) and that of a
  tuple split into blocks (z, u).
* `vinoCount k Z T`: N(Z; T₁, …, T_m), the number of (z, u, z′, u′) with z, z′ ∈ Z,
  u, u′ ∈ T₁ × ⋯ × T_m and ∑ zᵢ^j + ∑ uᵢ^j = ∑ z′ᵢ^j + ∑ u′ᵢ^j for 1 ≤ j ≤ k.
* `mul_vinoCount_le_sum`: m · N(Z; T₁, …, T_m) ≤ ∑ᵢ N(Z; Tᵢ, …, Tᵢ).
* `vinoCount_biUnion_le`: if T is the disjoint union of S_c over c ∈ C, then
  N(Z; T, …, T) ≤ |C|^(2m−1) ∑_c N(Z; S_c, …, S_c).

Not proved here: the counts in Karatsuba's iteration (G6, G7), the iteration itself (G3) and the
mean value theorem (C36).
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


/-! ## G5 · Hölder over residue classes -/

/-- The power vector (t, t², …, t^k) of an integer t. -/
def monoVec (k : ℕ) (t : ℤ) : Fin k → ℤ := fun j => t ^ ((j : ℕ) + 1)

/-- The power-sum vector (∑ xᵢ, ∑ xᵢ², …, ∑ xᵢ^k) of a tuple x. -/
def powVec (k : ℕ) {ι : Type*} [Fintype ι] (x : ι → ℤ) : Fin k → ℤ :=
  fun j => ∑ i, x i ^ ((j : ℕ) + 1)

/-- The power-sum vector of a tuple (z, u) split into two blocks. -/
def vinoVec (k : ℕ) {a m : ℕ} (p : (Fin a → ℤ) × (Fin m → ℤ)) : Fin k → ℤ :=
  powVec k p.1 + powVec k p.2

/-- G5. N(Z; T₁, …, T_m): the number of (z, u, z′, u′) with z, z′ ∈ Z, u, u′ ∈ T₁ × ⋯ × T_m and
∑ zᵢ^j + ∑ uᵢ^j = ∑ z′ᵢ^j + ∑ u′ᵢ^j for 1 ≤ j ≤ k. -/
def vinoCount (k : ℕ) {a m : ℕ} (Z : Finset (Fin a → ℤ)) (T : Fin m → Finset ℤ) : ℕ :=
  (((Z ×ˢ Fintype.piFinset T) ×ˢ (Z ×ˢ Fintype.piFinset T)).filter fun ab =>
    vinoVec k ab.1 = vinoVec k ab.2).card

/-- e(θ · v(z, u)) = e(θ · v(z)) ∏ᵢ e(θ · (uᵢ, …, uᵢ^k)). -/
private lemma stdAddChar_vinoVec {k a m M : ℕ} [NeZero M] (θ : Fin k → ZMod M)
    (z : Fin a → ℤ) (u : Fin m → ℤ) :
    ZMod.stdAddChar (∑ j, θ j * ((vinoVec k (z, u) j : ℤ) : ZMod M)) =
      ZMod.stdAddChar (∑ j, θ j * (powVec k z j : ZMod M)) *
        ∏ i, ZMod.stdAddChar (∑ j, θ j * (monoVec k (u i) j : ZMod M)) := by
  have e : ∀ j, θ j * ((vinoVec k (z, u) j : ℤ) : ZMod M) =
      θ j * (powVec k z j : ZMod M) + ∑ i, θ j * (monoVec k (u i) j : ZMod M) := by
    intro j
    simp only [vinoVec, Pi.add_apply, powVec, monoVec, Int.cast_add, Int.cast_sum, mul_add,
      Finset.mul_sum]
  have hswap : ∑ j, ∑ i, θ j * (monoVec k (u i) j : ZMod M) =
      ∑ i, ∑ j, θ j * (monoVec k (u i) j : ZMod M) := Finset.sum_comm
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, hswap,
    AddChar.map_add_eq_mul]
  congr 1
  exact stdAddChar_sum _ _

/-- F_{Z × T₁ × ⋯ × T_m}(θ) = F_Z(θ) ∏ᵢ F_{Tᵢ}(θ). -/
private lemma vinoExpSum_vinoVec {k a m M : ℕ} [NeZero M] (Z : Finset (Fin a → ℤ))
    (T : Fin m → Finset ℤ) (θ : Fin k → ZMod M) :
    vinoExpSum M (vinoVec k) (Z ×ˢ Fintype.piFinset T) θ =
      vinoExpSum M (powVec k) Z θ * ∏ i, vinoExpSum M (monoVec k) (T i) θ := by
  unfold vinoExpSum
  rw [Finset.sum_product]
  simp_rw [stdAddChar_vinoVec, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  exact (Finset.prod_univ_sum T fun i t =>
    ZMod.stdAddChar (∑ j, θ j * (monoVec k t j : ZMod M))).symm

/-- |F_{Z × T₁ × ⋯ × T_m}(θ)|² = |F_Z(θ)|² ∏ᵢ |F_{Tᵢ}(θ)|². -/
private lemma norm_sq_vinoExpSum_vinoVec {k a m M : ℕ} [NeZero M] (Z : Finset (Fin a → ℤ))
    (T : Fin m → Finset ℤ) (θ : Fin k → ZMod M) :
    ‖vinoExpSum M (vinoVec k) (Z ×ˢ Fintype.piFinset T) θ‖ ^ 2 =
      ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 * ∏ i, ‖vinoExpSum M (monoVec k) (T i) θ‖ ^ 2 := by
  rw [vinoExpSum_vinoVec, norm_mul, norm_prod, mul_pow, Finset.prod_pow]

/-- One modulus M that serves G4 for every Z × T₁ × ⋯ × T_m with all Tᵢ ⊆ U. -/
private lemma exists_modulus (k : ℕ) {a m : ℕ} (Z : Finset (Fin a → ℤ)) (U : Finset ℤ) :
    ∃ M : ℕ, 0 < M ∧ ∀ T : Fin m → Finset ℤ, (∀ i, T i ⊆ U) →
      ∀ x ∈ Z ×ˢ Fintype.piFinset T, ∀ y ∈ Z ×ˢ Fintype.piFinset T, ∀ j,
        |vinoVec k x j - vinoVec k y j| < M := by
  set A := Z ×ˢ Fintype.piFinset (fun _ : Fin m => U) with hA
  set S : ℤ := ∑ x ∈ A, ∑ j, |vinoVec k x j| with hSdef
  have hS : ∀ x ∈ A, ∀ j, |vinoVec k x j| ≤ S := by
    intro x hx j
    calc |vinoVec k x j| ≤ ∑ j', |vinoVec k x j'| :=
          Finset.single_le_sum (f := fun j' => |vinoVec k x j'|) (fun j' _ => abs_nonneg _)
            (Finset.mem_univ j)
      _ ≤ S := Finset.single_le_sum (f := fun x => ∑ j', |vinoVec k x j'|)
            (fun x _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) hx
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨(2 * S + 1).toNat, by omega, ?_⟩
  intro T hT x hx y hy j
  have hsub : ∀ w ∈ Z ×ˢ Fintype.piFinset T, w ∈ A := by
    intro w hw
    rw [Finset.mem_product, Fintype.mem_piFinset] at hw
    rw [hA, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hw.1, fun i => hT i (hw.2 i)⟩
  have h1 := abs_le.mp (hS x (hsub x hx) j)
  have h2 := abs_le.mp (hS y (hsub y hy) j)
  rw [Int.toNat_of_nonneg (by omega), abs_sub_lt_iff]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- N(Z; T₁, …, T_m) M^k = ∑_θ |F_Z(θ)|² ∏ᵢ |F_{Tᵢ}(θ)|² (G4). -/
private lemma vinoCount_mul_pow_eq {k a m M : ℕ} [NeZero M] (Z : Finset (Fin a → ℤ))
    (T : Fin m → Finset ℤ)
    (hM : ∀ x ∈ Z ×ˢ Fintype.piFinset T, ∀ y ∈ Z ×ˢ Fintype.piFinset T, ∀ j,
      |vinoVec k x j - vinoVec k y j| < M) :
    (vinoCount k Z T : ℝ) * (M : ℝ) ^ k =
      ∑ θ, ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 *
        ∏ i, ‖vinoExpSum M (monoVec k) (T i) θ‖ ^ 2 := by
  have h := card_mul_pow_eq_sum_norm_sq (vinoVec k) (Z ×ˢ Fintype.piFinset T) hM
  simp_rw [norm_sq_vinoExpSum_vinoVec] at h
  exact h

/-- The AM–GM inequality m ∏ xᵢ ≤ ∑ xᵢ^m for m nonnegative reals. -/
private lemma mul_prod_le_sum_pow {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (m : ℝ) * ∏ i, x i ≤ ∑ i, x i ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ∏ i, (x i ^ m) ^ ((m : ℝ)⁻¹) ≤ ∑ i, (m : ℝ)⁻¹ * x i ^ m :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹) (fun i => x i ^ m)
      (fun _ _ => inv_nonneg.mpr hm'.le)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hm'.ne')
      (fun i _ => pow_nonneg (hx i) m)
  have e : ∏ i, (x i ^ m) ^ ((m : ℝ)⁻¹) = ∏ i, x i :=
    Finset.prod_congr rfl fun i _ => Real.pow_rpow_inv_natCast (hx i) hm.ne'
  rw [e, ← Finset.mul_sum] at h
  calc (m : ℝ) * ∏ i, x i ≤ (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i, x i ^ m) :=
        mul_le_mul_of_nonneg_left h hm'.le
    _ = ∑ i, x i ^ m := by rw [← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul]

/-- |∑_{c ∈ C} F_c|^(n+1) ≤ |C|^n ∑_{c ∈ C} |F_c|^(n+1). -/
private lemma norm_sum_pow_le {ι : Type*} (C : Finset ι) (F : ι → ℂ) {n : ℕ} :
    ‖∑ c ∈ C, F c‖ ^ (n + 1) ≤ (C.card : ℝ) ^ n * ∑ c ∈ C, ‖F c‖ ^ (n + 1) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have h1 : ‖∑ c ∈ C, F c‖ ^ (n + 1) ≤ (∑ c ∈ C, ‖F c‖) ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
  have h2 := pow_sum_div_card_le_sum_pow (s := C) (f := fun c => ‖F c‖)
    (fun c _ => norm_nonneg _) n
  rw [div_le_iff₀ (by positivity)] at h2
  calc ‖∑ c ∈ C, F c‖ ^ (n + 1) ≤ (∑ c ∈ C, ‖F c‖) ^ (n + 1) := h1
    _ ≤ (∑ c ∈ C, ‖F c‖ ^ (n + 1)) * (C.card : ℝ) ^ n := h2
    _ = (C.card : ℝ) ^ n * ∑ c ∈ C, ‖F c‖ ^ (n + 1) := mul_comm _ _

/-- G5. m · N(Z; T₁, …, T_m) ≤ ∑ᵢ N(Z; Tᵢ, …, Tᵢ), so N(Z; T₁, …, T_m) is at most the largest
N(Z; Tᵢ, …, Tᵢ). By G4 and the AM–GM inequality m ∏ᵢ |F_{Tᵢ}|² ≤ ∑ᵢ |F_{Tᵢ}|^(2m). -/
theorem mul_vinoCount_le_sum (k : ℕ) {a m : ℕ} (hm : 0 < m) (Z : Finset (Fin a → ℤ))
    (T : Fin m → Finset ℤ) :
    m * vinoCount k Z T ≤ ∑ i, vinoCount k Z (fun _ : Fin m => T i) := by
  obtain ⟨M, hM0, hM⟩ := exists_modulus k (m := m) Z (Finset.univ.biUnion T)
  haveI : NeZero M := ⟨hM0.ne'⟩
  have hT : ∀ i, T i ⊆ Finset.univ.biUnion T := fun i =>
    Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
  have hA := vinoCount_mul_pow_eq (M := M) Z T (hM T hT)
  have hAi : ∀ i, (vinoCount k Z (fun _ : Fin m => T i) : ℝ) * (M : ℝ) ^ k =
      ∑ θ, ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 *
        (‖vinoExpSum M (monoVec k) (T i) θ‖ ^ 2) ^ m := by
    intro i
    rw [vinoCount_mul_pow_eq (M := M) Z _ (hM _ fun _ => hT i)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : (0 : ℝ) < (M : ℝ) ^ k := by positivity
  have key : (m : ℝ) * (vinoCount k Z T : ℝ) * (M : ℝ) ^ k ≤
      (∑ i, (vinoCount k Z (fun _ : Fin m => T i) : ℝ)) * (M : ℝ) ^ k := by
    rw [mul_assoc, hA, Finset.sum_mul]
    simp_rw [hAi]
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [← Finset.mul_sum]
    have hz : 0 ≤ ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 := by positivity
    have hg := mul_prod_le_sum_pow hm (fun i => ‖vinoExpSum M (monoVec k) (T i) θ‖ ^ 2)
      fun i => by positivity
    calc _ = ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 *
          ((m : ℝ) * ∏ i, ‖vinoExpSum M (monoVec k) (T i) θ‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hz
  have h := le_of_mul_le_mul_right key hpos
  exact_mod_cast h

/-- G5. If T is the disjoint union of the classes S_c over c ∈ C and m ≥ 1, then
N(Z; T, …, T) ≤ |C|^(2m−1) ∑_{c ∈ C} N(Z; S_c, …, S_c) (m copies), from
|∑_c F_{S_c}|^(2m) ≤ |C|^(2m−1) ∑_c |F_{S_c}|^(2m). -/
theorem vinoCount_biUnion_le (k : ℕ) {a m : ℕ} (hm : 0 < m) (Z : Finset (Fin a → ℤ))
    {ι : Type*} [DecidableEq ι] (C : Finset ι) (S : ι → Finset ℤ)
    (hS : (C : Set ι).PairwiseDisjoint S) :
    vinoCount k Z (fun _ : Fin m => C.biUnion S) ≤
      C.card ^ (2 * m - 1) * ∑ c ∈ C, vinoCount k Z (fun _ : Fin m => S c) := by
  obtain ⟨M, hM0, hM⟩ := exists_modulus k (m := m) Z (C.biUnion S)
  haveI : NeZero M := ⟨hM0.ne'⟩
  have hU := vinoCount_mul_pow_eq (M := M) Z (fun _ : Fin m => C.biUnion S)
    (hM _ fun _ => subset_rfl)
  have hc : ∀ c ∈ C, (vinoCount k Z (fun _ : Fin m => S c) : ℝ) * (M : ℝ) ^ k =
      ∑ θ, ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 *
        ‖vinoExpSum M (monoVec k) (S c) θ‖ ^ (2 * m) := by
    intro c hcC
    rw [vinoCount_mul_pow_eq (M := M) Z _
      (hM _ fun _ => Finset.subset_biUnion_of_mem S hcC)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hsplit : ∀ θ, vinoExpSum M (monoVec k) (C.biUnion S) θ =
      ∑ c ∈ C, vinoExpSum M (monoVec k) (S c) θ := by
    intro θ
    unfold vinoExpSum
    exact Finset.sum_biUnion hS
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
  have hpos : (0 : ℝ) < (M : ℝ) ^ k := by positivity
  have key : (vinoCount k Z (fun _ : Fin m => C.biUnion S) : ℝ) * (M : ℝ) ^ k ≤
      ((C.card : ℝ) ^ (2 * m - 1) *
        ∑ c ∈ C, (vinoCount k Z (fun _ : Fin m => S c) : ℝ)) * (M : ℝ) ^ k := by
    rw [hU, mul_assoc, Finset.sum_mul, Finset.sum_congr rfl hc, Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ => ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hsplit]
    rw [← Finset.mul_sum, show 2 * m - 1 = n by omega, hn]
    have hz : 0 ≤ ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 := by positivity
    have h1 := norm_sum_pow_le C (fun c => vinoExpSum M (monoVec k) (S c) θ) (n := n)
    calc _ ≤ ‖vinoExpSum M (powVec k) Z θ‖ ^ 2 * ((C.card : ℝ) ^ n *
          ∑ c ∈ C, ‖vinoExpSum M (monoVec k) (S c) θ‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h1 hz
      _ = _ := by ring
  have h := le_of_mul_le_mul_right key hpos
  exact_mod_cast h

end Farey
