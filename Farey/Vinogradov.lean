import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# C43 · Vinogradov systems

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound for the Mertens function (C18). In this repository it rests on the
Vinogradov–Korobov growth bound for ζ (C29), whose exponential-sum input C37 needs Vinogradov's
mean value theorem C36. C36 follows Karatsuba's p-adic argument (see Cook, Hughes, Li, Mudgal,
Robert and Yung, arXiv:2207.01097, §3):

* C43 (this file): the counting function J_{s,k}(P), its trivial bounds and translation
  invariance;
* still in C36: Newton–Girard (J_{k,k}(P) ≤ k! P^k), Linnik's lemma on congruences modulo p^k,
  Karatsuba's iteration step J_{s,k}(P) ≪_k p^(2s−2k+k(k−1)/2) P^k J_{s−k,k}(P/p), and the
  iteration from J_{k,k}.

## Proved here (C43)

* `vinogradovSystem k s x y`: x₁^j + … + x_s^j = y₁^j + … + y_s^j for 1 ≤ j ≤ k (natural
  numbers; decidable).
* `vinogradovJ s k P`: the number J_{s,k}(P) of pairs of s-tuples of integers in [1, P] with
  x₁^j + … + x_s^j = y₁^j + … + y_s^j for 1 ≤ j ≤ k. A tuple is a map `Fin s → Fin P`, and the
  integer xᵢ is `(x i : ℕ) + 1`.
* `vinogradovJ_le`: J_{s,k}(P) ≤ P^(2s).
* `pow_le_vinogradovJ`: P^s ≤ J_{s,k}(P), from the diagonal solutions xᵢ = yᵢ.
* `vinogradov_system_shift` and `vinogradov_system_shift_iff`: in any commutative ring,
  ∑ (xᵢ + c)^j = ∑ (yᵢ + c)^j for 1 ≤ j ≤ k if and only if ∑ xᵢ^j = ∑ yᵢ^j for 1 ≤ j ≤ k,
  by the binomial expansion ∑ᵢ (xᵢ + c)^j = ∑_{m≤j} C(j, m) c^(j−m) ∑ᵢ xᵢ^m.

These are elementary. Not proved here: the integral representation of J_{s,k}(P), Newton–Girard,
Linnik's lemma, the iteration step and the mean value theorem itself (C36), Korobov's bound (C37)
and the growth bound C29, so C22 and C18 remain open.
-/

namespace Farey

/-- The Vinogradov system of degree k: x₁^j + … + x_s^j = y₁^j + … + y_s^j for 1 ≤ j ≤ k. -/
def vinogradovSystem (k s : ℕ) (x y : Fin s → ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, ∑ i, x i ^ j = ∑ i, y i ^ j

instance (k s : ℕ) (x y : Fin s → ℕ) : Decidable (vinogradovSystem k s x y) := by
  unfold vinogradovSystem
  infer_instance

/-- J_{s,k}(P): the number of solutions of x₁^j + … + x_s^j = y₁^j + … + y_s^j (1 ≤ j ≤ k) in
integers 1 ≤ xᵢ, yᵢ ≤ P, written as maps `Fin s → Fin P` with xᵢ = `(x i : ℕ) + 1`. -/
def vinogradovJ (s k P : ℕ) : ℕ :=
  (Finset.univ.filter fun xy : (Fin s → Fin P) × (Fin s → Fin P) =>
    vinogradovSystem k s (fun i => (xy.1 i : ℕ) + 1) (fun i => (xy.2 i : ℕ) + 1)).card

/-- C43. J_{s,k}(P) ≤ P^(2s). -/
theorem vinogradovJ_le (s k P : ℕ) : vinogradovJ s k P ≤ P ^ (2 * s) := by
  unfold vinogradovJ
  calc _ ≤ (Finset.univ : Finset ((Fin s → Fin P) × (Fin s → Fin P))).card :=
        Finset.card_filter_le _ _
    _ = P ^ (2 * s) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring

/-- C43. P^s ≤ J_{s,k}(P), from the diagonal solutions. -/
theorem pow_le_vinogradovJ (s k P : ℕ) : P ^ s ≤ vinogradovJ s k P := by
  unfold vinogradovJ
  have hcard : (Finset.univ : Finset (Fin s → Fin P)).card = P ^ s := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun x => (x, x)) ?_ ?_
  · intro x _
    simp [vinogradovSystem]
  · intro a _ b _ h
    exact (Prod.mk.inj h).1

/-- ∑ᵢ (xᵢ + c)^j = ∑_{m≤j} (∑ᵢ xᵢ^m) c^(j−m) C(j, m). -/
private lemma sum_add_pow {R : Type*} [CommRing R] {s : ℕ} (x : Fin s → R) (c : R) (j : ℕ) :
    ∑ i, (x i + c) ^ j =
      ∑ m ∈ Finset.range (j + 1), (∑ i, x i ^ m) * c ^ (j - m) * (j.choose m : R) := by
  simp_rw [add_pow, Finset.sum_mul]
  exact Finset.sum_comm

/-- C43. Translation invariance of the Vinogradov system: if ∑ xᵢ^j = ∑ yᵢ^j for 1 ≤ j ≤ k,
then ∑ (xᵢ + c)^j = ∑ (yᵢ + c)^j for 1 ≤ j ≤ k. -/
theorem vinogradov_system_shift {R : Type*} [CommRing R] {s k : ℕ} (x y : Fin s → R) (c : R)
    (h : ∀ j ∈ Finset.Icc 1 k, ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ j ∈ Finset.Icc 1 k, ∑ i, (x i + c) ^ j = ∑ i, (y i + c) ^ j := by
  intro j hj
  have hjk := (Finset.mem_Icc.mp hj).2
  rw [sum_add_pow x c j, sum_add_pow y c j]
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [pow_zero]
  · have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [h m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- C43. Translation invariance of the Vinogradov system, both directions. -/
theorem vinogradov_system_shift_iff {R : Type*} [CommRing R] {s k : ℕ} (x y : Fin s → R)
    (c : R) :
    (∀ j ∈ Finset.Icc 1 k, ∑ i, (x i + c) ^ j = ∑ i, (y i + c) ^ j) ↔
      ∀ j ∈ Finset.Icc 1 k, ∑ i, x i ^ j = ∑ i, y i ^ j := by
  constructor
  · intro h
    have h' := vinogradov_system_shift (fun i => x i + c) (fun i => y i + c) (-c) h
    simpa only [add_neg_cancel_right] using h'
  · exact vinogradov_system_shift x y c

end Farey
