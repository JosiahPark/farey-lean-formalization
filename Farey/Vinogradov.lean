import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# C43, G1 · Vinogradov systems and Newton–Girard

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound for the Mertens function (C18). In this repository it rests on the
Vinogradov–Korobov growth bound for ζ (C29), whose exponential-sum input C37 needs Vinogradov's
mean value theorem C36. C36 follows Karatsuba's p-adic argument (see Cook, Hughes, Li, Mudgal,
Robert and Yung, arXiv:2207.01097, §3):

* C43 (this file): the counting function J_{s,k}(P), its trivial bounds and translation
  invariance;
* G1 (this file): Newton–Girard, so J_{k,k}(P) ≤ k! P^k;
* G2: Linnik's lemma on congruences modulo p^k;
* G3: Karatsuba's iteration step J_{s,k}(P) ≪_k p^(2s−2k+k(k−1)/2) P^k J_{s−k,k}(P/p);
* C36: the iteration from J_{k,k}.

Group G holds the steps of C36 because the next free ids in group C would collide with the
paper-result ids C44, C53 and C74.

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

## Proved here (G1)

* `prod_X_sub_C_eq_of_powerSum_eq`: over a commutative ring in which 1, …, n are invertible,
  equal power sums ∑ aᵢ^j = ∑ bᵢ^j for 1 ≤ j ≤ n give ∏ (X − aᵢ) = ∏ (X − bᵢ).
* `map_univ_eq_of_powerSum_eq`: over a field in which 1, …, n are nonzero, n-tuples with equal
  power sums ∑ aᵢ^j for 1 ≤ j ≤ n have the same values with multiplicity (Newton's identities,
  Vieta's formulas and the roots of ∏ (X − aᵢ)).
* `exists_perm_of_map_univ_eq`: tuples with the same values with multiplicity differ by a
  permutation of the indices.
* `vinogradovJ_self_le`: J_{k,k}(P) ≤ k! P^k.

These are elementary. Not proved here: the integral representation of J_{s,k}(P), Linnik's lemma
(G2), the iteration step (G3), the mean value theorem itself (C36), Korobov's bound (C37) and the
growth bound C29, so C22 and C18 remain open.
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

/-! ## G1 · Newton–Girard -/

open MvPolynomial in
/-- Newton's identities at a point a: m e_m(a) = (−1)^(m+1) ∑_{i+j=m, i<m} (−1)^i e_i(a) p_j(a),
where e_i(a) is the i-th elementary symmetric function and p_j(a) = ∑ aᵢ^j. -/
private lemma mul_esymm_eval {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (m : ℕ) :
    (m : K) * (Finset.univ.val.map a).esymm m = (-1) ^ (m + 1) *
      ∑ q ∈ Finset.antidiagonal m with q.1 < m,
        (-1) ^ q.1 * (Finset.univ.val.map a).esymm q.1 * ∑ i, a i ^ q.2 := by
  have h := congrArg (aeval a) (MvPolynomial.mul_esymm_eq_sum (Fin n) K m)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    aeval_esymm_eq_multiset_esymm, psum, aeval_X] at h
  exact h

/-- Equal power sums p_j for 1 ≤ j ≤ n give equal elementary symmetric functions e_m for m ≤ n,
when 1, …, n are invertible. -/
private lemma esymm_eq_of_powerSum_eq {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (hR : ∀ m ∈ Finset.Icc 1 n, IsUnit (m : R))
    (h : ∀ j ∈ Finset.Icc 1 n, ∑ i, a i ^ j = ∑ i, b i ^ j) :
    ∀ m ≤ n, (Finset.univ.val.map a).esymm m = (Finset.univ.val.map b).esymm m := by
  intro m
  refine Nat.strong_induction_on m fun m ih hm => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Multiset.esymm_zero]
  · apply (hR m (Finset.mem_Icc.mpr ⟨hm0, hm⟩)).mul_left_cancel
    rw [mul_esymm_eval a m, mul_esymm_eval b m]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hq
    rw [ih q.1 hq.2 (by omega), h q.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-- G1. Newton–Girard over a commutative ring in which 1, …, n are invertible: if
∑ aᵢ^j = ∑ bᵢ^j for 1 ≤ j ≤ n, then ∏ (X − aᵢ) = ∏ (X − bᵢ). Newton's identities give equal
elementary symmetric functions, which are the coefficients up to sign (Vieta). -/
theorem prod_X_sub_C_eq_of_powerSum_eq {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (hR : ∀ m ∈ Finset.Icc 1 n, IsUnit (m : R))
    (h : ∀ j ∈ Finset.Icc 1 n, ∑ i, a i ^ j = ∑ i, b i ^ j) :
    ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod =
      ((Finset.univ.val.map b).map fun r => Polynomial.X - Polynomial.C r).prod := by
  have hE := esymm_eq_of_powerSum_eq a b hR h
  have hca : Multiset.card (Finset.univ.val.map a) = n := by simp
  have hcb : Multiset.card (Finset.univ.val.map b) = n := by simp
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hca, hcb]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hE j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- G1. Newton–Girard: over a field in which 1, …, n are nonzero (characteristic 0, or a prime
p > n), two n-tuples with ∑ aᵢ^j = ∑ bᵢ^j for 1 ≤ j ≤ n have the same values with multiplicity,
because ∏ (X − aᵢ) = ∏ (X − bᵢ) have the same roots. -/
theorem map_univ_eq_of_powerSum_eq {K : Type*} [Field K] {n : ℕ} (a b : Fin n → K)
    (hK : ∀ m ∈ Finset.Icc 1 n, (m : K) ≠ 0)
    (h : ∀ j ∈ Finset.Icc 1 n, ∑ i, a i ^ j = ∑ i, b i ^ j) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  have hpoly := prod_X_sub_C_eq_of_powerSum_eq a b (fun m hm => (hK m hm).isUnit) h
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hpoly

/-- G1. Two tuples with the same values, counted with multiplicity, differ by a permutation of
the indices: y = x ∘ σ. Both sorted rearrangements are the same list. -/
theorem exists_perm_of_map_univ_eq {α : Type*} [LinearOrder α] {n : ℕ} {x y : Fin n → α}
    (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  have hs : x ∘ Tuple.sort x = y ∘ Tuple.sort y :=
    List.ofFn_injective <| List.Perm.eq_of_sortedLE
      (Tuple.monotone_sort x).sortedLE_ofFn (Tuple.monotone_sort y).sortedLE_ofFn
      (((Tuple.sort x).ofFn_comp_perm x).trans
        (h.trans ((Tuple.sort y).ofFn_comp_perm y).symm))
  refine ⟨(Tuple.sort y).symm.trans (Tuple.sort x), funext fun i => ?_⟩
  have hi := congrFun hs ((Tuple.sort y).symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact hi.symm

/-- A solution of the Vinogradov system with s = k, read in [1, P], has y a rearrangement of x
(G1 over ℚ). -/
private lemma map_univ_eq_of_vinogradovSystem {k P : ℕ} {x y : Fin k → Fin P}
    (h : vinogradovSystem k k (fun i => (x i : ℕ) + 1) (fun i => (y i : ℕ) + 1)) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  unfold vinogradovSystem at h
  let g : Fin P → ℚ := fun v => ((v : ℕ) : ℚ) + 1
  have hg : Function.Injective g := fun v w hvw => Fin.ext (by simpa [g] using hvw)
  apply Multiset.map_injective hg
  rw [Multiset.map_map, Multiset.map_map]
  refine map_univ_eq_of_powerSum_eq (g ∘ x) (g ∘ y) (fun m hm => ?_) (fun j hj => ?_)
  · exact Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  · have hj' := h j hj
    simp only [Function.comp_apply, g]
    exact_mod_cast hj'

/-- G1. J_{k,k}(P) ≤ k! P^k: every solution with s = k is (x, x ∘ σ) for a tuple x and a
permutation σ, by Newton–Girard. -/
theorem vinogradovJ_self_le (k P : ℕ) : vinogradovJ k k P ≤ k.factorial * P ^ k := by
  unfold vinogradovJ
  calc _ ≤ (Finset.univ.image fun xσ : (Fin k → Fin P) × Equiv.Perm (Fin k) =>
          (xσ.1, xσ.1 ∘ xσ.2)).card := by
        refine Finset.card_le_card ?_
        intro xy hxy
        rw [Finset.mem_filter] at hxy
        obtain ⟨σ, hσ⟩ := exists_perm_of_map_univ_eq (map_univ_eq_of_vinogradovSystem hxy.2)
        exact Finset.mem_image.mpr ⟨(xy.1, σ), Finset.mem_univ _, Prod.ext rfl hσ.symm⟩
    _ ≤ (Finset.univ : Finset ((Fin k → Fin P) × Equiv.Perm (Fin k))).card :=
        Finset.card_image_le
    _ = k.factorial * P ^ k := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_perm]
        ring

end Farey
