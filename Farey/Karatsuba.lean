import Farey.Vinogradov
import Farey.VinogradovFourier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# G8, G6, G7, G9, G3 · Karatsuba's iteration step

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. Vinogradov's mean value theorem (C36) rests on
Karatsuba's iteration step (G3), which compares J_{s+k,k}(P) with J_{s+k,k}(⌈P/p⌉) and
J_{s,k}(⌈P/p⌉) for a prime p > k with P ≤ p^k. Write v(x) = (∑ xᵢ, …, ∑ xᵢ^k) and
⌈P/p⌉ = (P + p − 1)/p (natural-number division).

## Proved here (G8, fibre counts)

* `fibreEnergy v A`: the number of (a, b) ∈ A × A with v(a) = v(b).
* `card_shift_le_fibreEnergy`: #{(a, b) ∈ A × A : v(a) = v(b) + d} ≤ #{(a, b) : v(a) = v(b)}.
* `fibreEnergy_le_of_cover`: if A is covered by the sets S_c, c ∈ C, then the count for A is at
  most |C| times the sum of the counts for the S_c.
* `vinogradovJ_eq_fibreEnergy`: J_{s,k}(Q) counts the pairs (w, w′) of s-tuples in [1, Q] ⊆ ℤ
  with v(w) = v(w′).
* `vinoVec_shift_iff`: translation invariance (C43) for tuples in two blocks.

## Proved here (G6, distinct residues)

* `vinoCount_distinct_le`: for a prime p > k, P ≤ p^k and a residue c, the solutions with z, z′
  in [1, P]^k having entries distinct modulo p, and u, u′ ∈ [1, P]^s with all entries ≡ c
  (mod p), number at most k! p^(k(k−1)/2) P^k J_{s,k}(⌈P/p⌉).

## Proved here (G7, few residue classes)

* `fewPatterns p n k`: the patterns in (ℤ/p)^n with fewer than k distinct values;
  `card_fewPatterns_le`: there are at most C(p, k−1)(k−1)^n of them, for 1 ≤ k ≤ p + 1.
* `fibreEnergy_fewPatterns_le`: the pairs (x, y) of n-tuples in [1, P] with v(x) = v(y) and both
  residue patterns in B = `fewPatterns p n k` number at most |B|² J_{n,k}(⌈P/p⌉).

## Proved here (G9, choosing k coordinates)

* `fibreEnergy_manyPatterns_le`: the pairs whose residue patterns have at least k distinct values
  number at most C(k + s, k)² N(D; [1, P], …, [1, P]) with D = `distinctTuples p P k`.

## Proved here (G3, the iteration step)

* `karatsuba_step`: for a prime p > k, s ≥ 1 and P ≤ p^k,
  J_{k+s,k}(P) ≤ 2|B|² J_{k+s,k}(⌈P/p⌉) + 2 C(k + s, k)² p^(2s) k! p^(k(k−1)/2) P^k J_{s,k}(⌈P/p⌉).

Not proved here: the iteration down to J_{k,k} and the mean value theorem itself (C36), Korobov's
bound (C37) and the growth bound C29, so C22 and C18 remain open.
-/

namespace Farey

/-! ## G8 · Fibre counts -/

/-- G8. The number of pairs (a, b) ∈ A × A with v(a) = v(b). -/
def fibreEnergy {α β : Type*} [DecidableEq β] (v : α → β) (A : Finset α) : ℕ :=
  ((A ×ˢ A).filter fun ab => v ab.1 = v ab.2).card

/-- Sorting the pairs with v(a) = v(b) + d by h = v(b). -/
private lemma card_shift_eq_sum {α β : Type*} [DecidableEq β] [AddGroup β] (v : α → β)
    (A : Finset α) (I : Finset β) (hI : ∀ a ∈ A, v a ∈ I) (d : β) :
    ((A ×ˢ A).filter fun ab => v ab.1 = v ab.2 + d).card =
      ∑ h ∈ I, (A.filter fun a => v a = h + d).card * (A.filter fun a => v a = h).card := by
  have hmaps : ∀ ab ∈ (A ×ˢ A).filter (fun ab => v ab.1 = v ab.2 + d), v ab.2 ∈ I :=
    fun ab hab => hI _ (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ab : α × α => v ab.2) (t := I) hmaps]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hbh⟩
    exact ⟨⟨ha, by rw [hab, hbh]⟩, hb, hbh⟩
  · rintro ⟨⟨ha, hah⟩, hb, hbh⟩
    exact ⟨⟨⟨ha, hb⟩, by rw [hah, hbh]⟩, hbh⟩

private lemma fibreEnergy_eq_sum {α β : Type*} [DecidableEq β] [AddGroup β] (v : α → β)
    (A : Finset α) (I : Finset β) (hI : ∀ a ∈ A, v a ∈ I) :
    fibreEnergy v A =
      ∑ h ∈ I, (A.filter fun a => v a = h).card * (A.filter fun a => v a = h).card := by
  simpa only [fibreEnergy, add_zero] using card_shift_eq_sum v A I hI 0

private lemma two_mul_mul_le (x y : ℕ) : 2 * (x * y) ≤ x * x + y * y := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

/-- G8. #{(a, b) ∈ A × A : v(a) = v(b) + d} ≤ #{(a, b) ∈ A × A : v(a) = v(b)}, by
2 r(h + d) r(h) ≤ r(h + d)² + r(h)² for the fibre sizes r of v. -/
theorem card_shift_le_fibreEnergy {α β : Type*} [DecidableEq β] [AddGroup β] (v : α → β)
    (A : Finset α) (d : β) :
    ((A ×ˢ A).filter fun ab => v ab.1 = v ab.2 + d).card ≤ fibreEnergy v A := by
  have hI : ∀ a ∈ A, v a ∈ A.image v := fun a ha => Finset.mem_image_of_mem v ha
  rw [card_shift_eq_sum v A (A.image v) hI d, fibreEnergy_eq_sum v A (A.image v) hI]
  have h2 : ∑ h ∈ A.image v,
      (A.filter fun a => v a = h + d).card * (A.filter fun a => v a = h + d).card ≤
      ∑ h ∈ A.image v, (A.filter fun a => v a = h).card * (A.filter fun a => v a = h).card := by
    calc ∑ h ∈ A.image v,
          (A.filter fun a => v a = h + d).card * (A.filter fun a => v a = h + d).card =
        ∑ h ∈ (A.image v).image (fun h => h + d),
          (A.filter fun a => v a = h).card * (A.filter fun a => v a = h).card :=
          (Finset.sum_image (f := fun h =>
            (A.filter fun a => v a = h).card * (A.filter fun a => v a = h).card)
            (fun x _ y _ hxy => add_right_cancel hxy)).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_ne_zero fun h _ hne => ?_
          have h0 : (A.filter fun a => v a = h).card ≠ 0 := by
            intro h0
            apply hne
            show (A.filter fun a => v a = h).card * (A.filter fun a => v a = h).card = 0
            rw [h0, Nat.zero_mul]
          obtain ⟨a, ha⟩ := Finset.card_ne_zero.mp h0
          rw [Finset.mem_filter] at ha
          exact Finset.mem_image.mpr ⟨a, ha.1, ha.2⟩
  have h4 := Finset.sum_le_sum fun h (_ : h ∈ A.image v) =>
    two_mul_mul_le (A.filter fun a => v a = h + d).card (A.filter fun a => v a = h).card
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h4
  linarith

/-- G8. Cauchy–Schwarz over a cover: if every a ∈ A lies in some S_c with c ∈ C, then
#{(a, b) ∈ A × A : v(a) = v(b)} ≤ |C| ∑_{c ∈ C} #{(a, b) ∈ S_c × S_c : v(a) = v(b)}. -/
theorem fibreEnergy_le_of_cover {α β ι : Type*} [DecidableEq β] [AddGroup β] (v : α → β)
    (A : Finset α) (C : Finset ι) (S : ι → Finset α) (hA : ∀ a ∈ A, ∃ c ∈ C, a ∈ S c) :
    fibreEnergy v A ≤ C.card * ∑ c ∈ C, fibreEnergy v (S c) := by
  classical
  have hIA : ∀ a ∈ A, v a ∈ (C.biUnion S).image v := by
    intro a ha
    obtain ⟨c, hc, hac⟩ := hA a ha
    exact Finset.mem_image_of_mem v (Finset.mem_biUnion.mpr ⟨c, hc, hac⟩)
  have hIS : ∀ c ∈ C, ∀ a ∈ S c, v a ∈ (C.biUnion S).image v := fun c hc a ha =>
    Finset.mem_image_of_mem v (Finset.mem_biUnion.mpr ⟨c, hc, ha⟩)
  rw [fibreEnergy_eq_sum v A _ hIA,
    Finset.sum_congr rfl fun c hc => fibreEnergy_eq_sum v (S c) _ (hIS c hc),
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have h1 : (A.filter fun a => v a = h).card ≤
      ∑ c ∈ C, ((S c).filter fun a => v a = h).card := by
    refine (Finset.card_le_card (t := C.biUnion fun c => (S c).filter fun a => v a = h)
      ?_).trans Finset.card_biUnion_le
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨c, hc, hac⟩ := hA a ha.1
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hac, ha.2⟩⟩
  have h2 := sq_sum_le_card_mul_sum_sq (s := C)
    (f := fun c => ((S c).filter fun a => v a = h).card)
  simp only [sq, Nat.cast_id] at h2
  exact (Nat.mul_le_mul h1 h1).trans h2

private lemma succ_mem_Icc {Q : ℕ} (x : Fin Q) :
    ((x : ℕ) : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) Q := by
  have := x.isLt
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The Vinogradov system for `Fin s → Fin Q` in terms of the integer vector v. -/
private lemma vinogradovSystem_iff_powVec {s k Q : ℕ} (x y : Fin s → Fin Q) :
    vinogradovSystem k s (fun i => (x i : ℕ) + 1) (fun i => (y i : ℕ) + 1) ↔
      powVec k (fun i => ((x i : ℕ) : ℤ) + 1) = powVec k (fun i => ((y i : ℕ) : ℤ) + 1) := by
  constructor
  · intro h
    funext j
    have hj : ∑ i, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) = ∑ i, ((y i : ℕ) + 1) ^ ((j : ℕ) + 1) :=
      h ((j : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    change ∑ i, (((x i : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1) =
      ∑ i, (((y i : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1)
    exact_mod_cast hj
  · intro h j hj
    have hj' := Finset.mem_Icc.mp hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hm : ∑ i, (((x i : ℕ) : ℤ) + 1) ^ (m + 1) = ∑ i, (((y i : ℕ) : ℤ) + 1) ^ (m + 1) :=
      congrFun h ⟨m, by omega⟩
    change ∑ i, ((x i : ℕ) + 1) ^ (m + 1) = ∑ i, ((y i : ℕ) + 1) ^ (m + 1)
    exact_mod_cast hm

/-- G8. J_{s,k}(Q) is the number of pairs (w, w′) of s-tuples of integers in [1, Q] with
∑ wᵢ^j = ∑ w′ᵢ^j for 1 ≤ j ≤ k. -/
theorem vinogradovJ_eq_fibreEnergy (s k Q : ℕ) :
    vinogradovJ s k Q =
      fibreEnergy (powVec k) (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) Q) := by
  have pull : ∀ w : Fin s → ℤ, (∀ i, w i ∈ Finset.Icc (1 : ℤ) Q) →
      ∃ x : Fin s → Fin Q, (fun i => ((x i : ℕ) : ℤ) + 1) = w := by
    intro w hw
    refine ⟨fun i => ⟨(w i - 1).toNat, ?_⟩, funext fun i => ?_⟩
    · have := Finset.mem_Icc.mp (hw i)
      omega
    · have := Finset.mem_Icc.mp (hw i)
      change (((w i - 1).toNat : ℕ) : ℤ) + 1 = w i
      omega
  unfold vinogradovJ fibreEnergy
  refine Finset.card_bij (fun xy _ =>
    ((fun i => ((xy.1 i : ℕ) : ℤ) + 1), (fun i => ((xy.2 i : ℕ) : ℤ) + 1))) ?_ ?_ ?_
  · intro xy hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => succ_mem_Icc _,
        Fintype.mem_piFinset.mpr fun i => succ_mem_Icc _⟩,
      (vinogradovSystem_iff_powVec _ _).mp (Finset.mem_filter.mp hxy).2⟩
  · intro a _ b _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_)
    · have hi : ((a.1 i : ℕ) : ℤ) + 1 = ((b.1 i : ℕ) : ℤ) + 1 := congrFun h1 i
      omega
    · have hi : ((a.2 i : ℕ) : ℤ) + 1 = ((b.2 i : ℕ) : ℤ) + 1 := congrFun h2 i
      omega
  · rintro ⟨w, w'⟩ h
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp h
    obtain ⟨hw, hw'⟩ := Finset.mem_product.mp hp
    obtain ⟨x, rfl⟩ := pull w (Fintype.mem_piFinset.mp hw)
    obtain ⟨y, rfl⟩ := pull w' (Fintype.mem_piFinset.mp hw')
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (vinogradovSystem_iff_powVec x y).mpr he⟩, rfl⟩

/-- Two blocks (z, u) as one concatenated tuple. -/
private lemma vinoVec_eq_iff (k : ℕ) {a m : ℕ} (x y : (Fin a → ℤ) × (Fin m → ℤ)) :
    vinoVec k x = vinoVec k y ↔ ∀ j ∈ Finset.Icc 1 k,
      ∑ i, Fin.append x.1 x.2 i ^ j = ∑ i, Fin.append y.1 y.2 i ^ j := by
  have hsum : ∀ (w : (Fin a → ℤ) × (Fin m → ℤ)) (j : ℕ),
      ∑ i, Fin.append w.1 w.2 i ^ j = ∑ i, w.1 i ^ j + ∑ i, w.2 i ^ j := by
    intro w j
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  constructor
  · intro h j hj
    have hj' := Finset.mem_Icc.mp hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [hsum, hsum]
    exact congrFun h ⟨m, by omega⟩
  · intro h
    funext j
    have hj := h ((j : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    rw [hsum, hsum] at hj
    exact hj

/-- G8. Translation invariance for tuples in two blocks: v(z + c, u + c) = v(z′ + c, u′ + c) if
and only if v(z, u) = v(z′, u′) (C43). -/
theorem vinoVec_shift_iff (k : ℕ) {a m : ℕ} (c : ℤ) (z z' : Fin a → ℤ) (u u' : Fin m → ℤ) :
    vinoVec k ((fun i => z i + c), (fun i => u i + c)) =
        vinoVec k ((fun i => z' i + c), (fun i => u' i + c)) ↔
      vinoVec k (z, u) = vinoVec k (z', u') := by
  have happ : ∀ (f : Fin a → ℤ) (g : Fin m → ℤ),
      Fin.append (fun i => f i + c) (fun i => g i + c) = fun i => Fin.append f g i + c := by
    intro f g
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  refine (vinoVec_eq_iff k _ _).trans (Iff.trans ?_ (vinoVec_eq_iff k _ _).symm)
  have h := vinogradov_system_shift_iff (k := k) (Fin.append z u) (Fin.append z' u') c
  simpa only [happ] using h

/-- If v(z, c₀ + q w) = v(z′, c₀ + q w′), then translating by −c₀ gives
∑ (zᵢ − c₀)^j + q^j ∑ wᵢ^j = ∑ (z′ᵢ − c₀)^j + q^j ∑ w′ᵢ^j for 1 ≤ j ≤ k. -/
private lemma shifted_equation {k a s : ℕ} (c₀ q : ℤ) {z z' : Fin a → ℤ} {w w' : Fin s → ℤ}
    (h : vinoVec k (z, fun i => c₀ + q * w i) = vinoVec k (z', fun i => c₀ + q * w' i))
    (j : Fin k) :
    ∑ i, (z i - c₀) ^ ((j : ℕ) + 1) + q ^ ((j : ℕ) + 1) * powVec k w j =
      ∑ i, (z' i - c₀) ^ ((j : ℕ) + 1) + q ^ ((j : ℕ) + 1) * powVec k w' j := by
  have h1 := congrFun ((vinoVec_shift_iff k (-c₀) z z' (fun i => c₀ + q * w i)
    (fun i => c₀ + q * w' i)).mpr h) j
  change ∑ i, (z i + -c₀) ^ ((j : ℕ) + 1) + ∑ i, (c₀ + q * w i + -c₀) ^ ((j : ℕ) + 1) =
    ∑ i, (z' i + -c₀) ^ ((j : ℕ) + 1) + ∑ i, (c₀ + q * w' i + -c₀) ^ ((j : ℕ) + 1) at h1
  have e : ∀ t : Fin s → ℤ, ∑ i, (c₀ + q * t i + -c₀) ^ ((j : ℕ) + 1) =
      q ^ ((j : ℕ) + 1) * powVec k t j := by
    intro t
    change _ = q ^ ((j : ℕ) + 1) * ∑ i, t i ^ ((j : ℕ) + 1)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_pow]
    congr 1
    ring
  rw [e, e] at h1
  simpa only [sub_eq_add_neg] using h1

/-- The integers t ≡ c (mod p) in [1, P]. -/
def residueClass (p P : ℕ) (c : ℤ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) P).filter fun t => t ≡ c [ZMOD p]

/-- The integers t ≡ c (mod p) in [1, P] are t = c₀ + p ψ(t) with 1 ≤ ψ(t) ≤ ⌈P/p⌉. -/
private lemma exists_class_param {p : ℕ} (hp : 0 < p) (P : ℕ) (c : ℤ) :
    ∃ (c₀ : ℤ) (ψ : ℤ → ℤ), ∀ t ∈ residueClass p P c,
      ψ t ∈ Finset.Icc (1 : ℤ) (((P + p - 1) / p : ℕ) : ℤ) ∧ t = c₀ + p * ψ t := by
  refine ⟨-((-c) % p), fun t => (t + (-c) % p) / p, fun t ht => ?_⟩
  obtain ⟨ht1, htc⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht0, htP⟩ := Finset.mem_Icc.mp ht1
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hr0 := Int.emod_nonneg (-c) hpZ.ne'
  have hrp := Int.emod_lt_of_pos (-c) hpZ
  have hdvd : (p : ℤ) ∣ t + (-c) % p := by
    have h1 : t + (-c) % p ≡ c + (-c) [ZMOD p] := htc.add (Int.mod_modEq _ _)
    rw [add_neg_cancel] at h1
    exact Int.modEq_zero_iff_dvd.mp h1
  obtain ⟨w, hw⟩ := hdvd
  have hψ : (t + (-c) % p) / p = w := by rw [hw, Int.mul_ediv_cancel_left _ hpZ.ne']
  have hw1 : 1 ≤ w := by
    by_contra hneg
    have hw0 : w ≤ 0 := by omega
    nlinarith
  have hw2 : w * p < P + p := by
    rw [mul_comm]
    linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
  have hn : n * p < P + p := by exact_mod_cast hw2
  have hn2 : n ≤ (P + p - 1) / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  constructor
  · change (t + (-c) % p) / p ∈ Finset.Icc (1 : ℤ) (((P + p - 1) / p : ℕ) : ℤ)
    rw [hψ]
    exact Finset.mem_Icc.mpr ⟨hw1, by exact_mod_cast hn2⟩
  · change t = -((-c) % p) + p * ((t + (-c) % p) / p)
    rw [hψ, ← hw]
    ring

/-- `shifted_equation` for blocks u, u′ with all entries ≡ c (mod p). -/
private lemma class_equation {k a s p P : ℕ} {c c₀ B : ℤ} {ψ : ℤ → ℤ}
    (hψ : ∀ t ∈ residueClass p P c, ψ t ∈ Finset.Icc (1 : ℤ) B ∧ t = c₀ + p * ψ t)
    {z z' : Fin a → ℤ} {u u' : Fin s → ℤ} (hu : ∀ i, u i ∈ residueClass p P c)
    (hu' : ∀ i, u' i ∈ residueClass p P c) (he : vinoVec k (z, u) = vinoVec k (z', u'))
    (j : Fin k) :
    ∑ i, (z i - c₀) ^ ((j : ℕ) + 1) + (p : ℤ) ^ ((j : ℕ) + 1) * powVec k (fun i => ψ (u i)) j =
      ∑ i, (z' i - c₀) ^ ((j : ℕ) + 1) +
        (p : ℤ) ^ ((j : ℕ) + 1) * powVec k (fun i => ψ (u' i)) j := by
  apply shifted_equation c₀ (p : ℤ)
  have e1 : (fun i => c₀ + (p : ℤ) * ψ (u i)) = u := funext fun i => (hψ _ (hu i)).2.symm
  have e2 : (fun i => c₀ + (p : ℤ) * ψ (u' i)) = u' := funext fun i => (hψ _ (hu' i)).2.symm
  rw [e1, e2]
  exact he

/-! ## G6 · Distinct residues -/

/-- The k-tuples of integers in [1, P] whose entries are pairwise distinct modulo p. -/
def distinctTuples (p P k : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) P).filter fun z =>
    ∀ i l, z i ≡ z l [ZMOD p] → i = l

private lemma exists_residue_map (N : ℕ) (hN : 0 < N) (c : ℤ) :
    ∃ φ : ℤ → Fin N, ∀ t, ((φ t : ℕ) : ℤ) = (t - c) % (N : ℤ) := by
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨fun t => ⟨((t - c) % (N : ℤ)).toNat, ?_⟩, fun t => ?_⟩
  · have h1 := Int.emod_nonneg (t - c) hNZ.ne'
    have h2 := Int.emod_lt_of_pos (t - c) hNZ
    omega
  · exact Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ.ne')

/-- For fixed z′, Linnik's lemma bounds the z ∈ [1, P]^k with entries distinct modulo p and
∑ (zᵢ − c₀)^j ≡ ∑ (z′ᵢ − c₀)^j (mod p^j) for 1 ≤ j ≤ k. -/
private lemma card_admissible_le {p k P : ℕ} (hp : p.Prime) (hk : k < p) (hP : P ≤ p ^ k)
    (c₀ : ℤ) (z' : Fin k → ℤ) :
    ((distinctTuples p P k).filter fun z => ∀ j ∈ Finset.Icc 1 k,
      (∑ i, (z i - c₀) ^ j) ≡ ∑ i, (z' i - c₀) ^ j [ZMOD (p : ℤ) ^ j]).card ≤
        k.factorial * p ^ (k * (k - 1) / 2) := by
  have hN : 0 < p ^ k := pow_pos hp.pos k
  obtain ⟨φ, hφ⟩ := exists_residue_map (p ^ k) hN c₀
  have hφ' : ∀ t, ((φ t : ℕ) : ℤ) ≡ t - c₀ [ZMOD ((p ^ k : ℕ) : ℤ)] := by
    intro t
    rw [hφ t]
    exact Int.mod_modEq _ _
  refine le_trans ?_ (linnik_lemma hp hk fun j => ∑ i, (z' i - c₀) ^ j)
  refine Finset.card_le_card_of_injOn (fun z i => φ (z i)) ?_ ?_
  · intro z hz
    obtain ⟨hzD, hzs⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    obtain ⟨-, hzd⟩ := Finset.mem_filter.mp hzD
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, And.intro ?_ ?_⟩)
    · intro i l hil
      have hk0 : k ≠ 0 := by
        have := i.isLt
        omega
      have hdvd : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_pow]
        exact dvd_pow_self _ hk0
      have h1 : ((φ (z i) : ℕ) : ℤ) ≡ ((φ (z l) : ℕ) : ℤ) [ZMOD p] :=
        Int.natCast_modEq_iff.mpr hil
      have h2 : z i - c₀ ≡ z l - c₀ [ZMOD p] :=
        ((hφ' (z i)).of_dvd hdvd).symm.trans (h1.trans ((hφ' (z l)).of_dvd hdvd))
      have h3 := h2.add_right c₀
      rw [sub_add_cancel, sub_add_cancel] at h3
      exact hzd i l h3
    · intro j hj
      have hdvd : (p : ℤ) ^ j ∣ ((p ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_pow]
        exact pow_dvd_pow _ (Finset.mem_Icc.mp hj).2
      have h1 : (∑ i, ((φ (z i) : ℕ) : ℤ) ^ j) ≡ ∑ i, (z i - c₀) ^ j [ZMOD (p : ℤ) ^ j] :=
        Int.ModEq.sum fun i _ => ((hφ' (z i)).of_dvd hdvd).pow j
      exact h1.trans (hzs j hj)
  · intro z hz y hy hzy
    have hz1 := Fintype.mem_piFinset.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1).1
    have hy1 := Fintype.mem_piFinset.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1
    funext i
    have hi : φ (z i) = φ (y i) := congrFun hzy i
    have h1 : z i - c₀ ≡ y i - c₀ [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      refine (hφ' (z i)).symm.trans ?_
      rw [hi]
      exact hφ' (y i)
    have hPZ : (P : ℤ) ≤ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hP
    have hzi := Finset.mem_Icc.mp (hz1 i)
    have hyi := Finset.mem_Icc.mp (hy1 i)
    have h0 : y i - c₀ - (z i - c₀) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd h1.dvd ?_
      rw [abs_lt]
      constructor <;> linarith [hzi.1, hzi.2, hyi.1, hyi.2]
    linarith

/-- G6. For a prime p > k, P ≤ p^k and a residue c, the number of (z, u, z′, u′) with
∑ zᵢ^j + ∑ uᵢ^j = ∑ z′ᵢ^j + ∑ u′ᵢ^j for 1 ≤ j ≤ k, where z, z′ ∈ [1, P]^k have entries pairwise
distinct modulo p and u, u′ ∈ [1, P]^s have all entries ≡ c (mod p), is at most
k! p^(k(k−1)/2) P^k J_{s,k}(⌈P/p⌉). -/
theorem vinoCount_distinct_le {p k P : ℕ} (s : ℕ) (hp : p.Prime) (hk : k < p)
    (hP : P ≤ p ^ k) (c : ℤ) :
    vinoCount k (distinctTuples p P k) (fun _ : Fin s => residueClass p P c) ≤
      k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vinogradovJ s k ((P + p - 1) / p) := by
  obtain ⟨c₀, ψ, hψ⟩ := exists_class_param hp.pos P c
  have hAdm : (((distinctTuples p P k) ×ˢ (distinctTuples p P k)).filter
      fun zz => ∀ j ∈ Finset.Icc 1 k,
        (∑ i, (zz.1 i - c₀) ^ j) ≡ ∑ i, (zz.2 i - c₀) ^ j [ZMOD (p : ℤ) ^ j]).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) * P ^ k := by
    have hD : (distinctTuples p P k).card ≤ P ^ k := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      simp
    refine (Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd)
      (t := distinctTuples p P k) ?_ (k.factorial * p ^ (k * (k - 1) / 2)) ?_).trans
      (Nat.mul_le_mul_left _ hD)
    · intro zz hzz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hzz).1).2
    · intro z' _
      refine le_trans ?_ (card_admissible_le hp hk hP c₀ z')
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro zz hzz
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hzz)
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        refine Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h3).1, ?_⟩)
        rw [← h2]
        exact h4
      · intro a ha b hb hab
        have h2a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have h2b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        exact Prod.ext hab (h2a.trans h2b.symm)
  have hmain : vinoCount k (distinctTuples p P k) (fun _ : Fin s => residueClass p P c) ≤
      vinogradovJ s k ((P + p - 1) / p) *
        (((distinctTuples p P k) ×ˢ (distinctTuples p P k)).filter
          fun zz => ∀ j ∈ Finset.Icc 1 k,
            (∑ i, (zz.1 i - c₀) ^ j) ≡ ∑ i, (zz.2 i - c₀) ^ j [ZMOD (p : ℤ) ^ j]).card := by
    unfold vinoCount
    refine Finset.card_le_mul_card_image_of_maps_to
      (f := fun ab : ((Fin k → ℤ) × (Fin s → ℤ)) × ((Fin k → ℤ) × (Fin s → ℤ)) =>
        (ab.1.1, ab.2.1)) ?_ _ ?_
    · rintro ⟨⟨z, u⟩, ⟨z', u'⟩⟩ hab
      obtain ⟨hab1, he⟩ := Finset.mem_filter.mp hab
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab1
      obtain ⟨hz, hu⟩ := Finset.mem_product.mp h1
      obtain ⟨hz', hu'⟩ := Finset.mem_product.mp h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hz'⟩, ?_⟩
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hm : m < k := by omega
      have h : ∑ i, (z i - c₀) ^ (m + 1) +
          (p : ℤ) ^ (m + 1) * powVec k (fun i => ψ (u i)) ⟨m, hm⟩ =
          ∑ i, (z' i - c₀) ^ (m + 1) +
          (p : ℤ) ^ (m + 1) * powVec k (fun i => ψ (u' i)) ⟨m, hm⟩ :=
        class_equation hψ (Fintype.mem_piFinset.mp hu) (Fintype.mem_piFinset.mp hu') he ⟨m, hm⟩
      change (∑ i, (z i - c₀) ^ (m + 1)) ≡ ∑ i, (z' i - c₀) ^ (m + 1) [ZMOD (p : ℤ) ^ (m + 1)]
      refine Int.modEq_iff_dvd.mpr ⟨powVec k (fun i => ψ (u i)) ⟨m, hm⟩ -
        powVec k (fun i => ψ (u' i)) ⟨m, hm⟩, ?_⟩
      rw [mul_sub]
      linarith
    · rintro ⟨z, z'⟩ _
      rw [vinogradovJ_eq_fibreEnergy]
      refine le_trans ?_ (card_shift_le_fibreEnergy (powVec k)
        (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) (((P + p - 1) / p : ℕ) : ℤ))
        (fun j => (∑ i, (z' i - c₀) ^ ((j : ℕ) + 1) - ∑ i, (z i - c₀) ^ ((j : ℕ) + 1)) /
          (p : ℤ) ^ ((j : ℕ) + 1)))
      refine Finset.card_le_card_of_injOn
        (fun ab => ((fun i => ψ (ab.1.2 i)), (fun i => ψ (ab.2.2 i)))) ?_ ?_
      · rintro ⟨⟨z₁, u⟩, ⟨z₂, u'⟩⟩ hab
        obtain ⟨hS, hzz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
        have hz₁ : z₁ = z := congrArg Prod.fst hzz
        have hz₂ : z₂ = z' := congrArg Prod.snd hzz
        obtain ⟨hab1, he⟩ := Finset.mem_filter.mp hS
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab1
        have hu := Fintype.mem_piFinset.mp (Finset.mem_product.mp h1).2
        have hu' := Fintype.mem_piFinset.mp (Finset.mem_product.mp h2).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun i => (hψ _ (hu i)).1,
            Fintype.mem_piFinset.mpr fun i => (hψ _ (hu' i)).1⟩, ?_⟩)
        funext j
        have h := class_equation hψ hu hu' he j
        rw [hz₁, hz₂] at h
        change powVec k (fun i => ψ (u i)) j = powVec k (fun i => ψ (u' i)) j +
          (∑ i, (z' i - c₀) ^ ((j : ℕ) + 1) - ∑ i, (z i - c₀) ^ ((j : ℕ) + 1)) /
            (p : ℤ) ^ ((j : ℕ) + 1)
        have hd : ∑ i, (z' i - c₀) ^ ((j : ℕ) + 1) - ∑ i, (z i - c₀) ^ ((j : ℕ) + 1) =
            (p : ℤ) ^ ((j : ℕ) + 1) *
              (powVec k (fun i => ψ (u i)) j - powVec k (fun i => ψ (u' i)) j) := by
          rw [mul_sub]
          linarith
        have hp0 : (p : ℤ) ^ ((j : ℕ) + 1) ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
        rw [hd, Int.mul_ediv_cancel_left _ hp0]
        ring
      · rintro ⟨⟨z₁, u⟩, ⟨z₂, u'⟩⟩ ha ⟨⟨y₁, w⟩, ⟨y₂, w'⟩⟩ hb hab
        obtain ⟨hSa, hza⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        obtain ⟨hSb, hzb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hSa).1
        obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hSb).1
        have hu := Fintype.mem_piFinset.mp (Finset.mem_product.mp ha1).2
        have hu' := Fintype.mem_piFinset.mp (Finset.mem_product.mp ha2).2
        have hw := Fintype.mem_piFinset.mp (Finset.mem_product.mp hb1).2
        have hw' := Fintype.mem_piFinset.mp (Finset.mem_product.mp hb2).2
        have hz : (z₁, z₂) = (y₁, y₂) := hza.trans hzb.symm
        have e1 : z₁ = y₁ := congrArg Prod.fst hz
        have e2 : z₂ = y₂ := congrArg Prod.snd hz
        have h1 : ∀ i, ψ (u i) = ψ (w i) := fun i => congrFun (congrArg Prod.fst hab) i
        have h2 : ∀ i, ψ (u' i) = ψ (w' i) := fun i => congrFun (congrArg Prod.snd hab) i
        have e3 : u = w := funext fun i => by
          calc u i = c₀ + (p : ℤ) * ψ (u i) := (hψ _ (hu i)).2
            _ = c₀ + (p : ℤ) * ψ (w i) := by rw [h1 i]
            _ = w i := (hψ _ (hw i)).2.symm
        have e4 : u' = w' := funext fun i => by
          calc u' i = c₀ + (p : ℤ) * ψ (u' i) := (hψ _ (hu' i)).2
            _ = c₀ + (p : ℤ) * ψ (w' i) := by rw [h2 i]
            _ = w' i := (hψ _ (hw' i)).2.symm
        rw [e1, e2, e3, e4]
  calc vinoCount k (distinctTuples p P k) (fun _ : Fin s => residueClass p P c) ≤ _ := hmain
    _ = _ * vinogradovJ s k ((P + p - 1) / p) := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_right _ hAdm

/-! ## G7 · Few residue classes -/

/-- The residue patterns b ∈ (ℤ/p)^n with fewer than k distinct values. -/
def fewPatterns (p n k : ℕ) [NeZero p] : Finset (Fin n → ZMod p) :=
  Finset.univ.filter fun b => (Finset.univ.image b).card < k

/-- G7. There are at most C(p, k−1)(k−1)^n patterns in (ℤ/p)^n with at most k − 1 distinct
values, for 1 ≤ k ≤ p + 1. -/
theorem card_fewPatterns_le {p : ℕ} [NeZero p] {k : ℕ} (n : ℕ) (hk : 0 < k) (hkp : k ≤ p + 1) :
    (fewPatterns p n k).card ≤ p.choose (k - 1) * (k - 1) ^ n := by
  have hsub : fewPatterns p n k ⊆
      ((Finset.univ : Finset (ZMod p)).powersetCard (k - 1)).biUnion
        fun S => Fintype.piFinset fun _ : Fin n => S := by
    intro b hb
    have hb' : (Finset.univ.image b).card < k := (Finset.mem_filter.mp hb).2
    obtain ⟨S, hbS, -, hS⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.image b)) (n := k - 1) (by omega)
      (by rw [Finset.card_univ, ZMod.card]; omega)
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
      Fintype.mem_piFinset.mpr fun i =>
        hbS (Finset.mem_image_of_mem b (Finset.mem_univ i))⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ ((k - 1) ^ n) ?_).trans ?_
  · intro S hS
    rw [Fintype.card_piFinset_const, (Finset.mem_powersetCard.mp hS).2]
  · rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]

/-- A block with every entry in one residue class: the count is at most J_{n,k}(⌈P/p⌉). -/
private lemma vinoCount_class_le {p : ℕ} (hp : 0 < p) (n k P : ℕ) (c : ℤ) :
    vinoCount k ({Fin.elim0} : Finset (Fin 0 → ℤ)) (fun _ : Fin n => residueClass p P c) ≤
      vinogradovJ n k ((P + p - 1) / p) := by
  obtain ⟨c₀, ψ, hψ⟩ := exists_class_param hp P c
  rw [vinogradovJ_eq_fibreEnergy]
  unfold vinoCount fibreEnergy
  refine Finset.card_le_card_of_injOn
    (fun ab => ((fun i => ψ (ab.1.2 i)), (fun i => ψ (ab.2.2 i)))) ?_ ?_
  · rintro ⟨⟨z, u⟩, ⟨z', u'⟩⟩ hab
    obtain ⟨hab1, he⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab1
    have hu := Fintype.mem_piFinset.mp (Finset.mem_product.mp h1).2
    have hu' := Fintype.mem_piFinset.mp (Finset.mem_product.mp h2).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => (hψ _ (hu i)).1,
        Fintype.mem_piFinset.mpr fun i => (hψ _ (hu' i)).1⟩, ?_⟩)
    funext j
    have h := class_equation hψ hu hu' he j
    have hp0 : (p : ℤ) ^ ((j : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, zero_add, zero_add] at h
    exact mul_left_cancel₀ hp0 h
  · rintro ⟨⟨z₁, u⟩, ⟨z₂, u'⟩⟩ ha ⟨⟨y₁, w⟩, ⟨y₂, w'⟩⟩ hb hab
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    have hu := Fintype.mem_piFinset.mp (Finset.mem_product.mp ha1).2
    have hu' := Fintype.mem_piFinset.mp (Finset.mem_product.mp ha2).2
    have hw := Fintype.mem_piFinset.mp (Finset.mem_product.mp hb1).2
    have hw' := Fintype.mem_piFinset.mp (Finset.mem_product.mp hb2).2
    have e1 : z₁ = y₁ := Subsingleton.elim _ _
    have e2 : z₂ = y₂ := Subsingleton.elim _ _
    have h1 : ∀ i, ψ (u i) = ψ (w i) := fun i => congrFun (congrArg Prod.fst hab) i
    have h2 : ∀ i, ψ (u' i) = ψ (w' i) := fun i => congrFun (congrArg Prod.snd hab) i
    have e3 : u = w := funext fun i => by
      calc u i = c₀ + (p : ℤ) * ψ (u i) := (hψ _ (hu i)).2
        _ = c₀ + (p : ℤ) * ψ (w i) := by rw [h1 i]
        _ = w i := (hψ _ (hw i)).2.symm
    have e4 : u' = w' := funext fun i => by
      calc u' i = c₀ + (p : ℤ) * ψ (u' i) := (hψ _ (hu' i)).2
        _ = c₀ + (p : ℤ) * ψ (w' i) := by rw [h2 i]
        _ = w' i := (hψ _ (hw' i)).2.symm
    rw [e1, e2, e3, e4]

/-- A product T₁ × ⋯ × T_n is the case of `vinoCount` with an empty first block. -/
private lemma fibreEnergy_piFinset_le (k : ℕ) {n : ℕ} (T : Fin n → Finset ℤ) :
    fibreEnergy (powVec k) (Fintype.piFinset T) ≤
      vinoCount k ({Fin.elim0} : Finset (Fin 0 → ℤ)) T := by
  have e0 : ∀ x : Fin n → ℤ, vinoVec k ((Fin.elim0 : Fin 0 → ℤ), x) = powVec k x := by
    intro x
    funext j
    simp [vinoVec, powVec]
  unfold vinoCount fibreEnergy
  refine Finset.card_le_card_of_injOn
    (fun xy => (((Fin.elim0 : Fin 0 → ℤ), xy.1), ((Fin.elim0 : Fin 0 → ℤ), xy.2))) ?_ ?_
  · rintro ⟨x, y⟩ hxy
    obtain ⟨h1, he⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hxy)
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp h1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hx⟩,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hy⟩⟩, ?_⟩)
    exact (e0 x).trans (Eq.trans he (e0 y).symm)
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    have h1 : x = x' := congrArg (fun q => q.1.2) h
    have h2 : y = y' := congrArg (fun q => q.2.2) h
    rw [h1, h2]

/-- G7. Let B be the patterns in (ℤ/p)^n with fewer than k distinct values. The pairs (x, y) of
n-tuples of integers in [1, P] with ∑ xᵢ^j = ∑ yᵢ^j for 1 ≤ j ≤ k and both residue patterns in B
number at most |B|² J_{n,k}(⌈P/p⌉), for n ≥ 1. -/
theorem fibreEnergy_fewPatterns_le {p : ℕ} [NeZero p] {n : ℕ} (hn : 0 < n) (k P : ℕ) :
    fibreEnergy (powVec k)
        ((Fintype.piFinset fun _ : Fin n => Finset.Icc (1 : ℤ) P).filter
          fun x => (fun i => ((x i : ℤ) : ZMod p)) ∈ fewPatterns p n k) ≤
      (fewPatterns p n k).card ^ 2 * vinogradovJ n k ((P + p - 1) / p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hS : ∀ b : Fin n → ZMod p,
      fibreEnergy (powVec k) (Fintype.piFinset fun i => residueClass p P ((b i).val : ℤ)) ≤
        vinogradovJ n k ((P + p - 1) / p) := by
    intro b
    refine (fibreEnergy_piFinset_le k _).trans ?_
    refine Nat.le_of_mul_le_mul_left ((mul_vinoCount_le_sum k hn _ _).trans ?_) hn
    refine (Finset.sum_le_sum fun i _ => vinoCount_class_le hp n k P ((b i).val : ℤ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine (fibreEnergy_le_of_cover (powVec k) _ (fewPatterns p n k)
    (fun b => Fintype.piFinset fun i => residueClass p P ((b i).val : ℤ)) ?_).trans ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    refine ⟨_, hx2, Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp hx1 i, ?_⟩⟩
    refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hS b)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, sq, mul_assoc]


/-! ## G9 · Choosing k coordinates -/

/-- A map with at least k distinct values is injective on some k-element set of indices. -/
private lemma exists_injOn_card_eq {n k : ℕ} {β : Type*} [DecidableEq β] (b : Fin n → β)
    (hb : k ≤ (Finset.univ.image b).card) :
    ∃ I : Finset (Fin n), I.card = k ∧ Set.InjOn b I := by
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hb
  have hpre : ∀ t ∈ T, ∃ i, b i = t := fun t ht => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hT ht)
    exact ⟨i, hi⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · have hk0 : k = 0 := by simpa using hb
    exact ⟨∅, by simp [hk0], by simp⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose! g hg using hpre
  have hginj : Set.InjOn g T := fun t ht t' ht' h => by
    rw [← hg t ht, ← hg t' ht', h]
  refine ⟨T.image g, by rw [Finset.card_image_of_injOn hginj, hTc], ?_⟩
  intro i hi l hl hil
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
  have h1 : t = t' := by rw [← hg t ht, ← hg t' ht']; exact hil
  rw [h1]

/-- Reindexing an n-tuple by Fin a ⊕ Fin b ≃ Fin n splits its power sums into two blocks. -/
private lemma powVec_eq_vinoVec_equiv (k : ℕ) {n a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    (x : Fin n → ℤ) :
    powVec k x = vinoVec k ((fun i => x (e (Sum.inl i))), (fun i => x (e (Sum.inr i)))) := by
  funext j
  change ∑ i, x i ^ ((j : ℕ) + 1) =
    ∑ i, x (e (Sum.inl i)) ^ ((j : ℕ) + 1) + ∑ i, x (e (Sum.inr i)) ^ ((j : ℕ) + 1)
  have h1 : ∑ t, x (e t) ^ ((j : ℕ) + 1) =
      ∑ i, x (e (Sum.inl i)) ^ ((j : ℕ) + 1) + ∑ i, x (e (Sum.inr i)) ^ ((j : ℕ) + 1) :=
    Fintype.sum_sum_type _
  have h2 : ∑ t, x (e t) ^ ((j : ℕ) + 1) = ∑ i, x i ^ ((j : ℕ) + 1) :=
    Equiv.sum_comp e (fun i => x i ^ ((j : ℕ) + 1))
  rw [← h2, h1]

/-- G9. The pairs (x, y) of (k + s)-tuples of integers in [1, P] with ∑ xᵢ^j = ∑ yᵢ^j for
1 ≤ j ≤ k, in which neither residue pattern lies in B = `fewPatterns p (k + s) k`, number at most
C(k + s, k)² N(D; [1, P], …, [1, P]) (s copies), where D = `distinctTuples p P k`. Each such tuple
has k coordinates with distinct residues (C(k + s, k) choices of the set; Cauchy–Schwarz by G8),
and moving them to the front maps the solutions for one choice injectively into those counted by
N(D; [1, P], …, [1, P]). -/
theorem fibreEnergy_manyPatterns_le {p : ℕ} [NeZero p] (k s P : ℕ) :
    fibreEnergy (powVec k)
        ((Fintype.piFinset fun _ : Fin (k + s) => Finset.Icc (1 : ℤ) P).filter
          fun x => (fun i => ((x i : ℤ) : ZMod p)) ∉ fewPatterns p (k + s) k) ≤
      (k + s).choose k ^ 2 *
        vinoCount k (distinctTuples p P k) (fun _ : Fin s => Finset.Icc (1 : ℤ) P) := by
  classical
  let X : Finset (Fin (k + s)) → Finset (Fin (k + s) → ℤ) := fun I =>
    (Fintype.piFinset fun _ : Fin (k + s) => Finset.Icc (1 : ℤ) P).filter
      fun x => Set.InjOn (fun i => ((x i : ℤ) : ZMod p)) I
  have hX : ∀ I ∈ (Finset.univ : Finset (Fin (k + s))).powersetCard k,
      fibreEnergy (powVec k) (X I) ≤
        vinoCount k (distinctTuples p P k) (fun _ : Fin s => Finset.Icc (1 : ℤ) P) := by
    intro I hI
    have hIk : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hIc : Iᶜ.card = s := by
      rw [Finset.card_compl, Fintype.card_fin, hIk]
      omega
    let e := finSumEquivOfFinset hIk hIc
    have heI : ∀ i, e (Sum.inl i) ∈ I := fun i => by
      change finSumEquivOfFinset hIk hIc (Sum.inl i) ∈ I
      rw [finSumEquivOfFinset_inl]
      exact Finset.orderEmbOfFin_mem I hIk i
    let f : (Fin (k + s) → ℤ) → (Fin k → ℤ) × (Fin s → ℤ) := fun x =>
      ((fun i => x (e (Sum.inl i))), (fun i => x (e (Sum.inr i))))
    have hf : Function.Injective f := by
      intro x y h
      funext i
      obtain ⟨t, rfl⟩ := e.surjective i
      cases t with
      | inl t => exact congrFun (congrArg Prod.fst h) t
      | inr t => exact congrFun (congrArg Prod.snd h) t
    have hmem : ∀ x ∈ X I, f x ∈ distinctTuples p P k ×ˢ
        Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) P) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hx1' := Fintype.mem_piFinset.mp hx1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => hx1' _, fun i l hil => ?_⟩,
        Fintype.mem_piFinset.mpr fun i => hx1' _⟩
      have h1 : ((x (e (Sum.inl i)) : ℤ) : ZMod p) = ((x (e (Sum.inl l)) : ℤ) : ZMod p) :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hil
      have h2 := hx2 (Finset.mem_coe.mpr (heI i)) (Finset.mem_coe.mpr (heI l)) h1
      exact Sum.inl_injective (e.injective h2)
    unfold fibreEnergy vinoCount
    refine Finset.card_le_card_of_injOn (fun xy => (f xy.1, f xy.2)) ?_ ?_
    · rintro ⟨x, y⟩ hxy
      obtain ⟨h1, he⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hxy)
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp h1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hmem x hx, hmem y hy⟩, ?_⟩)
      change vinoVec k (f x) = vinoVec k (f y)
      rw [← powVec_eq_vinoVec_equiv, ← powVec_eq_vinoVec_equiv]
      exact he
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      have h1 : f x = f x' := congrArg Prod.fst h
      have h2 : f y = f y' := congrArg Prod.snd h
      rw [hf h1, hf h2]
  have hcover : ∀ x ∈ (Fintype.piFinset fun _ : Fin (k + s) => Finset.Icc (1 : ℤ) P).filter
      (fun x => (fun i => ((x i : ℤ) : ZMod p)) ∉ fewPatterns p (k + s) k),
      ∃ I ∈ (Finset.univ : Finset (Fin (k + s))).powersetCard k, x ∈ X I := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hk : k ≤ (Finset.univ.image fun i => ((x i : ℤ) : ZMod p)).card := by
      by_contra h
      exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    obtain ⟨I, hIk, hI⟩ := exists_injOn_card_eq _ hk
    exact ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIk⟩,
      Finset.mem_filter.mpr ⟨hx1, hI⟩⟩
  refine (fibreEnergy_le_of_cover (powVec k) _ _ X hcover).trans ?_
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum hX)).trans (le_of_eq ?_)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, sq, mul_assoc]

/-! ## G3 · Karatsuba's iteration step -/

private lemma Icc_eq_biUnion_residueClass {p : ℕ} (hp : 0 < p) (P : ℕ) :
    (Finset.range p).biUnion (fun c : ℕ => residueClass p P (c : ℤ)) =
      Finset.Icc (1 : ℤ) P := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_range, residueClass, Finset.mem_filter]
  constructor
  · rintro ⟨c, -, ht, -⟩
    exact ht
  · intro ht
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
    have h0 := Int.emod_nonneg t hpZ.ne'
    have h1 := Int.emod_lt_of_pos t hpZ
    refine ⟨(t % p).toNat, ?_, ht, ?_⟩
    · have h2 : ((t % (p : ℤ)).toNat : ℤ) < p := by rw [Int.toNat_of_nonneg h0]; exact h1
      exact_mod_cast h2
    · rw [Int.toNat_of_nonneg h0]
      exact (Int.mod_modEq t p).symm

private lemma residueClass_pairwiseDisjoint (p P : ℕ) :
    ((Finset.range p : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun c : ℕ => residueClass p P (c : ℤ)) := by
  intro c hc c' hc' hne
  change Disjoint (residueClass p P (c : ℤ)) (residueClass p P (c' : ℤ))
  rw [Finset.disjoint_left]
  intro t ht ht'
  apply hne
  have h1 := (Finset.mem_filter.mp ht).2
  have h2 := (Finset.mem_filter.mp ht').2
  have h3 : (c : ℤ) ≡ (c' : ℤ) [ZMOD p] := h1.symm.trans h2
  exact (Int.natCast_modEq_iff.mp h3).eq_of_lt_of_lt
    (Finset.mem_range.mp (Finset.mem_coe.mp hc)) (Finset.mem_range.mp (Finset.mem_coe.mp hc'))

/-- G3. Karatsuba's iteration step. For a prime p > k, s ≥ 1 and P ≤ p^k, with
Q = ⌈P/p⌉ = (P + p − 1)/p and B = `fewPatterns p (k + s) k`:
J_{k+s,k}(P) ≤ 2|B|² J_{k+s,k}(Q) + 2 C(k + s, k)² p^(2s) · k! p^(k(k−1)/2) P^k J_{s,k}(Q).
Split the tuples by their residue patterns (G8): those with fewer than k residue classes give the
first term (G7); the others have k coordinates with distinct residues (G9), G5 puts the other s
coordinates into one class, and G6 counts the rest. This is Ford's Lemma 6.6 up to constants:
C(k + s, k)² k! ≤ (k + s)^(2k)/k!. -/
theorem karatsuba_step {p k s P : ℕ} [NeZero p] (hp : p.Prime) (hk : k < p) (hs : 0 < s)
    (hP : P ≤ p ^ k) :
    vinogradovJ (k + s) k P ≤
      2 * (fewPatterns p (k + s) k).card ^ 2 * vinogradovJ (k + s) k ((P + p - 1) / p) +
        2 * (k + s).choose k ^ 2 * p ^ (2 * s) *
          (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vinogradovJ s k ((P + p - 1) / p)) := by
  classical
  have hn : 0 < k + s := by omega
  let X := Fintype.piFinset fun _ : Fin (k + s) => Finset.Icc (1 : ℤ) P
  let Bad := X.filter fun x => (fun i => ((x i : ℤ) : ZMod p)) ∈ fewPatterns p (k + s) k
  let Good := X.filter fun x => (fun i => ((x i : ℤ) : ZMod p)) ∉ fewPatterns p (k + s) k
  have h1 : vinogradovJ (k + s) k P ≤
      2 * (fibreEnergy (powVec k) Bad + fibreEnergy (powVec k) Good) := by
    rw [vinogradovJ_eq_fibreEnergy]
    refine le_trans (fibreEnergy_le_of_cover (powVec k) X (Finset.univ : Finset Bool)
      (fun b => if b then Bad else Good) ?_) (le_of_eq ?_)
    · intro x hx
      by_cases h : (fun i => ((x i : ℤ) : ZMod p)) ∈ fewPatterns p (k + s) k
      · exact ⟨true, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
      · exact ⟨false, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    · rw [Finset.card_univ, Fintype.card_bool, Fintype.sum_bool]
      rfl
  have h2 : fibreEnergy (powVec k) Bad ≤
      (fewPatterns p (k + s) k).card ^ 2 * vinogradovJ (k + s) k ((P + p - 1) / p) :=
    fibreEnergy_fewPatterns_le hn k P
  have h3 : fibreEnergy (powVec k) Good ≤ (k + s).choose k ^ 2 *
      vinoCount k (distinctTuples p P k) (fun _ : Fin s => Finset.Icc (1 : ℤ) P) :=
    fibreEnergy_manyPatterns_le k s P
  have h4 : vinoCount k (distinctTuples p P k) (fun _ : Fin s => Finset.Icc (1 : ℤ) P) ≤
      p ^ (2 * s) * (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k *
        vinogradovJ s k ((P + p - 1) / p)) := by
    have hb := vinoCount_biUnion_le k hs (distinctTuples p P k) (Finset.range p)
      (fun c : ℕ => residueClass p P (c : ℤ)) (residueClass_pairwiseDisjoint p P)
    rw [Icc_eq_biUnion_residueClass hp.pos P, Finset.card_range] at hb
    refine hb.trans ?_
    have hc : ∀ c ∈ Finset.range p,
        vinoCount k (distinctTuples p P k) (fun _ : Fin s => residueClass p P ((c : ℕ) : ℤ)) ≤
          k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vinogradovJ s k ((P + p - 1) / p) :=
      fun c _ => vinoCount_distinct_le s hp hk hP ((c : ℕ) : ℤ)
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum hc)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← mul_assoc, ← pow_succ,
      show 2 * s - 1 + 1 = 2 * s by omega]
  have h5 := h3.trans (Nat.mul_le_mul_left ((k + s).choose k ^ 2) h4)
  calc vinogradovJ (k + s) k P
      ≤ 2 * (fibreEnergy (powVec k) Bad + fibreEnergy (powVec k) Good) := h1
    _ ≤ 2 * ((fewPatterns p (k + s) k).card ^ 2 * vinogradovJ (k + s) k ((P + p - 1) / p) +
          (k + s).choose k ^ 2 * (p ^ (2 * s) * (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k *
            vinogradovJ s k ((P + p - 1) / p)))) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add h2 h5)
    _ = _ := by ring

/-! ## G10 · Adding variables, monotonicity and the pattern count

Reference: arXiv:2612.25953v1, §3 (the Vinogradov–Korobov input to Theorem 3.1). Bookkeeping for
the iteration (C36, split into G10–G12): Karatsuba's step G3 is applied with s = rk to pass from
J_{rk,k} to J_{(r+1)k,k}, and the induction on P in G12 needs a crude bound for small P.

Proved here (unconditional):

* `vinogradovJ_add_le`: J_{s+t,k}(P) ≤ P^(2t) J_{s,k}(P). For fixed t-tuples (u, u′) the s-tuples
  (z, z′) with v(z) = v(z′) + v(u′) − v(u) number at most J_{s,k}(P) (`card_shift_le_fibreEnergy`).
* `vinogradovJ_mono`: J_{s,k}(P) is nondecreasing in P.
* `card_fewPatterns_le_pow`: for 1 ≤ k ≤ p + 1, at most p^(k−1)(k−1)^n patterns in (ℤ/p)^n have
  fewer than k distinct values.
* `karatsuba_step_pow`: G3 with 2(p^(k−1)(k−1)^(k+s))² in place of 2|B|².

Not proved here: the step in real exponents (G11), the induction on P (G12) and Vinogradov's
mean value theorem itself (C36).
-/

/-- The power sums of a tuple of length s + t split into its first s and last t entries. -/
private lemma powVec_split (k : ℕ) {s t : ℕ} (x : Fin (s + t) → ℤ) :
    powVec k x = powVec k (fun i : Fin s => x (Fin.castAdd t i)) +
      powVec k (fun i : Fin t => x (Fin.natAdd s i)) := by
  funext j
  simp only [powVec, Pi.add_apply]
  exact Fin.sum_univ_add _

/-- A tuple of length s + t is determined by its first s and last t entries. -/
private lemma eq_of_split_eq {s t : ℕ} {x y : Fin (s + t) → ℤ}
    (h1 : ∀ i, x (Fin.castAdd t i) = y (Fin.castAdd t i))
    (h2 : ∀ i, x (Fin.natAdd s i) = y (Fin.natAdd s i)) : x = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact h1 j
  · exact h2 j

private lemma card_Icc_one (P : ℕ) : (Finset.Icc (1 : ℤ) P).card = P := by
  rw [Int.card_Icc]
  omega

/-- G10. Adding t variables costs at most P^(2t): J_{s+t,k}(P) ≤ P^(2t) J_{s,k}(P). -/
theorem vinogradovJ_add_le (s t k P : ℕ) :
    vinogradovJ (s + t) k P ≤ P ^ (2 * t) * vinogradovJ s k P := by
  rw [vinogradovJ_eq_fibreEnergy, vinogradovJ_eq_fibreEnergy]
  set I := Finset.Icc (1 : ℤ) P with hI
  set A := Fintype.piFinset fun _ : Fin s => I with hA
  set U := Fintype.piFinset fun _ : Fin t => I with hU
  set X := Fintype.piFinset fun _ : Fin (s + t) => I with hX
  have hdef : fibreEnergy (powVec k) X =
      ((X ×ˢ X).filter fun xy => powVec k xy.1 = powVec k xy.2).card := rfl
  have hmaps : ∀ xy ∈ (X ×ˢ X).filter (fun xy => powVec k xy.1 = powVec k xy.2),
      ((fun i : Fin t => xy.1 (Fin.natAdd s i)), (fun i : Fin t => xy.2 (Fin.natAdd s i))) ∈
        U ×ˢ U := by
    intro xy hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
    exact Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx _,
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hy _⟩
  rw [hdef, Finset.card_eq_sum_card_fiberwise
    (f := fun xy : (Fin (s + t) → ℤ) × (Fin (s + t) → ℤ) =>
      ((fun i : Fin t => xy.1 (Fin.natAdd s i)), (fun i : Fin t => xy.2 (Fin.natAdd s i))))
    (t := U ×ˢ U) hmaps]
  have hfib : ∀ uu ∈ U ×ˢ U,
      (((X ×ˢ X).filter fun xy => powVec k xy.1 = powVec k xy.2).filter fun xy =>
        ((fun i : Fin t => xy.1 (Fin.natAdd s i)), (fun i : Fin t => xy.2 (Fin.natAdd s i))) =
          uu).card ≤ fibreEnergy (powVec k) A := by
    intro uu _
    refine le_trans ?_ (card_shift_le_fibreEnergy (powVec k) A (powVec k uu.2 - powVec k uu.1))
    refine Finset.card_le_card_of_injOn (fun xy =>
      ((fun i : Fin s => xy.1 (Fin.castAdd t i)), (fun i : Fin s => xy.2 (Fin.castAdd t i))))
      ?_ ?_
    · intro xy hxy
      have hxy' := Finset.mem_filter.mp (Finset.mem_coe.mp hxy)
      obtain ⟨hxy1, hu⟩ := hxy'
      obtain ⟨hpr, he⟩ := Finset.mem_filter.mp hxy1
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpr
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx _,
          Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hy _⟩, ?_⟩)
      have hu1 := congrArg Prod.fst hu
      have hu2 := congrArg Prod.snd hu
      simp only at hu1 hu2
      have e1 := powVec_split k xy.1
      have e2 := powVec_split k xy.2
      rw [hu1] at e1
      rw [hu2] at e2
      funext j
      have f1 := congrFun e1 j
      have f2 := congrFun e2 j
      have f := congrFun he j
      simp only [Pi.add_apply, Pi.sub_apply] at f1 f2 ⊢
      linarith
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hab1 := congrArg Prod.fst hab
      have hab2 := congrArg Prod.snd hab
      simp only at hab1 hab2
      have hu := ha'.2.trans hb'.2.symm
      have hu1 := congrArg Prod.fst hu
      have hu2 := congrArg Prod.snd hu
      simp only at hu1 hu2
      refine Prod.ext (eq_of_split_eq (fun i => congrFun hab1 i) (fun i => congrFun hu1 i))
        (eq_of_split_eq (fun i => congrFun hab2 i) (fun i => congrFun hu2 i))
  calc _ ≤ ∑ uu ∈ U ×ˢ U, fibreEnergy (powVec k) A := Finset.sum_le_sum hfib
    _ = P ^ (2 * t) * fibreEnergy (powVec k) A := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, hU,
          Fintype.card_piFinset_const, hI, card_Icc_one, ← pow_add, two_mul]

/-- G10. J_{s,k}(P) is nondecreasing in P. -/
theorem vinogradovJ_mono (s k : ℕ) {P P' : ℕ} (h : P ≤ P') :
    vinogradovJ s k P ≤ vinogradovJ s k P' := by
  rw [vinogradovJ_eq_fibreEnergy, vinogradovJ_eq_fibreEnergy]
  have hsub : (Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) P) ⊆
      Fintype.piFinset fun _ : Fin s => Finset.Icc (1 : ℤ) P' := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    have hi := Finset.mem_Icc.mp (hx i)
    have hP : (P : ℤ) ≤ P' := by exact_mod_cast h
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hP⟩
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.product_subset_product hsub hsub))

/-- G10. For 1 ≤ k ≤ p + 1 there are at most p^(k−1)(k−1)^n patterns in (ℤ/p)^n with fewer than
k distinct values. -/
theorem card_fewPatterns_le_pow {p : ℕ} [NeZero p] {k : ℕ} (n : ℕ) (hk : 0 < k)
    (hkp : k ≤ p + 1) :
    (fewPatterns p n k).card ≤ p ^ (k - 1) * (k - 1) ^ n :=
  (card_fewPatterns_le n hk hkp).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_pow p (k - 1)))

/-- G10. Karatsuba's step (G3) with the pattern count of `card_fewPatterns_le_pow`: for a prime
p > k ≥ 1, s ≥ 1 and P ≤ p^k, with Q = ⌈P/p⌉ = (P + p − 1)/p,
J_{k+s,k}(P) ≤ 2(p^(k−1)(k−1)^(k+s))² J_{k+s,k}(Q) + 2 C(k + s, k)² p^(2s) k! p^(k(k−1)/2) P^k J_{s,k}(Q). -/
theorem karatsuba_step_pow {p k s P : ℕ} [NeZero p] (hp : p.Prime) (hk0 : 0 < k) (hk : k < p)
    (hs : 0 < s) (hP : P ≤ p ^ k) :
    vinogradovJ (k + s) k P ≤
      2 * (p ^ (k - 1) * (k - 1) ^ (k + s)) ^ 2 * vinogradovJ (k + s) k ((P + p - 1) / p) +
        2 * (k + s).choose k ^ 2 * p ^ (2 * s) *
          (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vinogradovJ s k ((P + p - 1) / p)) := by
  have hB := Nat.pow_le_pow_left (card_fewPatterns_le_pow (p := p) (k + s) hk0 (by omega)) 2
  refine (karatsuba_step hp hk hs hP).trans (Nat.add_le_add_right ?_ _)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB)

/-! ## G11 · One step in real exponents

Reference: arXiv:2612.25953v1, §3 (the Vinogradov–Korobov input to Theorem 3.1), through Ford's
form of Karatsuba's iteration (arXiv:1910.08209, Lemma 6.7). For k ≥ 2 write
η_r = k²(1 − 1/k)^r/2 (`vinoEta k r`) and E_r = 2rk − k(k+1)/2 + η_r (`vinoExp k r`). The step G10
(`karatsuba_step_pow`) with s = rk passes from J_{rk,k} and J_{(r+1)k,k} at ⌈P/p⌉ to J_{(r+1)k,k} at
P; this section chooses the prime p and converts the two terms into powers of P.

Proved here (unconditional):

* `vinoEta_nonneg`, `vinoEta_le`, `vinoEta_succ`, `vinoEta_div_le`: 0 ≤ η_r ≤ k²/2,
  η_(r+1) = η_r − η_r/k and η_r/k ≤ (k − 1)/2 for r ≥ 1.
* `vinoExp_one`, `vinoExp_succ`, `le_vinoExp`, `vinoExp_excess`: E₁ = k,
  E_(r+1) = E_r + 2k − η_r/k, E_r ≥ rk for r ≥ 1 and 2rk + k(k−1)/2 − E_r = k² − η_r.
* `vinoGap_ge`: g = E_(r+1) − 2k + 2 ≥ (k + 5)/2 + 3k(r − 1)/2 for r ≥ 1.
* `exists_step_prime`: for k ≥ 2 and an integer P ≥ k^k there is a prime p with
  P^(1/k) < p ≤ 4P^(1/k), k < p, P ≤ p^k and p ≤ 2P (Bertrand's postulate,
  `Nat.exists_prime_lt_and_le_two_mul`, applied to ⌈P^(1/k)⌉).
* `step_quotient_bounds`: for 2 ≤ p ≤ 2P and P ≥ 2, Q = ⌈P/p⌉ = (P + p − 1)/p satisfies
  1 ≤ Q < P and Q ≤ 2P/p.
* `step_second_term_le`: if J_{rk,k}(Q) ≤ D Q^(E_r), the second term of G10's step with s = rk is
  at most 2 C((r+1)k, k)² k! 2^(E_r) 4^(k²) D P^(E_(r+1)), because 2rk + k(k−1)/2 − E_r = k² − η_r ≥ 0,
  p ≤ 4P^(1/k) and P^k P^(E_r) P^(k − η_r/k) = P^(E_(r+1)).
* `step_first_term_le`: if J_{(r+1)k,k}(Q) ≤ D′ Q^(E_(r+1)), the first term is at most
  2(k − 1)^(2(r+1)k) 2^(E_(r+1)) D′ P^(E_(r+1) − g/k), because p > P^(1/k) and g ≥ 0.
* `vinogradovJ_step_real`: the two bounds together. If k ≥ 2, r ≥ 1, P ≥ k^k, J_{rk,k}(Q) ≤ D Q^(E_r)
  for every Q ≥ 1 and J_{(r+1)k,k}(Q) ≤ D′ Q^(E_(r+1)) for 1 ≤ Q < P, then
  J_{(r+1)k,k}(P) ≤ 2(k−1)^(2(r+1)k) 2^(E_(r+1)) D′ P^(E_(r+1) − g/k)
    + 2 C((r+1)k, k)² k! 2^(E_r) 4^(k²) D P^(E_(r+1)).

Nothing in the paper or in the roadmap item was contradicted or weakened.

## Proved here (G12, the induction on P)

* `vinoK`, `pow_le_vinoK`: K_r = 4(2k)^(5k²) C((r+1)k, k)² k! 4^(rk) ≥ (2k)^(5k²).
* `vinogradovJ_succ_le` (Ford's Lemma 6.7, arXiv:1910.08209): if k ≥ 2, r ≥ 1, D ≥ 1 and
  J_{rk,k}(Q) ≤ D Q^(E_r) for every Q ≥ 1, then J_{(r+1)k,k}(P) ≤ K_r D P^(E_(r+1)) for every P ≥ 1.
  Strong induction on P. For P ≤ P₀ = (2k)^(9k), G10 gives J_{(r+1)k,k}(P) ≤ P^(2k) D P^(E_r)
  = P^(η_r/k) D P^(E_(r+1)) with P^(η_r/k) ≤ P₀^(k/2) ≤ (2k)^(5k²) ≤ K_r. For P > P₀, G11 with
  D′ = K_r D: the first term is at most half the bound because
  4(k−1)^(2(r+1)k) 2^(E_(r+1)) ≤ 2^(g+2k) k^(2(r+1)k) ≤ (2k)^(9g) ≤ P^(g/k) (2k ≤ 8g and
  2(r+1)k ≤ 9g by `vinoGap_ge`), and the second is at most half of it because E_r ≤ 2rk and
  4^(k²) ≤ (2k)^(5k²).

Nothing in the paper or in the roadmap item was contradicted or weakened.

Not proved here: Vinogradov's mean value theorem itself (C36), which still needs an argument for
r > k.
-/

/-- G11. η_r = k²(1 − 1/k)^r/2. -/
noncomputable def vinoEta (k r : ℕ) : ℝ := (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) ^ r / 2

/-- G11. E_r = 2rk − k(k+1)/2 + η_r. -/
noncomputable def vinoExp (k r : ℕ) : ℝ := 2 * (r : ℝ) * k - (k : ℝ) * (k + 1) / 2 + vinoEta k r

private lemma one_sub_inv_mem {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk'
  have h0 : 0 ≤ 1 / (k : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- G11. η_r ≥ 0. -/
theorem vinoEta_nonneg {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 0 ≤ vinoEta k r := by
  rw [vinoEta]
  have := pow_nonneg (one_sub_inv_mem hk).1 r
  positivity

/-- G11. η_r ≤ k²/2. -/
theorem vinoEta_le {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : vinoEta k r ≤ (k : ℝ) ^ 2 / 2 := by
  rw [vinoEta]
  have h := pow_le_one₀ (one_sub_inv_mem hk).1 (one_sub_inv_mem hk).2 (n := r)
  have hk2 : 0 ≤ (k : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h hk2
  linarith

/-- G11. η_(r+1) = η_r − η_r/k. -/
theorem vinoEta_succ {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    vinoEta k (r + 1) = vinoEta k r - vinoEta k r / k := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [vinoEta, vinoEta, pow_succ]
  ring

/-- G11. η_r/k ≤ (k − 1)/2 for r ≥ 1. -/
theorem vinoEta_div_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    vinoEta k r / k ≤ ((k : ℝ) - 1) / 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm := one_sub_inv_mem hk
  have hpow : (1 - 1 / (k : ℝ)) ^ r ≤ (1 - 1 / (k : ℝ)) ^ 1 :=
    pow_le_pow_of_le_one hm.1 hm.2 hr
  rw [pow_one] at hpow
  rw [div_le_iff₀ hk0, vinoEta]
  have hk2 : 0 ≤ (k : ℝ) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left hpow hk2
  have e : (k : ℝ) ^ 2 * (1 - 1 / (k : ℝ)) = ((k : ℝ) - 1) * k := by
    first
      | (field_simp; ring)
      | field_simp
  nlinarith

/-- G11. E₁ = k. -/
theorem vinoExp_one {k : ℕ} (hk : 1 ≤ k) : vinoExp k 1 = k := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [vinoExp, vinoEta]
  field_simp
  ring

/-- G11. E_(r+1) = E_r + 2k − η_r/k. -/
theorem vinoExp_succ {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    vinoExp k (r + 1) = vinoExp k r + 2 * k - vinoEta k r / k := by
  rw [vinoExp, vinoExp, vinoEta_succ hk r]
  push_cast
  ring

/-- G11. 2rk + k(k−1)/2 − E_r = k² − η_r. -/
theorem vinoExp_excess (k r : ℕ) :
    2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2 - vinoExp k r = (k : ℝ) ^ 2 - vinoEta k r := by
  rw [vinoExp]
  ring

/-- G11. E_r ≥ rk for r ≥ 1. -/
theorem le_vinoExp {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) : (r : ℝ) * k ≤ vinoExp k r := by
  induction r, hr using Nat.le_induction with
  | base => rw [vinoExp_one hk]; simp
  | succ r hr ih =>
    rw [vinoExp_succ hk r]
    have h := vinoEta_div_le hk hr
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

/-- G11. g = E_(r+1) − 2k + 2 ≥ (k + 5)/2 + 3k(r − 1)/2 for r ≥ 1. -/
theorem vinoGap_ge {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    ((k : ℝ) + 5) / 2 + 3 * k * ((r : ℝ) - 1) / 2 ≤ vinoExp k (r + 1) - 2 * k + 2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [vinoExp_succ hk 1, vinoExp_one hk]
    have hk0 : (k : ℝ) ≠ 0 := by
      have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have e : vinoEta k 1 / k = ((k : ℝ) - 1) / 2 := by
      rw [vinoEta]
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    push_cast
    linarith
  | succ r hr ih =>
    rw [vinoExp_succ hk (r + 1)]
    have h := vinoEta_div_le hk (by omega : 1 ≤ r + 1)
    push_cast
    nlinarith

/-- G11. For k ≥ 2 and an integer P ≥ k^k there is a prime p with P^(1/k) < p ≤ 4P^(1/k); then
k < p, P ≤ p^k and p ≤ 2P. -/
theorem exists_step_prime {k P : ℕ} (hk : 2 ≤ k) (hP : k ^ k ≤ P) :
    ∃ p : ℕ, p.Prime ∧ (P : ℝ) ^ ((k : ℝ)⁻¹) < p ∧ (p : ℝ) ≤ 4 * (P : ℝ) ^ ((k : ℝ)⁻¹) ∧
      k < p ∧ P ≤ p ^ k ∧ p ≤ 2 * P := by
  have hk0 : k ≠ 0 := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hPR : ((k : ℝ)) ^ k ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  set y : ℝ := (P : ℝ) ^ ((k : ℝ)⁻¹) with hy
  have hyk : y ^ k = P := Real.rpow_inv_natCast_pow hP0 hk0
  have hy0 : 0 ≤ y := Real.rpow_nonneg hP0 _
  have hky : (k : ℝ) ≤ y := by
    have h := Real.rpow_le_rpow (by positivity) hPR (inv_nonneg.2 (Nat.cast_nonneg k))
    rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) hk0] at h
  set n : ℕ := ⌈y⌉₊ with hn
  have hyn : y ≤ n := Nat.le_ceil y
  have hny : (n : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have hkn : k ≤ n := by exact_mod_cast hky.trans hyn
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hnpR : (n : ℝ) < p := by exact_mod_cast hnp
  have hp2nR : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp2n
  have hyp : y < p := lt_of_le_of_lt hyn hnpR
  refine ⟨p, hp, hyp, by linarith, by omega, ?_, ?_⟩
  · have h := pow_lt_pow_left₀ hyp hy0 hk0
    rw [hyk] at h
    exact_mod_cast h.le
  · -- p < 2y + 2 ≤ 2y² ≤ 2P
    have hy2 : y ^ 2 ≤ y ^ k := pow_le_pow_right₀ (by linarith) hk
    have hsq : 2 * y + 2 ≤ 2 * y ^ 2 := by nlinarith
    have hpR : (p : ℝ) ≤ 2 * P := by
      rw [← hyk]
      linarith
    exact_mod_cast hpR

/-- G11. For 2 ≤ p ≤ 2P and P ≥ 2, Q = ⌈P/p⌉ = (P + p − 1)/p satisfies 1 ≤ Q < P and
Q ≤ 2P/p. -/
theorem step_quotient_bounds {p P : ℕ} (hp : 2 ≤ p) (hP : 2 ≤ P) (hpP : p ≤ 2 * P) :
    1 ≤ (P + p - 1) / p ∧ (P + p - 1) / p < P ∧
      (((P + p - 1) / p : ℕ) : ℝ) ≤ 2 * P / p := by
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hp0]
    omega
  · rw [Nat.div_lt_iff_lt_mul hp0]
    have h : (P : ℤ) + p ≤ P * p := by
      have hP' : (2 : ℤ) ≤ P := by exact_mod_cast hP
      have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith [mul_nonneg (sub_nonneg.2 hP') (sub_nonneg.2 hp')]
    have h' : P + p ≤ P * p := by exact_mod_cast h
    generalize P * p = m at h' ⊢
    omega
  · have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    rcases le_or_gt p (P + 1) with h | h
    · refine (Nat.cast_div_le).trans ?_
      rw [div_le_div_iff_of_pos_right hpR]
      have : P + p - 1 ≤ 2 * P := by omega
      exact_mod_cast this
    · have hQ : (P + p - 1) / p = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hQ, Nat.cast_one, le_div_iff₀ hpR, one_mul]
      exact_mod_cast hpP

/-- The binomial index k + rk is (r + 1)k. -/
private lemma add_mul_index (k r : ℕ) : k + r * k = (r + 1) * k := by ring

/-- G11. The second term of G10's step with s = rk: if J_{rk,k}(Q) ≤ D Q^(E_r), Q ≤ 2P/p and
p ≤ 4P^(1/k), then 2 C((r+1)k, k)² p^(2rk) k! p^(k(k−1)/2) P^k J_{rk,k}(Q) is at most
2 C((r+1)k, k)² k! 2^(E_r) 4^(k²) D P^(E_(r+1)). -/
theorem step_second_term_le {k r p P Q : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hp0 : 0 < p) (hp4 : (p : ℝ) ≤ 4 * (P : ℝ) ^ ((k : ℝ)⁻¹)) (hQ : (Q : ℝ) ≤ 2 * P / p)
    {D : ℝ} (hD : 0 ≤ D) (hJ : (vinogradovJ (r * k) k Q : ℝ) ≤ D * (Q : ℝ) ^ vinoExp k r) :
    ((2 * ((r + 1) * k).choose k ^ 2 * p ^ (2 * (r * k)) *
        (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k * vinogradovJ (r * k) k Q) : ℕ) : ℝ) ≤
      2 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 2 ^ vinoExp k r * 4 ^ (k ^ 2) * D *
        (P : ℝ) ^ vinoExp k (r + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (k : ℝ) ≠ 0 := by
    have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  have hEr : 0 ≤ vinoExp k r := by
    have := le_vinoExp hk1 hr
    have : (0 : ℝ) ≤ (r : ℝ) * k := by positivity
    linarith
  have hη0 := vinoEta_nonneg hk1 r
  have hηle := vinoEta_le hk1 r
  -- the natural exponent of p
  have hhalf : (((k * (k - 1) / 2 : ℕ) : ℝ)) = (k : ℝ) * (k - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub hk1, Nat.cast_one, Nat.cast_ofNat]
  have hNexp : (p : ℝ) ^ (2 * (r * k)) * (p : ℝ) ^ (k * (k - 1) / 2) =
      (p : ℝ) ^ (2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2) := by
    rw [← pow_add, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_add, hhalf]
    push_cast
    ring
  -- Q^(E_r) ≤ 2^(E_r) P^(E_r) p^(−E_r)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQE : (Q : ℝ) ^ vinoExp k r ≤ 2 ^ vinoExp k r * (P : ℝ) ^ vinoExp k r *
      (p : ℝ) ^ (-vinoExp k r) := by
    refine (Real.rpow_le_rpow hQ0 hQ hEr).trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) hpR.le, Real.mul_rpow (by norm_num) hP0.le,
      Real.rpow_neg hpR.le]
    ring
  -- p^(k² − η_r) ≤ 4^(k²) P^(k − η_r/k)
  have hpow : (p : ℝ) ^ ((k : ℝ) ^ 2 - vinoEta k r) ≤
      4 ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - vinoEta k r / k) := by
    have hexp0 : 0 ≤ (k : ℝ) ^ 2 - vinoEta k r := by
      have : (k : ℝ) ^ 2 / 2 ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
      linarith
    have h1 := Real.rpow_le_rpow hpR.le hp4 hexp0
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP0.le _), ← Real.rpow_mul hP0.le] at h1
    have h2 : (4 : ℝ) ^ ((k : ℝ) ^ 2 - vinoEta k r) ≤ 4 ^ (k ^ 2) := by
      rw [show (4 : ℝ) ^ (k ^ 2) = (4 : ℝ) ^ (((k ^ 2 : ℕ) : ℝ)) from
        (Real.rpow_natCast 4 (k ^ 2)).symm]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      linarith
    have e : (k : ℝ)⁻¹ * ((k : ℝ) ^ 2 - vinoEta k r) = (k : ℝ) - vinoEta k r / k := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP0.le _))
  -- assemble
  have hJ' := hJ
  have hC : 0 ≤ 2 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial := by positivity
  push_cast
  have key : (p : ℝ) ^ (2 * (r * k)) * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) *
      (P : ℝ) ^ k * (vinogradovJ (r * k) k Q : ℝ)) ≤
      k.factorial * 2 ^ vinoExp k r * 4 ^ (k ^ 2) * D * (P : ℝ) ^ vinoExp k (r + 1) := by
    have hpp : (p : ℝ) ^ (2 * (r * k)) * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) *
        (P : ℝ) ^ k * (vinogradovJ (r * k) k Q : ℝ)) =
        (k.factorial : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2) *
          (P : ℝ) ^ k * (vinogradovJ (r * k) k Q : ℝ) := by
      rw [← hNexp]
      ring
    rw [hpp]
    have hA : 0 ≤ (k.factorial : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2) *
        (P : ℝ) ^ k := by positivity
    calc (k.factorial : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2) *
          (P : ℝ) ^ k * (vinogradovJ (r * k) k Q : ℝ)
        ≤ (k.factorial : ℝ) * (p : ℝ) ^ (2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2) *
          (P : ℝ) ^ k * (D * (2 ^ vinoExp k r * (P : ℝ) ^ vinoExp k r *
            (p : ℝ) ^ (-vinoExp k r))) :=
          mul_le_mul_of_nonneg_left (hJ'.trans (mul_le_mul_of_nonneg_left hQE hD)) hA
      _ = (k.factorial : ℝ) * 2 ^ vinoExp k r * D *
          ((p : ℝ) ^ (2 * (r : ℝ) * k + (k : ℝ) * (k - 1) / 2) * (p : ℝ) ^ (-vinoExp k r)) *
          ((P : ℝ) ^ k * (P : ℝ) ^ vinoExp k r) := by ring
      _ = (k.factorial : ℝ) * 2 ^ vinoExp k r * D *
          (p : ℝ) ^ ((k : ℝ) ^ 2 - vinoEta k r) *
          ((P : ℝ) ^ k * (P : ℝ) ^ vinoExp k r) := by
          rw [← Real.rpow_add hpR, ← vinoExp_excess k r]
          ring_nf
      _ ≤ (k.factorial : ℝ) * 2 ^ vinoExp k r * D *
          (4 ^ (k ^ 2) * (P : ℝ) ^ ((k : ℝ) - vinoEta k r / k)) *
          ((P : ℝ) ^ k * (P : ℝ) ^ vinoExp k r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (k.factorial : ℝ) * 2 ^ vinoExp k r * 4 ^ (k ^ 2) * D *
          ((P : ℝ) ^ ((k : ℝ) - vinoEta k r / k) * (P : ℝ) ^ ((k : ℕ) : ℝ) *
            (P : ℝ) ^ vinoExp k r) := by
          rw [Real.rpow_natCast]
          ring
      _ = (k.factorial : ℝ) * 2 ^ vinoExp k r * 4 ^ (k ^ 2) * D *
          (P : ℝ) ^ vinoExp k (r + 1) := by
          rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, vinoExp_succ hk1 r]
          ring_nf
  calc 2 * (((r + 1) * k).choose k : ℝ) ^ 2 * (p : ℝ) ^ (2 * (r * k)) *
        ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) * (P : ℝ) ^ k *
          (vinogradovJ (r * k) k Q : ℝ))
      = 2 * (((r + 1) * k).choose k : ℝ) ^ 2 * ((p : ℝ) ^ (2 * (r * k)) *
        ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2) * (P : ℝ) ^ k *
          (vinogradovJ (r * k) k Q : ℝ))) := by ring
    _ ≤ 2 * (((r + 1) * k).choose k : ℝ) ^ 2 *
        (k.factorial * 2 ^ vinoExp k r * 4 ^ (k ^ 2) * D * (P : ℝ) ^ vinoExp k (r + 1)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- G11. The first term of G10's step with s = rk: if J_{(r+1)k,k}(Q) ≤ D′ Q^(E_(r+1)),
Q ≤ 2P/p and p > P^(1/k), then 2(p^(k−1)(k−1)^((r+1)k))² J_{(r+1)k,k}(Q) is at most
2(k − 1)^(2(r+1)k) 2^(E_(r+1)) D′ P^(E_(r+1) − g/k), with g = E_(r+1) − 2k + 2. -/
theorem step_first_term_le {k r p P Q : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hp : (P : ℝ) ^ ((k : ℝ)⁻¹) < p) (hQ : (Q : ℝ) ≤ 2 * P / p) {D : ℝ} (hD : 0 ≤ D)
    (hJ : (vinogradovJ ((r + 1) * k) k Q : ℝ) ≤ D * (Q : ℝ) ^ vinoExp k (r + 1)) :
    ((2 * (p ^ (k - 1) * (k - 1) ^ ((r + 1) * k)) ^ 2 * vinogradovJ ((r + 1) * k) k Q : ℕ) : ℝ) ≤
      2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ vinoExp k (r + 1) * D *
        (P : ℝ) ^ (vinoExp k (r + 1) - (vinoExp k (r + 1) - 2 * k + 2) / k) := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  have hx0 : 0 < (P : ℝ) ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hP0 _
  have hpR : (0 : ℝ) < p := hx0.trans hp
  set E := vinoExp k (r + 1) with hE
  set g := E - 2 * k + 2 with hg
  have hg0 : 0 ≤ g := by
    have h := vinoGap_ge hk1 hr
    have : (0 : ℝ) ≤ 3 * k * ((r : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
      positivity
    have : (0 : ℝ) ≤ ((k : ℝ) + 5) / 2 := by positivity
    linarith
  have hE0 : 0 ≤ E := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQE : (Q : ℝ) ^ E ≤ 2 ^ E * (P : ℝ) ^ E * (p : ℝ) ^ (-E) := by
    refine (Real.rpow_le_rpow hQ0 hQ hE0).trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) hpR.le, Real.mul_rpow (by norm_num) hP0.le,
      Real.rpow_neg hpR.le]
    ring
  -- p^(2k − 2 − E) = p^(−g) ≤ P^(−g/k)
  have hpg : (p : ℝ) ^ (-g) ≤ (P : ℝ) ^ (-g / k) := by
    have h := Real.rpow_le_rpow_of_nonpos hx0 hp.le (by linarith : -g ≤ 0)
    rwa [← Real.rpow_mul hP0.le, show (k : ℝ)⁻¹ * -g = -g / k by ring] at h
  have hpk : ((p ^ (k - 1) : ℕ) : ℝ) ^ 2 = (p : ℝ) ^ (2 * (k : ℝ) - 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hpR.le]
    congr 1
    push_cast [Nat.cast_sub hk1]
    ring
  have hk1R : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hcast : ((2 * (p ^ (k - 1) * (k - 1) ^ ((r + 1) * k)) ^ 2 *
      vinogradovJ ((r + 1) * k) k Q : ℕ) : ℝ) =
      2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * (((p ^ (k - 1) : ℕ) : ℝ) ^ 2 *
        (vinogradovJ ((r + 1) * k) k Q : ℝ)) := by
    push_cast [hk1R]
    ring
  rw [hcast, hpk]
  have hB : 0 ≤ 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) := by
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  calc 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) *
        ((p : ℝ) ^ (2 * (k : ℝ) - 2) * (vinogradovJ ((r + 1) * k) k Q : ℝ))
      ≤ 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) *
        ((p : ℝ) ^ (2 * (k : ℝ) - 2) * (D * (2 ^ E * (P : ℝ) ^ E * (p : ℝ) ^ (-E)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hQE hD))
          (Real.rpow_nonneg hpR.le _)
    _ = 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E * D *
        ((p : ℝ) ^ (2 * (k : ℝ) - 2) * (p : ℝ) ^ (-E)) * (P : ℝ) ^ E := by ring
    _ = 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E * D * (p : ℝ) ^ (-g) * (P : ℝ) ^ E := by
        rw [← Real.rpow_add hpR, hg]
        ring_nf
    _ ≤ 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E * D * (P : ℝ) ^ (-g / k) *
        (P : ℝ) ^ E := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hP0.le _)
        exact mul_le_mul_of_nonneg_left hpg (by positivity)
    _ = 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E * D * (P : ℝ) ^ (E - g / k) := by
        rw [mul_assoc _ ((P : ℝ) ^ (-g / k)), ← Real.rpow_add hP0]
        ring_nf

/-- G11. One step in real exponents. Let k ≥ 2, r ≥ 1 and P ≥ k^k, and suppose
J_{rk,k}(Q) ≤ D Q^(E_r) for every Q ≥ 1 and J_{(r+1)k,k}(Q) ≤ D′ Q^(E_(r+1)) for 1 ≤ Q < P, with
D, D′ ≥ 0. Then, with g = E_(r+1) − 2k + 2,
J_{(r+1)k,k}(P) ≤ 2(k−1)^(2(r+1)k) 2^(E_(r+1)) D′ P^(E_(r+1) − g/k)
  + 2 C((r+1)k, k)² k! 2^(E_r) 4^(k²) D P^(E_(r+1)). -/
theorem vinogradovJ_step_real {k r P : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hP : k ^ k ≤ P) {D D' : ℝ}
    (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (h1 : ∀ Q : ℕ, 1 ≤ Q → (vinogradovJ (r * k) k Q : ℝ) ≤ D * (Q : ℝ) ^ vinoExp k r)
    (h2 : ∀ Q : ℕ, 1 ≤ Q → Q < P →
      (vinogradovJ ((r + 1) * k) k Q : ℝ) ≤ D' * (Q : ℝ) ^ vinoExp k (r + 1)) :
    (vinogradovJ ((r + 1) * k) k P : ℝ) ≤
      2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ vinoExp k (r + 1) * D' *
          (P : ℝ) ^ (vinoExp k (r + 1) - (vinoExp k (r + 1) - 2 * k + 2) / k) +
        2 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 2 ^ vinoExp k r * 4 ^ (k ^ 2) * D *
          (P : ℝ) ^ vinoExp k (r + 1) := by
  obtain ⟨p, hp, hpy, hp4, hkp, hPp, hp2P⟩ := exists_step_prime hk hP
  have hk1 : 1 ≤ k := by omega
  have hkk : 2 ≤ k ^ k := by
    calc 2 ≤ k := hk
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ k := Nat.pow_le_pow_right (by omega) hk1
  have hP2 : 2 ≤ P := hkk.trans hP
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨hQ1, hQP, hQ⟩ := step_quotient_bounds hp2 hP2 hp2P
  have : NeZero p := ⟨hp.ne_zero⟩
  have hstep := karatsuba_step_pow (s := r * k) hp (by omega) hkp
    (Nat.mul_pos (by omega) (by omega)) hPp
  rw [add_mul_index k r] at hstep
  have hstepR : (vinogradovJ ((r + 1) * k) k P : ℝ) ≤
      ((2 * (p ^ (k - 1) * (k - 1) ^ ((r + 1) * k)) ^ 2 *
          vinogradovJ ((r + 1) * k) k ((P + p - 1) / p) : ℕ) : ℝ) +
        ((2 * ((r + 1) * k).choose k ^ 2 * p ^ (2 * (r * k)) *
          (k.factorial * p ^ (k * (k - 1) / 2) * P ^ k *
            vinogradovJ (r * k) k ((P + p - 1) / p)) : ℕ) : ℝ) := by
    exact_mod_cast hstep
  refine hstepR.trans (add_le_add ?_ ?_)
  · exact step_first_term_le hk hr (by omega) hpy hQ hD' (h2 _ hQ1 hQP)
  · exact step_second_term_le hk hr (by omega) (by omega) hp4 hQ hD (h1 _ hQ1)

/-! ## G12 · Induction on P -/

/-- G12. K_r = 4(2k)^(5k²) C((r+1)k, k)² k! 4^(rk). -/
noncomputable def vinoK (k r : ℕ) : ℝ :=
  4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 4 ^ (r * k)

/-- G12. (2k)^(5k²) ≤ K_r. -/
theorem pow_le_vinoK (k r : ℕ) : (2 * (k : ℝ)) ^ (5 * k ^ 2) ≤ vinoK k r := by
  have hX : 0 ≤ (2 * (k : ℝ)) ^ (5 * k ^ 2) := by positivity
  have hC : (1 : ℝ) ≤ (((r + 1) * k).choose k : ℝ) ^ 2 := by
    have h : 1 ≤ ((r + 1) * k).choose k :=
      Nat.choose_pos (Nat.le_mul_of_pos_left k (Nat.succ_pos r))
    have h' : (1 : ℝ) ≤ (((r + 1) * k).choose k : ℝ) := by exact_mod_cast h
    nlinarith
  have hF : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4 : (1 : ℝ) ≤ 4 ^ (r * k) := one_le_pow₀ (by norm_num)
  rw [vinoK]
  have h1 : (2 * (k : ℝ)) ^ (5 * k ^ 2) ≤ 4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) := by linarith
  have h2 : 4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) ≤
      4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 :=
    le_mul_of_one_le_right (by positivity) hC
  have h3 : 4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 ≤
      4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial :=
    le_mul_of_one_le_right (by positivity) hF
  have h5 : 4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial ≤
      4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial *
        4 ^ (r * k) :=
    le_mul_of_one_le_right (by positivity) h4
  linarith

/-- G12. Below P₀ = (2k)^(9k): P^(η_r/k) ≤ K_r for 1 ≤ P ≤ P₀. -/
private lemma rpow_eta_le_vinoK {k r P : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hsmall : P ≤ (2 * k) ^ (9 * k)) :
    (P : ℝ) ^ (vinoEta k r / k) ≤ vinoK k r := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hη : vinoEta k r / k ≤ (k : ℝ) / 2 := by
    have := vinoEta_div_le hk1 hr
    linarith
  have hB : (1 : ℝ) ≤ 2 * k := by linarith
  have hsmallR : (P : ℝ) ≤ (2 * (k : ℝ)) ^ (9 * k) := by exact_mod_cast hsmall
  calc (P : ℝ) ^ (vinoEta k r / k) ≤ (P : ℝ) ^ ((k : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hPR hη
    _ ≤ ((2 * (k : ℝ)) ^ (9 * k)) ^ ((k : ℝ) / 2) :=
        Real.rpow_le_rpow hP0 hsmallR (by positivity)
    _ = (2 * (k : ℝ)) ^ (((9 * k : ℕ) : ℝ) * ((k : ℝ) / 2)) :=
        (Real.rpow_natCast_mul (by positivity) (9 * k) _).symm
    _ ≤ (2 * (k : ℝ)) ^ (((5 * k ^ 2 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hB ?_
        push_cast
        nlinarith
    _ = (2 * (k : ℝ)) ^ (5 * k ^ 2) := Real.rpow_natCast _ _
    _ ≤ vinoK k r := pow_le_vinoK k r

/-- G12. Above P₀ the first term of G11's step is at most half the bound:
4(k − 1)^(2(r+1)k) 2^(E_(r+1)) ≤ P^(g/k) for P ≥ (2k)^(9k), g = E_(r+1) − 2k + 2. -/
private lemma first_term_factor_le {k r P : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hlarge : (2 * k) ^ (9 * k) ≤ P) :
    4 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ vinoExp k (r + 1) ≤
      (P : ℝ) ^ ((vinoExp k (r + 1) - 2 * k + 2) / k) := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set E := vinoExp k (r + 1) with hE
  set g := E - 2 * k + 2 with hg
  have hgap := vinoGap_ge hk1 hr
  rw [← hE, ← hg] at hgap
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkr : 0 ≤ (k : ℝ) * ((r : ℝ) - 1) := mul_nonneg hk0.le (by linarith)
  have hg0 : 0 ≤ g := by nlinarith
  -- 2k ≤ 8g and 2(r+1)k ≤ 9g
  have hg8 : 2 * (k : ℝ) ≤ 8 * g := by nlinarith
  have hg9 : 2 * (((r : ℝ) + 1) * k) ≤ 9 * g := by nlinarith
  have hlargeR : (2 * (k : ℝ)) ^ (9 * k) ≤ P := by exact_mod_cast hlarge
  -- P^(g/k) ≥ (2k)^(9g) = 2^(9g) k^(9g)
  have hP : (2 * (k : ℝ)) ^ (9 * g) ≤ (P : ℝ) ^ (g / k) := by
    have h1 : ((2 * (k : ℝ)) ^ (9 * k)) ^ (g / k) = (2 * (k : ℝ)) ^ (9 * g) := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      congr 1
      push_cast
      have hkne : (k : ℝ) ≠ 0 := hk0.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hlargeR (div_nonneg hg0 hk0.le)
  have hsplit : (2 * (k : ℝ)) ^ (9 * g) = (2 : ℝ) ^ (9 * g) * (k : ℝ) ^ (9 * g) :=
    Real.mul_rpow (by norm_num) hk0.le
  -- the left side is at most 2^(g + 2k) k^(2(r+1)k)
  have hkpow : ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) ≤ (k : ℝ) ^ (2 * ((r + 1) * k)) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hE2 : (4 : ℝ) * 2 ^ E = (2 : ℝ) ^ (g + 2 * k) := by
    rw [show g + 2 * (k : ℝ) = 2 + E by rw [hg]; ring, Real.rpow_add (by norm_num),
      Real.rpow_two]
    norm_num
  have h2 : (2 : ℝ) ^ (g + 2 * k) ≤ (2 : ℝ) ^ (9 * g) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hk2 : (k : ℝ) ^ (2 * ((r + 1) * k)) ≤ (k : ℝ) ^ (9 * g) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    push_cast
    linarith
  have h2E : 0 ≤ (2 : ℝ) ^ E := by positivity
  calc 4 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E
      ≤ 4 * (k : ℝ) ^ (2 * ((r + 1) * k)) * 2 ^ E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkpow (by norm_num)) h2E
    _ = (2 : ℝ) ^ (g + 2 * k) * (k : ℝ) ^ (2 * ((r + 1) * k)) := by rw [← hE2]; ring
    _ ≤ (2 : ℝ) ^ (9 * g) * (k : ℝ) ^ (9 * g) :=
        mul_le_mul h2 hk2 (by positivity) (by positivity)
    _ = (2 * (k : ℝ)) ^ (9 * g) := hsplit.symm
    _ ≤ (P : ℝ) ^ (g / k) := hP

/-- G12. The second term of G11's step is at most half the bound:
4 C((r+1)k, k)² k! 2^(E_r) 4^(k²) ≤ K_r. -/
private lemma second_term_factor_le {k r : ℕ} (hk : 2 ≤ k) :
    4 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 2 ^ vinoExp k r * 4 ^ (k ^ 2) ≤
      vinoK k r := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  -- 2^(E_r) ≤ 4^(rk)
  have hEr : vinoExp k r ≤ 2 * (r : ℝ) * k := by
    have := vinoEta_le hk1 r
    rw [vinoExp]
    nlinarith
  have h2 : (2 : ℝ) ^ vinoExp k r ≤ 4 ^ (r * k) := by
    calc (2 : ℝ) ^ vinoExp k r ≤ (2 : ℝ) ^ (((2 * (r * k) : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          linarith
      _ = (2 : ℝ) ^ (2 * (r * k)) := Real.rpow_natCast _ _
      _ = 4 ^ (r * k) := by rw [pow_mul]; norm_num
  -- 4^(k²) ≤ (2k)^(5k²)
  have h4 : (4 : ℝ) ^ (k ^ 2) ≤ (2 * (k : ℝ)) ^ (5 * k ^ 2) := by
    calc (4 : ℝ) ^ (k ^ 2) ≤ (2 * (k : ℝ)) ^ (k ^ 2) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ ≤ (2 * (k : ℝ)) ^ (5 * k ^ 2) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_left (k ^ 2) (by norm_num))
  have hC : 0 ≤ 4 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial := by positivity
  have h2E : 0 ≤ (2 : ℝ) ^ vinoExp k r := by positivity
  rw [vinoK]
  calc 4 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 2 ^ vinoExp k r * 4 ^ (k ^ 2)
      ≤ 4 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 4 ^ (r * k) *
          (2 * (k : ℝ)) ^ (5 * k ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hC) h4 (by positivity) (by positivity)
    _ = 4 * (2 * (k : ℝ)) ^ (5 * k ^ 2) * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial *
          4 ^ (r * k) := by ring

/-- G12. Induction on P (Ford's Lemma 6.7, arXiv:1910.08209). Let k ≥ 2, r ≥ 1 and D ≥ 1 with
J_{rk,k}(Q) ≤ D Q^(E_r) for every integer Q ≥ 1. Then J_{(r+1)k,k}(P) ≤ K_r D P^(E_(r+1)) for every
integer P ≥ 1, with K_r = 4(2k)^(5k²) C((r+1)k, k)² k! 4^(rk). -/
theorem vinogradovJ_succ_le {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {D : ℝ} (hD : 1 ≤ D)
    (h1 : ∀ Q : ℕ, 1 ≤ Q → (vinogradovJ (r * k) k Q : ℝ) ≤ D * (Q : ℝ) ^ vinoExp k r)
    (P : ℕ) (hP : 1 ≤ P) :
    (vinogradovJ ((r + 1) * k) k P : ℝ) ≤ vinoK k r * D * (P : ℝ) ^ vinoExp k (r + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hK0 : 0 ≤ vinoK k r := (by positivity : (0 : ℝ) ≤ (2 * (k : ℝ)) ^ (5 * k ^ 2)).trans
    (pow_le_vinoK k r)
  revert hP
  refine Nat.strong_induction_on P ?_
  intro P ih hP
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  by_cases hsmall : P ≤ (2 * k) ^ (9 * k)
  · -- G10: J_{(r+1)k,k}(P) ≤ P^(2k) J_{rk,k}(P)
    have hadd := vinogradovJ_add_le (r * k) k k P
    rw [show r * k + k = (r + 1) * k by ring] at hadd
    have hadd' : (vinogradovJ ((r + 1) * k) k P : ℝ) ≤
        (P : ℝ) ^ (2 * k) * vinogradovJ (r * k) k P := by exact_mod_cast hadd
    have heq : (P : ℝ) ^ (2 * k) * (P : ℝ) ^ vinoExp k r =
        (P : ℝ) ^ (vinoEta k r / k) * (P : ℝ) ^ vinoExp k (r + 1) := by
      rw [← Real.rpow_add hP0, vinoExp_succ hk1 r, ← Real.rpow_natCast, ← Real.rpow_add hP0]
      congr 1
      push_cast
      ring
    have hη := rpow_eta_le_vinoK hk hr hP hsmall
    have hPE : 0 ≤ (P : ℝ) ^ vinoExp k (r + 1) := by positivity
    calc (vinogradovJ ((r + 1) * k) k P : ℝ)
        ≤ (P : ℝ) ^ (2 * k) * (D * (P : ℝ) ^ vinoExp k r) :=
          hadd'.trans (mul_le_mul_of_nonneg_left (h1 P hP) (by positivity))
      _ = D * ((P : ℝ) ^ (vinoEta k r / k) * (P : ℝ) ^ vinoExp k (r + 1)) := by
          rw [← heq]; ring
      _ ≤ D * (vinoK k r * (P : ℝ) ^ vinoExp k (r + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη hPE) hD0
      _ = vinoK k r * D * (P : ℝ) ^ vinoExp k (r + 1) := by ring
  · -- G11 with D′ = K_r D from the induction hypothesis
    push_neg at hsmall
    have hlarge : (2 * k) ^ (9 * k) ≤ P := hsmall.le
    have hkk : k ^ k ≤ P := by
      refine le_trans ?_ hlarge
      calc k ^ k ≤ (2 * k) ^ k := Nat.pow_le_pow_left (by omega) k
        _ ≤ (2 * k) ^ (9 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hstep := vinogradovJ_step_real hk hr hkk hD0 (mul_nonneg hK0 hD0) h1
      (fun Q hQ hQP => ih Q hQP hQ)
    set E := vinoExp k (r + 1) with hE
    set g := E - 2 * k + 2 with hg
    have hF := first_term_factor_le hk hr hlarge
    rw [← hE, ← hg] at hF
    have hS := second_term_factor_le (r := r) hk
    have hPE : 0 < (P : ℝ) ^ E := Real.rpow_pos_of_pos hP0 _
    have hPg : 0 < (P : ℝ) ^ (g / k) := Real.rpow_pos_of_pos hP0 _
    have hsub : (P : ℝ) ^ (E - g / k) = (P : ℝ) ^ E / (P : ℝ) ^ (g / k) :=
      Real.rpow_sub hP0 _ _
    -- the first term
    have hT1 : 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E * (vinoK k r * D) *
        (P : ℝ) ^ (E - g / k) ≤ vinoK k r * D * (P : ℝ) ^ E / 2 := by
      have hA : 0 ≤ vinoK k r * D * (P : ℝ) ^ E := mul_nonneg (mul_nonneg hK0 hD0) hPE.le
      have hrw : 2 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E * (vinoK k r * D) *
          (P : ℝ) ^ (E - g / k) = (vinoK k r * D * (P : ℝ) ^ E *
            (4 * ((k : ℝ) - 1) ^ (2 * ((r + 1) * k)) * 2 ^ E)) / (2 * (P : ℝ) ^ (g / k)) := by
        rw [hsub]
        ring
      rw [hrw, div_le_div_iff₀ (mul_pos two_pos hPg) (by norm_num : (0 : ℝ) < 2)]
      have key := mul_le_mul_of_nonneg_left hF hA
      nlinarith
    -- the second term
    have hT2 : 2 * (((r + 1) * k).choose k : ℝ) ^ 2 * k.factorial * 2 ^ vinoExp k r *
        4 ^ (k ^ 2) * D * (P : ℝ) ^ E ≤ vinoK k r * D * (P : ℝ) ^ E / 2 := by
      have hDP : 0 ≤ D * (P : ℝ) ^ E := mul_nonneg hD0 hPE.le
      have key := mul_le_mul_of_nonneg_right hS hDP
      nlinarith
    calc (vinogradovJ ((r + 1) * k) k P : ℝ) ≤ _ := hstep
      _ ≤ vinoK k r * D * (P : ℝ) ^ E / 2 + vinoK k r * D * (P : ℝ) ^ E / 2 :=
          add_le_add hT1 hT2
      _ = vinoK k r * D * (P : ℝ) ^ E := by ring

/-! ### G13 · G12 iterated from G1 -/

/-- G13. D₀ = k! and D_(r+1) = K_(r+1) D_r, the constants of the iterated bound. -/
noncomputable def vinoD (k : ℕ) : ℕ → ℝ
  | 0 => k.factorial
  | r + 1 => vinoK k (r + 1) * vinoD k r

/-- G13. K_r ≥ 1 for k ≥ 1. -/
theorem one_le_vinoK {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 1 ≤ vinoK k r := by
  have h2k : (1 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact (one_le_pow₀ h2k).trans (pow_le_vinoK k r)

/-- G13. D_r ≥ 1 for k ≥ 1. -/
theorem one_le_vinoD {k : ℕ} (hk : 1 ≤ k) : ∀ r : ℕ, 1 ≤ vinoD k r
  | 0 => by
    show (1 : ℝ) ≤ (k.factorial : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  | r + 1 => by
    show 1 ≤ vinoK k (r + 1) * vinoD k r
    have h1 := one_le_vinoK hk (r + 1)
    have h2 := one_le_vinoD hk r
    nlinarith

/-- G13. G12 iterated from G1: J_((r+1)k,k)(P) ≤ D_r P^(E_(r+1)) for k ≥ 2, every r and
every P ≥ 1. Each step multiplies the constant by K_r, so D_r grows like
exp(O(r k² log k + r² k)); this is Stechkin's constant exp(O(r k² log k)) for r ≪ k log k. -/
theorem vinogradovJ_iter_le {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℕ, ∀ P : ℕ, 1 ≤ P →
      (vinogradovJ ((r + 1) * k) k P : ℝ) ≤ vinoD k r * (P : ℝ) ^ vinoExp k (r + 1)
  | 0, P, hP => by
    have hk1 : 1 ≤ k := by omega
    have h := vinogradovJ_self_le k P
    have hc : (vinogradovJ k k P : ℝ) ≤ (k.factorial : ℝ) * (P : ℝ) ^ k := by
      exact_mod_cast h
    rw [zero_add, one_mul, vinoExp_one hk1, Real.rpow_natCast]
    exact hc
  | r + 1, P, hP => by
    have hk1 : 1 ≤ k := by omega
    have h := vinogradovJ_succ_le (r := r + 1) hk (by omega) (one_le_vinoD hk1 r)
      (fun Q hQ => vinogradovJ_iter_le hk r Q hQ) P hP
    exact h

end Farey
