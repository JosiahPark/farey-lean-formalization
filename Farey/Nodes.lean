import Farey.Discrepancy
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Farey

/-- A finite search box; filtering by the canonical denominator removes spurious fractions. -/
def nodeCandidates (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 0 n).product (Finset.Icc 1 n)).image
    (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)

/-- All reduced rational nodes in the closed unit interval, of order at most `n`. -/
def closedNodes (n : ℕ) : Finset ℚ :=
  (nodeCandidates n).filter fun q => 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

theorem mem_closedNodes (n : ℕ) (q : ℚ) :
    q ∈ closedNodes n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨h0, h1, hd⟩
    refine Finset.mem_filter.mpr ⟨?_, h0, h1, hd⟩
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have hbound : q.num ≤ (q.den : ℤ) := by
      have h := (div_le_one (show (0 : ℚ) < q.den by exact_mod_cast q.den_pos)).mp
        (show (q.num : ℚ) / q.den ≤ 1 by simpa only [Rat.num_div_den] using h1)
      exact_mod_cast h
    apply Finset.mem_image.mpr
    refine ⟨(q.num.toNat, q.den), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [Finset.mem_Icc, Nat.zero_le, true_and]
      have : q.num.toNat ≤ q.den := by omega
      exact this.trans hd
    · exact Finset.mem_Icc.mpr ⟨q.den_pos, hd⟩
    · change (q.num.toNat : ℚ) / q.den = q
      have he : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum
      rw [he, Rat.num_div_den]

/-- Positive Farey nodes: zero is omitted, one is retained for positive order. -/
def positiveNodes (n : ℕ) : Finset ℚ := (closedNodes n).erase 0

theorem mem_positiveNodes (n : ℕ) (q : ℚ) :
    q ∈ positiveNodes n ↔ 0 < q ∧ q ≤ 1 ∧ q.den ≤ n := by
  simp only [positiveNodes, Finset.mem_erase, mem_closedNodes]
  constructor
  · rintro ⟨hne, h0, h1, hd⟩
    exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1, hd⟩
  · rintro ⟨h0, h1, hd⟩
    exact ⟨ne_of_gt h0, h0.le, h1, hd⟩

theorem closedNodes_reflection (n : ℕ) (q : ℚ) :
    1 - q ∈ closedNodes n ↔ q ∈ closedNodes n := by
  simp only [mem_closedNodes, Rat.ofNat_sub_den]
  constructor <;> rintro ⟨h0, h1, hd⟩ <;> exact ⟨by linarith, by linarith, hd⟩

theorem closedNodes_sum (n : ℕ) :
    ∑ q ∈ closedNodes n, (q : ℝ) = ((closedNodes n).card : ℝ) / 2 := by
  have hs : (∑ q ∈ closedNodes n, (q : ℝ)) =
      ∑ q ∈ closedNodes n, (1 - (q : ℝ)) := by
    apply Finset.sum_bij (fun q _ => 1 - q)
    · intro q hq
      exact (closedNodes_reflection n q).mpr hq
    · intro a _ b _ h
      linarith
    · intro q hq
      refine ⟨1 - q, (closedNodes_reflection n q).mpr hq, ?_⟩
      ring
    · intro q _
      push_cast
      ring
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  linarith

theorem positiveNodes_sum (n : ℕ) (hn : 0 < n) :
    ∑ q ∈ positiveNodes n, (q : ℝ) = (((positiveNodes n).card : ℝ) + 1) / 2 := by
  have hz : (0 : ℚ) ∈ closedNodes n := by
    simp only [mem_closedNodes, le_refl, zero_le_one, Rat.den_zero, true_and]
    exact hn
  have hc := Finset.card_erase_add_one hz
  have hs := closedNodes_sum n
  have he : ∑ q ∈ positiveNodes n, (q : ℝ) = ∑ q ∈ closedNodes n, (q : ℝ) := by
    simpa only [positiveNodes, Rat.cast_zero, add_zero] using
      (Finset.sum_erase_add (closedNodes n) (fun q : ℚ => (q : ℝ)) hz)
  rw [he, hs]
  exact congrArg (fun x : ℝ => x / 2) (by exact_mod_cast hc.symm)

/-- The ordered reduced nodes, indexed without duplication. -/
noncomputable def orderedNodes (n : ℕ) : Fin (positiveNodes n).card ↪o ℚ :=
  (positiveNodes n).orderEmbOfFin rfl

theorem orderedNodes_mem (n : ℕ) (i : Fin (positiveNodes n).card) :
    orderedNodes n i ∈ positiveNodes n :=
  (positiveNodes n).orderEmbOfFin_mem rfl i

theorem orderedNodes_sum (n : ℕ) (hn : 0 < n) :
    ∑ i : Fin (positiveNodes n).card, (orderedNodes n i : ℝ) =
      (((positiveNodes n).card : ℝ) + 1) / 2 := by
  have hs := Finset.sum_image (f := fun q : ℚ => (q : ℝ))
    (s := (Finset.univ : Finset (Fin (positiveNodes n).card)))
    (g := orderedNodes n) (orderedNodes n).injective.injOn
  have hi : Finset.image (orderedNodes n) Finset.univ = positiveNodes n := by
    exact Finset.image_orderEmbOfFin_univ (positiveNodes n) rfl
  rw [hi] at hs
  exact hs.symm.trans (positiveNodes_sum n hn)

/-- One-based real-valued version used by the discrepancy and transport formulas. -/
noncomputable def node (n k : ℕ) : ℝ :=
  if h : k - 1 < (positiveNodes n).card then
    (orderedNodes n ⟨k - 1, h⟩ : ℚ)
  else 0

theorem node_sum (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 (positiveNodes n).card, node n k =
      (((positiveNodes n).card : ℝ) + 1) / 2 := by
  rw [← orderedNodes_sum n hn]
  apply Finset.sum_bij (fun k hk =>
    (⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩ : Fin (positiveNodes n).card))
  · intro k hk
    exact Finset.mem_univ _
  · intro a ha b hb he
    have := Finset.mem_Icc.mp ha
    have := Finset.mem_Icc.mp hb
    have hv : a - 1 = b - 1 := congrArg Fin.val he
    omega
  · intro i _
    refine ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Fin.ext
    simp
  · intro k hk
    have h : k - 1 < (positiveNodes n).card := by
      have := Finset.mem_Icc.mp hk
      omega
    simp only [node, h, dite_true]

theorem grid_sum (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (m : ℝ) = ((m : ℝ) + 1) / 2 := by
  have hs : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) =
      (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  rw [← Finset.sum_div, hs]
  have h : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem positiveNodes_card_pos (n : ℕ) (hn : 0 < n) :
    0 < (positiveNodes n).card := by
  apply Finset.card_pos.mpr
  refine ⟨1, (mem_positiveNodes n 1).mpr ?_⟩
  simp only [zero_lt_one, le_refl, Rat.den_one, true_and]
  exact hn

/-- The two sum hypotheses in `reflection_sum`, now for actual ordered Farey nodes. -/
theorem farey_reflection_sum (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 (positiveNodes n).card,
      (node n k - (k : ℝ) / ((positiveNodes n).card : ℝ)) = 0 := by
  exact reflection_sum _ _ (node_sum n hn)
    (grid_sum _ (positiveNodes_card_pos n hn))

/-- A5. The reduced-fraction enumeration used by the roadmap, including both endpoints. -/
theorem mem_closedNodes_iff_reduced (n : ℕ) (q : ℚ) :
    q ∈ closedNodes n ↔ ∃ a d : ℕ, 0 < d ∧ d ≤ n ∧ a ≤ d ∧
      Nat.Coprime a d ∧ q = (a : ℚ) / d := by
  rw [mem_closedNodes]
  constructor
  · rintro ⟨h0,h1,hd⟩
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have he : (q.num.natAbs : ℚ) / q.den = q := by
      rw [show (q.num.natAbs : ℚ) = (q.num : ℚ) by
        have h : (q.num.natAbs : ℤ) = q.num := by omega
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) h,
        Rat.num_div_den]
    have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    refine ⟨q.num.natAbs,q.den,q.den_pos,hd,?_,q.reduced,he.symm⟩
    have hb := (div_le_one hden).mp (he.le.trans h1)
    exact_mod_cast hb
  · rintro ⟨a,d,hd,hdn,ha,_,rfl⟩
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have hdiv : ((a : ℚ) / d).den ∣ d := by
      have hh := Rat.den_dvd (a : ℤ) (d : ℤ)
      rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hh
      exact_mod_cast hh
    exact ⟨by positivity, (div_le_one hd').mpr (by exact_mod_cast ha),
      (Nat.le_of_dvd hd hdiv).trans hdn⟩

/-- A5. Removing the first endpoint decreases the order-n sequence length by one. -/
theorem closedNodes_card_eq (n : ℕ) (hn : 0 < n) :
    (closedNodes n).card = (positiveNodes n).card + 1 := by
  have h0 : (0 : ℚ) ∈ closedNodes n := by
    rw [mem_closedNodes, Rat.den_zero]
    exact ⟨le_rfl, zero_le_one, hn⟩
  exact (Finset.card_erase_add_one h0).symm

end Farey
