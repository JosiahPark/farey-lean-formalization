import Farey.Discrepancy

namespace Farey
noncomputable section
open Finset

/-- Images remove repetitions, so each rational value occurs once. -/
def fullNodes (n : ℕ) : Finset ℝ :=
  (Icc 1 n).biUnion fun q => (Icc 0 q).image fun p => (p : ℝ) / q

def nodes (n : ℕ) := (fullNodes n).erase 0

theorem full_mem {n : ℕ} {x : ℝ} :
    x ∈ fullNodes n ↔ ∃ q : ℕ, 1 ≤ q ∧ q ≤ n ∧ ∃ p : ℕ, p ≤ q ∧ (p : ℝ) / q = x := by
  simp [fullNodes, and_assoc]

theorem complement_mem {n : ℕ} {x : ℝ} (hx : x ∈ fullNodes n) :
    1 - x ∈ fullNodes n := by
  obtain ⟨q,hq,hn,p,hp,rfl⟩ := full_mem.mp hx
  refine full_mem.mpr ⟨q,hq,hn,q-p,Nat.sub_le _ _,?_⟩
  have h : (q : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hp, sub_div, div_self h]

theorem zero_mem {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) ∈ fullNodes n :=
  full_mem.mpr ⟨1,le_rfl,hn,0,by decide,by norm_num⟩

theorem one_mem {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ∈ nodes n := by
  exact mem_erase.mpr ⟨one_ne_zero,full_mem.mpr ⟨1,le_rfl,hn,1,le_rfl,by norm_num⟩⟩

theorem reflected_total {n : ℕ} (hn : 1 ≤ n) :
    ∑ x ∈ nodes n, x = (((nodes n).card : ℝ) + 1) / 2 := by
  have h : ∑ x ∈ fullNodes n, (1 - x) = ∑ x ∈ fullNodes n, x := by
    refine sum_bij' (fun x _ => 1-x) (fun x _ => 1-x)
      (fun _ h => complement_mem h) (fun _ h => complement_mem h) ?_ ?_ (fun _ _ => rfl)
    · intros; ring
    · intros; ring
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  have he : insert (0 : ℝ) (nodes n) = fullNodes n := insert_erase (zero_mem hn)
  have hz : (0 : ℝ) ∉ nodes n := by simp [nodes]
  rw [← he, card_insert_of_notMem hz, sum_insert hz, zero_add, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- The one-based increasing enumeration, extended by zero off its index set. -/
def entry (s : Finset ℝ) (k : ℕ) : ℝ :=
  if h : k ∈ Icc 1 s.card then
    s.orderEmbOfFin rfl ⟨k-1,by have := mem_Icc.mp h; omega⟩
  else 0

theorem entry_strict (s : Finset ℝ) : StrictMonoOn (entry s) (Icc 1 s.card) := by
  intro i hi j hj hij
  rw [entry, dif_pos hi, entry, dif_pos hj]
  apply (s.orderEmbOfFin rfl).strictMono
  change i - 1 < j - 1
  have := mem_Icc.mp hi
  omega

theorem entry_image (s : Finset ℝ) : (Icc 1 s.card).image (entry s) = s := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [entry, dif_pos hk]
    exact orderEmbOfFin_mem _ _ _
  · rw [card_image_of_injOn (entry_strict s).injOn, Nat.card_Icc]
    omega

theorem entry_total (s : Finset ℝ) :
    ∑ k ∈ Icc 1 s.card, entry s k = ∑ x ∈ s, x := by
  calc
    _ = ∑ x ∈ (Icc 1 s.card).image (entry s), x :=
      (sum_image (f := fun x : ℝ => x) (entry_strict s).injOn).symm
    _ = _ := by rw [entry_image]

theorem grid_total (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, (k : ℝ) / m = ((m : ℝ) + 1) / 2 := by
  have h : ∑ k ∈ Icc 1 m, ((m + 1 - k : ℕ) : ℝ) = ∑ k ∈ Icc 1 m, (k : ℝ) := by
    refine sum_bij' (fun k _ => m+1-k) (fun k _ => m+1-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro k hk; simp only [mem_Icc] at *; omega
  have he : ∑ k ∈ Icc 1 m, ((m + 1 - k : ℕ) : ℝ) =
      ∑ k ∈ Icc 1 m, ((m : ℝ) + 1 - k) := by
    refine sum_congr rfl ?_
    intro k hk
    have := mem_Icc.mp hk
    rw [Nat.cast_sub (by omega : k ≤ m + 1), Nat.cast_add, Nat.cast_one]
  rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
      show m+1-1=m by omega] at h
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← sum_div, div_eq_iff hm']
  linarith

theorem farey_cancellation {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 (nodes n).card, (entry (nodes n) k - (k : ℝ) / (nodes n).card) = 0 :=
  reflection_sum _ _ ((entry_total _).trans (reflected_total hn))
    (grid_total _ (card_pos.mpr ⟨1,one_mem hn⟩))

end
end Farey
