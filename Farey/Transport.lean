import Farey.Nodes

namespace Farey
open Finset
noncomputable section

def cellCost (m k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in ((k : ℝ)-1)/m..(k : ℝ)/m, (x-t)^2

theorem integrate_cell (m k : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    cellCost m k x = (x - (k : ℝ)/m)^2 / m +
      (x - (k : ℝ)/m) / (m : ℝ)^2 + 1 / (3*(m : ℝ)^3) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => -(x-u)^3/3) ((x-t)^2) t := by
    intro t
    convert ((((hasDerivAt_id' t).const_sub x).pow 3).neg.div_const 3) using 1 <;> ring
  unfold cellCost
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by fun_prop : Continuous (fun t : ℝ => (x-t)^2)).intervalIntegrable _ _)]
  have h : (m : ℝ) ≠ 0 := by positivity
  convert cell_error x (k : ℝ) (m : ℝ) h using 1 <;> ring

theorem farey_cell_cost {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 (nodes n).card, cellCost (nodes n).card k (entry (nodes n) k) =
    energy (nodes n).card (entry (nodes n)) / (nodes n).card +
      1 / (3*((nodes n).card : ℝ)^2) := by
  have hm : 1 ≤ (nodes n).card := card_pos.mpr ⟨1,one_mem hn⟩
  have h : ((nodes n).card : ℝ) ≠ 0 := by positivity
  simp only [integrate_cell _ _ hm, sum_add_distrib, ← sum_div, farey_cancellation hn,
    zero_div, add_zero, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, energy]
  field_simp
  <;> ring

end
end Farey
