import Farey.Nodes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
    ∑ k ∈ Icc 1 (positiveNodes n).card, cellCost (positiveNodes n).card k (node n k) =
    energy (positiveNodes n).card (node n) / (positiveNodes n).card +
      1 / (3*((positiveNodes n).card : ℝ)^2) := by
  have hm : 1 ≤ (positiveNodes n).card := positiveNodes_card_pos n hn
  have h : ((positiveNodes n).card : ℝ) ≠ 0 := by positivity
  simp only [integrate_cell _ _ hm]
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, farey_reflection_sum n hn,
      zero_div, add_zero, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  unfold energy
  field_simp
  <;> ring



/-- The prices make neighboring adjusted costs agree at their shared boundary. -/
def price (m : ℕ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => price m a j + (a (j+1) - (j : ℝ)/m)^2 - (a j - (j : ℝ)/m)^2

def adjusted (m : ℕ) (a : ℕ → ℝ) (j : ℕ) (t : ℝ) :=
  (a j - t)^2 - price m a j

theorem price_step (m : ℕ) (a : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    adjusted m a (j+1) t - adjusted m a j t =
    2 * (a (j+1) - a j) * ((j : ℝ)/m - t) := by
  unfold adjusted
  rw [price]
  ring

theorem cell_minimum {m : ℕ} {a : ℕ → ℝ} (ha : StrictMonoOn a (Icc 1 m))
    {i j : ℕ} (hi : i ∈ Icc 1 m) (hj : j ∈ Icc 1 m)
    {t : ℝ} (hl : ((i : ℝ)-1)/m ≤ t) (hr : t ≤ (i : ℝ)/m) :
    adjusted m a i t ≤ adjusted m a j t := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have inc : ∀ k, 1 ≤ k → k < m → 0 ≤ 2 * (a (k+1) - a k) := by
    intro k hk hkm
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (ha (show k ∈ Icc 1 m from mem_Icc.mpr ⟨hk,by omega⟩) (show k+1 ∈ Icc 1 m from mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)).le)
  rcases le_total i j with h|h
  · suffices ∀ k, i ≤ k → k ≤ m → adjusted m a i t ≤ adjusted m a k t from
      this j h hj₂
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      intro hkm
      apply le_trans (ih (by omega))
      rw [← sub_nonneg, price_step]
      exact mul_nonneg (inc k (by omega) (by omega))
        (sub_nonneg.mpr (hr.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast hk) (by positivity))))
  · suffices ∀ k, j ≤ k → k ≤ i → adjusted m a k t ≤ adjusted m a j t from
      this i h le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k hk ih =>
      intro hki
      apply le_trans _ (ih (by omega))
      rw [← sub_nonpos, price_step]
      have hc : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hki
      exact mul_nonpos_of_nonneg_of_nonpos (inc k (by omega) (by omega))
        (sub_nonpos.mpr ((div_le_div_of_nonneg_right (by linarith : (k : ℝ) ≤ (i : ℝ) - 1)
          (by positivity : (0 : ℝ) ≤ m)).trans hl))

theorem node_strict (n : ℕ) : StrictMonoOn (node n) (Icc 1 (positiveNodes n).card) := by
  intro i hi j hj hij
  change i ∈ Icc 1 (positiveNodes n).card at hi
  change j ∈ Icc 1 (positiveNodes n).card at hj
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have h₁ : i-1 < (positiveNodes n).card := by omega
  have h₂ : j-1 < (positiveNodes n).card := by omega
  simp only [node, h₁, h₂, dite_true]
  exact Rat.cast_lt.mpr ((orderedNodes n).strictMono (show
    (⟨i-1,h₁⟩ : Fin (positiveNodes n).card) < ⟨j-1,h₂⟩ from
    (show i-1 < j-1 by omega)))

open MeasureTheory
abbrev Plan := ℕ → ℕ → Measure ℝ

def evaluatePlan (m : ℕ) (π : Plan) (f : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 m, ∑ j ∈ Icc 1 m,
    ∫ t in ((i : ℝ)-1)/m..(i : ℝ)/m, f i j t ∂(π i j)

/-- Only the restriction of π i j to cell i is used. Testing against u(i,t)+v(j)
fixes both marginals, with mass 1/m at each target index. -/
def Admissible (m : ℕ) (π : Plan) : Prop :=
  (∀ i j, IsLocallyFiniteMeasure (π i j)) ∧
  ∀ (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ), (∀ i, Continuous (u i)) →
    evaluatePlan m π (fun i j t => u i t + v j) =
      ∑ i ∈ Icc 1 m, ∫ t in ((i : ℝ)-1)/m..(i : ℝ)/m, u i t + v i

def diagonalPlan : Plan := fun i j => if i = j then volume else 0

theorem diagonal_eval (m : ℕ) (f : ℕ → ℕ → ℝ → ℝ) :
    evaluatePlan m diagonalPlan f =
    ∑ i ∈ Icc 1 m, ∫ t in ((i : ℝ)-1)/m..(i : ℝ)/m, f i i t := by
  unfold evaluatePlan
  refine sum_congr rfl ?_
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · simp [diagonalPlan]
  · intro j _ hji
    simp [diagonalPlan, Ne.symm hji, intervalIntegral]

theorem diagonal_admissible (m : ℕ) : Admissible m diagonalPlan := by
  constructor
  · intro i j
    unfold diagonalPlan
    split <;> infer_instance
  · intro u v _
    exact diagonal_eval m (fun i j t => u i t + v j)

def quadraticCost (a : ℕ → ℝ) (_i j : ℕ) (t : ℝ) := (a j - t)^2

theorem monotone_optimal {m : ℕ} {a : ℕ → ℝ} (ha : StrictMonoOn a (Icc 1 m))
    (π : Plan) (hp : Admissible m π) :
    (∑ i ∈ Icc 1 m, cellCost m i (a i)) ≤ evaluatePlan m π (quadraticCost a) := by
  have hdual := hp.2 (adjusted m a) (price m a) (by intro i; unfold adjusted; fun_prop)
  simp only [adjusted, sub_add_cancel] at hdual
  unfold cellCost
  rw [← hdual]
  unfold evaluatePlan
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  letI : IsLocallyFiniteMeasure (π i j) := hp.1 i j
  have hl : ((i : ℝ)-1)/m ≤ (i : ℝ)/m :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply intervalIntegral.integral_mono_on hl
  · exact (by fun_prop : Continuous (fun t : ℝ =>
      (a i - t)^2 - price m a i + price m a j)).intervalIntegrable _ _
  · exact (by unfold quadraticCost; fun_prop : Continuous (quadraticCost a i j)).intervalIntegrable _ _
  · intro t ht
    have hmin := cell_minimum ha hi hj ht.1 ht.2
    unfold adjusted at hmin
    exact le_sub_iff_add_le.mp hmin

/-- Equation (1.1), expressed as the attained minimum over all split Borel plans. -/
theorem transport_formula (n : ℕ) (hn : 0 < n) :
    IsLeast {c : ℝ | ∃ π : Plan, Admissible (positiveNodes n).card π ∧
        evaluatePlan (positiveNodes n).card π (quadraticCost (node n)) = c}
      (energy (positiveNodes n).card (node n) / (positiveNodes n).card +
        1 / (3*((positiveNodes n).card : ℝ)^2)) := by
  rw [← farey_cell_cost (n := n) hn]
  constructor
  · exact ⟨diagonalPlan, diagonal_admissible _, diagonal_eval _ (quadraticCost (node n))⟩
  · rintro c ⟨π,hπ,rfl⟩
    exact monotone_optimal (node_strict n) π hπ

end
end Farey
