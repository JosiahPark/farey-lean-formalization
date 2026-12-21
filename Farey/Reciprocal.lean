import Farey.ZeroFree
import Farey.Mertens
import Farey.Criterion
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local reciprocal estimate (Lemma 4.2)

We remove one zero at a time with the canonical factor of the outer disc.
The boundary modulus stays fixed and the central modulus grows by at least
19/17 per removal, counting repeated zeros automatically. This gives both
termination and the exponent 9P. The last, zero-free disc uses C26.
-/

namespace Farey
noncomputable section

open Metric Set
open scoped ComplexConjugate Topology

private def removeDiscZero (f : ℂ → ℂ) (w z : ℂ) : ℂ :=
  (((19 / 10 : ℝ) : ℂ) ^ 2 - conj w * z) / ((19 / 10 : ℝ) : ℂ) * dslope f w z

private lemma removeDiscZero_eq {f : ℂ → ℂ} {w z : ℂ} (hw : f w = 0) (hz : z ≠ w) :
    removeDiscZero f w z = Complex.canonicalFactor (19 / 10) w z * f z := by
  rw [removeDiscZero, dslope_of_ne _ hz, slope_def_module, hw, sub_zero,
    smul_eq_mul, Complex.canonicalFactor_apply]
  ring

private lemma removeDiscZero_diff {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 (19 / 10))) (hw : ‖w‖ < 17 / 10) :
    DifferentiableOn ℂ (removeDiscZero f w) (closedBall 0 (19 / 10)) := by
  have hm : w ∈ ball (0 : ℂ) (19 / 10) := mem_ball_zero_iff.mpr (by linarith)
  have hd := (Complex.differentiableOn_dslope
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hm) ball_subset_closedBall)).mpr hf
  exact DifferentiableOn.mul (by fun_prop) hd

private lemma removeDiscZero_bound {f : ℂ → ℂ} {w : ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 (19 / 10))) (hw : ‖w‖ < 17 / 10)
    (hw0 : f w = 0) (hb : ∀ y ∈ closedBall (0 : ℂ) (19 / 10), ‖f y‖ ≤ M) :
    ∀ y ∈ closedBall (0 : ℂ) (19 / 10), ‖removeDiscZero f w y‖ ≤ M := by
  intro y hy
  have hm : w ∈ ball (0 : ℂ) (19 / 10) := mem_ball_zero_iff.mpr (by linarith)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((removeDiscZero_diff hf hw).diffContOnCl_ball subset_rfl) ?_ ?_
  · intro z hz
    have h := frontier_ball_subset_sphere hz
    rw [removeDiscZero_eq hw0 (sphere_disjoint_ball.ne_of_mem h hm), norm_mul,
      Complex.norm_canonicalFactor_eval_circle_eq_one hm h, one_mul]
    exact hb z (sphere_subset_closedBall h)
  · rwa [closure_ball (by norm_num : (19 / 10 : ℝ) ≠ 0)]

private lemma removeDiscZero_center {f : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 17 / 10)
    (hw0 : f w = 0) (hf : 0 < ‖f 0‖) :
    ‖f 0‖ * (19 / 17) ≤ ‖removeDiscZero f w 0‖ := by
  have hn : (0 : ℂ) ≠ w := fun h => hf.ne' (by rw [h, hw0, norm_zero])
  rw [removeDiscZero_eq hw0 hn, norm_mul, mul_comm ‖f 0‖]
  apply mul_le_mul_of_nonneg_right _ hf.le
  rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hp := norm_pos_iff.mpr hn.symm
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma removeDiscZero_cost {f : ℂ → ℂ} {w z : ℂ} {L : ℝ} (hw : ‖w‖ < 17 / 10)
    (hw0 : f w = 0) (hz : ‖z‖ ≤ 3 / 2) (hL : 1 ≤ L) (hd : 1 / L ≤ ‖z - w‖) :
    ‖removeDiscZero f w z‖ ≤ ‖f z‖ * (4 * L) := by
  have hl : 0 < L := by linarith
  have hp := lt_of_lt_of_le (one_div_pos.mpr hl) hd
  have hn := sub_ne_zero.mp (norm_pos_iff.mp hp)
  rw [removeDiscZero_eq hw0 hn, norm_mul, mul_comm ‖f z‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Complex.canonicalFactor_apply, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num), div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_mul,
    Complex.norm_conj]
  have hh := (div_le_iff₀ hl).mp hd
  nlinarith [mul_le_mul hw.le hz (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 17 / 10)]

private lemma disc_zero_free_bound {f : ℂ → ℂ} {M P : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 (19 / 10)))
    (hb : ∀ y ∈ closedBall (0 : ℂ) (19 / 10), ‖f y‖ ≤ M)
    (hc : 1 / 2 ≤ ‖f 0‖) (hP : 2 ≤ Real.exp P) (hM : 2 * M ≤ Real.exp P)
    (hz : ‖z‖ ≤ 3 / 2) (hne : ∀ w ∈ ball (0 : ℂ) (17 / 10), f w ≠ 0) :
    1 ≤ ‖f z‖ * Real.exp (16 * P) := by
  have hi : ball (0 : ℂ) (17 / 10) ⊆ closedBall 0 (19 / 10) :=
    (ball_subset_ball (by norm_num)).trans ball_subset_closedBall
  have hpos : 0 ≤ P := Real.one_le_exp_iff.mp (by linarith)
  have hm : M ≤ Real.exp P * ‖f 0‖ := by nlinarith [Real.exp_pos P]
  have h := norm_ge_of_zeroFree (hf.mono hi) hne (fun w hw => (hb w (hi hw)).trans hm)
    (s := z) (mem_ball_zero_iff.mpr (by linarith))
  rw [sub_zero] at h
  have he : 2 * P * ‖z‖ / (17 / 10 - ‖z‖) ≤ 15 * P := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc
    1 ≤ ‖f 0‖ * Real.exp P := by nlinarith
    _ = ‖f 0‖ * Real.exp (-(15 * P)) * Real.exp (16 * P) := by
      rw [mul_assoc, ← Real.exp_add, show -(15 * P) + 16 * P = P by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (norm_nonneg _)).trans h)
      (Real.exp_pos _).le

private lemma disc_remove_induction {M P L : ℝ} {z : ℂ} (hP : 2 ≤ Real.exp P)
    (hM : 2 * M ≤ Real.exp P) (hz : ‖z‖ ≤ 3 / 2) (hL : 1 ≤ L)
    (n : ℕ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 (19 / 10)))
    (hb : ∀ y ∈ closedBall (0 : ℂ) (19 / 10), ‖f y‖ ≤ M)
    (hc : 1 / 2 ≤ ‖f 0‖) (hd : ∀ w, ‖w‖ < 17 / 10 → f w = 0 → 1 / L ≤ ‖z - w‖)
    (hn : M < ‖f 0‖ * (19 / 17) ^ n) :
    ∃ k : ℕ, ‖f 0‖ * (19 / 17) ^ k ≤ M ∧
      1 ≤ ‖f z‖ * Real.exp (16 * P) * (4 * L) ^ k := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, mul_one] at hn
    exact (hn.not_ge (hb 0 (mem_closedBall_self (by norm_num)))).elim
  | succ n ih =>
    by_cases hne : ∀ w ∈ ball (0 : ℂ) (17 / 10), f w ≠ 0
    · refine ⟨0, ?_, ?_⟩
      · simpa using hb 0 (mem_closedBall_self (by norm_num))
      · simpa using disc_zero_free_bound hf hb hc hP hM hz hne
    push Not at hne
    obtain ⟨w, hw, hw0⟩ := hne
    have hw' := mem_ball_zero_iff.mp hw
    have hbig := removeDiscZero_center hw' hw0 (by linarith)
    have hnew : M < ‖removeDiscZero f w 0‖ * (19 / 17) ^ n := by
      rw [pow_succ', ← mul_assoc] at hn
      exact hn.trans_le (mul_le_mul_of_nonneg_right hbig (by positivity))
    have hd' : ∀ y, ‖y‖ < 17 / 10 → removeDiscZero f w y = 0 → 1 / L ≤ ‖z - y‖ := by
      intro y hy hzero
      by_cases he : y = w
      · subst y
        exact hd w hw' hw0
      rw [removeDiscZero_eq hw0 he] at hzero
      have hm : y ∈ closedBall (0 : ℂ) (19 / 10) := mem_closedBall_zero_iff.mpr (by linarith)
      have hwR : w ∈ ball (0 : ℂ) (19 / 10) := mem_ball_zero_iff.mpr (by linarith)
      exact hd y hy ((mul_eq_zero.mp hzero).resolve_left
        (Complex.canonicalFactor_ne_zero hwR hm he))
    obtain ⟨k, hk, hcost⟩ := ih (removeDiscZero_diff hf hw')
      (removeDiscZero_bound hf hw' hw0 hb) (by linarith) hd' hnew
    refine ⟨k + 1, ?_, hcost.trans ?_⟩
    · rw [pow_succ', ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hbig (by positivity)).trans hk
    · have h := removeDiscZero_cost hw' hw0 hz hL (hd w hw' hw0)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
        (by positivity : 0 ≤ (4 * L) ^ k)).trans_eq ?_
      rw [pow_succ]
      ring

/-- A local minimum modulus bound at distance at least 1/L from all inner zeros. -/
theorem disc_reciprocal_bound {f : ℂ → ℂ} {M P L : ℝ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 (19 / 10)))
    (hb : ∀ y ∈ closedBall (0 : ℂ) (19 / 10), ‖f y‖ ≤ M)
    (hc : 1 / 2 ≤ ‖f 0‖) (hP : 2 ≤ Real.exp P) (hM : 2 * M ≤ Real.exp P)
    (hz : ‖z‖ ≤ 3 / 2) (hL : 1 ≤ L)
    (hd : ∀ w, ‖w‖ < 17 / 10 → f w = 0 → 1 / L ≤ ‖z - w‖) :
    1 ≤ ‖f z‖ * Real.exp (16 * P) * (4 * L) ^ (9 * P) := by
  have h0 : 0 < ‖f 0‖ := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖f 0‖) (by norm_num : (1 : ℝ) < 19 / 17)
  rw [div_lt_iff₀ h0, mul_comm] at hn
  obtain ⟨k, hk, hcost⟩ := disc_remove_induction hP hM hz hL n hf hb hc hd hn
  have he : Real.exp 1 ≤ (19 / 17 : ℝ) ^ 9 :=
    Real.exp_one_lt_d9.le.trans (by norm_num)
  have hr : (1 : ℝ) ≤ 9 * Real.log (19 / 17) := by
    have h := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp, Real.log_pow] at h
    norm_num at h
    exact h
  have hk' : (19 / 17 : ℝ) ^ k ≤ Real.exp P := by
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (19 / 17 : ℝ) ^ k)]
  have hlog := Real.log_le_log (by positivity) hk'
  rw [Real.log_pow, Real.log_exp] at hlog
  have hcnt : (k : ℝ) ≤ 9 * P := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← Real.rpow_natCast (4 * L) k] at hcost
  exact hcost.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4 * L) hcnt) (by positivity))

end
end Farey
