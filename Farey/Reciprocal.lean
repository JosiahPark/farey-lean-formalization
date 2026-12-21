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
  simp only [div_eq_mul_inv, mul_inv]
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
  · rwa [closure_ball (0 : ℂ) (by norm_num : (19 / 10 : ℝ) ≠ 0)]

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

/-! ## Applying the disc bound to the regularized zeta function -/

/-- The reciprocal continued across the pole at one. -/
def zetaReciprocal (s : ℂ) : ℂ := (s - 1) / regularZeta s

@[simp]
theorem zetaReciprocal_one : zetaReciprocal 1 = 0 := by
  simp [zetaReciprocal]

theorem zetaReciprocal_eq {s : ℂ} (hs : s ≠ 1) :
    zetaReciprocal s = (riemannZeta s)⁻¹ := by
  rw [zetaReciprocal, regularZeta, Function.update_of_ne hs]
  simpa only [mul_one, one_div] using
    mul_div_mul_left (1 : ℂ) (riemannZeta s) (sub_ne_zero.mpr hs)

theorem analyticAt_zetaReciprocal_one : AnalyticAt ℂ zetaReciprocal 1 :=
  (analyticAt_id.sub analyticAt_const).div (analyticAt_regularZeta 1) (by simp [regularZeta])

private lemma center_re (t : ℝ) : (contourPoint 2 t).re = 2 := by
  simp [contourPoint]

private lemma center_norm (t : ℝ) : ‖contourPoint 2 t‖ ≤ 2 + |t| := by
  unfold contourPoint
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Lower bound at the centre from the absolutely convergent Möbius series. -/
theorem regularZeta_center_lower (t : ℝ) : 1 / 2 ≤ ‖regularZeta (contourPoint 2 t)‖ := by
  let s := contourPoint 2 t
  have hr : s.re = 2 := center_re t
  have h1 : 1 < s.re := by linarith
  have hn : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hr; norm_num at hr
  have hζ : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re h1)
  have hi := norm_inv_zeta_le_of_one_lt_re h1
  have hr' : 1 < (s.re : ℂ).re := by rwa [Complex.ofReal_re]
  have hb := hi.trans (norm_zeta_le_of_one_lt_re hr')
  rw [norm_inv, Complex.ofReal_re, hr] at hb
  have hlow : 1 / 2 ≤ ‖riemannZeta s‖ := by
    rw [← one_div, div_le_iff₀ hζ] at hb
    norm_num at hb
    linarith
  have hd : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re, hr] at h
    norm_num at h
    exact h
  change 1 / 2 ≤ ‖regularZeta s‖
  rw [regularZeta, Function.update_of_ne hn, norm_mul]
  exact hlow.trans (le_mul_of_one_le_left hζ.le hd)

/-- The outer disc lies in Re s ≥ 1/10. The apparent singularity is removable. -/
theorem regularZeta_disc_upper (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 19 / 10) :
    ‖regularZeta (contourPoint 2 t + w)‖ ≤ 10 * (|t| + 5) ^ 2 := by
  let s := contourPoint 2 t + w
  have hr : 1 / 10 ≤ s.re := by
    rw [show s = contourPoint 2 t + w by rfl, Complex.add_re, center_re]
    linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  have hs : ‖s‖ ≤ |t| + 39 / 10 := by
    exact (norm_add_le _ _).trans (by linarith [center_norm t])
  have hs1 : ‖s - 1‖ ≤ |t| + 49 / 10 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  change ‖regularZeta s‖ ≤ _
  by_cases he : s = 1
  · rw [he, show regularZeta 1 = 1 by simp [regularZeta], norm_one]
    nlinarith [abs_nonneg t]
  have hp : 0 < s.re := by linarith
  have hi : ‖fractIntegral s‖ ≤ 10 := by
    refine (norm_fractIntegral_le hp).trans ?_
    rw [div_le_iff₀ hp]
    linarith
  have hid : regularZeta s = s - (s - 1) * s * fractIntegral s := by
    rw [regularZeta, Function.update_of_ne he, zeta_eq_fractIntegral hp he,
      mul_sub, mul_div_cancel₀ _ (sub_ne_zero.mpr he), mul_assoc]
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (|t| + 39 / 10) + (|t| + 49 / 10) * (|t| + 39 / 10) * 10 := by gcongr
    _ ≤ _ := by nlinarith [abs_nonneg t]

/-- P(t) in Lemma 4.2. -/
def reciprocalP (t : ℝ) := Real.log (20 * (|t| + 5) ^ 2)

/-- Formula (4.2), with the zero exclusion needed only on the inner disc. -/
theorem local_reciprocal_disc {β L : ℝ} {s : ℂ} (hβ : 1 / 2 ≤ β)
    (hL : 1 ≤ L) (hσ : β + 1 / L ≤ s.re) (h2 : s.re ≤ 2)
    (hz : ∀ v : ℂ, ‖v - contourPoint 2 s.im‖ < 17 / 10 → β < v.re →
      v ≠ 1 → riemannZeta v ≠ 0) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) := by
  let c := contourPoint 2 s.im
  let z := s - c
  let f := fun w : ℂ => regularZeta (c + w)
  let M := 10 * (|s.im| + 5) ^ 2
  let P := reciprocalP s.im
  have h0 : 0 < L := by linarith
  have hs : 1 / 2 ≤ s.re := by linarith [one_div_pos.mpr h0]
  have he : z = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z, c, contourPoint]
  have hzn : ‖z‖ ≤ 3 / 2 := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith
  have hf : DifferentiableOn ℂ f (closedBall 0 (19 / 10)) := by
    intro w _
    exact ((analyticAt_regularZeta (c + w)).differentiableAt.comp w
      (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
  have hb : ∀ w ∈ closedBall (0 : ℂ) (19 / 10), ‖f w‖ ≤ M :=
    fun w hw => regularZeta_disc_upper s.im (mem_closedBall_zero_iff.mp hw)
  have hc : 1 / 2 ≤ ‖f 0‖ := by simpa [f, c] using regularZeta_center_lower s.im
  have hm : Real.exp P = 20 * (|s.im| + 5) ^ 2 := Real.exp_log (by positivity)
  have hp : 2 ≤ Real.exp P := by rw [hm]; nlinarith [abs_nonneg s.im]
  have hM : 2 * M ≤ Real.exp P := by rw [hm]; unfold M; exact le_of_eq (by ring)
  have hd : ∀ w, ‖w‖ < 17 / 10 → f w = 0 → 1 / L ≤ ‖z - w‖ := by
    intro w hw hw0
    have hle : (c + w).re ≤ β := by
      by_contra! h
      have hne : c + w ≠ 1 := by
        intro h1
        simp [f, h1, regularZeta] at hw0
      have hζ := hz (c + w) (by change ‖c + w - c‖ < _; rwa [add_sub_cancel_left]) h hne
      rw [show f w = regularZeta (c + w) by rfl, regularZeta, Function.update_of_ne hne] at hw0
      exact mul_ne_zero (sub_ne_zero.mpr hne) hζ hw0
    have hr : 1 / L ≤ (z - w).re := by
      rw [show z - w = s - (c + w) by unfold z; abel, Complex.sub_re]
      linarith
    exact hr.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h := disc_reciprocal_bound hf hb hc hp hM hzn hL hd
  have hcz : f z = regularZeta s := by simp [f, z]
  rw [hcz] at h
  have hpos : 0 < ‖regularZeta s‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg _), zero_mul, zero_mul] at h
    norm_num at h
  have hnorm : ‖s - 1‖ ≤ |s.im| + 5 := by
    have hsum : s = c + z := by simp [z]
    have hb' : ‖s‖ ≤ |s.im| + 7 / 2 :=
      calc ‖s‖ = ‖c + z‖ := congrArg norm hsum
        _ ≤ _ := (norm_add_le _ _).trans (by linarith [show ‖c‖ ≤ 2 + |s.im| from center_norm s.im])
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [zetaReciprocal, norm_div, div_le_iff₀ hpos]
  refine hnorm.trans ((le_mul_of_one_le_right (by positivity : 0 ≤ |s.im| + 5) h).trans_eq ?_)
  unfold P
  ring

/-- Lemma 4.2 for a zero-free half-plane. -/
theorem local_reciprocal {β L : ℝ} {s : ℂ} (hβ : 1 / 2 ≤ β)
    (hz : ∀ v : ℂ, β < v.re → v ≠ 1 → riemannZeta v ≠ 0)
    (hL : 1 ≤ L) (hσ : β + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) :=
  local_reciprocal_disc hβ hL hσ h2 (fun v _ => hz v)

/-- Any upper bound on the real parts of nontrivial zeros gives the required exclusion. -/
theorem local_reciprocal_of_upperBound {β L : ℝ} {s : ℂ} (hβ : 1 / 2 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) (hL : 1 ≤ L)
    (hσ : β + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) := by
  refine local_reciprocal hβ ?_ hL hσ h2
  intro v hv hv1 hv0
  have hn : ¬ ∃ n : ℕ, v = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hv.not_ge (hub (show v.re ∈ zeroRealParts from ⟨v, hv0, hn, hv1, rfl⟩))

/-- Under RH the line can be taken just to the right of 1/2. -/
theorem local_reciprocal_of_rh (hrh : RiemannHypothesis) {L : ℝ} {s : ℂ}
    (hL : 1 ≤ L) (hσ : 1 / 2 + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) :=
  local_reciprocal_of_upperBound le_rfl (rh_iff_zero_upper_bound.mp hrh) hL hσ h2

/-- An unconditional version using the upper boundary with a floor at 1/2.
This also covers the empty-set convention for the real supremum. -/
theorem local_reciprocal_boundary {L : ℝ} {s : ℂ} (hL : 1 ≤ L)
    (hσ : max (1 / 2) (sSup zeroRealParts) + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) := by
  refine local_reciprocal_of_upperBound (le_max_left _ _) ?_ hL hσ h2
  intro x hx
  exact le_max_of_le_right ((zeroRealParts_lub ⟨x, hx⟩).1 hx)

/-- For a nonempty set of zero real parts, reflection removes the floor and gives
the estimate for Θ itself without any assumption of RH. -/
theorem local_reciprocal_theta (hne : zeroRealParts.Nonempty) {L : ℝ} {s : ℂ}
    (hL : 1 ≤ L) (hσ : sSup zeroRealParts + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) := by
  have hub := (zeroRealParts_lub hne).1
  refine local_reciprocal_of_upperBound ?_ hub hL hσ h2
  obtain ⟨x, hx⟩ := hne
  rcases le_or_gt (1 / 2 : ℝ) x with h | h
  · exact h.trans (hub hx)
  · linarith [hub (reflect_zero_left hx h)]

/-- The polynomial in height used in the contour shift for Theorem 5.2.
The exponent is uniform on the whole closed strip. -/
theorem local_reciprocal_polynomial {β L : ℝ} {s : ℂ} (hβ : 1 / 2 ≤ β)
    (hub : β ∈ upperBounds zeroRealParts) (hL : 1 ≤ L)
    (hσ : β + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    let B := 16 + 9 * Real.log (4 * L)
    ‖zetaReciprocal s‖ ≤ (20 : ℝ) ^ B * (|s.im| + 5) ^ (2 * B + 1) := by
  refine (local_reciprocal_of_upperBound hβ hub hL hσ h2).trans_eq ?_
  set y := |s.im| + 5
  have hy : 0 < y := by unfold y; positivity
  have hl : 0 < 4 * L := by linarith
  have hp : reciprocalP s.im = Real.log 20 + 2 * Real.log y := by
    change Real.log (20 * y ^ 2) = _
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20),
    Real.rpow_def_of_pos hy, hp]
  conv_lhs =>
    lhs
    lhs
    rw [← Real.exp_log hy]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end
end Farey
