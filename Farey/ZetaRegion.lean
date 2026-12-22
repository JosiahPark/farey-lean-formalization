import Farey.ZeroFree
import Farey.ZetaLogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local estimates toward the Vinogradov–Korobov region

C32 combines Landau's lemma with the 3–4–1 inequality at two heights.
The growth bound on each closed disc is an explicit hypothesis.
-/

namespace Farey
noncomputable section

open Complex Metric

/-- Relative growth on a closed disc with centre c and radius r. -/
def ZetaDiscBound (c : ℂ) (r M : ℝ) : Prop :=
  ∀ s ∈ closedBall c r, ‖riemannZeta s‖ ≤ Real.exp M * ‖riemannZeta c‖

private lemma zeta_disc_diff {c : ℂ} {r : ℝ} (ht : r < |c.im|) :
    DifferentiableOn ℂ riemannZeta (closedBall c r) := by
  intro s hs
  refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
  intro he
  subst s
  rw [mem_closedBall, dist_eq_norm] at hs
  have h := Complex.abs_im_le_norm (1 - c)
  rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at h
  exact ht.not_ge (h.trans hs)

private lemma zeta_re_lt_one {w : ℂ} (hw : riemannZeta w = 0) : w.re < 1 :=
  lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hw

/-- The centre estimate retains the contribution of any one zero in the inner disc. -/
theorem neg_logDeriv_zeta_disc {c : ℂ} {r M : ℝ} (hc : 1 < c.re)
    (hr : 0 < r) (ht : r < |c.im|) (hM : ZetaDiscBound c r M) :
    (-deriv riemannZeta c / riemannZeta c).re ≤ 4 * M / r ∧
    ∀ w ∈ closedBall c (r / 2), riemannZeta w = 0 →
      (-deriv riemannZeta c / riemannZeta c).re ≤ 4 * M / r - (1 / (c - w)).re := by
  have hf := riemannZeta_ne_zero_of_one_lt_re hc
  obtain ⟨n, z, g, hz, hg, hfg, hg0, -⟩ :=
    exists_zeros_factor hr (zeta_disc_diff ht) hf hM
  have h := norm_logDeriv_sub_sum_le_center hr hz hg hfg hg0 hf hM
  have hs : (-deriv riemannZeta c / riemannZeta c).re ≤
      4 * M / r - ∑ i, (1 / (c - z i)).re := by
    rw [neg_div, Complex.neg_re, ← Complex.re_sum]
    have h' := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re, abs_le] at h'
    linarith [h'.1]
  have sub : closedBall c (r / 2) ⊆ closedBall c r :=
    closedBall_subset_closedBall (by linarith)
  have hpos (i : Fin n) : 0 ≤ (1 / (c - z i)).re := by
    have hz0 : riemannZeta (z i) = 0 := by
      rw [hfg _ (sub (hz i)), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul]
    rw [one_div, Complex.inv_re, Complex.sub_re]
    exact div_nonneg (sub_nonneg.mpr ((zeta_re_lt_one hz0).trans hc).le) (Complex.normSq_nonneg _)
  refine ⟨hs.trans (sub_le_self _ (Finset.sum_nonneg fun i _ => hpos i)), ?_⟩
  intro w hw hw0
  rw [hfg _ (sub hw)] at hw0
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hw0).resolve_right (hg0 w hw))
  rw [sub_eq_zero.mp hi]
  exact hs.trans (sub_le_sub_left (Finset.single_le_sum (fun j _ => hpos j)
    (Finset.mem_univ i)) _)

/-- C32. A zero at height γ in the inner disc forces the following inequality.
The first disc supplies its pole term and the second supplies the error at 2γ. -/
theorem zeta_zero_distance {σ β γ r M A : ℝ} (hσ : 1 < σ) (hr : 0 < r)
    (ht : r < |γ|) (hA : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤
      1 / (σ - 1) + A)
    (h1 : ZetaDiscBound ((σ : ℂ) + γ * I) r M)
    (h2 : ZetaDiscBound ((σ : ℂ) + 2 * γ * I) r M)
    (hz : riemannZeta ((β : ℂ) + γ * I) = 0) (hd : σ - β ≤ r / 2) :
    4 / (σ - β) ≤ 3 / (σ - 1) + 3 * A + 20 * M / r := by
  have hβ : β < 1 := by simpa using zeta_re_lt_one hz
  have hmem : (β : ℂ) + γ * I ∈ closedBall ((σ : ℂ) + γ * I) (r / 2) := by
    rw [mem_closedBall, dist_comm, dist_eq_norm, add_sub_add_right_eq_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hd
  have hx := (neg_logDeriv_zeta_disc (by simpa using hσ) hr (by simpa using ht) h1).2
    _ hmem hz
  have hy := (neg_logDeriv_zeta_disc (by simpa using hσ) hr (by
    simp [abs_mul]
    linarith [abs_nonneg γ]) h2).1
  rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, one_div, ← Complex.ofReal_inv,
    Complex.ofReal_re, ← one_div] at hx
  linarith [three_four_one_logDeriv_zeta hσ γ]

/-- A strict exclusion test for a candidate point to the left of the centre. -/
theorem zeta_ne_zero_of_disc_bounds {σ β γ r M A : ℝ} (hσ : 1 < σ) (hr : 0 < r)
    (ht : r < |γ|) (hA : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤
      1 / (σ - 1) + A)
    (h1 : ZetaDiscBound ((σ : ℂ) + γ * I) r M)
    (h2 : ZetaDiscBound ((σ : ℂ) + 2 * γ * I) r M)
    (hd : σ - β ≤ r / 2)
    (hsmall : (σ - β) * (3 / (σ - 1) + 3 * A + 20 * M / r) < 4) :
    riemannZeta ((β : ℂ) + γ * I) ≠ 0 := by
  intro hz
  have hβ : β < 1 := by simpa using zeta_re_lt_one hz
  have h := zeta_zero_distance hσ hr ht hA h1 h2 hz hd
  rw [div_le_iff₀ (by linarith : 0 < σ - β), mul_comm] at h
  exact hsmall.not_ge h

end
end Farey
