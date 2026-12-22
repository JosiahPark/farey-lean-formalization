import Farey.ZeroFree
import Farey.Mertens
import Farey.ZetaLogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local estimates toward the Vinogradov–Korobov region

C32 combines Landau's lemma with the 3–4–1 inequality at two heights.
C33 controls the logarithmic derivative and reciprocal on a smaller disc.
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
  have h341 := three_four_one_logDeriv_zeta hσ γ
  simp only [div_eq_mul_inv] at hA hx hy h341 ⊢
  linarith only [hA, hx, hy, h341]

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

/-! ## C33. Comparing logarithmic derivatives in a smaller disc -/

/-- Movement by at most 3η/2 changes the pole term by at most three times
its real part at the centre, provided the horizontal gap is at least 2η. -/
theorem norm_sub_pole_le_three_re {c s w : ℂ} {η : ℝ} (hη : 0 < η)
    (hd : 2 * η ≤ (c - w).re) (hs : ‖s - c‖ ≤ 3 * η / 2) :
    ‖1 / (s - w) - 1 / (c - w)‖ ≤ 3 * (1 / (c - w)).re := by
  have hd' := (le_abs_self (c - w).re).trans (Complex.abs_re_le_norm _)
  have ht := dist_triangle c s w
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev c s] at ht
  have hc : 0 < ‖c - w‖ := by linarith
  have hw : 0 < ‖s - w‖ := by linarith
  have he : (1 / (c - w)).re = (c - w).re / ‖c - w‖ ^ 2 := by
    simp [Complex.div_re, Complex.normSq_eq_norm_sq]
  rw [he, one_div, one_div, inv_sub_inv (norm_pos_iff.mp hw) (norm_pos_iff.mp hc),
    show c - w - (s - w) = c - s by abel, norm_div, norm_mul, norm_sub_rev c s]
  have hratio : ‖s - c‖ * ‖c - w‖ ≤ 3 * (c - w).re * ‖s - w‖ := by
    calc
      _ ≤ (3 * η / 2) * (4 * ‖s - w‖) :=
        mul_le_mul hs (by linarith) hc.le (by positivity)
      _ = 3 * (2 * η) * ‖s - w‖ := by ring
      _ ≤ _ := by gcongr
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hratio hc.le]

private lemma bound_logDeriv_by_poles {a b : ℂ} {n : ℕ} {u v : Fin n → ℂ}
    {D : ℝ} (ha : ‖a - ∑ i, u i‖ ≤ D) (hb : ‖b - ∑ i, v i‖ ≤ 12 * D)
    (hv : ∀ i, ‖v i - u i‖ ≤ 3 * (u i).re) :
    ‖b‖ ≤ 4 * ‖a‖ + 16 * D := by
  have hre : (∑ i, u i).re ≤ ‖a‖ + D := by
    have h := (Complex.abs_re_le_norm _).trans ha
    rw [Complex.sub_re, abs_le] at h
    linarith [h.1, le_abs_self a.re, Complex.abs_re_le_norm a]
  have hsum : ‖(∑ i, v i) - ∑ i, u i‖ ≤ 3 * (‖a‖ + D) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hv i).trans ?_)
    rw [← Finset.mul_sum, ← Complex.re_sum]
    exact mul_le_mul_of_nonneg_left hre (by norm_num)
  have htri (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have h1 := htri (∑ i, u i) a
  rw [norm_sub_rev] at h1
  linarith [htri b (∑ i, v i), htri (∑ i, v i) (∑ i, u i)]

/-- C33. The bound holds on the entire closed disc of radius 3η/2. -/
theorem norm_logDeriv_zeta_near {η r t M : ℝ} (hη : 0 < η) (hr : 6 * η ≤ r)
    (ht : r < |t|) (hM : ZetaDiscBound (↑(1 + η : ℝ) + t * I) r M)
    (hz : ∀ w ∈ closedBall (↑(1 + η : ℝ) + t * I) (r / 2),
      riemannZeta w = 0 → w.re ≤ 1 - η)
    {s : ℂ} (hs : s ∈ closedBall (↑(1 + η : ℝ) + t * I) (3 * η / 2)) :
    riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s / riemannZeta s‖ ≤
      4 * (-deriv riemannZeta (↑(1 + η : ℝ)) / riemannZeta (↑(1 + η : ℝ))).re +
      64 * M / r := by
  let c : ℂ := ↑(1 + η : ℝ) + t * I
  have hc : c.re = 1 + η := by simp [c]
  have hr0 : 0 < r := by linarith
  have hd : DifferentiableOn ℂ riemannZeta (closedBall c r) :=
    zeta_disc_diff (by simpa [c] using ht)
  have h0 := riemannZeta_ne_zero_of_one_lt_re (s := c) (by linarith)
  have hs' : ‖s - c‖ ≤ 3 * η / 2 := by
    rw [← dist_eq_norm]; exact mem_closedBall.mp hs
  have hne : riemannZeta s ≠ 0 := by
    intro he
    have hle := hz s (closedBall_subset_closedBall (by linarith) hs) he
    have h := (Complex.abs_re_le_norm _).trans hs'
    rw [Complex.sub_re, abs_le] at h
    linarith [h.1]
  refine ⟨hne, ?_⟩
  obtain ⟨n, z, g, hmem, hg, hfg, hg0, -⟩ := exists_zeros_factor hr0 hd h0 hM
  have ha := norm_logDeriv_sub_sum_le_center hr0 hmem hg hfg hg0 h0 hM
  have hb := norm_logDeriv_sub_sum_le hr0 hmem hg hfg hg0 hM
    (closedBall_subset_closedBall (by linarith) hs) hne
  rw [show 48 * M / r = 12 * (4 * M / r) by ring] at hb
  have hcmp (i : Fin n) : ‖1 / (s - z i) - 1 / (c - z i)‖ ≤ 3 * (1 / (c - z i)).re := by
    have hz0 : riemannZeta (z i) = 0 := by
      rw [hfg _ (closedBall_subset_closedBall (by linarith) (hmem i)),
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_mul]
    refine norm_sub_pole_le_three_re hη ?_ hs'
    rw [Complex.sub_re]
    linarith [hz _ (hmem i) hz0]
  have hu := norm_logDeriv_zeta_le (σ := 1 + η) (by linarith) t
  rw [show 64 * M / r = 16 * (4 * M / r) by ring]
  exact (bound_logDeriv_by_poles ha hb hcmp).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num)) le_rfl)

/-- Integrate the logarithmic derivative along a segment inside a zero-free disc. -/
theorem norm_inv_le_of_logDeriv_disc {f : ℂ → ℂ} {c s : ℂ} {R d K : ℝ}
    (hd : 0 ≤ d) (hdR : d < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hk : ∀ z ∈ closedBall c d, ‖deriv f z / f z‖ ≤ K) (hs : s ∈ closedBall c d) :
    ‖(f s)⁻¹‖ ≤ ‖(f c)⁻¹‖ * Real.exp (d * K) := by
  obtain ⟨L, h0, hL, he⟩ := exists_log_of_zeroFree hf hn
  have hsub : closedBall c d ⊆ ball c R := closedBall_subset_ball hdR
  have hc : c ∈ closedBall c d := mem_closedBall_self hd
  have hK := (norm_nonneg _).trans (hk c hc)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := L)
    (fun z hz => (hL z (hsub hz)).differentiableAt)
    (fun z hz => by rw [(hL z (hsub hz)).deriv]; exact hk z hz)
    (convex_closedBall c d) hc hs
  rw [h0, sub_zero, ← dist_eq_norm] at h
  have hm : -(L s).re ≤ d * K := by
    rw [mul_comm]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hs) hK)))
  rw [he s (hsub hs), norm_inv, norm_mul, Complex.norm_exp, mul_inv, norm_inv, ← Real.exp_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) (by positivity)

/-- C33. The same relative growth hypothesis and local zero exclusion control
the reciprocal along the horizontal segment from 1+η+it to 1−η/2+it. -/
theorem zeta_reciprocal_near {η r t M σ : ℝ} (hη : 0 < η) (hr : 6 * η ≤ r)
    (ht : r < |t|) (hM : ZetaDiscBound (↑(1 + η : ℝ) + t * I) r M)
    (hz : ∀ w ∈ closedBall (↑(1 + η : ℝ) + t * I) (r / 2),
      riemannZeta w = 0 → w.re ≤ 1 - η)
    (hl : 1 - η / 2 ≤ σ) (hu : σ ≤ 1 + η) :
    let K := 4 * (-deriv riemannZeta (↑(1 + η : ℝ)) / riemannZeta (↑(1 + η : ℝ))).re +
      64 * M / r
    riemannZeta (↑σ + t * I) ≠ 0 ∧
      ‖deriv riemannZeta (↑σ + t * I) / riemannZeta (↑σ + t * I)‖ ≤ K ∧
      ‖(riemannZeta (↑σ + t * I))⁻¹‖ ≤
        ‖(riemannZeta (↑(1 + η : ℝ) + t * I))⁻¹‖ * Real.exp (3 * η / 2 * K) := by
  let c : ℂ := ↑(1 + η : ℝ) + t * I
  have hs : (σ : ℂ) + t * I ∈ closedBall c (3 * η / 2) := by
    unfold c
    rw [mem_closedBall, dist_comm, dist_eq_norm, add_sub_add_right_eq_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
    linarith
  have h := norm_logDeriv_zeta_near hη hr ht hM hz hs
  have hd : DifferentiableOn ℂ riemannZeta (closedBall c r) :=
    zeta_disc_diff (by simpa [c] using ht)
  have hne : ∀ w ∈ ball c (2 * η), riemannZeta w ≠ 0 := by
    intro w hw hw0
    have hm : w ∈ closedBall c (r / 2) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hw)
    have hle := hz w hm hw0
    rw [mem_ball, dist_eq_norm] at hw
    have ha := (Complex.abs_re_le_norm _).trans_lt hw
    rw [Complex.sub_re, abs_lt] at ha
    have hc : c.re = 1 + η := by simp [c]
    linarith [ha.1]
  exact ⟨h.1, h.2, norm_inv_le_of_logDeriv_disc (by positivity) (by linarith)
    (hd.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))) hne
    (fun _ hw => (norm_logDeriv_zeta_near hη hr ht hM hz hw).2) hs⟩

/-- A local input for C28. Apply C32 at each candidate zero's own height.
The larger real shift 4η creates a strict margin in the 3–4–1 inequality.
No zero-free hypothesis is required in this step. -/
theorem zeta_gap_of_nearby_discs {η r t M A : ℝ} (hη : 0 < η)
    (hr : 20 * η ≤ r) (ht : r < |t|)
    (hA : (-deriv riemannZeta (↑(1 + 4 * η : ℝ)) / riemannZeta (↑(1 + 4 * η : ℝ))).re ≤
      1 / (4 * η) + A)
    (hsmall : η * (3 * A + 40 * M / r) < 1 / 20)
    (hdiscs : ∀ γ : ℝ, |γ - t| ≤ r / 2 →
      ZetaDiscBound (↑(1 + 4 * η : ℝ) + γ * I) (r / 2) M ∧
      ZetaDiscBound (↑(1 + 4 * η : ℝ) + 2 * γ * I) (r / 2) M) :
    ∀ w ∈ closedBall (↑(1 + η : ℝ) + t * I) (r / 2), riemannZeta w = 0 →
      w.re ≤ 1 - η := by
  intro w hw hw0
  by_contra! hw1
  have hγ : |w.im - t| ≤ r / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hw
    simpa using (Complex.abs_im_le_norm _).trans hw
  have hgt : r / 2 < |w.im| := by
    have hh := abs_sub_abs_le_abs_sub t w.im
    rw [abs_sub_comm] at hh
    linarith
  obtain ⟨h1, h2⟩ := hdiscs w.im hγ
  have hA' : (-deriv riemannZeta (↑(1 + 4 * η : ℝ)) /
      riemannZeta (↑(1 + 4 * η : ℝ))).re ≤ 1 / (1 + 4 * η - 1) + A := by
    rwa [add_sub_cancel_left]
  have hz : riemannZeta ((w.re : ℂ) + w.im * I) = 0 := by rwa [Complex.re_add_im]
  have hh := zeta_zero_distance (by linarith) (by linarith) hgt hA' h1 h2 hz (by linarith)
  rw [add_sub_cancel_left, show 20 * M / (r / 2) = 40 * M / r by ring] at hh
  have hl : 4 / (5 * η) ≤ 4 / (1 + 4 * η - w.re) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith [zeta_re_lt_one hw0]) (by linarith)
  have he := mul_le_mul_of_nonneg_left (hl.trans hh) hη.le
  rw [mul_add, mul_add, show η * (4 / (5 * η)) = 4 / 5 by field_simp,
    show η * (3 / (4 * η)) = 3 / 4 by field_simp] at he
  linarith

private lemma right_reciprocal_bound {η σ t : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hσ : 1 + η ≤ σ) :
    ‖(riemannZeta (↑σ + t * I))⁻¹‖ ≤ 2 / η := by
  have hs : 1 < σ := by linarith
  have h := norm_inv_zeta_le_of_one_lt_re (s := ↑σ + t * I) (by simpa using hs)
  have hb := norm_zeta_le_of_one_lt_re (s := ↑σ) (by simpa using hs)
  have he : (↑σ + t * I : ℂ).re = σ := by simp
  rw [he] at h
  rw [Complex.ofReal_re] at hb
  refine h.trans (hb.trans ?_)
  rw [div_le_div_iff₀ (by linarith) hη]
  nlinarith [mul_le_mul_of_nonneg_right hσ (by linarith : 0 ≤ 2 - η)]

/-- C28, local part. The constant A is uniform in the height. Relative growth
on the indicated discs alone gives nonvanishing and a reciprocal bound on the
entire horizontal ray. Choosing the parameters from the growth theorem is separate. -/
theorem zeta_local_region_of_growth :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {η r t M : ℝ}, 0 < η → η ≤ 1 / 4 → 20 * η ≤ r →
      r < |t| → 0 ≤ M → η * (3 * A + 40 * M / r) < 1 / 20 →
      ZetaDiscBound (↑(1 + η : ℝ) + t * I) r M →
      (∀ γ : ℝ, |γ - t| ≤ r / 2 →
        ZetaDiscBound (↑(1 + 4 * η : ℝ) + γ * I) (r / 2) M ∧
        ZetaDiscBound (↑(1 + 4 * η : ℝ) + 2 * γ * I) (r / 2) M) →
      ∀ σ : ℝ, 1 - η / 2 ≤ σ → riemannZeta (↑σ + t * I) ≠ 0 ∧
        ‖(riemannZeta (↑σ + t * I))⁻¹‖ ≤ 2 / η * Real.exp 7 := by
  obtain ⟨a, ha⟩ := neg_logDeriv_zeta_le_inv_sub_one
  let A := max a 0
  have hA : 0 ≤ A := le_max_right _ _
  have hreal (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) :
      (-deriv riemannZeta (↑(1 + δ : ℝ)) / riemannZeta (↑(1 + δ : ℝ))).re ≤
        1 / δ + A := by
    have h := ha (1 + δ) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at h
    exact h.trans (add_le_add le_rfl (le_max_left _ _))
  refine ⟨A, hA, ?_⟩
  intro η r t M hη hu hr ht hM hsmall hb hdiscs σ hl
  have hr0 : 0 < r := by linarith
  rcases le_total σ (1 + η) with hs | hs
  · have hgap := zeta_gap_of_nearby_discs hη hr ht (hreal (4 * η) (by positivity)
      (by linarith)) hsmall hdiscs
    obtain ⟨hne, _, hrec⟩ :=
      zeta_reciprocal_near hη (by linarith) ht hb hgap hl hs
    refine ⟨hne, hrec.trans (mul_le_mul (right_reciprocal_bound hη (by linarith) le_rfl)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))⟩
    have hlog := hreal η hη (by linarith)
    calc
      _ ≤ 3 * η / 2 * (4 * (1 / η + A) + 64 * M / r) := by gcongr
      _ = 6 + 6 * (η * A) + 96 * (η * (M / r)) := by field_simp; ring
      _ ≤ 7 := by
        have hm : 0 ≤ η * (M / r) := by positivity
        have ha' : 0 ≤ η * A := by positivity
        have hsm : 3 * (η * A) + 40 * (η * (M / r)) < 1 / 20 := by
          convert hsmall using 1
          ring
        linarith
  · have hσ : 1 < (↑σ + t * I : ℂ).re := by simpa using (show 1 < σ by linarith)
    exact ⟨riemannZeta_ne_zero_of_one_lt_re hσ,
      (right_reciprocal_bound hη (by linarith) hs).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num)))⟩

end
end Farey
