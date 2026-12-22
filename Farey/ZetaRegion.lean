import Farey.ZeroFree
import Farey.Mertens
import Farey.ZetaLogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local estimates toward the Vinogradov–Korobov region

Use the C32 exclusion theorem from ZeroFree at nearby heights.
C33 controls the logarithmic derivative and reciprocal on a smaller disc.
The growth bound on each closed disc is an explicit hypothesis.
C40 derives such disc bounds from the C29 growth bound, itself an explicit hypothesis.
C41 gives nonvanishing and a bounded reciprocal at bounded heights, unconditionally.
C42 gives the region and the reciprocal bound at large heights under the C29 growth hypothesis.
C28 combines C41 and C42 into `VinogradovKorobovRegion` under the C29 growth hypothesis.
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
    simp [Complex.normSq_eq_norm_sq]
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
  have hw1' : w.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hw0
  have hh := zero_exclusion_at_height (by linarith) (by linarith) hgt hA' h1 h2 hz (by linarith)
  rw [add_sub_cancel_left, show 20 * M / (r / 2) = 40 * M / r by ring] at hh
  have hl : 4 / (5 * η) ≤ 4 / (1 + 4 * η - w.re) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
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

/-! ## C40. Disc bounds from the growth hypothesis

Part of the Landau step C28 toward the zero-free region C22 used for Theorem 3.1 of
arXiv:2612.25953v1. `VinogradovKorobovGrowth A B` is the statement of C29 with named constants:
|ζ(σ + it)| ≤ A |t|^(B·max(0, 1 − σ)^(3/2)) (log |t|)^(2/3) for σ ≥ 1/2 and |t| ≥ 3.
C29 is not proved, so this is used only as an explicit hypothesis.

* `zetaDiscBound_mono`: a disc bound persists for a smaller radius and a larger M.
* `norm_zeta_ge_of_one_lt_re`: (σ − 1)/σ ≤ |ζ(s)| for σ = Re s > 1, from |1/ζ(s)| ≤ ζ(σ).
* `zetaDiscBound_of_growth`: under the growth hypothesis with A > 0 and B ≥ 0, for σ₀ > 1,
  0 < ρ ≤ σ₀ − 1/2 and |τ| ≥ 3 + ρ, the closed disc of radius ρ about σ₀ + iτ satisfies
  `ZetaDiscBound` with M = log A + Bρ^(3/2) log(|τ| + ρ) + (2/3) log log(|τ| + ρ) + log(σ₀/(σ₀ − 1)).

Not proved here: bounded heights (C41), the choice of r, M and η at the Vinogradov–Korobov
scale (C42), and the region itself (C28), so C22 remains open.
-/

/-- C29 with named constants, used only as a hypothesis:
|ζ(σ + it)| ≤ A |t|^(B·max(0, 1 − σ)^(3/2)) (log |t|)^(2/3) for σ ≥ 1/2 and |t| ≥ 3. -/
def VinogradovKorobovGrowth (A B : ℝ) : Prop :=
  ∀ σ t : ℝ, 1 / 2 ≤ σ → 3 ≤ |t| →
    ‖riemannZeta (↑σ + ↑t * I)‖ ≤
      A * |t| ^ (B * max 0 (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |t| ^ (2 / 3 : ℝ)

/-- C40. A disc bound persists for a smaller radius and a larger exponent. -/
theorem zetaDiscBound_mono {c : ℂ} {r r' M M' : ℝ} (hr : r' ≤ r) (hM : M ≤ M')
    (h : ZetaDiscBound c r M) : ZetaDiscBound c r' M' := by
  intro s hs
  exact (h s (closedBall_subset_closedBall hr hs)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hM) (norm_nonneg _))

/-- C40. To the right of Re s = 1, |ζ(s)| ≥ 1/ζ(σ) ≥ (σ − 1)/σ with σ = Re s. -/
theorem norm_zeta_ge_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (s.re - 1) / s.re ≤ ‖riemannZeta s‖ := by
  have hz : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have h1 := norm_inv_zeta_le_of_one_lt_re hs
  have h2 := norm_zeta_le_of_one_lt_re (s := (s.re : ℂ)) (by simpa using hs)
  rw [Complex.ofReal_re] at h2
  rw [norm_inv] at h1
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hz.le
  rw [mul_inv_cancel₀ hz.ne', mul_div_assoc', le_div_iff₀ (by linarith)] at h3
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- C40. Under the C29 growth hypothesis, the closed disc of radius ρ ≤ σ₀ − 1/2 about σ₀ + iτ,
with σ₀ > 1 and |τ| ≥ 3 + ρ, carries the relative bound with the explicit exponent
log A + Bρ^(3/2) log(|τ| + ρ) + (2/3) log log(|τ| + ρ) + log(σ₀/(σ₀ − 1)). -/
theorem zetaDiscBound_of_growth {A B σ₀ τ ρ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hG : VinogradovKorobovGrowth A B) (hσ₀ : 1 < σ₀) (hρ : 0 < ρ)
    (hρσ : ρ ≤ σ₀ - 1 / 2) (hτ : 3 + ρ ≤ |τ|) :
    ZetaDiscBound (↑σ₀ + ↑τ * I) ρ
      (Real.log A + B * ρ ^ (3 / 2 : ℝ) * Real.log (|τ| + ρ) +
        2 / 3 * Real.log (Real.log (|τ| + ρ)) + Real.log (σ₀ / (σ₀ - 1))) := by
  intro s hs
  have hcre : (↑σ₀ + ↑τ * I : ℂ).re = σ₀ := by simp
  have hcim : (↑σ₀ + ↑τ * I : ℂ).im = τ := by simp
  rw [mem_closedBall, dist_eq_norm] at hs
  have hre := (Complex.abs_re_le_norm _).trans hs
  have him := (Complex.abs_im_le_norm _).trans hs
  rw [Complex.sub_re, hcre] at hre
  rw [Complex.sub_im, hcim] at him
  have hre' := (abs_le.mp hre).1
  have hlo := abs_sub_abs_le_abs_sub τ s.im
  have hhi := abs_sub_abs_le_abs_sub s.im τ
  rw [abs_sub_comm] at hlo
  have ht3 : 3 ≤ |s.im| := by linarith
  have htT : |s.im| ≤ |τ| + ρ := by linarith
  have hT1 : 1 ≤ |τ| + ρ := by linarith
  have hT0 : 0 < |τ| + ρ := by linarith
  have hL0 : 0 < Real.log (|τ| + ρ) := Real.log_pos (by linarith)
  have hg := hG s.re s.im (by linarith) ht3
  rw [Complex.re_add_im] at hg
  have hmax : max 0 (1 - s.re) ≤ ρ := max_le hρ.le (by linarith)
  have hexp : B * max 0 (1 - s.re) ^ (3 / 2 : ℝ) ≤ B * ρ ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) hmax (by norm_num)) hB
  have hp1 : |s.im| ^ (B * max 0 (1 - s.re) ^ (3 / 2 : ℝ)) ≤
      (|τ| + ρ) ^ (B * ρ ^ (3 / 2 : ℝ)) :=
    (Real.rpow_le_rpow (abs_nonneg _) htT
      (mul_nonneg hB (Real.rpow_nonneg (le_max_left _ _) _))).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 hexp)
  have hp2 : Real.log |s.im| ^ (2 / 3 : ℝ) ≤ Real.log (|τ| + ρ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) htT)
      (by norm_num)
  have hc := norm_zeta_ge_of_one_lt_re (s := ↑σ₀ + ↑τ * I) (by rw [hcre]; exact hσ₀)
  rw [hcre] at hc
  have he1 : (|τ| + ρ) ^ (B * ρ ^ (3 / 2 : ℝ)) =
      Real.exp (B * ρ ^ (3 / 2 : ℝ) * Real.log (|τ| + ρ)) := by
    rw [Real.rpow_def_of_pos hT0, mul_comm (Real.log (|τ| + ρ))]
  have he2 : Real.log (|τ| + ρ) ^ (2 / 3 : ℝ) =
      Real.exp (2 / 3 * Real.log (Real.log (|τ| + ρ))) := by
    rw [Real.rpow_def_of_pos hL0, mul_comm (Real.log (Real.log (|τ| + ρ)))]
  have hσ1 : 0 < σ₀ - 1 := by linarith
  have hσ0 : 0 < σ₀ := by linarith
  have hq : σ₀ / (σ₀ - 1) * ((σ₀ - 1) / σ₀) = 1 := by
    rw [div_mul_div_comm, mul_comm σ₀ (σ₀ - 1), div_self (mul_pos hσ1 hσ0).ne']
  calc ‖riemannZeta s‖
      ≤ A * |s.im| ^ (B * max 0 (1 - s.re) ^ (3 / 2 : ℝ)) * Real.log |s.im| ^ (2 / 3 : ℝ) := hg
    _ ≤ A * (|τ| + ρ) ^ (B * ρ ^ (3 / 2 : ℝ)) * Real.log (|τ| + ρ) ^ (2 / 3 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1 hA.le) hp2
          (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
    _ = Real.exp (Real.log A + B * ρ ^ (3 / 2 : ℝ) * Real.log (|τ| + ρ) +
          2 / 3 * Real.log (Real.log (|τ| + ρ)) + Real.log (σ₀ / (σ₀ - 1))) *
          ((σ₀ - 1) / σ₀) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hA,
          Real.exp_log (div_pos hσ0 hσ1), ← he1, ← he2, mul_assoc _ (σ₀ / (σ₀ - 1)), hq,
          mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

/-! ## C41. Bounded heights

Part of the Landau step C28 toward the zero-free region C22 used for Theorem 3.1 of
arXiv:2612.25953v1. This part is unconditional.

* `regularZeta_ne_zero_of_one_le_re`: the entire function (s − 1)ζ(s) of B4 has no zeros on
  Re s ≥ 1 (Mathlib's nonvanishing of ζ there, and the value 1 at s = 1 from the residue).
* `zeta_bounded_heights`: for every real T there are δ > 0 and A₁ such that ζ(σ + it) ≠ 0 and
  |1/ζ(σ + it)| ≤ A₁ whenever |t| ≤ T, σ ≥ 1 − δ and σ + it ≠ 1. The rectangle
  [1, 2] × [−T, T] is compact and avoids the zeros of (s − 1)ζ(s), so some closed
  δ-neighbourhood of it does too, and 1/((s − 1)ζ(s)) is bounded on that compact
  neighbourhood; |s − 1| ≤ 1 + |T| on the part with σ ≤ 2, and |1/ζ(s)| ≤ 2 for σ ≥ 2 (C23).

The constants δ and A₁ come from compactness and are not explicit. Not proved here: the large
heights (C42) and the region itself (C28), so C22 remains open.
-/

/-- C41. The entire function (s − 1)ζ(s) of B4 has no zeros on Re s ≥ 1. -/
theorem regularZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : regularZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp [regularZeta]
  · rw [regularZeta, Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

/-- C41. Bounded heights, unconditionally: for every T there are δ > 0 and A₁ such that
ζ(σ + it) ≠ 0 and |1/ζ(σ + it)| ≤ A₁ whenever |t| ≤ T, σ ≥ 1 − δ and σ + it ≠ 1. -/
theorem zeta_bounded_heights (T : ℝ) :
    ∃ δ A₁ : ℝ, 0 < δ ∧ ∀ σ t : ℝ, |t| ≤ T → 1 - δ ≤ σ → (↑σ + ↑t * I : ℂ) ≠ 1 →
      riemannZeta (↑σ + ↑t * I) ≠ 0 ∧ ‖(riemannZeta (↑σ + ↑t * I))⁻¹‖ ≤ A₁ := by
  have hcont : Continuous regularZeta :=
    continuous_iff_continuousAt.mpr fun s => (analyticAt_regularZeta s).continuousAt
  have hK : IsCompact (Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-T) T) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hU : IsOpen {s : ℂ | regularZeta s ≠ 0} := isOpen_ne_fun hcont continuous_const
  have hKU : Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-T) T ⊆ {s : ℂ | regularZeta s ≠ 0} :=
    fun s hs => regularZeta_ne_zero_of_one_le_re (mem_reProdIm.mp hs).1.1
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    (hcont.continuousOn.inv₀ fun s hs => hsub hs)
  have hd0 : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨min δ 1, max C 0 * (1 + |T|) + 2, hd0, ?_⟩
  intro σ t ht hσ hs1
  have hC0 : 0 ≤ max C 0 * (1 + |T|) := by positivity
  rcases lt_or_ge 2 σ with h2 | h2
  · have h1 : 1 < (↑σ + ↑t * I : ℂ).re := by simpa using (show 1 < σ by linarith)
    refine ⟨riemannZeta_ne_zero_of_one_lt_re h1, ?_⟩
    have h := right_reciprocal_bound (t := t) one_pos le_rfl (show 1 + 1 ≤ σ by linarith)
    rw [div_one] at h
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max σ 1 := ⟨_, rfl⟩
  have hm1 : m ≤ σ + min δ 1 := by rw [hm]; exact max_le (by linarith) (by linarith)
  have hm2 : σ ≤ m := by rw [hm]; exact le_max_left _ _
  have hm3 : 1 ≤ m := by rw [hm]; exact le_max_right _ _
  have hm4 : m ≤ 2 := by rw [hm]; exact max_le h2 (by norm_num)
  have hp : (↑m + ↑t * I : ℂ) ∈ Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-T) T := by
    have hre : (↑m + ↑t * I : ℂ).re = m := by simp
    have him : (↑m + ↑t * I : ℂ).im = t := by simp
    rw [mem_reProdIm, hre, him]
    exact ⟨⟨hm3, hm4⟩, abs_le.mp ht⟩
  have hdist : dist (↑σ + ↑t * I : ℂ) (↑m + ↑t * I) ≤ δ := by
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have h : |σ - m| ≤ min δ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [min_le_left δ 1]
  have hmem := mem_cthickening_of_dist_le _ _ δ _ hp hdist
  have hne : regularZeta (↑σ + ↑t * I) ≠ 0 := hsub hmem
  have hb : ‖(regularZeta (↑σ + ↑t * I))⁻¹‖ ≤ C := hC _ hmem
  have hr : regularZeta (↑σ + ↑t * I) =
      ((↑σ + ↑t * I : ℂ) - 1) * riemannZeta (↑σ + ↑t * I) := by
    rw [regularZeta, Function.update_of_ne hs1]
  have hz : riemannZeta (↑σ + ↑t * I) ≠ 0 := fun h0 => hne (by rw [hr, h0, mul_zero])
  refine ⟨hz, ?_⟩
  have hn : ‖(↑σ + ↑t * I : ℂ) - 1‖ ≤ 1 + |T| := by
    have h := Complex.norm_le_abs_re_add_abs_im ((↑σ + ↑t * I : ℂ) - 1)
    have hre : ((↑σ + ↑t * I : ℂ) - 1).re = σ - 1 := by simp
    have him : ((↑σ + ↑t * I : ℂ) - 1).im = t := by simp
    rw [hre, him] at h
    have h3 : |σ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [min_le_right δ 1], by linarith⟩
    linarith [le_abs_self T]
  have hinv : (riemannZeta (↑σ + ↑t * I))⁻¹ =
      ((↑σ + ↑t * I : ℂ) - 1) * (regularZeta (↑σ + ↑t * I))⁻¹ := by
    rw [hr, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
  rw [hinv, norm_mul]
  calc ‖(↑σ + ↑t * I : ℂ) - 1‖ * ‖(regularZeta (↑σ + ↑t * I))⁻¹‖
      ≤ (1 + |T|) * max C 0 :=
        mul_le_mul hn (hb.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    _ = max C 0 * (1 + |T|) := mul_comm _ _
    _ ≤ max C 0 * (1 + |T|) + 2 := le_add_of_nonneg_right (by norm_num)

/-! ## C42. Large heights

Part of the Landau step C28 toward the zero-free region C22 used for Theorem 3.1 of
arXiv:2612.25953v1. The C29 growth bound enters only through the explicit hypothesis
`VinogradovKorobovGrowth A B`; C29 itself is not proved.

* `zeta_large_heights`: under `VinogradovKorobovGrowth A B` with A > 0 and B ≥ 0 there are T₀,
  c₀ > 0 and A₀ > 0 such that ζ(σ + it) ≠ 0 and |1/ζ(σ + it)| ≤ A₀ λ^(2/3) (log λ)^(1/3)
  whenever |t| ≥ T₀ and σ ≥ 1 − c₀ λ^(−2/3) (log λ)^(−1/3), with λ = log(|t| + 3).
  The proof gives c₀ = 1/(3200K) and A₀ = 3200 e⁷ K with K = B + 4.

Proof: put ℓ = log λ and apply `zeta_local_region_of_growth` with r = (ℓ/λ)^(2/3), M = Kℓ and
η = r/(1600M), so that η/2 = λ^(−2/3) ℓ^(−1/3)/(3200K) and 2/η = 3200K λ^(2/3) ℓ^(1/3).
C40 (`zetaDiscBound_of_growth`) gives the disc bounds of radius r about 1 + η + it and of
radius r/2 about 1 + 4η + iγ and 1 + 4η + 2iγ for |γ − t| ≤ r/2. Using r^(3/2) = ℓ/λ,
log ℓ ≤ ℓ/2 and log(2/η) ≤ log(3200K) + ℓ, each exponent is at most
(B + 5/3)ℓ + |log A| + B + 1 + log(3200K), which is at most Kℓ once
ℓ ≥ |log A| + B + 1 + log(3200K). The height T₀ = exp(exp ℓ₀) + 4 is not explicit, because
ℓ₀ also involves the constant of C31 that `zeta_local_region_of_growth` uses.

The combination of C41 and C42 into `VinogradovKorobovRegion` is C28, below. Not proved here:
the growth bound itself (C29), so C22 remains open.
-/

private lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' two_ne_zero] at h
  have h2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  linarith

/-- C40 with the exponent bounded by M = Bℓ + 4ℓ, given the three estimates for its terms. -/
private lemma vk_disc_of_growth {A B K ℓ M σ₀ τ ρ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hG : VinogradovKorobovGrowth A B) (hσ₀ : 1 < σ₀) (hρ : 0 < ρ) (hρσ : ρ ≤ σ₀ - 1 / 2)
    (hτ : 3 + ρ ≤ |τ|) (hℓ0 : 0 ≤ ℓ) (hℓ : |Real.log A| + B + 1 + Real.log (3200 * K) ≤ ℓ)
    (hM : M = B * ℓ + 4 * ℓ) (h1 : ρ ^ (3 / 2 : ℝ) * Real.log (|τ| + ρ) ≤ ℓ + 1)
    (h2 : Real.log (Real.log (|τ| + ρ)) ≤ ℓ + 1)
    (h3 : Real.log (σ₀ / (σ₀ - 1)) ≤ Real.log (3200 * K) + ℓ) :
    ZetaDiscBound (↑σ₀ + ↑τ * I) ρ M :=
  zetaDiscBound_mono le_rfl
    (by linarith [mul_le_mul_of_nonneg_left h1 hB, le_abs_self (Real.log A)])
    (zetaDiscBound_of_growth hA hB hG hσ₀ hρ hρσ hτ)

/-- The parameters of C42: r = (ℓ/λ)^(2/3) written as exp((2/3)(p − ℓ)) with p = log ℓ and
λ = e^ℓ, M = Kℓ and η = r/(1600M). -/
private lemma vk_params {a B K L ℓ p r M η : ℝ} (hK : K = B + 4) (hB : 0 ≤ B)
    (hLexp : Real.exp ℓ = L) (hpexp : Real.exp p = ℓ) (hℓ3 : 3 ≤ ℓ) (hpℓ : p ≤ ℓ / 2)
    (ha0 : 0 ≤ a) (haℓ : a + 1 ≤ ℓ) (hr : r = Real.exp (2 / 3 * (p - ℓ))) (hM : M = K * ℓ)
    (hη : η = r / (1600 * M)) :
    0 < r ∧ r ≤ 1 / 2 ∧ r ^ (3 / 2 : ℝ) = ℓ / L ∧ 0 < M ∧ M = B * ℓ + 4 * ℓ ∧ 0 < η ∧
      20 * η ≤ r ∧ η ≤ 1 / 4 ∧ 2 / η = 3200 * K * Real.exp (p / 3 + 2 / 3 * ℓ) ∧
      η * (3 * a + 40 * M / r) < 1 / 20 := by
  have hK4 : 4 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have hr0 : 0 < r := by rw [hr]; exact Real.exp_pos _
  have hM0 : 0 < M := by rw [hM]; exact mul_pos hK0 hℓpos
  have hMB : M = B * ℓ + 4 * ℓ := by rw [hM, hK]; ring
  have hM12 : 12 ≤ M := by
    rw [hM]; linarith [mul_le_mul hK4 hℓ3 (by norm_num : (0 : ℝ) ≤ 3) hK0.le]
  have hrpow : r ^ (3 / 2 : ℝ) = ℓ / L := by
    rw [Real.rpow_def_of_pos hr0, hr, Real.log_exp,
      show 2 / 3 * (p - ℓ) * (3 / 2) = p - ℓ by ring, Real.exp_sub, hpexp, hLexp]
  have hr_half : r ≤ 1 / 2 := by
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h1 : r * Real.exp 1 ≤ 1 := by
      rw [hr, ← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
    linarith [mul_le_mul_of_nonneg_left he hr0.le]
  have hηr : η * (1600 * M) = r := by
    rw [hη]; exact div_mul_cancel₀ r (by positivity)
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη20 : 20 * η ≤ r := by
    linarith [mul_le_mul_of_nonneg_left (show (20 : ℝ) ≤ 1600 * M by linarith) hη0.le]
  have h2η : 2 / η = 3200 * K * Real.exp (p / 3 + 2 / 3 * ℓ) := by
    rw [hη, hM, hr, show p / 3 + 2 / 3 * ℓ = p - 2 / 3 * (p - ℓ) by ring,
      Real.exp_sub, hpexp, div_div_eq_mul_div]
    ring
  have hsmall : η * (3 * a + 40 * M / r) < 1 / 20 := by
    have e : η * (40 * M / r) = 1 / 40 := by
      rw [hη, div_mul_div_comm, div_eq_iff (by positivity)]
      ring
    have h6400 : 6400 * (a + 1) ≤ 1600 * M := by
      rw [hM]; linarith [mul_le_mul_of_nonneg_right hK4 hℓpos.le]
    have h := mul_le_mul_of_nonneg_left h6400 hη0.le
    rw [show η * (3 * a + 40 * M / r) = 3 * a * η + η * (40 * M / r) by ring, e]
    linarith
  exact ⟨hr0, hr_half, hrpow, hM0, hMB, hη0, hη20, by linarith, h2η, hsmall⟩

/-- C42, the disc of radius r about 1 + η + it. -/
private lemma vk_main_disc {A B K L ℓ η r M t : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hG : VinogradovKorobovGrowth A B) (ht4 : 4 ≤ |t|) (hL : L = Real.log (|t| + 3))
    (hℓ : ℓ = Real.log L) (hL0 : 0 < L) (hℓ0 : 0 ≤ ℓ)
    (hC : |Real.log A| + B + 1 + Real.log (3200 * K) ≤ ℓ) (hMB : M = B * ℓ + 4 * ℓ)
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hrpow : r ^ (3 / 2 : ℝ) = ℓ / L) (hη0 : 0 < η)
    (hη4 : η ≤ 1 / 4) (hlog2η : Real.log (2 / η) ≤ Real.log (3200 * K) + ℓ) :
    ZetaDiscBound (↑(1 + η : ℝ) + ↑t * I) r M := by
  have hlogt : Real.log (|t| + r) ≤ L := by
    rw [hL]; exact Real.log_le_log (by linarith) (by linarith)
  have hlogt0 : 0 < Real.log (|t| + r) := Real.log_pos (by linarith)
  refine vk_disc_of_growth (σ₀ := 1 + η) (τ := t) (ρ := r) hA hB hG (by linarith) hr0
    (by linarith) (by linarith) hℓ0 hC hMB ?_ ?_ ?_
  · rw [hrpow]
    calc ℓ / L * Real.log (|t| + r) ≤ ℓ / L * L :=
          mul_le_mul_of_nonneg_left hlogt (div_nonneg hℓ0 hL0.le)
      _ = ℓ := div_mul_cancel₀ ℓ hL0.ne'
      _ ≤ ℓ + 1 := by linarith
  · have h := Real.log_le_log hlogt0 hlogt
    rw [← hℓ] at h
    linarith
  · rw [add_sub_cancel_left]
    exact (Real.log_le_log (div_pos (by linarith) hη0)
      (div_le_div_of_nonneg_right (by linarith) hη0.le)).trans hlog2η

/-- C42, the discs of radius r/2 about 1 + 4η + iτ for the heights τ that C28 needs. -/
private lemma vk_side_disc {A B K L ℓ η r M t τ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hG : VinogradovKorobovGrowth A B) (hL : L = Real.log (|t| + 3))
    (hℓ : ℓ = Real.log L) (hL0 : 0 < L) (hℓ0 : 0 ≤ ℓ) (hℓL : ℓ ≤ L - 1)
    (hC : |Real.log A| + B + 1 + Real.log (3200 * K) ≤ ℓ) (hMB : M = B * ℓ + 4 * ℓ)
    (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hrpow : r ^ (3 / 2 : ℝ) = ℓ / L) (hη0 : 0 < η)
    (hη4 : η ≤ 1 / 4) (hlog2η : Real.log (2 / η) ≤ Real.log (3200 * K) + ℓ)
    (hτ1 : 3 + r / 2 ≤ |τ|) (hτ2 : |τ| + r / 2 ≤ 2 * (|t| + 3)) :
    ZetaDiscBound (↑(1 + 4 * η : ℝ) + ↑τ * I) (r / 2) M := by
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hlogτ0 : 0 < Real.log (|τ| + r / 2) := Real.log_pos (by linarith)
  have hlogτ : Real.log (|τ| + r / 2) ≤ Real.log 2 + L := by
    rw [hL, ← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by linarith) hτ2
  refine vk_disc_of_growth (σ₀ := 1 + 4 * η) (τ := τ) (ρ := r / 2) hA hB hG (by linarith)
    (by linarith) (by linarith) hτ1 hℓ0 hC hMB ?_ ?_ ?_
  · have hrp : (r / 2) ^ (3 / 2 : ℝ) ≤ ℓ / L := by
      rw [← hrpow]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    calc (r / 2) ^ (3 / 2 : ℝ) * Real.log (|τ| + r / 2)
        ≤ ℓ / L * (Real.log 2 + L) :=
          mul_le_mul hrp hlogτ hlogτ0.le (div_nonneg hℓ0 hL0.le)
      _ = ℓ / L * Real.log 2 + ℓ := by rw [mul_add, div_mul_cancel₀ ℓ hL0.ne']
      _ ≤ 1 * 1 + ℓ := add_le_add (mul_le_mul ((div_le_one hL0).mpr (by linarith))
          hlog2 (Real.log_nonneg one_le_two) zero_le_one) le_rfl
      _ = ℓ + 1 := by ring
  · calc Real.log (Real.log (|τ| + r / 2)) ≤ Real.log (2 * L) :=
          Real.log_le_log hlogτ0 (by linarith)
      _ = Real.log 2 + ℓ := by rw [Real.log_mul two_ne_zero hL0.ne', hℓ]
      _ ≤ ℓ + 1 := by linarith
  · rw [add_sub_cancel_left]
    refine (Real.log_le_log (div_pos (by linarith) (by linarith)) ?_).trans hlog2η
    rw [div_le_div_iff₀ (by linarith) hη0]
    linarith [mul_le_mul_of_nonneg_left hη4 hη0.le]

/-- C42. Large heights under the C29 growth hypothesis: with λ = log(|t| + 3), ζ(σ + it) ≠ 0 and
|1/ζ(σ + it)| ≤ A₀ λ^(2/3) (log λ)^(1/3) for |t| ≥ T₀ and σ ≥ 1 − c₀ λ^(−2/3) (log λ)^(−1/3). -/
theorem zeta_large_heights {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hG : VinogradovKorobovGrowth A B) :
    ∃ T₀ c₀ A₀ : ℝ, 0 < c₀ ∧ 0 < A₀ ∧ ∀ σ t : ℝ, T₀ ≤ |t| →
      1 - c₀ * Real.log (|t| + 3) ^ (-(2 / 3 : ℝ)) *
          Real.log (Real.log (|t| + 3)) ^ (-(1 / 3 : ℝ)) ≤ σ →
        riemannZeta (↑σ + ↑t * I) ≠ 0 ∧
          ‖(riemannZeta (↑σ + ↑t * I))⁻¹‖ ≤
            A₀ * Real.log (|t| + 3) ^ (2 / 3 : ℝ) *
              Real.log (Real.log (|t| + 3)) ^ (1 / 3 : ℝ) := by
  obtain ⟨a, ha0, hloc⟩ := zeta_local_region_of_growth
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = B + 4 := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith only [hKdef, hB]
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀ : ℝ,
      ℓ₀ = max 3 (max (a + 1) (|Real.log A| + B + 1 + Real.log (3200 * K))) := ⟨_, rfl⟩
  have h3ℓ₀ : 3 ≤ ℓ₀ := by rw [hℓ₀]; exact le_max_left _ _
  have haℓ₀ : a + 1 ≤ ℓ₀ := by
    rw [hℓ₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCℓ₀ : |Real.log A| + B + 1 + Real.log (3200 * K) ≤ ℓ₀ := by
    rw [hℓ₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Real.exp (Real.exp ℓ₀) + 4, 1 / (3200 * K), 3200 * K * Real.exp 7,
    div_pos one_pos (by positivity), mul_pos (by positivity) (Real.exp_pos 7), ?_⟩
  intro σ t ht hσ
  have ht4 : 4 ≤ |t| := by linarith only [ht, Real.exp_pos (Real.exp ℓ₀)]
  -- L = λ = log(|t| + 3), ℓ = log λ and p = log ℓ
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (|t| + 3) := ⟨_, rfl⟩
  rw [← hLdef] at hσ ⊢
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Real.log L := ⟨_, rfl⟩
  rw [← hℓdef] at hσ ⊢
  have hLge : Real.exp ℓ₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    linarith only [ht]
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hLge
  have hℓge : ℓ₀ ≤ ℓ := by rw [hℓdef, Real.le_log_iff_exp_le hL0]; exact hLge
  have hℓpos : 0 < ℓ := by linarith only [hℓge, h3ℓ₀]
  have hLexp : Real.exp ℓ = L := by rw [hℓdef, Real.exp_log hL0]
  have hℓL : ℓ ≤ L - 1 := by rw [hℓdef]; exact Real.log_le_sub_one_of_pos hL0
  obtain ⟨p, hpdef⟩ : ∃ p, p = Real.log ℓ := ⟨_, rfl⟩
  have hpexp : Real.exp p = ℓ := by rw [hpdef, Real.exp_log hℓpos]
  have hpℓ : p ≤ ℓ / 2 := by rw [hpdef]; exact log_le_half_self hℓpos
  have hC : |Real.log A| + B + 1 + Real.log (3200 * K) ≤ ℓ := hCℓ₀.trans hℓge
  -- the parameters r = (ℓ/λ)^(2/3), M = Kℓ and η = r/(1600M)
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.exp (2 / 3 * (p - ℓ)) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = K * ℓ := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η, η = r / (1600 * M) := ⟨_, rfl⟩
  obtain ⟨hr0, hr, hrpow, hM0, hMB, hη0, hη20, hη4, h2η, hsmall⟩ :=
    vk_params hKdef hB hLexp hpexp (h3ℓ₀.trans hℓge) hpℓ ha0 (haℓ₀.trans hℓge) hrdef hMdef
      hηdef
  have hlog2η : Real.log (2 / η) ≤ Real.log (3200 * K) + ℓ := by
    rw [h2η, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith only [hpℓ, hℓpos]
  have hb := vk_main_disc hA hB hG ht4 hLdef hℓdef hL0 hℓpos.le hC hMB hr0 hr hrpow hη0 hη4
    hlog2η
  have hdiscs : ∀ γ : ℝ, |γ - t| ≤ r / 2 →
      ZetaDiscBound (↑(1 + 4 * η : ℝ) + γ * I) (r / 2) M ∧
      ZetaDiscBound (↑(1 + 4 * η : ℝ) + 2 * γ * I) (r / 2) M := by
    intro γ hγ
    have h1 := abs_sub_abs_le_abs_sub γ t
    have h2 := abs_sub_abs_le_abs_sub t γ
    rw [abs_sub_comm t γ] at h2
    have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_two]
    refine ⟨vk_side_disc (τ := γ) hA hB hG hLdef hℓdef hL0 hℓpos.le hℓL hC hMB hr0 hr hrpow
      hη0 hη4 hlog2η (by linarith only [h2, hγ, ht4, hr])
      (by linarith only [h1, hγ, hr, abs_nonneg t]), ?_⟩
    have h := vk_side_disc (τ := 2 * γ) hA hB hG hLdef hℓdef hL0 hℓpos.le hℓL hC hMB hr0 hr
      hrpow hη0 hη4 hlog2η (by rw [h2γ]; linarith only [h2, hγ, ht4, hr])
      (by rw [h2γ]; linarith only [h1, hγ, hr, abs_nonneg t])
    rwa [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
  -- apply the local region and translate η back into λ and ℓ
  have hηhalf : 1 / (3200 * K) * L ^ (-(2 / 3 : ℝ)) * ℓ ^ (-(1 / 3 : ℝ)) = η / 2 := by
    rw [Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hℓpos, ← hℓdef, ← hpdef, mul_assoc,
      ← Real.exp_add, show η / 2 = (2 / η)⁻¹ by rw [inv_div], h2η, mul_inv, ← Real.exp_neg,
      one_div, show ℓ * -(2 / 3) + p * -(1 / 3) = -(p / 3 + 2 / 3 * ℓ) by ring]
  rw [hηhalf] at hσ
  obtain ⟨hne, hbd⟩ :=
    hloc hη0 hη4 hη20 (by linarith only [hr, ht4]) hM0.le hsmall hb hdiscs σ hσ
  refine ⟨hne, hbd.trans_eq ?_⟩
  rw [h2η, Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hℓpos, ← hℓdef, ← hpdef,
    show p / 3 + 2 / 3 * ℓ = ℓ * (2 / 3) + p * (1 / 3) by ring, Real.exp_add]
  ring

/-! ## C28. The region from the growth bound

Landau's step C28 toward the zero-free region C22 used for Theorem 3.1 of arXiv:2612.25953v1.
The C29 growth bound enters only through the explicit hypothesis `VinogradovKorobovGrowth A B`;
C29 itself is not proved.

* `vinogradovKorobovRegion_of_growth`: if `VinogradovKorobovGrowth A B` holds with A > 0 and
  B ≥ 0, then `VinogradovKorobovRegion` (the statement of C22, from Mertens.lean) holds.

Proof: take T₀, c₀ and A₀ from C42 (`zeta_large_heights`) and δ, A₁ from C41
(`zeta_bounded_heights`) with T = T₀. With λ = log(|t| + 3) ≥ log 3 > 1 and
m = log log 3 > 0 one has λ^(−2/3)(log λ)^(−1/3) ≤ m^(−1/3) and λ^(2/3)(log λ)^(1/3) ≥ m^(1/3)
at every height, so c = min(c₀, δ m^(1/3)) and A = max(A₀, max(A₁, 0) m^(−1/3)) work for
|t| < T₀ as well as for |t| ≥ T₀.

The constants are not explicit, because δ and A₁ come from compactness. Not proved here: the
growth bound C29, so C22, and everything in Mertens.lean and Gaussian.lean that takes
`VinogradovKorobovRegion` as a hypothesis, stay conditional on `VinogradovKorobovGrowth A B`.
-/

/-- C28. Landau's method under the C29 growth hypothesis: if
|ζ(σ + it)| ≤ A |t|^(B·max(0, 1 − σ)^(3/2)) (log |t|)^(2/3) for σ ≥ 1/2 and |t| ≥ 3, with A > 0
and B ≥ 0, then there are c₀ > 0 and A₀ such that, with λ = log(|t| + 3), ζ(σ + it) ≠ 0 and
|1/ζ(σ + it)| ≤ A₀ λ^(2/3) (log λ)^(1/3) whenever σ + it ≠ 1 and
σ ≥ 1 − c₀ λ^(−2/3) (log λ)^(−1/3). -/
theorem vinogradovKorobovRegion_of_growth {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hG : VinogradovKorobovGrowth A B) : VinogradovKorobovRegion := by
  obtain ⟨T₀, c₀, A₀, hc₀, hA₀, hlarge⟩ := zeta_large_heights hA hB hG
  obtain ⟨δ, A₁, hδ, hsmall⟩ := zeta_bounded_heights T₀
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = Real.log (Real.log 3) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hmdef]; exact Real.log_pos hl3
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = m ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμdef]; exact Real.rpow_pos_of_pos hm0 _
  have hδμ : 0 < δ * μ := mul_pos hδ hμ0
  refine ⟨min c₀ (δ * μ), lt_min hc₀ hδμ, max A₀ (max A₁ 0 / μ), ?_⟩
  intro σ t hne hσ
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (|t| + 3) := ⟨_, rfl⟩
  rw [← hLdef] at hσ ⊢
  have hL3 : Real.log 3 ≤ L := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hmℓ : m ≤ Real.log L := by rw [hmdef]; exact Real.log_le_log (by linarith) hL3
  have hℓ0 : 0 < Real.log L := hm0.trans_le hmℓ
  have hX : 0 ≤ L ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hY : 0 ≤ Real.log L ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hℓ0.le _
  have hX' : 1 ≤ L ^ (2 / 3 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hY' : μ ≤ Real.log L ^ (1 / 3 : ℝ) := by
    rw [hμdef]; exact Real.rpow_le_rpow hm0.le hmℓ (by norm_num)
  have hY'0 : 0 ≤ Real.log L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hℓ0.le _
  rcases le_or_gt T₀ |t| with ht | ht
  · -- large heights: C42
    have hc : min c₀ (δ * μ) * L ^ (-(2 / 3 : ℝ)) * Real.log L ^ (-(1 / 3 : ℝ)) ≤
        c₀ * L ^ (-(2 / 3 : ℝ)) * Real.log L ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hX) hY
    obtain ⟨h0, hb⟩ := hlarge σ t ht (by rw [← hLdef]; linarith)
    rw [← hLdef] at hb
    refine ⟨h0, hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hY'0
  · -- bounded heights: C41
    have hXle : L ^ (-(2 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have hYle : Real.log L ^ (-(1 / 3 : ℝ)) ≤ μ⁻¹ := by
      rw [hμdef, ← Real.rpow_neg hm0.le]
      exact Real.rpow_le_rpow_of_nonpos hm0 hmℓ (by norm_num)
    have hw : min c₀ (δ * μ) * L ^ (-(2 / 3 : ℝ)) * Real.log L ^ (-(1 / 3 : ℝ)) ≤ δ := by
      calc min c₀ (δ * μ) * L ^ (-(2 / 3 : ℝ)) * Real.log L ^ (-(1 / 3 : ℝ))
          ≤ δ * μ * 1 * μ⁻¹ :=
            mul_le_mul (mul_le_mul (min_le_right _ _) hXle hX hδμ.le) hYle hY
              (by rw [mul_one]; exact hδμ.le)
        _ = δ := by rw [mul_one, mul_assoc, mul_inv_cancel₀ hμ0.ne', mul_one]
    obtain ⟨h0, hb⟩ := hsmall σ t ht.le (by linarith) hne
    refine ⟨h0, hb.trans ?_⟩
    have hprod : μ ≤ L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) := by
      calc μ = 1 * μ := (one_mul μ).symm
        _ ≤ L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) := mul_le_mul hX' hY' hμ0.le (by linarith)
    calc A₁ ≤ max A₁ 0 := le_max_left _ _
      _ = max A₁ 0 / μ * μ := (div_mul_cancel₀ (max A₁ 0) hμ0.ne').symm
      _ ≤ max A₀ (max A₁ 0 / μ) * (L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ)) :=
          mul_le_mul (le_max_right _ _) hprod hμ0.le (le_max_of_le_left hA₀.le)
      _ = max A₀ (max A₁ 0 / μ) * L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) := by ring

end
end Farey
