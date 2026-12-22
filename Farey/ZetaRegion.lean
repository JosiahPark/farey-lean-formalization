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

end
end Farey
