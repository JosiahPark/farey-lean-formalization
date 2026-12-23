import Farey.ZetaRegion
import Farey.Criterion

/-!
# Mertens decay under a zero-free half-plane

If every nontrivial zero of ζ has real part at most β for some β < 1, then M(n) saves a power
of n, so `MertensDecay` (the hypothesis of C17) holds. RH is the case β = 1/2. Hence (3.5) holds
under RH without the Vinogradov–Korobov estimate C18.

* `mertens_bound_of_large`: a bound D x exp(−g(log x)) for log x ≥ ℓ₀, with g nondecreasing,
  extends to every n ≥ 1 with another constant, since |M(n)| ≤ n.
* `mertens_power_saving`: |M(n)| ≤ C n exp(−δ log n) for some δ > 0.
  With η = (1 − β)/36, Borel–Carathéodory (C26) on the disc of radius 18η about 1 + η + it
  gives |1/ζ| ≤ (2/η) e^(M/4) on 1 − η ≤ σ ≤ 1 + η, where e^M = 6(|t| + 3)/η bounds
  |ζ(s)/ζ(1 + η + it)| on the disc. The exponent 1/4 is less than the 1/2 allowed by C25, which
  is then applied with u = κ log x and κ = min(η, δ₀); δ₀ comes from C41 with |t| ≤ 2.
* `mertensDecay_of_upperBound`, `mertensDecay_of_rh`, `reconstruction_of_rh`: the consequences.
-/

namespace Farey
noncomputable section

open Complex Metric

/-- A bound for large x extends to all n ≥ 1 through |M(n)| ≤ n. -/
theorem mertens_bound_of_large {g : ℝ → ℝ} {D ℓ₀ : ℝ}
    (hg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → g a ≤ g b)
    (h : ∀ x : ℝ, 1 ≤ x → ℓ₀ ≤ Real.log x →
      |(mertens ⌊x⌋₊ : ℝ)| ≤ D * x * Real.exp (-(g (Real.log x)))) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(mertens n : ℝ)| ≤ C * n * Real.exp (-(g (Real.log n))) := by
  refine ⟨max D (Real.exp (g ℓ₀)), fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hE := (Real.exp_pos (-(g (Real.log n)))).le
  rcases le_or_gt ℓ₀ (Real.log n) with hl | hl
  · have k := h n (by exact_mod_cast hn) hl
    rw [Nat.floor_natCast] at k
    exact k.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0) hE)
  · have hm := hg _ _ (Real.log_natCast_nonneg n) hl.le
    have h1 : 1 ≤ Real.exp (g ℓ₀) * Real.exp (-(g (Real.log n))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc |(mertens n : ℝ)| ≤ n := abs_mertens_le n
      _ = 1 * n := (one_mul _).symm
      _ ≤ Real.exp (g ℓ₀) * Real.exp (-(g (Real.log n))) * n :=
          mul_le_mul_of_nonneg_right h1 hn0
      _ = Real.exp (g ℓ₀) * n * Real.exp (-(g (Real.log n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hn0) hE

/-- Borel–Carathéodory near Re s = 1 in a zero-free half-plane, with exponent M/4. -/
private lemma reciprocal_near_one {β η t σ M : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hub : β ∈ upperBounds zeroRealParts) (hη : η = (1 - β) / 36) (ht : 2 ≤ |t|)
    (hl : 1 - η ≤ σ) (hu : σ ≤ 1 + η) (hM : 6 * (|t| + 3) / η ≤ Real.exp M) :
    riemannZeta (contourPoint σ t) ≠ 0 ∧
      ‖(riemannZeta (contourPoint σ t))⁻¹‖ ≤ 2 / η * Real.exp (M / 4) := by
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 / 72 := by rw [hη]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = contourPoint (1 + η) t := ⟨_, rfl⟩
  have hcre : c.re = 1 + η := by rw [hc]; simp [contourPoint]
  have hcim : c.im = t := by rw [hc]; simp [contourPoint]
  have key : ∀ s ∈ ball c (18 * η),
      β < s.re ∧ 1 / 2 ≤ s.re ∧ 1 ≤ |s.im| ∧ ‖s‖ ≤ |t| + 3 := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hs
    have hre := (Complex.abs_re_le_norm (s - c)).trans hs.le
    have him := (Complex.abs_im_le_norm (s - c)).trans hs.le
    rw [Complex.sub_re, hcre] at hre
    rw [Complex.sub_im, hcim] at him
    obtain ⟨hr1, hr2⟩ := abs_le.mp hre
    have h1 := abs_sub_abs_le_abs_sub s.im t
    have h2 := abs_sub_abs_le_abs_sub t s.im
    rw [abs_sub_comm] at h2
    have h3 := Complex.norm_le_abs_re_add_abs_im s
    have h4 : 0 ≤ s.re := by linarith
    rw [abs_of_nonneg h4] at h3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hs1 : ∀ s ∈ ball c (18 * η), s ≠ 1 := by
    intro s hs h1
    have h := (key s hs).2.2.1
    rw [h1, Complex.one_im, abs_zero] at h
    linarith
  have hne : ∀ s ∈ ball c (18 * η), riemannZeta s ≠ 0 := by
    intro v hv hv0
    obtain ⟨hv1, hv2, _, _⟩ := key v hv
    have hn : ¬ ∃ n : ℕ, v = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hr := congrArg Complex.re hn
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hv1.not_ge (hub (show v.re ∈ zeroRealParts from ⟨v, hv0, hn, hs1 v hv, rfl⟩))
  have hd : DifferentiableOn ℂ riemannZeta (ball c (18 * η)) := fun s hs =>
    (differentiableAt_riemannZeta (hs1 s hs)).differentiableWithinAt
  have hlow : η / 2 ≤ ‖riemannZeta c‖ := by
    have h := norm_zeta_ge_of_one_lt_re (s := c) (by rw [hcre]; linarith)
    rw [hcre] at h
    refine le_trans ?_ h
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hMb : ∀ s ∈ ball c (18 * η), ‖riemannZeta s‖ ≤ Real.exp M * ‖riemannZeta c‖ := by
    intro s hs
    obtain ⟨_, h2, h3, h4⟩ := key s hs
    calc ‖riemannZeta s‖ ≤ 3 * ‖s‖ := norm_zeta_le_three_mul h2 h3
      _ ≤ 3 * (|t| + 3) := by linarith
      _ = 6 * (|t| + 3) / η * (η / 2) := by
          have := hη0.ne'
          first
            | (field_simp; ring)
            | field_simp
      _ ≤ Real.exp M * ‖riemannZeta c‖ :=
          mul_le_mul hM hlow (by positivity) (Real.exp_pos _).le
  have hnorm : ‖contourPoint σ t - c‖ = 1 + η - σ := by
    rw [hc, show contourPoint σ t - contourPoint (1 + η) t = ((σ - (1 + η) : ℝ) : ℂ) by
      simp only [contourPoint]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  have hs : contourPoint σ t ∈ ball c (18 * η) := by
    rw [mem_ball, dist_eq_norm, hnorm]
    linarith
  have h := norm_ge_of_zeroFree hd hne hMb hs
  rw [hnorm] at h
  have hM0 : 0 ≤ M := by
    by_contra! hn
    have h1 : Real.exp M < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hn
    have h6 : 1 ≤ 6 * (|t| + 3) / η := by
      rw [le_div_iff₀ hη0]
      linarith
    linarith
  have hq : 2 * M * (1 + η - σ) / (18 * η - (1 + η - σ)) ≤ M / 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hM0 (show 0 ≤ 2 * η - (1 + η - σ) by linarith)]
  have hfin : η / 2 * Real.exp (-(M / 4)) ≤ ‖riemannZeta (contourPoint σ t)‖ :=
    (mul_le_mul hlow (Real.exp_le_exp.mpr (neg_le_neg hq)) (Real.exp_pos _).le
      (norm_nonneg _)).trans h
  refine ⟨hne _ hs, ?_⟩
  rw [norm_inv]
  refine (inv_anti₀ (by positivity) hfin).trans_eq ?_
  rw [mul_inv, inv_div, Real.exp_neg, inv_inv]

/-- If every nontrivial zero has real part at most β < 1, then M(n) saves a power of n. -/
theorem mertens_power_saving {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hub : β ∈ upperBounds zeroRealParts) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(mertens n : ℝ)| ≤ C * n * Real.exp (-(δ * Real.log n)) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - β) / 36 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 / 72 := by rw [hη]; linarith
  obtain ⟨δ, A₁, hδ, hsm⟩ := zeta_bounded_heights 2
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min η δ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min hη0 hδ
  have hκη : κ ≤ η := by rw [hκ]; exact min_le_left _ _
  have hκδ : κ ≤ δ := by rw [hκ]; exact min_le_right _ _
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 / η * Real.exp (Real.log (24 / η) / 4) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  refine ⟨κ / 4, by positivity, mertens_bound_of_large (g := fun y => κ / 4 * y)
    (D := 4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1)) + 3)
    (ℓ₀ := 1 + 1 / η + 16 / κ ^ 2 + 4 * G / κ + 2 * |A₁| / κ)
    (fun a b _ hab => mul_le_mul_of_nonneg_left hab (by positivity)) ?_⟩
  intro x hx1 hℓ
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log x := ⟨_, rfl⟩
  rw [← hℓdef] at hℓ
  have p1 : 0 ≤ 1 / η := by positivity
  have p2 : 0 ≤ 16 / κ ^ 2 := by positivity
  have p3 : 0 ≤ 4 * G / κ := by positivity
  have p4 : 0 ≤ 2 * |A₁| / κ := by positivity
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓη : 1 ≤ ℓ * η := (div_le_iff₀ hη0).mp (by linarith)
  have hℓ16 : 16 ≤ ℓ * κ ^ 2 := (div_le_iff₀ (by positivity)).mp (by linarith)
  have hℓG : 4 * G ≤ ℓ * κ := (div_le_iff₀ hκ0).mp (by linarith)
  have hℓA : 2 * |A₁| ≤ ℓ * κ := (div_le_iff₀ hκ0).mp (by linarith)
  have hu0 : 0 ≤ κ * ℓ := by positivity
  have e1 : ℓ + 2 ≤ Real.exp (κ * ℓ / 2) := by
    have h := Real.quadratic_le_exp_of_nonneg (x := κ * ℓ / 2) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hℓ16 hℓ0.le]
  have e2 : G ≤ Real.exp (κ * ℓ / 4) := by
    linarith [Real.add_one_le_exp (κ * ℓ / 4)]
  have e3 : A₁ ≤ Real.exp (κ * ℓ / 2) := by
    linarith [Real.add_one_le_exp (κ * ℓ / 2), le_abs_self A₁]
  have hz : PerronRectangle (1 - κ) (1 + 1 / Real.log x) (Real.exp (κ * ℓ))
      (Real.exp (κ * ℓ / 2)) := by
    intro σ hσ t ht hne
    have hta : |t| ≤ Real.exp (κ * ℓ) := abs_le.mpr ⟨ht.1, ht.2⟩
    rcases le_or_gt |t| 2 with h2 | h2
    · obtain ⟨h0, hb⟩ := hsm σ t h2 (by linarith [hσ.1]) hne
      exact ⟨h0, hb.trans e3⟩
    · have hinv : 1 / Real.log x ≤ η := by
        rw [← hℓdef, div_le_iff₀ hℓ0]
        linarith
      have hE1 : 1 ≤ Real.exp (κ * ℓ) := Real.one_le_exp hu0
      have hM : 6 * (|t| + 3) / η ≤ Real.exp (κ * ℓ + Real.log (24 / η)) := by
        rw [Real.exp_add, Real.exp_log (by positivity),
          show Real.exp (κ * ℓ) * (24 / η) = 24 * Real.exp (κ * ℓ) / η by ring]
        exact div_le_div_of_nonneg_right (by linarith) hη0.le
      obtain ⟨h0, hb⟩ := reciprocal_near_one (σ := σ) hβ hβ1 hub hη h2.le
        (by linarith [hσ.1]) (by linarith [hσ.2]) hM
      refine ⟨h0, hb.trans ?_⟩
      rw [show (κ * ℓ + Real.log (24 / η)) / 4 = Real.log (24 / η) / 4 + κ * ℓ / 4 by ring,
        Real.exp_add, ← mul_assoc, ← hG,
        show κ * ℓ / 2 = κ * ℓ / 4 + κ * ℓ / 4 by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
  have k := abs_mertens_le_of_perron_height (x := x) (a := 1 - κ) (u := κ * ℓ) hx1
    (by rw [← hℓdef]; exact hℓ1) (by linarith) hu0
    (by rw [← hℓdef, sub_sub_cancel]) (by rw [← hℓdef]; exact e1) hz
  rw [show κ * ℓ / 4 = κ / 4 * ℓ by ring, hℓdef] at k
  exact k

/-- The same saving written as a power of n. -/
theorem mertens_rpow_saving {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hub : β ∈ upperBounds zeroRealParts) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ (1 - δ) := by
  obtain ⟨δ, hδ, C, hC⟩ := mertens_power_saving hβ hβ1 hub
  refine ⟨δ, hδ, C, fun n hn => (hC n hn).trans_eq ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn0,
    show Real.log n * (1 - δ) = Real.log n + -(δ * Real.log n) by ring, Real.exp_add,
    Real.exp_log hn0, ← mul_assoc]

/-- A zero-free half-plane Re s > β with β < 1 gives the decay used in C17. -/
theorem mertensDecay_of_upperBound {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (hub : β ∈ upperBounds zeroRealParts) : MertensDecay := by
  obtain ⟨δ, hδ, C, hC⟩ := mertens_power_saving hβ hβ1 hub
  intro B hB
  refine ⟨max C 0 * Real.exp (B ^ 2 / (4 * δ)), fun n hn => (hC n hn).trans ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (Real.log n) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = Real.log n := by rw [hs]; exact Real.sq_sqrt (Real.log_natCast_nonneg n)
  rw [← hs, ← hs2]
  have hq : B * s ≤ δ * s ^ 2 + B ^ 2 / (4 * δ) := by
    rw [← sub_nonneg]
    have he : δ * s ^ 2 + B ^ 2 / (4 * δ) - B * s = (2 * δ * s - B) ^ 2 / (4 * δ) := by
      have := hδ.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [he]
    positivity
  calc C * n * Real.exp (-(δ * s ^ 2))
      ≤ max C 0 * n * Real.exp (-(δ * s ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)
          (Real.exp_pos _).le
    _ ≤ max C 0 * n * Real.exp (B ^ 2 / (4 * δ) + -(B * s)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
          (mul_nonneg (le_max_right _ _) hn0)
    _ = max C 0 * Real.exp (B ^ 2 / (4 * δ)) * n * Real.exp (-(B * s)) := by
        rw [Real.exp_add]
        ring

/-- RH gives the decay used in C17, without the Vinogradov–Korobov estimate. -/
theorem mertensDecay_of_rh (h : RiemannHypothesis) : MertensDecay :=
  mertensDecay_of_upperBound le_rfl (by norm_num) (rh_iff_zero_upper_bound.mp h)

/-- Under RH, (3.5) holds: |J_K(X) + V*(X)/√X| ≤ C L^(−K−1/2) for L = log X ≥ 1. -/
theorem reconstruction_of_rh (h : RiemannHypothesis) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
  reconstruction_of_mertensDecay (mertensDecay_of_rh h) hK

end
end Farey
