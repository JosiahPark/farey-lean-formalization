import Farey.PowerSaving

/-!
# Mertens decay from a zero-free region wider than every K/log t

C17 needs |M(n)| ≤ C n exp(−B √log n) for every B > 0. The region of Vinogradov and Korobov is
stronger than necessary: it is enough that for every fixed K > 0 the region
σ ≥ 1 − K/log(|t| + 3) is free of zeros at large heights, with 1/ζ = O(log |t|) there.
Constants and starting heights may depend on K in any way.

* `WideZeroFreeRegion`: this statement, used as a hypothesis.
* `mertensDecay_of_wideRegion`: it implies `MertensDecay`. For given B, apply C25 with
  s = √log x, u = 4Bs and a = 1 − 4B/s. On |t| ≤ e^u, log(|t| + 3) ≤ 4Bs + 2, so K = 16B² + 8B
  covers the rectangle; C41 covers bounded heights.
* `SmallGrowthNearOne`: for every ε > 0 there is θ in (0, 1/2] with ζ(σ + it) = O(|t|^(εθ)) for
  σ ≥ 1 − θ, that is, μ(σ) = o(1 − σ) as σ → 1. Used as a hypothesis.
* `wideZeroFreeRegion_of_growth`: it implies `WideZeroFreeRegion`, by Landau's method in the form
  `zeta_local_region_of_growth` with r = θ, η = 2K/log(|t| + 3) and ε = 1/(6400K).

Not proved here: `SmallGrowthNearOne`. It follows from a power saving for ∑ n^(−it) over dyadic
blocks N ≥ |t|^ε, with no uniformity in ε, so neither Vinogradov's mean value theorem nor
Korobov's estimate is needed.
-/

namespace Farey
noncomputable section

open Complex Metric

/-- For every K > 0 there are no zeros with σ ≥ 1 − K/log(|t| + 3) at large heights, and
1/ζ is at most a constant times log(|t| + 3) there. -/
def WideZeroFreeRegion : Prop :=
  ∀ K : ℝ, 0 < K → ∃ T A : ℝ, ∀ σ t : ℝ, T ≤ |t| → 1 - K / Real.log (|t| + 3) ≤ σ →
    riemannZeta (↑σ + ↑t * I) ≠ 0 ∧
      ‖(riemannZeta (↑σ + ↑t * I))⁻¹‖ ≤ A * Real.log (|t| + 3)

private lemma log_height_le {t u : ℝ} (hu : 0 ≤ u) (ht : |t| ≤ Real.exp u) :
    Real.log (|t| + 3) ≤ u + 2 := by
  have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h2 : 4 ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.log_le_iff_le_exp (show (0 : ℝ) < |t| + 3 by positivity), Real.exp_add]
  nlinarith

/-- A region wider than every K/log t gives the decay used in C17. -/
theorem mertensDecay_of_wideRegion (h : WideZeroFreeRegion) : MertensDecay := by
  intro B hB
  obtain ⟨T, A, hreg⟩ := h (16 * B ^ 2 + 8 * B) (by positivity)
  obtain ⟨δ, A₁, hδ, hsm⟩ := zeta_bounded_heights T
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = 1 + 8 * B + 4 * B / δ + 9 / (4 * B ^ 3) +
      |A| * (4 * B + 2) / (2 * B ^ 2) + |A₁| / (2 * B) := ⟨_, rfl⟩
  have p1 : 0 ≤ 4 * B / δ := by positivity
  have p2 : 0 ≤ 9 / (4 * B ^ 3) := by positivity
  have p3 : 0 ≤ |A| * (4 * B + 2) / (2 * B ^ 2) := by positivity
  have p4 : 0 ≤ |A₁| / (2 * B) := by positivity
  have hs₀1 : 1 ≤ s₀ := by linarith
  refine mertens_bound_of_large (g := fun y => B * Real.sqrt y)
    (D := 4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi + 6 * Real.exp 1)) + 3) (ℓ₀ := s₀ ^ 2)
    (fun a b _ hab => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) hB.le) ?_
  intro x hx1 hℓ
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  have hs : s₀ ≤ s := by rw [hsdef]; exact (Real.le_sqrt' (by linarith)).mpr hℓ
  have hs2 : s ^ 2 = Real.log x := by
    rw [hsdef]
    exact Real.sq_sqrt ((sq_nonneg s₀).trans hℓ)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have h8 : 8 * B ≤ s := by linarith
  have hδs : 4 * B ≤ s * δ := (div_le_iff₀ hδ).mp (by linarith)
  have h9 : 9 ≤ s * (4 * B ^ 3) := (div_le_iff₀ (by positivity)).mp (by linarith)
  have hAs : |A| * (4 * B + 2) ≤ s * (2 * B ^ 2) :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have hA₁s : |A₁| ≤ s * (2 * B) := (div_le_iff₀ (by positivity)).mp (by linarith)
  have hy0 : 0 ≤ 2 * B * s := by positivity
  have hquad := Real.quadratic_le_exp_of_nonneg hy0
  have e1 : s ^ 2 + 2 ≤ Real.exp (4 * B * s / 2) := by
    rw [show 4 * B * s / 2 = 2 * B * s by ring]
    have h3 := Real.pow_div_factorial_le_exp (2 * B * s) hy0 3
    rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h3
    refine le_trans ?_ h3
    have h4 := mul_le_mul_of_nonneg_right h9 (sq_nonneg s)
    have h5 : (2 * B * s) ^ 3 / 6 = s * (4 * B ^ 3) * s ^ 2 / 3 := by ring
    rw [h5]
    nlinarith
  have e2 : |A| * (4 * B * s + 2) ≤ Real.exp (4 * B * s / 2) := by
    rw [show 4 * B * s / 2 = 2 * B * s by ring]
    have h1 := mul_le_mul_of_nonneg_right hAs hs0.le
    have h2 := mul_nonneg (abs_nonneg A) (sub_nonneg.mpr hs1)
    nlinarith
  have e3 : A₁ ≤ Real.exp (4 * B * s / 2) := by
    rw [show 4 * B * s / 2 = 2 * B * s by ring]
    linarith [Real.add_one_le_exp (2 * B * s), le_abs_self A₁]
  have hu0 : 0 ≤ 4 * B * s := by positivity
  have hz : PerronRectangle (1 - 4 * B / s) (1 + 1 / Real.log x) (Real.exp (4 * B * s))
      (Real.exp (4 * B * s / 2)) := by
    intro σ hσ t ht hne
    have hta : |t| ≤ Real.exp (4 * B * s) := abs_le.mpr ⟨ht.1, ht.2⟩
    rcases le_or_gt T |t| with hT | hT
    · have hλ := log_height_le hu0 hta
      have hλ0 : 0 < Real.log (|t| + 3) := Real.log_pos (by linarith [abs_nonneg t])
      have hw : 4 * B / s ≤ (16 * B ^ 2 + 8 * B) / Real.log (|t| + 3) := by
        rw [div_le_div_iff₀ hs0 hλ0]
        have h1 := mul_le_mul_of_nonneg_left hλ (show 0 ≤ 4 * B by positivity)
        have h2 := mul_nonneg hB.le (sub_nonneg.mpr hs1)
        nlinarith
      obtain ⟨h0, hb⟩ := hreg σ t hT (by linarith [hσ.1])
      refine ⟨h0, hb.trans (le_trans ?_ e2)⟩
      exact mul_le_mul (le_abs_self A) hλ hλ0.le (abs_nonneg A)
    · have hw : 4 * B / s ≤ δ := by
        rw [div_le_iff₀ hs0]
        linarith
      obtain ⟨h0, hb⟩ := hsm σ t hT.le (by linarith [hσ.1]) hne
      exact ⟨h0, hb.trans e3⟩
  have hhalf : 4 * B / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs0]
    linarith
  have hwidth : 4 * B * s ≤ (1 - (1 - 4 * B / s)) * Real.log x := by
    rw [← hs2, sub_sub_cancel, sq, ← mul_assoc, div_mul_cancel₀ _ hs0.ne']
  have k := abs_mertens_le_of_perron_height (x := x) (a := 1 - 4 * B / s) (u := 4 * B * s) hx1
    (by rw [← hs2]; nlinarith) (by linarith) hu0 hwidth (by rw [← hs2]; exact e1) hz
  rw [show 4 * B * s / 4 = B * s by ring, hsdef] at k
  exact k

/-- With C17, a region wider than every K/log t gives (3.5). -/
theorem reconstruction_of_wideRegion (h : WideZeroFreeRegion) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
  reconstruction_of_mertensDecay (mertensDecay_of_wideRegion h) hK

/-! ## The region from growth near Re s = 1 -/

/-- For every ε > 0 some θ in (0, 1/2] has |ζ(σ + it)| ≤ C |t|^(εθ) for σ ≥ 1 − θ, |t| ≥ 3. -/
def SmallGrowthNearOne : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 1 ≤ C ∧
    ∀ σ t : ℝ, 1 - θ ≤ σ → 3 ≤ |t| →
      ‖riemannZeta (↑σ + ↑t * I)‖ ≤ C * |t| ^ (ε * θ)

private lemma disc_of_small_growth {ε θ C σ₀ τ H η M ρ : ℝ} (hεθ : 0 ≤ ε * θ) (hC : 0 ≤ C)
    (hG : ∀ σ t : ℝ, 1 - θ ≤ σ → 3 ≤ |t| →
      ‖riemannZeta (↑σ + ↑t * I)‖ ≤ C * |t| ^ (ε * θ))
    (hρ : ρ ≤ θ) (hθ : θ ≤ 1 / 2) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hσ₀ : 1 + η ≤ σ₀)
    (hτ : 4 ≤ |τ|) (hH : |τ| + 1 ≤ Real.exp H)
    (hM : C * Real.exp (ε * θ * H) * (2 / η) ≤ Real.exp M) :
    ZetaDiscBound (↑σ₀ + ↑τ * I) ρ M := by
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
  have hg := hG s.re s.im (by linarith) (by linarith)
  rw [Complex.re_add_im] at hg
  have hp : |s.im| ^ (ε * θ) ≤ Real.exp (ε * θ * H) := by
    refine (Real.rpow_le_rpow (abs_nonneg _) (show |s.im| ≤ Real.exp H by linarith)
      hεθ).trans_eq ?_
    rw [← Real.exp_mul, mul_comm]
  have hc := norm_zeta_ge_of_one_lt_re (s := ↑σ₀ + ↑τ * I) (by rw [hcre]; linarith)
  rw [hcre] at hc
  have hlow : η / 2 ≤ ‖riemannZeta (↑σ₀ + ↑τ * I)‖ := by
    refine le_trans ?_ hc
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ σ₀ - (1 + η) by linarith) (show 0 ≤ 1 - η / 2 by linarith),
      mul_nonneg hη0.le (show 0 ≤ 1 - η by linarith)]
  have hcancel : 2 / η * (η / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm η 2]
    exact div_self (by positivity)
  calc ‖riemannZeta s‖ ≤ C * |s.im| ^ (ε * θ) := hg
    _ ≤ C * Real.exp (ε * θ * H) := mul_le_mul_of_nonneg_left hp hC
    _ = C * Real.exp (ε * θ * H) * (2 / η) * (η / 2) := by
        rw [mul_assoc _ (2 / η), hcancel, mul_one]
    _ ≤ _ := mul_le_mul hM hlow (by positivity) (Real.exp_pos _).le

/-- Landau's method: growth |t|^(εθ) on σ ≥ 1 − θ for every ε gives a region wider than
every K/log t. -/
theorem wideZeroFreeRegion_of_growth (h : SmallGrowthNearOne) : WideZeroFreeRegion := by
  intro K hK
  obtain ⟨a, ha0, hloc⟩ := zeta_local_region_of_growth
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (6400 * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨θ, C, hθ0, hθ, hC, hG⟩ := h ε hε0
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = θ / (16000 * K) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ,
      L₀ = 1 + 8 * K + 40 * K / θ + 600 * a * K + C / (K * g ^ 2) := ⟨_, rfl⟩
  refine ⟨Real.exp L₀ + 5, Real.exp 7 / K, fun σ t ht hσ => ?_⟩
  have ht5 : 5 ≤ |t| := by linarith [Real.exp_pos L₀]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (|t| + 3) := ⟨_, rfl⟩
  rw [← hL] at hσ ⊢
  have hexpL : Real.exp L = |t| + 3 := by rw [hL]; exact Real.exp_log (by positivity)
  have hLL : L₀ ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have p1 : 0 ≤ 40 * K / θ := by positivity
  have p2 : 0 ≤ 600 * a * K := by positivity
  have p3 : 0 ≤ C / (K * g ^ 2) := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL8 : 8 * K ≤ L := by linarith
  have hLθ : 40 * K ≤ L * θ := (div_le_iff₀ hθ0).mp (by linarith)
  have hLa : 600 * a * K ≤ L := by linarith
  have hLC : C ≤ L * (K * g ^ 2) := (div_le_iff₀ (by positivity)).mp (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 2 * K / L := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη4 : η ≤ 1 / 4 := by
    rw [hη, div_le_iff₀ hL0]
    linarith
  have hη20 : 20 * η ≤ θ := by
    rw [hη, ← mul_div_assoc, div_le_iff₀ hL0]
    linarith
  -- the exponent M = log y + 2εθL with y = 2C/η = CL/K
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = C * L / K := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hK]
    nlinarith
  have hy0 : 0 < y := by linarith
  have hyη : C * (2 / η) = y := by
    have h1 := hK.ne'
    have h2 := hL0.ne'
    rw [hη, hy]
    first
      | (field_simp; ring)
      | field_simp
  have hyg : y ≤ (g * L) ^ 2 := by
    rw [hy, div_le_iff₀ hK]
    nlinarith [mul_le_mul_of_nonneg_right hLC hL0.le]
  have hlogy : Real.log y ≤ 2 * (g * L) := by
    refine (Real.log_le_log hy0 hyg).trans ?_
    rw [Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log y + ε * θ * (2 * L) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact add_nonneg (Real.log_nonneg hy1) (by positivity)
  have hexpM : C * Real.exp (ε * θ * (2 * L)) * (2 / η) ≤ Real.exp M := by
    rw [hM, Real.exp_add, Real.exp_log hy0, ← hyη]
    exact le_of_eq (by ring)
  have hMb : M ≤ 7 / 16000 * (L * θ / K) := by
    have he : 2 * (g * L) + ε * θ * (2 * L) = 7 / 16000 * (L * θ / K) := by
      have h1 := hK.ne'
      rw [hg, hε]
      first
        | (field_simp; ring)
        | (field_simp; norm_num)
        | field_simp
    linarith
  have hsmall : η * (3 * a + 40 * M / θ) < 1 / 20 := by
    have h1 : η * (3 * a) ≤ 1 / 100 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ hL0]
      linarith
    have h2 : η * (40 * M / θ) ≤ 7 / 200 := by
      have h3 : η * (40 * M / θ) ≤ η * (40 * (7 / 16000 * (L * θ / K)) / θ) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) hθ0.le) hη0.le
      refine h3.trans_eq ?_
      have h4 := hK.ne'
      have h5 := hL0.ne'
      have h6 := hθ0.ne'
      rw [hη]
      first
        | (field_simp; norm_num)
        | (field_simp; ring)
        | field_simp
    rw [mul_add]
    linarith
  have hεθ : 0 ≤ ε * θ := by positivity
  have hE2 : Real.exp (2 * L) = (|t| + 3) ^ 2 := by
    rw [two_mul, Real.exp_add, hexpL, sq]
  have hb : ZetaDiscBound (↑(1 + η : ℝ) + ↑t * I) θ M :=
    disc_of_small_growth hεθ (by linarith) hG le_rfl hθ hη0 hη4 le_rfl (by linarith)
      (by rw [hE2]; nlinarith) hexpM
  have hdiscs : ∀ γ : ℝ, |γ - t| ≤ θ / 2 →
      ZetaDiscBound (↑(1 + 4 * η : ℝ) + ↑γ * I) (θ / 2) M ∧
      ZetaDiscBound (↑(1 + 4 * η : ℝ) + 2 * ↑γ * I) (θ / 2) M := by
    intro γ hγ
    have h1 := abs_sub_abs_le_abs_sub γ t
    have h2 := abs_sub_abs_le_abs_sub t γ
    rw [abs_sub_comm t γ] at h2
    have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_two]
    refine ⟨disc_of_small_growth hεθ (by linarith) hG (by linarith) hθ hη0 hη4 (by linarith)
      (by linarith) (by rw [hE2]; nlinarith) hexpM, ?_⟩
    have h3 : ZetaDiscBound (↑(1 + 4 * η : ℝ) + ↑(2 * γ) * I) (θ / 2) M :=
      disc_of_small_growth hεθ (by linarith) hG (by linarith) hθ hη0 hη4 (by linarith)
        (by rw [h2γ]; linarith) (by rw [hE2, h2γ]; nlinarith) hexpM
    rwa [Complex.ofReal_mul, Complex.ofReal_ofNat] at h3
  have hη2 : η / 2 = K / L := by rw [hη]; ring
  obtain ⟨hne, hbd⟩ := hloc hη0 hη4 hη20 (by linarith) hM0 hsmall hb hdiscs σ
    (by rw [hη2]; exact hσ)
  refine ⟨hne, hbd.trans_eq ?_⟩
  have h1 := hK.ne'
  have h2 := hL0.ne'
  rw [hη]
  first
    | (field_simp; ring)
    | field_simp

/-- Growth of size |t|^(εθ) on σ ≥ 1 − θ for every ε gives the decay used in C17. -/
theorem mertensDecay_of_growth (h : SmallGrowthNearOne) : MertensDecay :=
  mertensDecay_of_wideRegion (wideZeroFreeRegion_of_growth h)

end
end Farey
