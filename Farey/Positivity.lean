import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# B10 · Positivity principle for Dirichlet series with nonnegative coefficients

Statements follow arXiv:2612.25953v1, Section 2, Lemma 2.2 (positivity principle):

  *A Mellin or generalized Dirichlet transform with nonnegative measure and finite real abscissa
  of convergence `c` has a singularity at `c`. In particular, if it continues meromorphically to
  `Re s > θ` and is regular at all real points there, its abscissa is at most `θ`.*

This file proves the lemma for ordinary Dirichlet series `L(a, s) = ∑ a(n) n^(-s)` with
`a(n) ≥ 0` (Mathlib's `LSeries`, nonnegativity in `ComplexOrder`), by the argument in the paper:
expand around the real point `x₀ = c + ε/4`, where the Taylor coefficients are
`(-1)^m ∑ a(n) (log n)^m n^(-x₀)`, evaluate the Taylor series at `x₀ - ε/2 = c - ε/4`, and use
Tonelli's theorem (here `summable_prod_of_nonneg`) to resum the nonnegative double series into
`∑ a(n) n^(-(c - ε/4))`, which contradicts the definition of `c`.

For nonnegative coefficients, convergence at a real point is absolute convergence, so the
abscissa of the lemma is Mathlib's `LSeries.abscissaOfAbsConv`.

Proved here:

* `lseries_singular_at_abscissa`: if `a ≥ 0` and the abscissa of absolute convergence equals the
  real number `c`, then for every `ε > 0` no function holomorphic on the disk `|s - c| < ε` agrees
  with `L(a, s)` on the part `Re s > c` of that disk (the singularity at `c`);
* `lseries_abscissa_le_of_regular`: if `a ≥ 0`, the abscissa is not `+∞`, and `L(a, s)` agrees on
  its half-plane of convergence with a function holomorphic on an open set `U` that contains every
  real point `y > θ`, then the abscissa is at most `θ`. A meromorphic continuation to `Re s > θ`
  that is regular at the real points is the case where `U` is the half-plane minus the poles.

Not proved here (items B11 and B12 of the roadmap): the same principle for generalized Dirichlet
series `∑ wₙ e^(-s uₙ)` with `wₙ, uₙ ≥ 0` (the sampled transform in the proof of Theorem 4.3) and
for Mellin transforms `∫₁^∞ g(X) X^(-s-1) dX` of nonnegative functions (applied to
`C X^θ - V(X)` after (2.3)). The general statement for nonnegative measures is therefore not yet
formalized.
-/

namespace Farey
noncomputable section
open scoped ComplexOrder

/-- The exponential series `∑ tᵐ/m! = eᵗ`. -/
private lemma hasSum_pow_div_factorial (t : ℝ) :
    HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

/-- Iterating `log ·` keeps nonnegative coefficients nonnegative. -/
private lemma logMul_iterate_nonneg {a : ℕ → ℂ} (ha : 0 ≤ a) (m k : ℕ) :
    0 ≤ (LSeries.logMul^[m] a) k := by
  induction m with
  | zero => exact ha k
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine mul_nonneg ?_ ih
    rw [← Complex.natCast_log]
    exact Complex.zero_le_real.mpr (Real.log_natCast_nonneg k)

/-- `‖(log n)^m a(n)‖ = (log n)^m ‖a(n)‖`. -/
private lemma norm_logMul_iterate (a : ℕ → ℂ) (m k : ℕ) :
    ‖(LSeries.logMul^[m] a) k‖ = Real.log k ^ m * ‖a k‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    show ‖Complex.log (k : ℂ) * (LSeries.logMul^[m] a) k‖ = _
    rw [norm_mul, ih, ← Complex.natCast_log, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_natCast_nonneg k), pow_succ]
    ring

/-- Lemma 2.2 (singularity at the abscissa) for Dirichlet series with nonnegative coefficients:
if the abscissa of absolute convergence of `∑ a(n) n^(-s)` is the real number `c`, then no
function holomorphic on a disk around `c` agrees with the series to the right of `c`. -/
theorem lseries_singular_at_abscissa {a : ℕ → ℂ} (ha : 0 ≤ a) {c : ℝ}
    (hc : LSeries.abscissaOfAbsConv a = c) {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (LSeries a) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) := by
  intro hEq
  -- Expand around `x₀ = c + ε/4` and evaluate at `x₀ - δ = c - ε/4`, where `δ = ε/2`.
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = c + ε / 4 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hdist : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := by
    intro x y
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsub : Metric.ball (x₀ : ℂ) (3 * ε / 4) ⊆ Metric.ball (c : ℂ) ε := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    have h1 : dist (x₀ : ℂ) (c : ℂ) = ε / 4 := by
      rw [hdist, hx₀, show c + ε / 4 - c = ε / 4 by ring,
        abs_of_pos (show (0 : ℝ) < ε / 4 by positivity)]
    linarith [dist_triangle w (x₀ : ℂ) (c : ℂ)]
  have hz : ((x₀ - δ : ℝ) : ℂ) ∈ Metric.ball (x₀ : ℂ) (3 * ε / 4) := by
    rw [Metric.mem_ball, hdist, show x₀ - δ - x₀ = -δ by ring, abs_neg, abs_of_pos hδpos, hδ]
    linarith
  have hzx : ((x₀ - δ : ℝ) : ℂ) - (x₀ : ℂ) = -(δ : ℂ) := by push_cast; ring
  have hx₀a : LSeries.abscissaOfAbsConv a < ((x₀ : ℂ)).re := by
    rw [hc, Complex.ofReal_re]
    exact_mod_cast (show c < x₀ by rw [hx₀]; linarith)
  -- Near `x₀`, `f` is the Dirichlet series.
  have hev : f =ᶠ[nhds (x₀ : ℂ)] LSeries a := by
    have hopen : IsOpen (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : (x₀ : ℂ) ∈ Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re} := by
      refine ⟨hsub (Metric.mem_ball_self (by positivity)), ?_⟩
      show c < ((x₀ : ℂ)).re
      rw [Complex.ofReal_re, hx₀]
      linarith
    exact Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) hEq
  -- The (real, nonnegative) Dirichlet series of `(log n)^m a(n)` at `x₀`.
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ,
      ∀ m, S m = ∑' k, ‖LSeries.term (LSeries.logMul^[m] a) (x₀ : ℂ) k‖ := ⟨_, fun _ => rfl⟩
  have hsumm : ∀ m, Summable fun k => ‖LSeries.term (LSeries.logMul^[m] a) (x₀ : ℂ) k‖ := by
    intro m
    have h : LSeriesSummable (LSeries.logMul^[m] a) (x₀ : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (by rw [LSeries.abscissaOfAbsConv_logPowMul]; exact hx₀a)
    exact Summable.norm h
  have hLS : ∀ m, LSeries (LSeries.logMul^[m] a) (x₀ : ℂ) = (S m : ℂ) := by
    intro m
    rw [hS m, Complex.ofReal_tsum, LSeries]
    refine tsum_congr fun k => ?_
    exact Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg (logMul_iterate_nonneg ha m k) x₀)
  -- Taylor expansion of `f` at `x₀`, evaluated at `x₀ - δ`.
  have hT : HasSum (fun m : ℕ => (((m.factorial : ℝ)⁻¹ * δ ^ m * S m : ℝ) : ℂ))
      (f ((x₀ - δ : ℝ) : ℂ)) := by
    convert Complex.hasSum_taylorSeries_on_ball (hf.mono hsub) hz using 1
    funext m
    rw [smul_eq_mul, smul_eq_mul, hev.iteratedDeriv_eq m, LSeries_iteratedDeriv m hx₀a, hLS m,
      hzx, neg_pow]
    have h1 : ((-1 : ℂ)) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linear_combination (-((m.factorial : ℂ))⁻¹ * (δ : ℂ) ^ m * (S m : ℂ)) * h1
  have hB : Summable fun m : ℕ => (m.factorial : ℝ)⁻¹ * δ ^ m * S m :=
    Complex.summable_ofReal.mp hT.summable
  -- The nonnegative double series and Tonelli.
  obtain ⟨G, hG⟩ : ∃ G : ℕ × ℕ → ℝ, ∀ p, G p =
      (p.1.factorial : ℝ)⁻¹ * δ ^ p.1 * ‖LSeries.term (LSeries.logMul^[p.1] a) (x₀ : ℂ) p.2‖ :=
    ⟨_, fun _ => rfl⟩
  have hG0 : ∀ p, 0 ≤ G p := by
    intro p
    rw [hG p]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hδpos.le _)) (norm_nonneg _)
  have hGs : Summable G := by
    refine (summable_prod_of_nonneg (f := G) (Pi.le_def.mpr fun p => hG0 p)).mpr
      ⟨fun m => ?_, ?_⟩
    · refine ((hsumm m).mul_left ((m.factorial : ℝ)⁻¹ * δ ^ m)).congr fun k => ?_
      simp only [hG]
    · refine hB.congr fun m => ?_
      simp only [hG]
      rw [tsum_mul_left, hS m]
  have hcol : ∀ k : ℕ, HasSum (fun m : ℕ => G (m, k))
      ‖LSeries.term a ((x₀ - δ : ℝ) : ℂ) k‖ := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have h0 : (fun m : ℕ => G (m, 0)) = fun _ => 0 := by
        funext m
        rw [hG]
        simp
      rw [h0, LSeries.term_zero, norm_zero]
      exact hasSum_zero
    · have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h := (hasSum_pow_div_factorial (δ * Real.log k)).mul_right (‖a k‖ / (k : ℝ) ^ x₀)
      convert h using 1
      · funext m
        rw [hG]
        dsimp only
        rw [LSeries.norm_term_eq]
        simp only [hk, ↓reduceIte]
        rw [norm_logMul_iterate, Complex.ofReal_re, mul_pow]
        ring
      · rw [LSeries.norm_term_eq]
        simp only [hk, ↓reduceIte]
        rw [Complex.ofReal_re, Real.rpow_sub hk', mul_comm δ (Real.log k),
          ← Real.rpow_def_of_pos hk', div_div_eq_mul_div]
        ring
  have hlim : Summable fun k : ℕ => ‖LSeries.term a ((x₀ - δ : ℝ) : ℂ) k‖ := by
    have h2 := ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => G p.swap)
      (Pi.le_def.mpr fun p => hG0 p.swap)).mp hGs.prod_symm).2
    exact h2.congr fun k => (hcol k).tsum_eq
  -- So the series converges absolutely at `c - ε/4 < c`.
  have hsummable : LSeriesSummable a ((x₀ - δ : ℝ) : ℂ) := hlim.of_norm
  have hle := hsummable.abscissaOfAbsConv_le
  rw [hc, Complex.ofReal_re] at hle
  have hle' : c ≤ x₀ - δ := by exact_mod_cast hle
  rw [hx₀, hδ] at hle'
  linarith

/-- Lemma 2.2, "in particular" part, for Dirichlet series with nonnegative coefficients: if the
series converges absolutely somewhere and agrees on its half-plane of absolute convergence with a
function holomorphic on an open set containing every real point `y > θ`, then its abscissa of
absolute convergence is at most `θ`. -/
theorem lseries_abscissa_le_of_regular {a : ℕ → ℂ} (ha : 0 ≤ a)
    (hfin : LSeries.abscissaOfAbsConv a < ⊤) {θ : ℝ} {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hreal : ∀ y : ℝ, θ < y → (y : ℂ) ∈ U)
    (hEq : ∀ s ∈ U, LSeries.abscissaOfAbsConv a < s.re → f s = LSeries a s) :
    LSeries.abscissaOfAbsConv a ≤ θ := by
  by_contra h
  rw [not_le] at h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, LSeries.abscissaOfAbsConv a = c :=
    ⟨_, (EReal.coe_toReal hfin.ne ((EReal.bot_lt_coe θ).trans h).ne').symm⟩
  have hθc : θ < c := by
    rw [hc] at h
    exact_mod_cast h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (c : ℂ) (hreal c hθc)
  refine lseries_singular_at_abscissa ha hc hε (hf.mono hball) ?_
  intro s hs
  refine hEq s (hball hs.1) ?_
  rw [hc]
  exact EReal.coe_lt_coe_iff.mpr hs.2

end

end Farey
