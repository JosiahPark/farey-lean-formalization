import Farey.Density
import Farey.Sobolev

/-!
# F4 · Corollary 7.4 and the applications of Section 1

Statements follow arXiv:2612.25953v1, Section 7.4 and Section 1.

* `corollary_7_4_F`, `corollary_7_4_E`: (7.20), |F(n)| ≪ √n (1 + log n)^{3/2} and
  E(n) ≪ (1 + log n)⁴/n, from the pointwise half of Ng's (7.7), `MertensPointwise`
  (|M(n)| ≪ √n (1 + log n)^{3/2}); Lemma 7.2 and Theorem 7.3 use only its mean-square half
  `WeakMeanSquare mertensReal`.
* `corollary_7_4_liminf`: (7.21), liminf nE(n)/log n ≥ C_F/2, under the hypotheses of
  Theorem 7.3 (the pointwise half of (7.7) is not needed here).
* `fareyW2`: W₂(νₙ, λ), the worst-case Sobolev quadrature error (`fareyW2_isGreatest`), with
  the pointwise bound O(n^{-3/2}(1 + log n)²) (`fareyW2_pointwise`) and the density asymptotic
  (1.3) (`fareyW2_density`); the rank error √(mE(n)) with its pointwise bound
  (`rank_error_pointwise`) and asymptotic (`rank_error_density`); and the interval count (1.4)
  (`interval_count_sq_le`).

The proof of (7.21) follows the paper: retain the terms with ⌊n/d⌋ = j ≤ ℓ in Lemma 2.1, count
the weights by (7.17), ∑_{d≤x} w(d) = x/ζ(3) + O(1), and compare with I_F(ℓ + 1) by (7.12). The
paper takes ℓ = ⌊n^α⌋ and lets α ↑ 1/2; here ℓ = ⌊√n/(1 + log n)⌋, which gives α = 1/2 at once,
and the error ∑_{j≤ℓ} F(j)² is bounded by Theorem 7.1 instead of (7.20).
-/

namespace Farey
noncomputable section

open Finset Filter Topology MeasureTheory ArithmeticFunction

local macro "fsr" : tactic => `(tactic| first | ring1 | (field_simp; ring1) | field_simp)

/-! ### The pointwise bounds (7.20) -/

/-- The pointwise half of Ng's (7.7): |M(n)| ≤ C √n (1 + log n)^{3/2}. Since M(x) = M(⌊x⌋),
this is the paper's bound for real x ≥ 1. -/
def MertensPointwise : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, |mertensReal n| ≤ C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2)

theorem summable_rpow_three_halves : Summable fun a : ℕ => 1 / (a : ℝ) ^ ((3 : ℝ) / 2) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

theorem one_le_one_add_log (n : ℕ) : 1 ≤ 1 + Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.log_nonneg this]

theorem one_add_log_nonneg (n : ℕ) : 0 ≤ 1 + Real.log n :=
  zero_le_one.trans (one_le_one_add_log n)

theorem mul_sqrt_eq_rpow {a : ℝ} (ha : 0 < a) : a * Real.sqrt a = a ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha,
    Real.rpow_one]

theorem rpow_three_halves_sq {y : ℝ} (hy : 0 ≤ y) : (y ^ ((3 : ℝ) / 2)) ^ 2 = y ^ 3 := by
  rw [← Real.rpow_mul_natCast hy, ← Real.rpow_natCast]
  congr 1
  norm_num

/-- |F(n)| ≤ C ζ(3/2) √n (1 + log n)^{3/2} from the pointwise bound for M, by
F(n) = ∑_{a≤n} M(n/a)/a. -/
theorem abs_fareyF_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : ℕ, |mertensReal n| ≤ C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2))
    (n : ℕ) :
    |fareyF n| ≤ C * zetaThreeHalves * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) := by
  have hP0 : 0 ≤ (1 + Real.log n) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (one_add_log_nonneg n) _
  have hterm : ∀ a ∈ Icc 1 n, |(mertens (n / a) : ℝ) / a| ≤
      C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) * (1 / (a : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro a ha
    obtain ⟨h1, -, h3⟩ := nat_div_bounds ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hM := hC (n / a)
    have hq0 : (0 : ℝ) < ((n / a : ℕ) : ℝ) := by exact_mod_cast h3
    have hlog : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log hq0 (by exact_mod_cast Nat.div_le_self n a)
    have hPa : (1 + Real.log ((n / a : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) ≤
        (1 + Real.log n) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (one_add_log_nonneg _) (by linarith) (by norm_num)
    have hsq : Real.sqrt ((n / a : ℕ) : ℝ) ≤ Real.sqrt n / Real.sqrt a := by
      rw [← Real.sqrt_div' _ hapos.le]
      exact Real.sqrt_le_sqrt h1
    have hM' : |(mertens (n / a) : ℝ)| ≤
        C * (Real.sqrt n / Real.sqrt a) * (1 + Real.log n) ^ ((3 : ℝ) / 2) := by
      calc |(mertens (n / a) : ℝ)| = |mertensReal (n / a)| := rfl
        _ ≤ C * Real.sqrt ((n / a : ℕ) : ℝ) * (1 + Real.log ((n / a : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) :=
          hM
        _ ≤ C * (Real.sqrt n / Real.sqrt a) * (1 + Real.log n) ^ ((3 : ℝ) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq hC0) hPa
            (Real.rpow_nonneg (one_add_log_nonneg _) _)
            (mul_nonneg hC0 (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
    have ha0 : (a : ℝ) ≠ 0 := hapos.ne'
    rw [abs_div, abs_of_pos hapos, div_le_iff₀ hapos, ← mul_sqrt_eq_rpow hapos]
    calc |(mertens (n / a) : ℝ)|
        ≤ C * (Real.sqrt n / Real.sqrt a) * (1 + Real.log n) ^ ((3 : ℝ) / 2) := hM'
      _ = C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) * (1 / (a * Real.sqrt a)) * a := by
          fsr
  rw [fareyF]
  calc |∑ a ∈ Icc 1 n, (mertens (n / a) : ℝ) / a|
      ≤ ∑ a ∈ Icc 1 n, |(mertens (n / a) : ℝ) / a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 n,
          C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) * (1 / (a : ℝ) ^ ((3 : ℝ) / 2)) :=
        sum_le_sum hterm
    _ = C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) *
          ∑ a ∈ Icc 1 n, 1 / (a : ℝ) ^ ((3 : ℝ) / 2) := by rw [mul_sum]
    _ ≤ C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) * zetaThreeHalves := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)) hP0)
        exact summable_rpow_three_halves.sum_le_tsum _ (fun a _ => by positivity)
    _ = C * zetaThreeHalves * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) := by ring

/-- (7.20), first half: |F(n)| ≪ √n (1 + log n)^{3/2}. -/
theorem corollary_7_4_F (h : MertensPointwise) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ n : ℕ, |fareyF n| ≤ K * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := h
  exact ⟨C * zetaThreeHalves, mul_nonneg hC0 zetaThreeHalves_nonneg, abs_fareyF_le hC0 hC⟩

theorem fareyF_sq_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n : ℕ, |mertensReal n| ≤ C * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2))
    (n : ℕ) : fareyF n ^ 2 ≤ (C * zetaThreeHalves) ^ 2 * n * (1 + Real.log n) ^ 3 := by
  have h := abs_fareyF_le hC0 hC n
  calc fareyF n ^ 2 = |fareyF n| ^ 2 := (sq_abs _).symm
    _ ≤ (C * zetaThreeHalves * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (C * zetaThreeHalves) ^ 2 * (Real.sqrt n) ^ 2 *
          ((1 + Real.log n) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
    _ = _ := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n), rpow_three_halves_sq (one_add_log_nonneg n)]

/-- Q(n) ≤ K n (1 + log n)⁴ when F(k)² ≤ K k (1 + log k)³. -/
theorem divisorMoment_le_of_sq {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ k : ℕ, fareyF k ^ 2 ≤ K * k * (1 + Real.log k) ^ 3) (n : ℕ) :
    divisorMoment fareyF n ≤ K * n * (1 + Real.log n) ^ 4 := by
  have hL := one_add_log_nonneg n
  have hK3 : 0 ≤ K * n * (1 + Real.log n) ^ 3 :=
    mul_nonneg (mul_nonneg hK (Nat.cast_nonneg n)) (pow_nonneg hL 3)
  have hterm : ∀ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 ≤
      K * n * (1 + Real.log n) ^ 3 * (1 / (d : ℝ)) := by
    intro d hd
    obtain ⟨h1, -, h3⟩ := nat_div_bounds hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hq0 : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast h3
    have hlog : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log hq0 (by exact_mod_cast Nat.div_le_self n d)
    have hL3 : (1 + Real.log ((n / d : ℕ) : ℝ)) ^ 3 ≤ (1 + Real.log n) ^ 3 :=
      pow_le_pow_left₀ (one_add_log_nonneg _) (by linarith) 3
    calc weight d * fareyF (n / d) ^ 2 ≤ 1 * fareyF (n / d) ^ 2 :=
          mul_le_mul_of_nonneg_right (weight_le_one d) (sq_nonneg _)
      _ ≤ K * ((n / d : ℕ) : ℝ) * (1 + Real.log ((n / d : ℕ) : ℝ)) ^ 3 := by
          rw [one_mul]
          exact hF (n / d)
      _ ≤ K * ((n : ℝ) / d) * (1 + Real.log n) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) hL3 (pow_nonneg (one_add_log_nonneg _) 3)
            (mul_nonneg hK (by positivity))
      _ = K * n * (1 + Real.log n) ^ 3 * (1 / (d : ℝ)) := by ring
  calc divisorMoment fareyF n = ∑ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 := rfl
    _ ≤ ∑ d ∈ Icc 1 n, K * n * (1 + Real.log n) ^ 3 * (1 / (d : ℝ)) := sum_le_sum hterm
    _ = K * n * (1 + Real.log n) ^ 3 * harmonicR n := by
        rw [← mul_sum]
        rfl
    _ ≤ K * n * (1 + Real.log n) ^ 3 * (1 + Real.log n) :=
        mul_le_mul_of_nonneg_left (harmonicR_le n) hK3
    _ = K * n * (1 + Real.log n) ^ 4 := by ring

/-- E(n) ≤ Q(n)/n², from 12 m E(n) + 1 = Q(n) and n² ≤ 12 m. -/
theorem nodeEnergy_le_divisorMoment {n : ℕ} (hn : 1 ≤ n) :
    nodeEnergy n ≤ divisorMoment fareyF n / (n : ℝ) ^ 2 := by
  have hQ : divisorMoment fareyF n = 12 * (positiveNodes n).card * nodeEnergy n + 1 := by
    have h := lemma_2_1 n (by omega)
    exact (h.1.trans h.2).symm
  have hb : (n : ℝ) ^ 2 ≤ 12 * (positiveNodes n).card := by
    exact_mod_cast (node_card_bounds n).1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hnpos 2
  have hE0 : 0 ≤ nodeEnergy n := energy_nonneg _ _
  rw [le_div_iff₀ hn0, hQ]
  nlinarith [mul_le_mul_of_nonneg_right hb hE0]

/-- (7.20), second half: E(n) ≪ (1 + log n)⁴/n. -/
theorem corollary_7_4_E (h : MertensPointwise) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → nodeEnergy n ≤ K * (1 + Real.log n) ^ 4 / n := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨(C * zetaThreeHalves) ^ 2, sq_nonneg _, fun n hn => ?_⟩
  have h1 := divisorMoment_le_of_sq (sq_nonneg (C * zetaThreeHalves)) (fareyF_sq_le hC0 hC) n
  have h2 := nodeEnergy_le_divisorMoment hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  calc nodeEnergy n ≤ divisorMoment fareyF n / (n : ℝ) ^ 2 := h2
    _ ≤ (C * zetaThreeHalves) ^ 2 * n * (1 + Real.log n) ^ 4 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = (C * zetaThreeHalves) ^ 2 * (1 + Real.log n) ^ 4 / n := by fsr

/-! ### Weight counts (7.17): ∑_{d≤k} w(d) = k/ζ(3) + O(1) -/

/-- W(k) = ∑_{d ≤ k} w(d). -/
def weightSum (k : ℕ) : ℝ := ∑ d ∈ Icc 1 k, weight d

theorem weightSum_eq (k : ℕ) :
    weightSum k = ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 2 * ((k / a : ℕ) : ℝ) := by
  rw [weightSum]
  have h := sum_weight_mul_real k (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  exact h

theorem abs_moebiusSum_sub_le (k : ℕ) :
    |moebiusSum 3 - ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3| ≤ 2 / ((k : ℝ) + 1) := by
  have ht := tendsto_sum_moebius_div_pow (show 2 ≤ 3 by norm_num)
  have h2 : Tendsto (fun M : ℕ => |∑ a ∈ Icc 1 M, (moebius a : ℝ) / (a : ℝ) ^ 3 -
      ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3|) atTop
      (𝓝 |moebiusSum 3 - ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3|) :=
    (ht.sub_const _).abs
  refine le_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop k] with M hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [icc_one_eq_ioc_zero, icc_one_eq_ioc_zero, ← sum_Ioc_consecutive _ (Nat.zero_le k) hM,
    add_sub_cancel_left]
  calc |∑ a ∈ Ioc k M, (moebius a : ℝ) / (a : ℝ) ^ 3|
      ≤ ∑ a ∈ Ioc k M, |(moebius a : ℝ) / (a : ℝ) ^ 3| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Ioc k M, 1 / ((k : ℝ) + 1) * (1 / (a : ℝ) ^ 2) := by
        refine sum_le_sum fun a ha => ?_
        have hka : k + 1 ≤ a := (mem_Ioc.mp ha).1
        have hka' : (k : ℝ) + 1 ≤ a := by exact_mod_cast hka
        have hapos : (0 : ℝ) < a := by linarith
        refine (abs_moebius_div_pow_le 3 a).trans ?_
        rw [div_mul_div_comm, one_mul]
        apply one_div_le_one_div_of_le (mul_pos hk1 (pow_pos hapos 2))
        have := mul_le_mul_of_nonneg_left hka' (sq_nonneg (a : ℝ))
        nlinarith [this]
    _ = 1 / ((k : ℝ) + 1) * ∑ a ∈ Ioc k M, 1 / (a : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ 1 / ((k : ℝ) + 1) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ a ∈ Ioc k M, 1 / (a : ℝ) ^ 2 ≤ ∑ a ∈ Icc 1 M, 1 / (a : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg
                (fun a ha => by
                  rw [mem_Ioc] at ha
                  rw [mem_Icc]
                  omega)
                (fun _ _ _ => by positivity)
          _ ≤ 2 := sum_Icc_inv_sq_le_two M
    _ = 2 / ((k : ℝ) + 1) := by ring

/-- (7.17) in the form |W(k) − k/ζ(3)| ≤ 4. -/
theorem abs_weightSum_sub_le (k : ℕ) : |weightSum k - k * moebiusSum 3| ≤ 4 := by
  rw [weightSum_eq]
  have htail := abs_moebiusSum_sub_le k
  have e1 : ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 2 * ((k / a : ℕ) : ℝ) =
      ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 2 * (((k / a : ℕ) : ℝ) - k / a) +
        k * ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hapos : (0 : ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
    have ha0 : (a : ℝ) ≠ 0 := hapos.ne'
    fsr
  rw [e1]
  have h1 : |∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 2 * (((k / a : ℕ) : ℝ) - k / a)| ≤ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => ?_).trans
      (sum_Icc_inv_sq_le_two k))
    obtain ⟨h1, h2, -⟩ := nat_div_bounds ha
    rw [abs_mul]
    have hd : |((k / a : ℕ) : ℝ) - k / a| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |(moebius a : ℝ) / (a : ℝ) ^ 2| * |((k / a : ℕ) : ℝ) - k / a| ≤ 1 / (a : ℝ) ^ 2 * 1 :=
          mul_le_mul (abs_moebius_div_pow_le 2 a) hd (abs_nonneg _) (by positivity)
      _ = 1 / (a : ℝ) ^ 2 := mul_one _
  have h2 : |(k : ℝ) * (moebiusSum 3 - ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (k : ℝ) * |moebiusSum 3 - ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3|
        ≤ k * (2 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg k)
      _ ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ hk1]
          linarith
  have e2 : ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 2 * (((k / a : ℕ) : ℝ) - k / a) +
        k * ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3 - k * moebiusSum 3 =
      ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 2 * (((k / a : ℕ) : ℝ) - k / a) -
        (k : ℝ) * (moebiusSum 3 - ∑ a ∈ Icc 1 k, (moebius a : ℝ) / (a : ℝ) ^ 3) := by ring
  rw [e2]
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith

theorem sum_Ioc_weight {a b : ℕ} (hab : a ≤ b) :
    ∑ d ∈ Ioc a b, weight d = weightSum b - weightSum a := by
  rw [weightSum, weightSum, icc_one_eq_ioc_zero, icc_one_eq_ioc_zero,
    ← sum_Ioc_consecutive _ (Nat.zero_le a) hab]
  ring

/-- ∑_{n/(j+1) < d ≤ n/j} w(d) ≥ n/(ζ(3) j(j+1)) − 1/ζ(3) − 8. -/
theorem weightSum_diff_ge {n j : ℕ} (hj : 1 ≤ j) :
    moebiusSum 3 * ((n : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) - (moebiusSum 3 + 8) ≤
      weightSum (n / j) - weightSum (n / (j + 1)) := by
  have hA := (moebiusSum_pos (show 2 ≤ 3 by norm_num)).le
  have h1 := abs_le.mp (abs_weightSum_sub_le (n / j))
  have h2 := abs_le.mp (abs_weightSum_sub_le (n / (j + 1)))
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hq1 : (n : ℝ) / j - 1 ≤ ((n / j : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := n) (show 0 < j by omega)
    have h' : (n : ℝ) < ((n / j : ℕ) : ℝ) * j + j := by exact_mod_cast this
    rw [div_sub_one hjpos.ne', div_le_iff₀ hjpos]
    linarith
  have hq2 : ((n / (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 1) := by
    rw [le_div_iff₀ hj1]
    have := Nat.div_mul_le_self n (j + 1)
    exact_mod_cast this
  have key : (n : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) = (n : ℝ) / j - (n : ℝ) / ((j : ℝ) + 1) := by
    have := hjpos.ne'
    have := hj1.ne'
    fsr
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left hq1 hA, mul_le_mul_of_nonneg_left hq2 hA]

/-! ### Retaining the terms with ⌊n/d⌋ ≤ ℓ -/

theorem mem_fiber_iff {n d j : ℕ} (hj : 1 ≤ j) :
    (d ∈ Icc 1 n ∧ n / d = j) ↔ d ∈ Ioc (n / (j + 1)) (n / j) := by
  rw [mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hd1, -⟩, hq⟩
    constructor
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h := Nat.lt_div_mul_add (a := n) (show 0 < d by omega)
      rw [hq] at h
      calc n < j * d + d := h
        _ = d * (j + 1) := by ring
    · rw [Nat.le_div_iff_mul_le (by omega)]
      have h := Nat.div_mul_le_self n d
      rw [hq] at h
      calc d * j = j * d := Nat.mul_comm d j
        _ ≤ n := h
  · rintro ⟨h1, h2⟩
    have hd1 : 1 ≤ d := lt_of_le_of_lt (Nat.zero_le _) h1
    have hdn : d ≤ n := le_trans h2 (Nat.div_le_self n j)
    refine ⟨⟨hd1, hdn⟩, le_antisymm ?_ ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
      have h3 : n / d < j + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        calc n < d * (j + 1) := h1
          _ = (j + 1) * d := Nat.mul_comm _ _
      exact Nat.lt_succ_iff.mp h3
    · rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.le_div_iff_mul_le (by omega)] at h2
      calc j * d = d * j := Nat.mul_comm _ _
        _ ≤ n := h2

/-- Q(n) ≥ ∑_{j≤ℓ} F(j)² ∑_{n/(j+1) < d ≤ n/j} w(d). -/
theorem divisorMoment_ge (n ℓ : ℕ) :
    ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 * (weightSum (n / j) - weightSum (n / (j + 1))) ≤
      divisorMoment fareyF n := by
  have hmaps : ∀ d ∈ (Icc 1 n).filter (fun d => n / d ∈ Icc 1 ℓ), n / d ∈ Icc 1 ℓ :=
    fun d hd => (mem_filter.mp hd).2
  have hfib := sum_fiberwise_of_maps_to hmaps (fun d => weight d * fareyF (n / d) ^ 2)
  have hsub : ∑ d ∈ (Icc 1 n).filter (fun d => n / d ∈ Icc 1 ℓ), weight d * fareyF (n / d) ^ 2 ≤
      divisorMoment fareyF n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ =>
      mul_nonneg (weight_nonneg d) (sq_nonneg _)
  rw [← hfib] at hsub
  refine le_trans (le_of_eq ?_) hsub
  refine sum_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hfil : ((Icc 1 n).filter (fun d => n / d ∈ Icc 1 ℓ)).filter (fun d => n / d = j) =
      Ioc (n / (j + 1)) (n / j) := by
    ext d
    rw [mem_filter, mem_filter, ← mem_fiber_iff hj1]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rw [h2]
      exact hj
  have hdiv : n / (j + 1) ≤ n / j := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc n / (j + 1) * j ≤ n / (j + 1) * (j + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := Nat.div_mul_le_self n (j + 1)
  rw [hfil, ← sum_Ioc_weight hdiv, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hq : n / d = j := ((mem_fiber_iff hj1).mpr hd).2
  rw [hq]
  ring

/-! ### The integral I_F as a sum over unit cells -/

private lemma cell_integrable (g : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    IntervalIntegrable (momentDensity g) volume (j : ℝ) (↑(j + 1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hl : (j : ℝ) ≤ (↑(j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hc : ContinuousOn (fun t : ℝ => (g j / t) ^ 2) (Set.uIcc (j : ℝ) (↑(j + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hl]
    exact (continuousOn_const.div continuousOn_id (fun t ht => (h.trans_le ht.1).ne')).pow 2
  refine (hc.intervalIntegrable).congr_uIoo ?_
  rw [Set.uIoo_of_le hl]
  intro t ht
  have he : ⌊t⌋₊ = j := (Nat.floor_eq_iff' (by omega : j ≠ 0)).mpr
    ⟨ht.1.le, by simpa using ht.2⟩
  simp [momentDensity, he]

/-- ∫_j^{j+1} (g(⌊t⌋)/t)² dt = g(j)²/(j(j + 1)). -/
theorem integral_cell (g : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ∫ t in (j : ℝ)..(↑(j + 1 : ℕ) : ℝ), momentDensity g t = g j ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have h : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hl : (j : ℝ) ≤ (↑(j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hcongr : ∫ t in (j : ℝ)..(↑(j + 1 : ℕ) : ℝ), momentDensity g t =
      ∫ t in (j : ℝ)..(↑(j + 1 : ℕ) : ℝ), (g j / t) ^ 2 := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [Set.uIoo_of_le hl]
    intro t ht
    have he : ⌊t⌋₊ = j := (Nat.floor_eq_iff' (by omega : j ≠ 0)).mpr
      ⟨ht.1.le, by simpa using ht.2⟩
    simp [momentDensity, he]
  rw [hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (j : ℝ) (↑(j + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => -(g j ^ 2) * t⁻¹) ((g j / x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hl] at hx
    have hx0 : x ≠ 0 := (h.trans_le hx.1).ne'
    have hd := (hasDerivAt_inv hx0).const_mul (-(g j ^ 2))
    convert hd using 1
    rw [div_pow]
    ring
  have hcont : ContinuousOn (fun t : ℝ => (g j / t) ^ 2)
      (Set.uIcc (j : ℝ) (↑(j + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hl]
    exact (continuousOn_const.div continuousOn_id (fun t ht => (h.trans_le ht.1).ne')).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hj0 : (j : ℝ) ≠ 0 := h.ne'
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  fsr

/-- I_F(Y + 1) = ∑_{j≤Y} g(j)²/(j(j + 1)). -/
theorem squareIntegral_eq_sum (g : ℕ → ℝ) (Y : ℕ) :
    squareIntegral g ((Y : ℝ) + 1) = ∑ j ∈ Icc 1 Y, g j ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun j : ℕ => (j : ℝ)) (show 1 ≤ Y + 1 by omega)
    (fun j hj => cell_integrable g hj.1)
  have hset : Ico 1 (Y + 1) = Icc 1 Y := by ext; simp
  rw [hset, Nat.cast_one, Nat.cast_add, Nat.cast_one] at he
  rw [squareIntegral, ← he]
  exact sum_congr rfl fun j hj => integral_cell g (mem_Icc.mp hj).1

/-! ### The lower bound (7.21) -/

/-- The lower bound for nE(n)/log n obtained by retaining ⌊n/d⌋ ≤ ℓ. -/
theorem nE_div_log_ge {CF : ℝ} (hCF0 : 0 ≤ CF)
    (hCF : ∀ Y : ℕ, 1 ≤ Y → discreteMoment fareyF Y ≤ CF * Real.log (2 * Y))
    {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : ℓ ≤ n) :
    nodeRatio n * (moebiusSum 3 * (squareIntegral fareyF ((ℓ : ℝ) + 1) / Real.log n) -
        ((moebiusSum 3 + 8) * ((ℓ : ℝ) ^ 2 * (CF * Real.log (2 * n))) + 1) /
          (n * Real.log n)) ≤
      n * nodeEnergy n / Real.log n := by
  have hA : 0 < moebiusSum 3 := moebiusSum_pos (by norm_num)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos hn1
  have hnL : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) hL
  have hsumF : ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 ≤ (ℓ : ℝ) ^ 2 * (CF * Real.log (2 * n)) := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hℓ1
    · subst h0
      simp
    · have hD := hCF ℓ hℓ1
      have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      have hℓn : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
      have hlog : Real.log (2 * (ℓ : ℝ)) ≤ Real.log (2 * n) :=
        Real.log_le_log (by linarith) (by linarith)
      calc ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 = ∑ j ∈ Icc 1 ℓ, (j : ℝ) ^ 2 * (fareyF j / j) ^ 2 := by
            refine sum_congr rfl fun j hj => ?_
            have : (j : ℝ) ≠ 0 := by
              exact_mod_cast (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega)
            fsr
        _ ≤ ∑ j ∈ Icc 1 ℓ, (ℓ : ℝ) ^ 2 * (fareyF j / j) ^ 2 := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have : (j : ℝ) ≤ ℓ := by exact_mod_cast (mem_Icc.mp hj).2
            exact pow_le_pow_left₀ (Nat.cast_nonneg j) this 2
        _ = (ℓ : ℝ) ^ 2 * discreteMoment fareyF ℓ := by
            rw [discreteMoment, mul_sum]
        _ ≤ (ℓ : ℝ) ^ 2 * (CF * Real.log (2 * n)) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact hD.trans (mul_le_mul_of_nonneg_left hlog hCF0)
  have hQ : moebiusSum 3 * n * squareIntegral fareyF ((ℓ : ℝ) + 1) -
      (moebiusSum 3 + 8) * ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 ≤ divisorMoment fareyF n := by
    have h1 := divisorMoment_ge n ℓ
    have h2 : ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 *
          (moebiusSum 3 * ((n : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) - (moebiusSum 3 + 8)) ≤
        ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 * (weightSum (n / j) - weightSum (n / (j + 1))) :=
      sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (weightSum_diff_ge (mem_Icc.mp hj).1) (sq_nonneg _)
    have h3 : ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 *
          (moebiusSum 3 * ((n : ℝ) / ((j : ℝ) * ((j : ℝ) + 1))) - (moebiusSum 3 + 8)) =
        moebiusSum 3 * n * squareIntegral fareyF ((ℓ : ℝ) + 1) -
          (moebiusSum 3 + 8) * ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 := by
      rw [squareIntegral_eq_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj0 : (j : ℝ) ≠ 0 := by
        exact_mod_cast (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      fsr
    linarith
  have hsc : (moebiusSum 3 + 8) * ∑ j ∈ Icc 1 ℓ, fareyF j ^ 2 ≤
      (moebiusSum 3 + 8) * ((ℓ : ℝ) ^ 2 * (CF * Real.log (2 * n))) :=
    mul_le_mul_of_nonneg_left hsumF (by linarith)
  rw [nE_div_log_eq hn]
  apply mul_le_mul_of_nonneg_left _ (nodeRatio_nonneg n)
  rw [qRat]
  have hL0 : Real.log n ≠ 0 := hL.ne'
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have e1 : moebiusSum 3 * (squareIntegral fareyF ((ℓ : ℝ) + 1) / Real.log n) -
      ((moebiusSum 3 + 8) * ((ℓ : ℝ) ^ 2 * (CF * Real.log (2 * n))) + 1) / (n * Real.log n) =
      (moebiusSum 3 * n * squareIntegral fareyF ((ℓ : ℝ) + 1) -
        (moebiusSum 3 + 8) * ((ℓ : ℝ) ^ 2 * (CF * Real.log (2 * n))) - 1) /
          (n * Real.log n) := by
    fsr
  rw [e1, div_sub_div_same, div_le_div_iff_of_pos_right hnL]
  linarith

/-- ℓ(n) = ⌊√n/(1 + log n)⌋. -/
def ellF (n : ℕ) : ℕ := ⌊Real.sqrt n / (1 + Real.log n)⌋₊

theorem ellF_le_div (n : ℕ) : (ellF n : ℝ) ≤ Real.sqrt n / (1 + Real.log n) :=
  Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (one_add_log_nonneg n))

theorem lt_ellF_add_one (n : ℕ) : Real.sqrt n / (1 + Real.log n) < (ellF n : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem ellF_le_sqrt (n : ℕ) : (ellF n : ℝ) ≤ Real.sqrt n :=
  (ellF_le_div n).trans (div_le_self (Real.sqrt_nonneg _) (one_le_one_add_log n))

theorem ellF_le (n : ℕ) : ellF n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ellF]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.sqrt n ≤ n := by
      have hs : 1 ≤ Real.sqrt n := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt hn1
      calc Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hs
        _ = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    exact_mod_cast (ellF_le_sqrt n).trans h1

theorem ellF_sq_le (n : ℕ) : (ellF n : ℝ) ^ 2 ≤ n / (1 + Real.log n) ^ 2 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (ellF_le_div n) 2
  rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h

theorem tendsto_log_one_add_log_div_log :
    Tendsto (fun n : ℕ => Real.log (1 + Real.log n) / Real.log n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 + Real.log n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) tendsto_log_nat
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h1
  have h3 : Tendsto (fun n : ℕ => (1 + Real.log n) / Real.log n) atTop (𝓝 1) := by
    have := (tendsto_const_div_log 1).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
    have := hn.ne'
    fsr
  have h4 := h2.mul h3
  rw [zero_mul] at h4
  refine h4.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  have h0 : 1 + Real.log n ≠ 0 := (by linarith : (0 : ℝ) < 1 + Real.log n).ne'
  have := hn.ne'
  fsr

theorem tendsto_log_ellF_div_log :
    Tendsto (fun n : ℕ => Real.log ((ellF n : ℝ) + 1) / Real.log n) atTop (𝓝 (1 / 2)) := by
  have hlow : Tendsto (fun n : ℕ => 1 / 2 - Real.log (1 + Real.log n) / Real.log n) atTop
      (𝓝 (1 / 2)) := by
    have := tendsto_log_one_add_log_div_log.const_sub (1 / 2 : ℝ)
    rwa [sub_zero] at this
  have hup : Tendsto (fun n : ℕ => 1 / 2 + Real.log 2 / Real.log n) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_div_log (Real.log 2)).const_add (1 / 2 : ℝ)
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hL1 : (0 : ℝ) < 1 + Real.log n := by linarith
    have hd : 0 < Real.sqrt n / (1 + Real.log n) := div_pos hsq hL1
    have h1 : Real.log (Real.sqrt n / (1 + Real.log n)) ≤ Real.log ((ellF n : ℝ) + 1) :=
      Real.log_le_log hd (lt_ellF_add_one n).le
    rw [Real.log_div hsq.ne' hL1.ne', Real.log_sqrt (by positivity)] at h1
    rw [le_div_iff₀ hL]
    have hL0 := hL.ne'
    have e : (1 / 2 - Real.log (1 + Real.log n) / Real.log n) * Real.log n =
        Real.log n / 2 - Real.log (1 + Real.log n) := by fsr
    rw [e]
    exact h1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hs1 : 1 ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hn1.le
    have hX : (ellF n : ℝ) + 1 ≤ 2 * Real.sqrt n := by
      have := ellF_le_sqrt n
      linarith
    have hXpos : 0 < (ellF n : ℝ) + 1 := by positivity
    have h1 : Real.log ((ellF n : ℝ) + 1) ≤ Real.log (2 * Real.sqrt n) :=
      Real.log_le_log hXpos hX
    rw [Real.log_mul (by norm_num) hsq.ne', Real.log_sqrt (by positivity)] at h1
    rw [div_le_iff₀ hL]
    have hL0 := hL.ne'
    have e : (1 / 2 + Real.log 2 / Real.log n) * Real.log n = Real.log 2 + Real.log n / 2 := by
      fsr
    rw [e]
    linarith

theorem tendsto_ellF_add_one : Tendsto (fun n : ℕ => (ellF n : ℝ) + 1) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => Real.log ((ellF n : ℝ) + 1) / Real.log n * Real.log n) atTop
      atTop := tendsto_log_ellF_div_log.pos_mul_atTop (by norm_num) tendsto_log_nat
  have h2 : Tendsto (fun n : ℕ => Real.log ((ellF n : ℝ) + 1)) atTop atTop := by
    refine h1.congr' ?_
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  refine tendsto_atTop_mono (fun n => ?_) h2
  have hpos : 0 < (ellF n : ℝ) + 1 := by positivity
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem tendsto_err_7_21 (A CF : ℝ) (hA : 0 ≤ A) (hCF : 0 ≤ CF) :
    Tendsto (fun n : ℕ => ((A + 8) * ((ellF n : ℝ) ^ 2 * (CF * Real.log (2 * n))) + 1) /
      (n * Real.log n)) atTop (𝓝 0) := by
  have hb := (tendsto_const_div_log (2 * (A + 8) * CF)).add tendsto_one_div_nlogn
  rw [add_zero] at hb
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hlog2 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
    refine div_nonneg (add_nonneg (mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _)
      (mul_nonneg hCF hlog2))) zero_le_one) (mul_pos (by linarith) hL).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hnL : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) hL
    have hlog2 : Real.log (2 * n) ≤ 2 * Real.log n := by
      have h := Real.log_le_log (by linarith : (0 : ℝ) < 2 * n)
        (by nlinarith : (2 : ℝ) * n ≤ n * n)
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have e : Real.log ((n : ℝ) * n) = 2 * Real.log n := by
        rw [Real.log_mul hn0 hn0]
        ring
      linarith
    have hprod : (ellF n : ℝ) ^ 2 * Real.log (2 * n) ≤ 2 * n := by
      calc (ellF n : ℝ) ^ 2 * Real.log (2 * n) ≤ (n / (1 + Real.log n) ^ 2) * (2 * Real.log n) :=
            mul_le_mul (ellF_sq_le n) hlog2 (Real.log_nonneg (by linarith)) (by positivity)
        _ ≤ 2 * n := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith) 2)]
            nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
              (add_nonneg (add_nonneg zero_le_one hL.le) (sq_nonneg (Real.log n)))]
    calc ((A + 8) * ((ellF n : ℝ) ^ 2 * (CF * Real.log (2 * n))) + 1) / (n * Real.log n)
        ≤ ((A + 8) * (CF * (2 * n)) + 1) / (n * Real.log n) := by
          apply div_le_div_of_nonneg_right _ hnL.le
          have : (A + 8) * ((ellF n : ℝ) ^ 2 * (CF * Real.log (2 * n))) ≤
              (A + 8) * (CF * (2 * n)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            calc (ellF n : ℝ) ^ 2 * (CF * Real.log (2 * n)) =
                CF * ((ellF n : ℝ) ^ 2 * Real.log (2 * n)) := by ring
              _ ≤ CF * (2 * n) := mul_le_mul_of_nonneg_left hprod hCF
          linarith
      _ = 2 * (A + 8) * CF / Real.log n + 1 / (n * Real.log n) := by
          have := hL.ne'
          have : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
          fsr

/-- (7.21): liminf nE(n)/log n ≥ C_F/2, under (7.6) and Ng's (7.7), (7.8). -/
theorem corollary_7_4_liminf {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, fareyConst / 2 - ε < n * nodeEnergy n / Real.log n := by
  obtain ⟨CF, hCF0, hCF⟩ := logMoment_mertens_iff.mp ((weakMeanSquare_iff_logMoment _).mp h77)
  have hA : 0 < moebiusSum 3 := moebiusSum_pos (by norm_num)
  have hX := tendsto_ellF_add_one
  have hSI := (tendsto_fareyIntegral_div_log hC h77 h78).comp hX
  have hmain : Tendsto (fun n : ℕ => squareIntegral fareyF ((ellF n : ℝ) + 1) / Real.log n)
      atTop (𝓝 (kappaF * (1 / 2))) := by
    refine (hSI.mul tendsto_log_ellF_div_log).congr' ?_
    filter_upwards [hX.eventually_gt_atTop 1, tendsto_log_nat.eventually_gt_atTop 0] with n h1 h2
    have h3 : Real.log ((ellF n : ℝ) + 1) ≠ 0 := (Real.log_pos h1).ne'
    have h4 : Real.log n ≠ 0 := h2.ne'
    simp only [Function.comp_apply]
    fsr
  have hL := tendsto_nodeRatio.mul ((hmain.const_mul (moebiusSum 3)).sub
    (tendsto_err_7_21 (moebiusSum 3) CF hA.le hCF0))
  have hval : Real.pi ^ 2 / 36 * (moebiusSum 3 * (kappaF * (1 / 2)) - 0) = fareyConst / 2 := by
    rw [fareyConst_eq, kappaA]
    ring
  rw [hval] at hL
  intro ε hε
  filter_upwards [hL.eventually (lt_mem_nhds (by linarith : fareyConst / 2 - ε < fareyConst / 2)),
    eventually_ge_atTop 2] with n h1 h2
  exact lt_of_lt_of_le h1 (nE_div_log_ge hCF0 hCF h2 (ellF_le n))

/-- Corollary 7.4: (7.20) under the pointwise half of (7.7), and (7.21). -/
theorem corollary_7_4 {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h77' : MertensPointwise)
    (h78 : SpectralApprox uMertens ngPoly) :
    (∃ K : ℝ, 0 ≤ K ∧
      ∀ n : ℕ, |fareyF n| ≤ K * Real.sqrt n * (1 + Real.log n) ^ ((3 : ℝ) / 2)) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → nodeEnergy n ≤ K * (1 + Real.log n) ^ 4 / n) ∧
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, fareyConst / 2 - ε < n * nodeEnergy n / Real.log n) :=
  ⟨corollary_7_4_F h77', corollary_7_4_E h77', corollary_7_4_liminf hC h77 h78⟩

/-! ### Transport, quadrature and rank -/

/-- W₂(νₙ, λ) = (E(n)/m + 1/(3m²))^{1/2}, the least transport cost of (1.1). -/
def fareyW2 (n : ℕ) : ℝ :=
  Real.sqrt (nodeEnergy n / (positiveNodes n).card +
    1 / (3 * ((positiveNodes n).card : ℝ) ^ 2))

theorem fareyW2_nonneg (n : ℕ) : 0 ≤ fareyW2 n := Real.sqrt_nonneg _

/-- (1.2): W₂(νₙ, λ) is the worst-case equal-weight quadrature error on the Sobolev ball. -/
theorem fareyW2_isGreatest {n : ℕ} (hn : 0 < n) :
    IsGreatest {e : ℝ | ∃ f, SobolevBall f ∧ e = |quadError n f|} (fareyW2 n) :=
  sobolev_worst_case n hn

/-- (n³/(3m²)) ≤ 48. -/
theorem cube_div_card_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 / (3 * ((positiveNodes n).card : ℝ) ^ 2) ≤ 48 := by
  have hm := card_pos_of_pos hn
  have hb : (n : ℝ) ^ 2 ≤ 12 * (positiveNodes n).card := by
    exact_mod_cast (node_card_bounds n).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (n : ℝ) ^ 4 ≤ 144 * ((positiveNodes n).card : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) hb 2
    nlinarith [this]
  have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ hn1 (show 3 ≤ 4 by norm_num)
    exact this
  rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hm 2))]
  linarith

/-- W₂² n³ ≤ (12K + 48)(1 + log n)⁴ when E(n) ≤ K (1 + log n)⁴/n. -/
theorem fareyW2_sq_mul_cube_le {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n)
    (hE : nodeEnergy n ≤ K * (1 + Real.log n) ^ 4 / n) :
    (nodeEnergy n / (positiveNodes n).card + 1 / (3 * ((positiveNodes n).card : ℝ) ^ 2)) *
      (n : ℝ) ^ 3 ≤ (12 * K + 48) * (1 + Real.log n) ^ 4 := by
  have hm := card_pos_of_pos hn
  have hb : (n : ℝ) ^ 2 ≤ 12 * (positiveNodes n).card := by
    exact_mod_cast (node_card_bounds n).1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : 0 ≤ nodeEnergy n := energy_nonneg _ _
  have hP : 1 ≤ (1 + Real.log n) ^ 4 := one_le_pow₀ (one_le_one_add_log n)
  have hEn : nodeEnergy n * n ≤ K * (1 + Real.log n) ^ 4 := by
    rwa [le_div_iff₀ hnpos] at hE
  have hr : (n : ℝ) ^ 2 / (positiveNodes n).card ≤ 12 := by
    rw [div_le_iff₀ hm]
    linarith
  have h1 : nodeEnergy n / (positiveNodes n).card * (n : ℝ) ^ 3 ≤ K * (1 + Real.log n) ^ 4 * 12 := by
    have e : nodeEnergy n / (positiveNodes n).card * (n : ℝ) ^ 3 =
        (nodeEnergy n * n) * ((n : ℝ) ^ 2 / (positiveNodes n).card) := by
      have := hm.ne'
      fsr
    rw [e]
    exact mul_le_mul hEn hr (by positivity) (mul_nonneg hK (by positivity))
  have h2 : 1 / (3 * ((positiveNodes n).card : ℝ) ^ 2) * (n : ℝ) ^ 3 ≤ 48 := by
    have := cube_div_card_sq_le hn
    rw [one_div_mul_eq_div]
    exact this
  rw [add_mul]
  nlinarith [h1, h2, hP]

/-- W₂(νₙ, λ) ≪ n^{-3/2} (1 + log n)², from (7.20). -/
theorem fareyW2_pointwise (h : MertensPointwise) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      fareyW2 n * (n * Real.sqrt n) ≤ K * (1 + Real.log n) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := corollary_7_4_E h
  refine ⟨Real.sqrt (12 * K + 48), Real.sqrt_nonneg _, fun n hn => ?_⟩
  have hb := fareyW2_sq_mul_cube_le hK0 hn (hK n hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcube : Real.sqrt ((n : ℝ) ^ 3) = n * Real.sqrt n := by
    rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hn0]
  have hfour : Real.sqrt ((1 + Real.log n) ^ 4) = (1 + Real.log n) ^ 2 := by
    rw [show (1 + Real.log n) ^ 4 = ((1 + Real.log n) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hstuff : 0 ≤ nodeEnergy n / (positiveNodes n).card +
      1 / (3 * ((positiveNodes n).card : ℝ) ^ 2) :=
    add_nonneg (div_nonneg (energy_nonneg _ _) (Nat.cast_nonneg _)) (by positivity)
  calc fareyW2 n * (n * Real.sqrt n)
      = Real.sqrt ((nodeEnergy n / (positiveNodes n).card +
          1 / (3 * ((positiveNodes n).card : ℝ) ^ 2)) * (n : ℝ) ^ 3) := by
        rw [Real.sqrt_mul hstuff, hcube]
        try rfl
    _ ≤ Real.sqrt ((12 * K + 48) * (1 + Real.log n) ^ 4) := Real.sqrt_le_sqrt hb
    _ = Real.sqrt (12 * K + 48) * (1 + Real.log n) ^ 2 := by
        rw [Real.sqrt_mul (by linarith), hfour]

/-- (∑_k |m aₖ − k|²/m)^{1/2} = √(m E(n)) (A2). -/
theorem rank_error_eq {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((∑ k ∈ Icc 1 (positiveNodes n).card,
        (((positiveNodes n).card : ℝ) * node n k - (k : ℝ)) ^ 2) / (positiveNodes n).card) =
      Real.sqrt ((positiveNodes n).card * nodeEnergy n) := by
  rw [rank_error _ (positiveNodes_card_pos n hn)]
  try rfl

/-- √(m E(n)) ≪ √n (1 + log n)², from (7.20). -/
theorem rank_error_pointwise (h : MertensPointwise) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      Real.sqrt ((positiveNodes n).card * nodeEnergy n) ≤
        K * Real.sqrt n * (1 + Real.log n) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := corollary_7_4_E h
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : 0 ≤ nodeEnergy n := energy_nonneg _ _
  have hmn : ((positiveNodes n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (node_card_bounds n).2
  have hEn : nodeEnergy n * n ≤ K * (1 + Real.log n) ^ 4 := by
    have := hK n hn
    rwa [le_div_iff₀ hnpos] at this
  have hb : ((positiveNodes n).card : ℝ) * nodeEnergy n ≤ K * n * (1 + Real.log n) ^ 4 := by
    calc ((positiveNodes n).card : ℝ) * nodeEnergy n ≤ (n : ℝ) ^ 2 * nodeEnergy n :=
          mul_le_mul_of_nonneg_right hmn hE0
      _ = (nodeEnergy n * n) * n := by ring
      _ ≤ K * (1 + Real.log n) ^ 4 * n := mul_le_mul_of_nonneg_right hEn hnpos.le
      _ = K * n * (1 + Real.log n) ^ 4 := by ring
  have hfour : Real.sqrt ((1 + Real.log n) ^ 4) = (1 + Real.log n) ^ 2 := by
    rw [show (1 + Real.log n) ^ 4 = ((1 + Real.log n) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  calc Real.sqrt ((positiveNodes n).card * nodeEnergy n)
      ≤ Real.sqrt (K * n * (1 + Real.log n) ^ 4) := Real.sqrt_le_sqrt hb
    _ = Real.sqrt K * Real.sqrt n * (1 + Real.log n) ^ 2 := by
        rw [Real.sqrt_mul (mul_nonneg hK0 hnpos.le), Real.sqrt_mul hK0, hfour]

/-- (1.3) and the rank asymptotic: outside one set of density zero,
W₂(νₙ, λ) n^{3/2}/√(log n) → π √(C_F/3) and √(m E(n))/√(n log n) → √(3 C_F/π²). -/
theorem fareyW2_density {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    ∃ S : Set ℕ, Tendsto (fun X : ℕ => ((S ∩ Set.Icc 1 X).ncard : ℝ) / X) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => fareyW2 n * (n * Real.sqrt n) / Real.sqrt (Real.log n))
        (atTop ⊓ 𝓟 Sᶜ) (𝓝 (Real.pi * Real.sqrt (fareyConst / 3))) ∧
      Tendsto (fun n : ℕ => Real.sqrt ((positiveNodes n).card * nodeEnergy n) /
          Real.sqrt (n * Real.log n))
        (atTop ⊓ 𝓟 Sᶜ) (𝓝 (Real.sqrt (3 * fareyConst / Real.pi ^ 2))) := by
  obtain ⟨S, hS, hlim⟩ := theorem_7_3_exceptional hC h77 h78
  refine ⟨S, hS, ?_, ?_⟩
  · have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (positiveNodes n).card) atTop
        (𝓝 (Real.pi ^ 2 / 3)) := by
      have h := tendsto_nodeRatio.const_mul 12
      rw [show 12 * (Real.pi ^ 2 / 36) = Real.pi ^ 2 / 3 by ring] at h
      refine h.congr fun n => ?_
      rw [nodeRatio]
      ring
    have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ 3 / (3 * ((positiveNodes n).card : ℝ) ^ 2) /
        Real.log n) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (tendsto_const_div_log 48)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn))
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
        exact div_le_div_of_nonneg_right (cube_div_card_sq_le (by omega)) hL.le
    have hF : atTop ⊓ 𝓟 Sᶜ ≤ atTop := inf_le_left
    have hsq := (hlim.mul (hr.mono_left hF)).add (hsmall.mono_left hF)
    rw [add_zero] at hsq
    have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq
    have hval : Real.sqrt (fareyConst * (Real.pi ^ 2 / 3)) =
        Real.pi * Real.sqrt (fareyConst / 3) := by
      rw [show fareyConst * (Real.pi ^ 2 / 3) = Real.pi ^ 2 * (fareyConst / 3) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
    rw [hval] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [(eventually_ge_atTop 2).filter_mono hF] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hm := card_pos_of_pos (show 1 ≤ n by omega)
    have hstuff : 0 ≤ nodeEnergy n / (positiveNodes n).card +
        1 / (3 * ((positiveNodes n).card : ℝ) ^ 2) :=
      add_nonneg (div_nonneg (energy_nonneg _ _) (Nat.cast_nonneg _)) (by positivity)
    have hcube : Real.sqrt ((n : ℝ) ^ 3) = n * Real.sqrt n := by
      rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hnpos.le]
    have e : n * nodeEnergy n / Real.log n * ((n : ℝ) ^ 2 / (positiveNodes n).card) +
        (n : ℝ) ^ 3 / (3 * ((positiveNodes n).card : ℝ) ^ 2) / Real.log n =
        (nodeEnergy n / (positiveNodes n).card + 1 / (3 * ((positiveNodes n).card : ℝ) ^ 2)) *
          (n : ℝ) ^ 3 / Real.log n := by
      have := hL.ne'
      have := hm.ne'
      fsr
    simp only [Function.comp_apply]
    rw [e, Real.sqrt_div' _ hL.le, Real.sqrt_mul hstuff, hcube]
    try rfl
  · have hr : Tendsto (fun n : ℕ => ((positiveNodes n).card : ℝ) / (n : ℝ) ^ 2) atTop
        (𝓝 (3 / Real.pi ^ 2)) := tendsto_card_positiveNodes
    have hF : atTop ⊓ 𝓟 Sᶜ ≤ atTop := inf_le_left
    have hq := hlim.mul (hr.mono_left hF)
    have hsqrt := (Real.continuous_sqrt.tendsto _).comp hq
    rw [show fareyConst * (3 / Real.pi ^ 2) = 3 * fareyConst / Real.pi ^ 2 by ring] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [(eventually_ge_atTop 2).filter_mono hF] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hnL : 0 < (n : ℝ) * Real.log n := mul_pos (by linarith) hL
    have e : n * nodeEnergy n / Real.log n * (((positiveNodes n).card : ℝ) / (n : ℝ) ^ 2) =
        ((positiveNodes n).card * nodeEnergy n) / (n * Real.log n) := by
      have := hL.ne'
      have : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
      fsr
    simp only [Function.comp_apply]
    rw [e, Real.sqrt_div' _ hnL.le]

/-! ### Distribution in shrinking intervals (1.4) -/

theorem intervalIntegrable_of_bdd_on {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ x ∈ Set.Icc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact hC x ⟨hx.1.le, hx.2⟩

theorem measurable_discrepancy (n : ℕ) : Measurable (discrepancy n) := by
  unfold discrepancy
  exact ((measurable_countBelow n).sub (measurable_id.const_mul _)).add_const _

theorem abs_discrepancy_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |discrepancy n x| ≤ (positiveNodes n).card + 1 := by
  have h1 := countBelow_le n x
  have h0 : (0 : ℝ) ≤ countBelow n x := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (positiveNodes n).card := Nat.cast_nonneg _
  have hx0 := hx.1
  have hx1 := hx.2
  have h2 : 0 ≤ ((positiveNodes n).card : ℝ) * x := mul_nonneg hm hx0
  have h3 : ((positiveNodes n).card : ℝ) * x ≤ (positiveNodes n).card := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 hm]
  unfold discrepancy
  rw [abs_le]
  constructor <;> linarith

/-- (1.4): ∫₀^{1−h} |Nₙ(x + h) − Nₙ(x) − m h|² dx ≤ 4 m E(n) + 1/3 for 0 ≤ h ≤ 1. -/
theorem interval_count_sq_le {n : ℕ} (hn : 0 < n) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ x in (0 : ℝ)..(1 - h),
        (((countBelow n (x + h) : ℝ) - countBelow n x) - (positiveNodes n).card * h) ^ 2 ≤
      4 * ((positiveNodes n).card * nodeEnergy n) + 1 / 3 := by
  set D := discrepancy n with hDdef
  set B : ℝ := (positiveNodes n).card + 1 with hB
  have hDm : Measurable D := measurable_discrepancy n
  have hDb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |D x| ≤ B := fun x hx => abs_discrepancy_le n hx
  have h1h : (0 : ℝ) ≤ 1 - h := by linarith
  have hmem1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 - h), x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hmem2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 - h), x + h ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsqb : ∀ {y : ℝ}, |y| ≤ B → |y ^ 2| ≤ B ^ 2 := fun {y} hy => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have e : ∀ x, ((countBelow n (x + h) : ℝ) - countBelow n x) - (positiveNodes n).card * h =
      D (x + h) - D x := by
    intro x
    simp only [hDdef, discrepancy]
    ring
  have hshift : Measurable fun x => D (x + h) := hDm.comp (measurable_id.add_const h)
  have hm1 : Measurable fun x => (D (x + h) - D x) ^ 2 := (hshift.sub hDm).pow_const 2
  have hm2 : Measurable fun x => D (x + h) ^ 2 := hshift.pow_const 2
  have hm3 : Measurable fun x => D x ^ 2 := hDm.pow_const 2
  have hi1 : IntervalIntegrable (fun x => (D (x + h) - D x) ^ 2) volume 0 (1 - h) := by
    refine intervalIntegrable_of_bdd_on hm1 h1h (C := (2 * B) ^ 2) fun x hx => ?_
    have ha := abs_le.mp (hDb _ (hmem2 x hx))
    have hb := abs_le.mp (hDb _ (hmem1 x hx))
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hi2 : IntervalIntegrable (fun x => D (x + h) ^ 2) volume 0 (1 - h) :=
    intervalIntegrable_of_bdd_on hm2 h1h fun x hx => hsqb (hDb _ (hmem2 x hx))
  have hi3 : IntervalIntegrable (fun x => D x ^ 2) volume 0 (1 - h) :=
    intervalIntegrable_of_bdd_on hm3 h1h fun x hx => hsqb (hDb _ (hmem1 x hx))
  have hi4 : IntervalIntegrable (fun x => D x ^ 2) volume 0 1 :=
    intervalIntegrable_of_bdd_on hm3 zero_le_one fun x hx => hsqb (hDb _ hx)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun x => D x ^ 2 :=
    Filter.Eventually.of_forall fun x => sq_nonneg (D x)
  have hA : ∫ x in (0 : ℝ)..(1 - h), D (x + h) ^ 2 ≤ ∫ x in (0 : ℝ)..1, D x ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun x => D x ^ 2) h, zero_add, sub_add_cancel]
    exact intervalIntegral.integral_mono_interval h0 h1 le_rfl hnn hi4
  have hB' : ∫ x in (0 : ℝ)..(1 - h), D x ^ 2 ≤ ∫ x in (0 : ℝ)..1, D x ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl h1h (by linarith) hnn hi4
  have hint := integral_discrepancy_sq n hn
  calc ∫ x in (0 : ℝ)..(1 - h),
        (((countBelow n (x + h) : ℝ) - countBelow n x) - (positiveNodes n).card * h) ^ 2
      = ∫ x in (0 : ℝ)..(1 - h), (D (x + h) - D x) ^ 2 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [e x]
    _ ≤ ∫ x in (0 : ℝ)..(1 - h), (2 * D (x + h) ^ 2 + 2 * D x ^ 2) := by
        refine intervalIntegral.integral_mono_on h1h hi1 ((hi2.const_mul 2).add (hi3.const_mul 2))
          fun x _ => ?_
        nlinarith [sq_nonneg (D (x + h) + D x)]
    _ = 2 * (∫ x in (0 : ℝ)..(1 - h), D (x + h) ^ 2) +
          2 * ∫ x in (0 : ℝ)..(1 - h), D x ^ 2 := by
        rw [intervalIntegral.integral_add (hi2.const_mul 2) (hi3.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        try rfl
    _ ≤ 2 * (∫ x in (0 : ℝ)..1, D x ^ 2) + 2 * ∫ x in (0 : ℝ)..1, D x ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hB' (by norm_num : (0 : ℝ) ≤ 2))
    _ = 4 * ∫ x in (0 : ℝ)..1, D x ^ 2 := by ring
    _ = 4 * ((positiveNodes n).card * nodeEnergy n) + 1 / 3 := by
        have hint' : ∫ x in (0 : ℝ)..1, D x ^ 2 =
            (positiveNodes n).card * nodeEnergy n + 1 / 12 := hint
        rw [hint']
        ring

end
end Farey
