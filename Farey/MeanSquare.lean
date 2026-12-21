import Farey.Parseval
import Mathlib.Analysis.PSeries

/-!
# Weak Mertens and the dyadic Farey bound (Theorem 7.1)

Work first with the finite norm squared D(g,Y) = ∑ (g(j)/j)².
Grouping by the quotient handles both convolution and divisor sums.
-/

namespace Farey
noncomputable section
open Finset ArithmeticFunction

def discreteMoment (g : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 Y, (g j / j) ^ 2

def mertensReal (n : ℕ) : ℝ := mertens n

def LogMoment (g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, 1 ≤ Y → discreteMoment g Y ≤ C * Real.log (2 * Y)

private lemma moment_nonneg (g : ℕ → ℝ) (Y : ℕ) : 0 ≤ discreteMoment g Y :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Möbius inversion for the scaled convolution defining F. -/
theorem mertens_inverse (N : ℕ) :
    mertensReal N = ∑ a ∈ Icc 1 N, (moebius a : ℝ) * fareyF (N / a) / a := by
  have hdiv (k : ℕ) : ∑ a ∈ k.divisors, moebius a =
      (if k = 1 then (1 : ℤ) else 0) := by
    rw [← mul_coe_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  symm
  calc
    _ = ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
        if a ∣ k then (moebius a : ℝ) * (mertens (N / k) : ℝ) / k else 0 := by
      refine sum_congr rfl fun a ha => ?_
      have ha1 : 0 < a := (mem_Icc.mp ha).1
      rw [← sum_filter, sum_multiples N a ha1, fareyF, mul_sum, sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [mul_comm b a, ← Nat.div_div_eq_div_mul, Nat.cast_mul]
      ring
    _ = ∑ k ∈ Icc 1 N, if k = 1 then mertensReal N else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      have e : (Icc 1 N).filter (fun a => a ∣ k) = k.divisors := by
        ext a
        rw [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
          ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hk1, (Nat.le_of_dvd hk1 h.1).trans hk2⟩,h.1⟩⟩
      rw [← sum_filter, e, ← sum_div, ← sum_mul, ← Int.cast_sum, hdiv]
      by_cases h : k = 1 <;> simp [h, mertensReal]
    _ = mertensReal N := by
      cases N with
      | zero => simp [mertensReal, mertens]
      | succ N => simp

private lemma fiber_size {a : ℕ} (ha : 0 < a) (Y j : ℕ) :
    ((Icc a Y).filter fun n => n / a = j).card ≤ a := by
  have h : ((Icc a Y).filter fun n => n / a = j) ⊆ Ico (j*a) (j*a+a) := by
    intro n hn
    have e := (mem_filter.mp hn).2
    rw [mem_Ico, ← Nat.succ_mul, ← Nat.le_div_iff_mul_le ha, ← Nat.div_lt_iff_lt_mul ha]
    omega
  exact (card_le_card h).trans (by simp)

private lemma quotient_mem {a Y n : ℕ} (ha : 0 < a) (hn : n ∈ Icc a Y) :
    n / a ∈ Icc 1 Y := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr (by simpa),
    (Nat.div_le_self n a).trans h2⟩

/-- A dilation by a costs at most 1/a in the squared norm. -/
theorem dilation_moment (g : ℕ → ℝ) (Y : ℕ) {a : ℕ} (ha : 0 < a) :
    (∑ n ∈ Icc a Y, (g (n / a) / n) ^ 2) ≤ discreteMoment g Y / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [discreteMoment, sum_div, ← sum_fiberwise_of_maps_to (g := fun n => n / a)
    (t := Icc 1 Y) (fun n hn => quotient_mem ha hn)]
  refine sum_le_sum fun j hj => ?_
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from (mem_Icc.mp hj).1)
  calc
    _ ≤ ∑ _n ∈ (Icc a Y).filter (fun n => n / a = j), (g j / ((j : ℝ) * a)) ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      have e := (mem_filter.mp hn).2
      have hn' : (j : ℝ) * a ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le ha).mp e.ge
      rw [e, div_pow, div_pow]
      gcongr
    _ ≤ (a : ℝ) * (g j / ((j : ℝ) * a)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_size ha Y j) (sq_nonneg _)
    _ = _ := by field_simp

private def coeff (a : ℕ) : ℝ := 1 / (a : ℝ) ^ (3 / 2 : ℝ)

private lemma coeff_pos {a : ℕ} (ha : 0 < a) : 0 < coeff a := by
  unfold coeff
  positivity

private lemma coeff_sq {a : ℕ} (ha : 0 < a) :
    coeff a * ((a : ℝ) * coeff a) = 1 / (a : ℝ)^2 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [mul_left_comm, ← sq, coeff, div_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

private lemma triangular (Y : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 Y, ∑ a ∈ Icc 1 n, f n a) =
      ∑ a ∈ Icc 1 Y, ∑ n ∈ Icc a Y, f n a := by
  calc
    _ = ∑ n ∈ Icc 1 Y, ∑ a ∈ Icc 1 Y, if a ≤ n then f n a else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter]
      have := mem_Icc.mp hn
      exact sum_congr (by ext; simp; omega) (fun _ _ => rfl)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter]
      have := mem_Icc.mp ha
      exact sum_congr (by ext; simp; omega) (fun _ _ => rfl)

/-- Transfer the logarithmic estimate through any convolution dominated by 1/a. -/
theorem logMoment_transfer {f g : ℕ → ℝ} (b : ℕ → ℝ) (hb : ∀ a, |b a| ≤ 1)
    (h : ∀ n, f n = ∑ a ∈ Icc 1 n, b a * g (n/a) / a) (hg : LogMoment g) :
    LogMoment f := by
  obtain ⟨C,hC,hg⟩ := hg
  let Z := ∑' a, coeff a
  have hz : Summable coeff := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => by unfold coeff; positivity)
  have hu (k : ℕ) : ∑ a ∈ Icc 1 k, coeff a ≤ Z :=
    hz.sum_le_tsum _ (fun i _ => by unfold coeff; positivity)
  let H := fun n a : ℕ => ((a : ℝ) * coeff a) * (g (n/a) / n)^2
  have hH (n a : ℕ) : 0 ≤ H n a := by unfold H coeff; positivity
  have hp (n : ℕ) : (f n / n)^2 ≤ Z * ∑ a ∈ Icc 1 n, H n a := by
    rw [h, sum_div]
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc 1 n)
      (f := coeff) (g := H n) (fun a ha => (coeff_pos (mem_Icc.mp ha).1).le)
      (fun a _ => hH n a) ?_) (mul_le_mul_of_nonneg_right (hu n) (sum_nonneg fun a _ => hH n a))
    intro a ha
    unfold H
    rw [← mul_assoc, coeff_sq (mem_Icc.mp ha).1]
    have hb' : (b a)^2 ≤ 1 := by nlinarith [sq_abs (b a), hb a, abs_nonneg (b a)]
    calc
      _ = (b a)^2 * (1 / (a : ℝ)^2 * (g (n / a) / n)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hb'
  refine ⟨Z * (Z * C), by positivity, fun Y hY => ?_⟩
  calc
    discreteMoment f Y ≤ ∑ n ∈ Icc 1 Y, Z * ∑ a ∈ Icc 1 n, H n a :=
      sum_le_sum fun n _ => hp n
    _ = Z * ∑ a ∈ Icc 1 Y, ∑ n ∈ Icc a Y, H n a := by rw [← mul_sum, triangular]
    _ ≤ Z * ∑ a ∈ Icc 1 Y, coeff a * discreteMoment g Y := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => ?_) hZ
      have ha1 : 0 < a := (mem_Icc.mp ha).1
      have hc := coeff_pos ha1
      unfold H
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (dilation_moment g Y ha1)
        (show 0 ≤ (a : ℝ) * coeff a by positivity)).trans ?_
      exact le_of_eq (by field_simp)
    _ ≤ Z * (Z * (C * Real.log (2 * Y))) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hu Y) (hg Y hY) (moment_nonneg g Y) hZ) hZ
    _ = _ := by ring

theorem logMoment_mertens_iff : LogMoment mertensReal ↔ LogMoment fareyF := by
  constructor
  · exact logMoment_transfer (fun _ => 1) (by simp) (fun n => by simp [fareyF, mertensReal])
  · exact logMoment_transfer (fun a => moebius a)
      (fun a => by exact_mod_cast (abs_moebius_le_one (n := a))) mertens_inverse

end
end Farey
