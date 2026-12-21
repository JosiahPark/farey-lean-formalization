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
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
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

/-! ### The two divisor estimates -/

def divisorMoment (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, weight d * g (n/d)^2

private lemma weight_pos (d : ℕ) : 0 < weight d :=
  lt_of_lt_of_le (by positivity) (inv_zeta_two_le_weight d)

private lemma divisor_nonneg (g : ℕ → ℝ) (n : ℕ) : 0 ≤ divisorMoment g n :=
  sum_nonneg fun d _ => mul_nonneg (weight_pos d).le (sq_nonneg _)

/-- Group first by d and then by the quotient j. Each fiber has at most d members. -/
theorem divisor_average_upper (g : ℕ → ℝ) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, divisorMoment g n ≤ (Y : ℝ)^2 * discreteMoment g Y := by
  let B := fun j d : ℕ => if j*d ≤ Y then (d : ℝ) * g j ^ 2 else 0
  calc
    _ = ∑ d ∈ Icc 1 Y, ∑ n ∈ Icc d Y, weight d * g (n/d)^2 :=
      triangular Y (fun n d => weight d * g (n/d)^2)
    _ ≤ ∑ d ∈ Icc 1 Y, ∑ j ∈ Icc 1 Y, B j d := by
      refine sum_le_sum fun d hd => ?_
      have hd1 : 0 < d := (mem_Icc.mp hd).1
      rw [← sum_fiberwise_of_maps_to' (g := fun n => n / d) (t := Icc 1 Y)
        (fun n hn => quotient_mem hd1 hn) (fun j => weight d * g j ^ 2)]
      refine sum_le_sum fun j hj => ?_
      unfold B
      split_ifs with h
      · rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (mul_le_of_le_one_right (by positivity) (weight_le_one d)).trans
          (by exact_mod_cast fiber_size hd1 Y j)
      · apply le_of_eq
        refine sum_eq_zero fun n hn => ?_
        obtain ⟨hn,e⟩ := mem_filter.mp hn
        exact (h (((Nat.le_div_iff_mul_le hd1).mp e.ge).trans (mem_Icc.mp hn).2)).elim
    _ = ∑ j ∈ Icc 1 Y, ∑ d ∈ Icc 1 Y, B j d := sum_comm
    _ ≤ _ := by
      rw [discreteMoment, mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hj1 : 0 < j := (mem_Icc.mp hj).1
      have hj' : (0 : ℝ) < j := by exact_mod_cast hj1
      have e : (Icc 1 Y).filter (fun d => j*d ≤ Y) = Icc 1 (Y/j) := by
        ext d
        rw [mem_filter, mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hj1, mul_comm j]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, le_trans
          ((Nat.le_div_iff_mul_le hj1).mpr h.2) (Nat.div_le_self Y j)⟩,h.2⟩⟩
      unfold B
      rw [← sum_filter, e]
      calc
        _ ≤ ∑ _d ∈ Icc 1 (Y/j), ((Y/j : ℕ) : ℝ) * g j ^ 2 :=
          sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (mem_Icc.mp hd).2) (sq_nonneg _)
        _ = ((Y/j : ℕ) : ℝ)^2 * g j ^ 2 := by simp [nsmul_eq_mul, sq, mul_assoc]
        _ ≤ ((Y : ℝ)/j)^2 * g j ^ 2 := by
          have hu : ((Y/j : ℕ) : ℝ) ≤ (Y : ℝ)/j :=
            (le_div_iff₀ hj').mpr (by exact_mod_cast Nat.div_mul_le_self Y j)
          gcongr
        _ = _ := by ring

private lemma fiber_lower {n j : ℕ} (hj : 0 < j) (hn : 4*j^2 ≤ n) :
    (n : ℝ) ≤ 4 * (j : ℝ)^2 *
      (((Icc 1 n).filter fun d => n / d = j).card : ℝ) := by
  have sub : Ioc (n/(j+1)) (n/j) ⊆ (Icc 1 n).filter (fun d => n / d = j) := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    have hd1 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1,h2.trans (Nat.div_le_self _ _)⟩, ?_⟩
    have h3 : j ≤ n/d := (Nat.le_div_iff_mul_le hd1).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hj).mp h2)
    have h4 : n/d < j+1 := (Nat.div_lt_iff_lt_mul hd1).mpr
      (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp h1)
    omega
  have hcard := card_le_card sub
  rw [Nat.card_Ioc] at hcard
  have h1 := Nat.div_mul_le_self n (j+1)
  have h2 : n < (n/j+1)*j := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)
  have h3 : n ≤ ((Icc 1 n).filter fun d => n / d = j).card * (j*(j+1)) + j*(j+1) := by
    have ha : n/j ≤ ((Icc 1 n).filter fun d => n / d = j).card + n/(j+1) := by omega
    nlinarith [Nat.mul_le_mul_right (j*(j+1)) ha, Nat.mul_le_mul_right j h1,
      Nat.mul_le_mul_right (j+1) h2.le]
  have h4 : j*(j+1) ≤ 2*j^2 := by nlinarith
  have h5 : n ≤ 4*j^2*((Icc 1 n).filter fun d => n / d = j).card := by
    nlinarith [Nat.mul_le_mul_left ((Icc 1 n).filter fun d => n / d = j).card h4]
  exact_mod_cast h5

/-- Lower estimate with no rounding exception once n ≥ 4Y². -/
theorem divisor_pointwise_lower (g : ℕ → ℝ) (Y n : ℕ) (hn : 4*Y^2 ≤ n) :
    6 / Real.pi ^ 2 * n * discreteMoment g Y ≤ 4 * divisorMoment g n := by
  have hYn : Y ≤ n := by nlinarith
  have hmap : ∀ d ∈ Icc 1 n, n / d ∈ Icc 1 n := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le h1).mpr (by simpa),Nat.div_le_self n d⟩
  unfold divisorMoment
  rw [← sum_fiberwise_of_maps_to (g := fun d => n/d) hmap, mul_sum, discreteMoment, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Icc 1 Y)
    (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hYn⟩)
    (fun j _ _ => mul_nonneg (by norm_num) (sum_nonneg fun d _ =>
      mul_nonneg (weight_pos d).le (sq_nonneg _))))
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj1)
  let S := (Icc 1 n).filter fun d => n/d = j
  have hlow : (n : ℝ) ≤ 4 * (j : ℝ)^2 * S.card := fiber_lower hj1 (by nlinarith)
  calc
    _ ≤ 6 / Real.pi^2 * (4 * (j : ℝ)^2 * S.card) * (g j / j)^2 := by gcongr
    _ = 4 * ∑ _d ∈ S, 6 / Real.pi^2 * g j ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun d hd => ?_) (by norm_num)
      rw [(mem_filter.mp hd).2]
      exact mul_le_mul_of_nonneg_right (inv_zeta_two_le_weight d) (sq_nonneg _)

/-! ### Node cardinality via denominator multiplicities -/

private lemma grid_count {m n : ℕ} (hm : m ≤ n) :
    ∑ q ∈ positiveNodes n, m / q.den = ∑ d ∈ Icc 1 m, d := by
  calc
    _ = ∑ q ∈ positiveNodes n, ∑ d ∈ Icc 1 m, if q.den ∣ d then 1 else 0 := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter, sum_multiples m q.den q.den_pos (fun _ => (1 : ℕ))]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      rw [← sum_filter]
      have e := grid_reindex n d h1 (h2.trans hm) (fun _ => 1)
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at e
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      exact_mod_cast e.symm

private lemma grid_twice (n : ℕ) : (∑ d ∈ Icc 1 n, d) * 2 = n*(n+1) := by
  have he : range (n+1) = insert 0 (Icc 1 n) := by ext; simp; omega
  have h := sum_range_id_mul_two (n+1)
  rw [he, sum_insert (by simp), zero_add, Nat.add_sub_cancel, mul_comm (n+1)] at h
  exact h

/-- Counting the grids up to n and up to n/4 yields a quadratic lower bound. -/
theorem node_card_bounds (n : ℕ) :
    n^2 ≤ 12 * (positiveNodes n).card ∧ (positiveNodes n).card ≤ n^2 := by
  let m := n/4
  have hm : m ≤ n := Nat.div_le_self _ _
  have hsmall : ∑ d ∈ Icc 1 m, d ≤ m^2 := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 m, m := sum_le_sum fun d hd => (mem_Icc.mp hd).2
      _ = _ := by simp [sq]
  have hcount : (∑ d ∈ Icc 1 n, d) ≤ 4 * (∑ d ∈ Icc 1 m, d) + 3 * (positiveNodes n).card := by
    have h3 : 3 * (positiveNodes n).card = ∑ _q ∈ positiveNodes n, (3 : ℕ) := by
      simp [mul_comm]
    rw [← grid_count (le_refl n), ← grid_count hm, mul_sum, h3, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have he : m / q.den = (n / q.den) / 4 := by
      unfold m
      rw [Nat.div_div_eq_div_mul, mul_comm 4, ← Nat.div_div_eq_div_mul]
    rw [he]
    omega
  have hup : (positiveNodes n).card ≤ ∑ d ∈ Icc 1 n, d := by
    rw [← grid_count (le_refl n)]
    calc
      _ = ∑ _q ∈ positiveNodes n, 1 := by simp
      _ ≤ _ := sum_le_sum fun q hq => (Nat.le_div_iff_mul_le q.den_pos).mpr
        (by simpa using ((mem_positiveNodes n q).mp hq).2.2)
  have h4 : 4*m ≤ n := by unfold m; omega
  have ht := grid_twice n
  constructor
  · nlinarith [Nat.pow_le_pow_left h4 2]
  · nlinarith [Nat.le_mul_self n]

/-! ### Passage to the dyadic sum of discrepancies -/

def nodeEnergy (n : ℕ) : ℝ := energy (positiveNodes n).card (node n)

def DyadicFareyBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (∑ n ∈ Ioc N (2*N), nodeEnergy n) ≤ C * Real.log (2 * N)

private lemma log2_lower {N : ℕ} (hN : 1 ≤ N) : Real.log 2 ≤ Real.log (2 * N) := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.log_le_log (by norm_num) (by linarith)

private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma dyadic_compare (N : ℕ) :
    (N : ℝ)^2 * (∑ n ∈ Ioc N (2*N), nodeEnergy n) ≤
      (∑ n ∈ Ioc N (2*N), divisorMoment fareyF n) ∧
    (∑ n ∈ Ioc N (2*N), divisorMoment fareyF n) ≤
      48 * (N : ℝ)^2 * (∑ n ∈ Ioc N (2*N), nodeEnergy n) + N := by
  have e (n : ℕ) (hn : n ∈ Ioc N (2*N)) :
      divisorMoment fareyF n = 12 * (positiveNodes n).card * nodeEnergy n + 1 := by
    have h := lemma_2_1 n (by have := mem_Ioc.mp hn; omega)
    exact (h.1.trans h.2).symm
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [e n hn]
    have h1 : (N : ℝ)^2 ≤ 12 * (positiveNodes n).card := by
      exact_mod_cast (Nat.pow_le_pow_left (mem_Ioc.mp hn).1.le 2).trans (node_card_bounds n).1
    exact le_trans (mul_le_mul_of_nonneg_right h1 (energy_nonneg _ _)) (by linarith)
  · have e1 : (N : ℝ) = ∑ _n ∈ Ioc N (2*N), (1 : ℝ) := by
      simp [show 2*N - N = N by omega]
    rw [mul_sum]
    conv_rhs => rhs; rw [e1]
    rw [← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    rw [e n hn]
    have h2 : ((positiveNodes n).card : ℝ) ≤ (2 * (N : ℝ))^2 := by
      exact_mod_cast (node_card_bounds n).2.trans (Nat.pow_le_pow_left (mem_Ioc.mp hn).2 2)
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith : 12 *
      ((positiveNodes n).card : ℝ) ≤ 48 * (N : ℝ)^2) (energy_nonneg _ _)) _

theorem dyadic_of_logMoment (h : LogMoment fareyF) : DyadicFareyBound := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨8*C, by positivity, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hlog : Real.log (2 * ((2*N : ℕ) : ℝ)) ≤ 2 * Real.log (2 * N) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [log2_lower hN]
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ)^2 by positivity)
  calc
    _ ≤ _ := (dyadic_compare N).1
    _ ≤ ∑ n ∈ Icc 1 (2*N), divisorMoment fareyF n := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => divisor_nonneg _ n)
      intro n hn
      have := mem_Ioc.mp hn
      rw [mem_Icc]
      omega
    _ ≤ _ := divisor_average_upper fareyF (2*N)
    _ ≤ ((2*N : ℕ) : ℝ)^2 * (C * (2 * Real.log (2 * N))) :=
      mul_le_mul_of_nonneg_left ((h _ (by omega)).trans (mul_le_mul_of_nonneg_left hlog hC))
        (sq_nonneg _)
    _ = _ := by push_cast; ring

theorem logMoment_of_dyadic (h : DyadicFareyBound) : LogMoment fareyF := by
  obtain ⟨C,hC,h⟩ := h
  let w := 6 / Real.pi^2
  have hw : 0 < w := by unfold w; positivity
  have hl := log2_pos
  refine ⟨4 * (48 * C * 3 + 1 / Real.log 2) / w, by positivity, fun Y hY => ?_⟩
  let N := 4*Y^2
  have hN : 1 ≤ N := by unfold N; nlinarith
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy' : (0 : ℝ) < Y := by linarith
  have hlog : Real.log (2 * N) ≤ 3 * Real.log (2 * Y) := by
    rw [show (3 : ℝ) * Real.log (2 * Y) = Real.log ((2 * (Y : ℝ))^3) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    unfold N
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (Y : ℝ))]
  have he : (N : ℝ) ≤ (N : ℝ)^2 * (1 / Real.log 2 * Real.log (2 * Y)) := by
    have hb : 1 ≤ 1 / Real.log 2 * Real.log (2 * Y) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hl, one_mul]
      exact log2_lower hY
    exact le_trans (by nlinarith : (N : ℝ) ≤ (N : ℝ)^2) (le_mul_of_one_le_right (sq_nonneg _) hb)
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ)^2 by positivity)
  calc
    _ = ∑ _n ∈ Ioc N (2*N), w * N * discreteMoment fareyF Y := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*N - N = N by omega]
      ring
    _ ≤ ∑ n ∈ Ioc N (2*N), 4 * divisorMoment fareyF n := by
      refine sum_le_sum fun n hn => ?_
      have hNn := (mem_Ioc.mp hn).1.le
      refine le_trans ?_ (divisor_pointwise_lower fareyF Y n hNn)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hNn) hw.le) (moment_nonneg _ _)
    _ ≤ 4 * (48 * (N : ℝ)^2 * (C * (3 * Real.log (2 * Y))) +
        (N : ℝ)^2 * (1 / Real.log 2 * Real.log (2 * Y))) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((dyadic_compare N).2.trans
        (add_le_add ?_ he)) (by norm_num)
      exact mul_le_mul_of_nonneg_left ((h N hN).trans
        (mul_le_mul_of_nonneg_left hlog hC)) (by positivity)
    _ = _ := by ring

theorem logMoment_farey_iff_dyadic : LogMoment fareyF ↔ DyadicFareyBound :=
  ⟨dyadic_of_logMoment, logMoment_of_dyadic⟩

/-! ### The step-function integrals in (7.1) and (7.2) -/

open MeasureTheory

def momentDensity (g : ℕ → ℝ) (t : ℝ) : ℝ := (g ⌊t⌋₊ / t)^2

def squareIntegral (g : ℕ → ℝ) (X : ℝ) : ℝ := ∫ t in (1 : ℝ)..X, momentDensity g t

def WeakMeanSquare (g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → squareIntegral g X ≤ C * Real.log (2 * X)

private lemma cell_int (g : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    IntervalIntegrable (momentDensity g) volume (j : ℝ) (↑(j+1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from hj)
  have hl : (j : ℝ) ≤ (↑(j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hc : ContinuousOn (fun t : ℝ => (g j / t)^2) (Set.uIcc (j : ℝ) (↑(j+1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hl]
    exact (continuousOn_const.div continuousOn_id (fun t ht => (h.trans_le ht.1).ne')).pow 2
  refine (hc.intervalIntegrable).congr_uIoo ?_
  rw [Set.uIoo_of_le hl]
  intro t ht
  have he : ⌊t⌋₊ = j := (Nat.floor_eq_iff' (by omega : j ≠ 0)).mpr
    ⟨ht.1.le, by simpa using ht.2⟩
  simp [momentDensity, he]

private lemma cell_estimate (g : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    let A := ∫ t in (j : ℝ)..(↑(j+1 : ℕ) : ℝ), momentDensity g t
    (g j / j)^2 / 4 ≤ A ∧ A ≤ (g j / j)^2 := by
  have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : (j : ℝ) ≤ (↑(j+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  have hi := cell_int g hj
  have he (t : ℝ) (ht : t ∈ Set.Ioo (j : ℝ) (↑(j+1 : ℕ) : ℝ)) :
      momentDensity g t = (g j)^2 / t^2 := by
    have hf : ⌊t⌋₊ = j := (Nat.floor_eq_iff' (by omega : j ≠ 0)).mpr
      ⟨ht.1.le, by simpa using ht.2⟩
    rw [momentDensity, hf, div_pow]
  have hk (c : ℝ) : (∫ _t in (j : ℝ)..(↑(j+1 : ℕ) : ℝ), c) = c := by
    simp [intervalIntegral.integral_const]
  constructor
  · refine (hk _).symm.le.trans (intervalIntegral.integral_mono_on_of_le_Ioo hl
      intervalIntegrable_const hi ?_)
    intro t ht
    have ht1 : (j : ℝ) < t := ht.1
    have ht2 : t < (j : ℝ) + 1 := by simpa using ht.2
    rw [he t ht, div_pow, show (g j)^2 / (j : ℝ)^2 / 4 = (g j)^2 / ((j : ℝ)^2 * 4) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (by nlinarith)
  · refine le_trans (intervalIntegral.integral_mono_on_of_le_Ioo hl hi
      intervalIntegrable_const ?_) (hk _).le
    intro t ht
    have ht1 : (j : ℝ) < t := ht.1
    rw [he t ht, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith) (by nlinarith)

/-- Compare the paper's integral with the finite sum at the end of a unit cell. -/
theorem squareIntegral_bounds (g : ℕ → ℝ) (Y : ℕ) :
    discreteMoment g Y / 4 ≤ squareIntegral g (Y + 1 : ℝ) ∧
    squareIntegral g (Y + 1 : ℝ) ≤ discreteMoment g Y := by
  have he := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun j : ℕ => (j : ℝ)) (show 1 ≤ Y+1 by omega)
    (fun j hj => cell_int g hj.1)
  have hset : Ico 1 (Y+1) = Icc 1 Y := by ext; simp; omega
  rw [hset, Nat.cast_one, Nat.cast_add, Nat.cast_one] at he
  rw [squareIntegral, ← he, discreteMoment, sum_div]
  exact ⟨sum_le_sum fun j hj => (cell_estimate g (mem_Icc.mp hj).1).1,
    sum_le_sum fun j hj => (cell_estimate g (mem_Icc.mp hj).1).2⟩

/-- Uniform bounds at all real cutoffs are equivalent to the discrete estimates. -/
theorem weakMeanSquare_iff_logMoment (g : ℕ → ℝ) : WeakMeanSquare g ↔ LogMoment g := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨8*C, by positivity, fun Y hY => ?_⟩
    have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hl : Real.log (2 * ((Y : ℝ) + 1)) ≤ 2 * Real.log (2 * Y) := by
      rw [show (2 : ℝ) * Real.log (2 * Y) = Real.log ((2 * (Y : ℝ))^2) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith)
    linarith [(squareIntegral_bounds g Y).1, h (Y+1) (by linarith),
      mul_le_mul_of_nonneg_left hl hC]
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,fun X hX => ?_⟩
    let Y := ⌊X⌋₊
    have hY : 1 ≤ Y := (Nat.le_floor (by simpa using hX))
    have hy : (Y : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hi := IntervalIntegrable.trans_iterate_Ico
      (a := fun j : ℕ => (j : ℝ)) (show 1 ≤ Y+1 by omega)
      (fun j hj => cell_int g hj.1)
    rw [Nat.cast_one, Nat.cast_add, Nat.cast_one] at hi
    have hm : squareIntegral g X ≤ squareIntegral g (Y+1) :=
      intervalIntegral.integral_mono_interval le_rfl hX (Nat.lt_floor_add_one X).le
        (Filter.Eventually.of_forall fun t => sq_nonneg _) hi
    exact hm.trans ((squareIntegral_bounds g Y).2.trans ((h Y hY).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC)))

/-- Theorem 7.1, equations (7.1) and (7.2). -/
theorem weak_mertens_iff_farey_integral :
    WeakMeanSquare mertensReal ↔ WeakMeanSquare fareyF :=
  (weakMeanSquare_iff_logMoment _).trans (logMoment_mertens_iff.trans
    (weakMeanSquare_iff_logMoment _).symm)

/-- Theorem 7.1, equations (7.2) and (7.3). -/
theorem weak_farey_integral_iff_dyadic : WeakMeanSquare fareyF ↔ DyadicFareyBound :=
  (weakMeanSquare_iff_logMoment _).trans logMoment_farey_iff_dyadic

/-- The weak Mertens conjecture is equivalent to the logarithmic dyadic Farey bound. -/
theorem weak_mertens_iff_dyadic : WeakMeanSquare mertensReal ↔ DyadicFareyBound :=
  weak_mertens_iff_farey_integral.trans weak_farey_integral_iff_dyadic

end
end Farey
