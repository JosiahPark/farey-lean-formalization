import Farey.Quadratic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# B3 · Divisor squares (second equality of Lemma 2.1)

Statements follow arXiv:2612.25953v1, Lemma 2.1. Real arguments are floored:
`M(x) = M(⌊x⌋)` and `F(x) = F(⌊x⌋)`, so `M(n/a)` is `mertens (n / a)` with natural
division, and `F(n/d)` is `fareyF (n / d)`.
-/

namespace Farey
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- The vector `v(a) = M(n/a)` of Lemma 2.1. -/
def mobiusVector (n a : ℕ) : ℝ := (mertens (n / a) : ℝ)

/-- The quadratic form `vᵀGv`, where `G(a,b) = gcd(a,b)²/(ab)` and `1 ≤ a, b ≤ n`. -/
def gcdForm (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n,
    mobiusVector n a * mobiusVector n b * ((Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * b))

/-- The weight `w(d) = ∏_{p ∣ d} (1 - p⁻²)`. -/
def weight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)

/-- `F(N) = ∑_{a ≤ N} M(N/a)/a`. -/
def fareyF (N : ℕ) : ℝ := ∑ a ∈ Icc 1 N, (mertens (N / a) : ℝ) / a

/-- `f(j) = j⁻¹ ∏_{p ∣ j} (1 - p)`. -/
def fareyf (j : ℕ) : ℝ := (1 / (j : ℝ)) * ∏ p ∈ j.primeFactors, (1 - (p : ℝ))

/-! ### Möbius sums over divisors -/

private lemma isMult_moebius_pmul (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) :
    IsMultiplicative ((((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul g) *
      (ζ : ArithmeticFunction ℝ)) :=
  (isMultiplicative_moebius.intCast.pmul hg).mul isMultiplicative_zeta.natCast

/-- For multiplicative `g`, `∑_{e ∣ j} μ(e) g(e) = ∏_{p ∣ j} (1 - g(p))`. -/
theorem sum_moebius_mul_eq_prod (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    {j : ℕ} (hj : j ≠ 0) :
    ∑ e ∈ j.divisors, (moebius e : ℝ) * g e = ∏ p ∈ j.primeFactors, (1 - g p) := by
  have key := (IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMult_moebius_pmul g hg) _
    (IsMultiplicative.prodPrimeFactors fun p => (1 - g p))).mpr ?_
  · have h := congrArg (fun F : ArithmeticFunction ℝ => F j) key
    simp only [coe_mul_zeta_apply, pmul_apply, intCoe_apply, prodPrimeFactors_apply hj] at h
    exact h
  · intro p k hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
      prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero)]
    rcases k with _ | k
    · simp [hg.map_one]
    · rw [Nat.primeFactors_prime_pow (Nat.add_one_ne_zero k) hp, prod_singleton,
        sum_range_succ']
      have hz : ∀ i ∈ range (k + 1),
          (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul g) (p ^ (i + 1)) =
            if i = 0 then -g p else 0 := by
        intro i _
        rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (Nat.add_one_ne_zero i)]
        by_cases hi : i = 0
        · subst hi
          simp
        · simp [hi]
      have h0 : (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul g) (p ^ 0)
          = 1 := by
        simp [hg.map_one]
      rw [sum_congr rfl hz, h0, sum_ite_eq', if_pos (mem_range.mpr (Nat.succ_pos k))]
      ring

/-! ### Jordan's totient `J₂(d) = d² w(d)` -/

/-- `J₂ = μ * (·)²`, so that `∑_{d ∣ r} J₂(d) = r²`. -/
def jordanTwo : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
    ((pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

theorem sum_divisors_jordanTwo {r : ℕ} (hr : r ≠ 0) :
    ∑ d ∈ r.divisors, jordanTwo d = (r : ℝ) ^ 2 := by
  have h : jordanTwo * (ζ : ArithmeticFunction ℝ) =
      ((pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) := by
    rw [jordanTwo, mul_assoc, mul_comm (((pow 2 : ArithmeticFunction ℕ) :
      ArithmeticFunction ℝ)), ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
  have h' := congrArg (fun F : ArithmeticFunction ℝ => F r) h
  simp only [coe_mul_zeta_apply, natCoe_apply, ArithmeticFunction.pow_apply] at h'
  rw [h']
  simp [hr]

private def invSq : ArithmeticFunction ℝ := ⟨fun e => 1 / (e : ℝ) ^ 2, by simp⟩

private lemma invSq_apply (e : ℕ) : invSq e = 1 / (e : ℝ) ^ 2 := rfl

private lemma invSq_mult : IsMultiplicative invSq := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invSq_apply], fun {m n} _ _ _ => ?_⟩
  simp only [invSq_apply]
  push_cast
  rw [mul_pow, one_div_mul_one_div]

theorem jordanTwo_apply {d : ℕ} (hd : d ≠ 0) : jordanTwo d = (d : ℝ) ^ 2 * weight d := by
  have hw := sum_moebius_mul_eq_prod invSq invSq_mult hd
  simp only [invSq_apply] at hw
  rw [weight, ← hw, mul_sum, jordanTwo, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y =>
      ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x *
        ((pow 2 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) y)]
  refine sum_congr rfl fun e he => ?_
  have he' := Nat.dvd_of_mem_divisors he
  have hepos : 0 < e := Nat.pos_of_mem_divisors he
  rw [natCoe_apply, intCoe_apply, ArithmeticFunction.pow_apply,
    if_neg (fun h : 2 = 0 ∧ d / e = 0 => absurd h.1 (by norm_num)), Nat.cast_pow,
    Nat.cast_div he' (by exact_mod_cast hepos.ne')]
  ring

/-- `∑_{d ∣ r} d² w(d) = r²`. -/
theorem sum_divisors_sq_weight {r : ℕ} (hr : r ≠ 0) :
    ∑ d ∈ r.divisors, (d : ℝ) ^ 2 * weight d = (r : ℝ) ^ 2 := by
  rw [← sum_divisors_jordanTwo hr]
  exact sum_congr rfl fun d hd => (jordanTwo_apply (Nat.pos_of_mem_divisors hd).ne').symm

/-! ### The divisor-square identity -/

private lemma gcd_sq_split {n a b : ℕ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) :
    (Nat.gcd a b : ℝ) ^ 2 =
      ∑ d ∈ Icc 1 n, if d ∣ a ∧ d ∣ b then (d : ℝ) ^ 2 * weight d else 0 := by
  have ha1 : 0 < a := (mem_Icc.mp ha).1
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha1).ne'
  rw [← sum_divisors_sq_weight hg, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha1, (Nat.le_of_dvd ha1 h.1).trans (mem_Icc.mp ha).2⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨h, hg⟩

private lemma divisible_part {n d : ℕ} (hd : 0 < d) :
    ∑ a ∈ Icc 1 n, (if d ∣ a then mobiusVector n a / a else 0) = fareyF (n / d) / d := by
  rw [← sum_filter, sum_multiples n d hd (fun a => mobiusVector n a / a), fareyF, sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [mobiusVector, Nat.div_div_eq_div_mul, mul_comm d c]
  push_cast
  ring

/-- B3. `vᵀGv = ∑_{d ≤ n} w(d) F(n/d)²`, the second equality of Lemma 2.1. -/
theorem gcdForm_eq_weighted (n : ℕ) :
    gcdForm n = ∑ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 := by
  calc gcdForm n
      = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
          (d : ℝ) ^ 2 * weight d *
            ((if d ∣ a then mobiusVector n a / a else 0) *
              (if d ∣ b then mobiusVector n b / b else 0)) := by
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        rw [gcd_sq_split ha hb, sum_div, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        by_cases hda : d ∣ a <;> by_cases hdb : d ∣ b <;>
          simp only [hda, hdb, and_self, and_true, true_and, and_false, false_and,
            ↓reduceIte, zero_div, mul_zero, zero_mul] <;> ring
    _ = ∑ d ∈ Icc 1 n, (d : ℝ) ^ 2 * weight d *
          ((∑ a ∈ Icc 1 n, if d ∣ a then mobiusVector n a / a else 0) *
            (∑ b ∈ Icc 1 n, if d ∣ b then mobiusVector n b / b else 0)) := by
        simp only [sum_mul_sum]
        simp only [mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        exact sum_comm
    _ = ∑ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 := by
        refine sum_congr rfl fun d hd => ?_
        have hd0 : 0 < d := (mem_Icc.mp hd).1
        rw [divisible_part hd0]
        have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
        field_simp
        try ring

/-! ### `F` as a summatory function and the bounds on `f` and `w` -/

private def natId : ArithmeticFunction ℝ := ⟨fun e => (e : ℝ), by simp⟩

private lemma natId_apply (e : ℕ) : natId e = (e : ℝ) := rfl

private lemma natId_mult : IsMultiplicative natId := by
  rw [IsMultiplicative.iff_ne_zero]
  exact ⟨by simp [natId_apply], fun {m n} _ _ _ => by simp [natId_apply]⟩

private lemma moebius_div_sum {j : ℕ} (hj : j ≠ 0) :
    ∑ a ∈ j.divisors, (moebius (j / a) : ℝ) / a = fareyf j := by
  have hprod := sum_moebius_mul_eq_prod natId natId_mult hj
  simp only [natId_apply] at hprod
  rw [fareyf, ← hprod, mul_sum, ← Nat.sum_div_divisors j (fun a => (moebius (j / a) : ℝ) / a)]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  rw [Nat.div_div_self hd' hj, Nat.cast_div hd' (by exact_mod_cast hdpos.ne')]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  first
  | ring
  | (field_simp; try ring)

/-- `F(N) = ∑_{j ≤ N} f(j)`, i.e. `f = μ * (1/j)`. -/
theorem fareyF_eq_sum (N : ℕ) : fareyF N = ∑ j ∈ Icc 1 N, fareyf j := by
  calc fareyF N
      = ∑ a ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if a ∣ j then (moebius (j / a) : ℝ) / a else 0 := by
        refine sum_congr rfl fun a ha => ?_
        have ha1 : 0 < a := (mem_Icc.mp ha).1
        rw [← sum_filter, sum_multiples N a ha1 (fun j => (moebius (j / a) : ℝ) / a), mertens,
          Int.cast_sum, sum_div]
        refine sum_congr rfl fun c _ => ?_
        rw [Nat.mul_div_cancel c ha1]
    _ = ∑ j ∈ Icc 1 N, fareyf j := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        have hj1 : 0 < j := (mem_Icc.mp hj).1
        rw [← moebius_div_sum hj1.ne', ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h⟩
          exact ⟨h, hj1.ne'⟩
        · rintro ⟨h, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h hj1, (Nat.le_of_dvd hj1 h).trans (mem_Icc.mp hj).2⟩, h⟩

/-- `|f(j)| ≤ 1` for `j ≥ 1`. -/
theorem abs_fareyf_le {j : ℕ} (hj : 0 < j) : |fareyf j| ≤ 1 := by
  have hprod : |∏ p ∈ j.primeFactors, (1 - (p : ℝ))| ≤ ∏ p ∈ j.primeFactors, (p : ℝ) := by
    rw [abs_prod]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hrad : (∏ p ∈ j.primeFactors, (p : ℝ)) ≤ j := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  rw [fareyf, abs_mul, abs_of_pos (one_div_pos.mpr hjpos)]
  calc 1 / (j : ℝ) * |∏ p ∈ j.primeFactors, (1 - (p : ℝ))|
      ≤ 1 / j * j := by gcongr; exact hprod.trans hrad
    _ = 1 := one_div_mul_cancel hjpos.ne'

/-- `w(d) ≤ 1`. -/
theorem weight_le_one (d : ℕ) : weight d ≤ 1 := by
  refine prod_le_one₀ (fun p hp => ?_) fun p hp => ?_
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; exact hp2
    linarith
  · have : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have : 0 < 1 / (p : ℝ) ^ 2 := by positivity
    linarith

private def invSqHom : ℕ →* ℝ where
  toFun e := 1 / (e : ℝ) ^ 2
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_pow, one_div_mul_one_div]

private lemma invSqHom_apply (e : ℕ) : invSqHom e = 1 / (e : ℝ) ^ 2 := rfl

/-- `1/ζ(2) = 6/π² ≤ w(d)`. -/
theorem inv_zeta_two_le_weight (d : ℕ) : 6 / Real.pi ^ 2 ≤ weight d := by
  have hsum : Summable (fun e : ℕ => invSqHom e) := by
    simp only [invSqHom_apply]
    exact Real.summable_one_div_nat_pow.mpr one_lt_two
  have hE := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum
    d.primeFactors
  have hfilter : (d.primeFactors.filter Nat.Prime) = d.primeFactors :=
    filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [hfilter] at hE
  have hle : ∑' m : Nat.factoredNumbers d.primeFactors, invSqHom m ≤ Real.pi ^ 2 / 6 := by
    have h2 : ∑' e : ℕ, invSqHom e = Real.pi ^ 2 / 6 := by
      simp only [invSqHom_apply]
      exact hasSum_zeta_two.tsum_eq
    rw [← h2]
    exact Summable.tsum_subtype_le (fun e : ℕ => invSqHom e) _
      (fun e => by rw [invSqHom_apply]; positivity) hsum
  have hfac : ∀ p ∈ d.primeFactors, (0 : ℝ) < 1 - 1 / (p : ℝ) ^ 2 := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by linarith)]; exact hp2
    linarith
  have hwpos : 0 < weight d := prod_pos hfac
  have hinv : (weight d)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    rw [weight, ← prod_inv_distrib]
    simp only [invSqHom_apply] at hE
    rw [hE]
    simpa only [invSqHom_apply] using hle
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have h6 : (6 : ℝ) / Real.pi ^ 2 = (Real.pi ^ 2 / 6)⁻¹ := by rw [inv_div]
  rw [h6]
  exact (inv_le_comm₀ hwpos (by positivity)).mp hinv

end
end Farey
