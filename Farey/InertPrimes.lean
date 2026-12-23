import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Chebyshev

/-!
# E6 · Inert-prime sums and Gaussian smoothing (first step of Theorem 6.1)

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6. With q = 18480, a prime D ≡ 9239 (mod q) and
the Legendre character χ_D modulo D, the paper defines

* (6.1) S_D(y) = ∑_{m ≤ y, m ≡ 1 (mod q)} Λ(m)(1 − χ_D(m))(m⁻¹ − y⁻¹),
* (6.2) R_D(y) = S_D(y) − log y/φ(q) − c_D with c_D = lim_{y → ∞} (S_D(y) − log y/φ(q)),
* (6.3) A_D(u) = (2π)^(−1/2) ∫₀^∞ e^v R_D(e^v) e^(−(v−u)²/2) dv,

and Theorem 6.1 proves, under Dirichlet GRH, R_D(y) = O(y^(−1/2)) for y ≥ 1, A_D(u) = O(e^(u/2))
for u ≥ 0 (6.4), the same with primes only, and the family average (6.5).

This file sets up these objects and proves the unconditional steps that turn the bound on R_D into
the bounds on A_D (the last paragraph of the proof of Theorem 6.1):

* Definitions: `inertCoeff q D m` = Λ(m)(1 − (m/D)) on m ≡ 1 (mod q) (the Jacobi symbol (m/D) is
  the Legendre symbol χ_D(m) for prime D) and `inertPrimeCoeff` (the same on primes only);
  `weightedSum a y` = ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹); `weightedConstant a κ`, the limit of
  `weightedSum a y − κ log y` (Mathlib's `limUnder`); `weightedRemainder`; `logGaussSmooth R u`,
  the Gaussian average (6.3); and `inertSum`, `inertConstant`, `inertRemainder`, `inertSmooth`
  for S_D, c_D, R_D, A_D with κ = 1/φ(q).
* `inertCoeff_nonneg`, `inertCoeff_le`: 0 ≤ a(m) ≤ 2Λ(m) (the coefficients are nonnegative, as the
  proof uses); `inertPrimeCoeff_eq`: the prime-only coefficients are the restriction to primes.
* `weightedSum_eq_zero_of_lt_one`: S(y) = 0 for y < 1.
* `tendsto_weightedSum_sub_log`, `weightedConstant_eq_of_bound`,
  `abs_weightedRemainder_le_of_bound`: if |S(y) − κ log y − c| ≤ C y^(−1/2) for y ≥ 1, the limit
  defining the constant exists and equals c, so the remainder has the same bound ("in particular
  the definition of c_D by a limit is valid").
* `abs_logGaussSmooth_le`, `abs_inertSmooth_le`: if |R(y)| ≤ C y^(−1/2) for y ≥ 1, then
  |A(u)| ≤ C e^(1/8) e^(u/2) for every real u, by extending the Gaussian integral of the majorant
  C e^(v/2) e^(−(v−u)²/2) to all real v.
* `abs_family_average_le`, `family_average_le_exp`: for a finite family of such remainders the
  average of the A_D is at most the mean of the constants times e^(1/8) e^(u/2); in particular
  (6.5) holds at u = a n^(2/3), with a constant independent of a and n.

Not proved here: the bound |R_D(y)| ≤ C y^(−1/2) itself (it needs Dirichlet GRH, the Dirichlet
series (6.6), the Perron identity (6.7) and the contour shift to (6.8); items E8 and E9) and the
assembled Theorem 6.1 (item E5). The removal of higher prime powers (item E7) is proved in the
last part of this file. Nothing in the paper was contradicted or weakened.
-/

namespace Farey
noncomputable section

open MeasureTheory Filter
open scoped Topology ArithmeticFunction.vonMangoldt

/-- The coefficients of (6.1): Λ(m)(1 − (m/D)) when m ≡ 1 (mod q), and 0 otherwise. For a prime D
the Jacobi symbol (m/D) is the Legendre character χ_D(m). -/
def inertCoeff (q D m : ℕ) : ℝ :=
  if (m : ZMod q) = 1 then Λ m * (1 - (jacobiSym m D : ℝ)) else 0

/-- The prime-only coefficients: log p (1 − (p/D)) at primes p ≡ 1 (mod q), and 0 otherwise. -/
def inertPrimeCoeff (q D m : ℕ) : ℝ :=
  if m.Prime ∧ (m : ZMod q) = 1 then Real.log m * (1 - (jacobiSym m D : ℝ)) else 0

/-- The weighted sum ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹) of (6.1). -/
def weightedSum (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, a m * ((m : ℝ)⁻¹ - y⁻¹)

/-- The constant c = lim_{y → ∞} (∑_{m ≤ y} a(m)(m⁻¹ − y⁻¹) − κ log y), when the limit exists. -/
def weightedConstant (a : ℕ → ℝ) (κ : ℝ) : ℝ :=
  limUnder atTop (fun y : ℝ => weightedSum a y - κ * Real.log y)

/-- The remainder (6.2): R(y) = S(y) − κ log y − c. -/
def weightedRemainder (a : ℕ → ℝ) (κ y : ℝ) : ℝ :=
  weightedSum a y - κ * Real.log y - weightedConstant a κ

/-- The Gaussian average (6.3): A(u) = (2π)^(−1/2) ∫₀^∞ e^v R(e^v) e^(−(v−u)²/2) dv. -/
def logGaussSmooth (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    ∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) * Real.exp (-(v - u) ^ 2 / 2)

/-- S_D(y) of (6.1), for the modulus q and the character (·/D). -/
def inertSum (q D : ℕ) (y : ℝ) : ℝ := weightedSum (inertCoeff q D) y

/-- c_D = lim_{y → ∞} (S_D(y) − log y/φ(q)). -/
def inertConstant (q D : ℕ) : ℝ := weightedConstant (inertCoeff q D) (Nat.totient q : ℝ)⁻¹

/-- R_D(y) = S_D(y) − log y/φ(q) − c_D of (6.2). -/
def inertRemainder (q D : ℕ) (y : ℝ) : ℝ :=
  weightedRemainder (inertCoeff q D) (Nat.totient q : ℝ)⁻¹ y

/-- A_D(u) of (6.3). -/
def inertSmooth (q D : ℕ) (u : ℝ) : ℝ := logGaussSmooth (inertRemainder q D) u

/-! ### The coefficients -/

private lemma jacobi_le_one (m D : ℕ) : (jacobiSym m D : ℝ) ≤ 1 := by
  rcases jacobiSym.trichotomy m D with h | h | h <;> rw [h] <;> norm_num

private lemma neg_one_le_jacobi (m D : ℕ) : -1 ≤ (jacobiSym m D : ℝ) := by
  rcases jacobiSym.trichotomy m D with h | h | h <;> rw [h] <;> norm_num

/-- The coefficients of (6.1) are nonnegative. -/
theorem inertCoeff_nonneg (q D m : ℕ) : 0 ≤ inertCoeff q D m := by
  unfold inertCoeff
  by_cases hq : (m : ZMod q) = 1
  · rw [if_pos hq]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith [jacobi_le_one m D])
  · simp [hq]

/-- The coefficients of (6.1) are at most 2Λ(m). -/
theorem inertCoeff_le (q D m : ℕ) : inertCoeff q D m ≤ 2 * Λ m := by
  have h0 : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
  unfold inertCoeff
  by_cases hq : (m : ZMod q) = 1
  · rw [if_pos hq]
    have h1 := neg_one_le_jacobi m D
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 1 + (jacobiSym m D : ℝ) by linarith)]
  · rw [if_neg hq]
    linarith

/-- The prime-only coefficients are the coefficients of (6.1) restricted to primes. -/
theorem inertPrimeCoeff_eq (q D m : ℕ) :
    inertPrimeCoeff q D m = if m.Prime then inertCoeff q D m else 0 := by
  by_cases hp : m.Prime
  · rw [if_pos hp, inertPrimeCoeff, inertCoeff, ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases hq : (m : ZMod q) = 1
    · rw [if_pos ⟨hp, hq⟩, if_pos hq]
    · rw [if_neg (fun h => hq h.2), if_neg hq]
  · rw [if_neg hp, inertPrimeCoeff, if_neg (fun h => hp h.1)]

/-! ### The weighted sum and its constant -/

/-- S(y) = 0 for y < 1. -/
theorem weightedSum_eq_zero_of_lt_one (a : ℕ → ℝ) {y : ℝ} (hy : y < 1) :
    weightedSum a y = 0 := by
  rw [weightedSum, Nat.floor_eq_zero.2 hy, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- A remainder bound C y^(−1/2) for y ≥ 1 forces S(y) − κ log y → c. -/
theorem tendsto_weightedSum_sub_log {a : ℕ → ℝ} {κ c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → |weightedSum a y - κ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun y : ℝ => weightedSum a y - κ * Real.log y) atTop (𝓝 c) := by
  have h0 : Tendsto (fun y : ℝ => C * y ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    rwa [mul_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs]
  exact h y hy

/-- Under a remainder bound C y^(−1/2), the limit defining the constant is c. -/
theorem weightedConstant_eq_of_bound {a : ℕ → ℝ} {κ c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → |weightedSum a y - κ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    weightedConstant a κ = c :=
  (tendsto_weightedSum_sub_log h).limUnder_eq

/-- Under a remainder bound C y^(−1/2) with some constant c, the remainder (6.2), defined with the
limit, has the same bound. -/
theorem abs_weightedRemainder_le_of_bound {a : ℕ → ℝ} {κ c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → |weightedSum a y - κ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    |weightedRemainder a κ y| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  rw [weightedRemainder, weightedConstant_eq_of_bound h]
  exact h y hy

/-! ### Gaussian smoothing -/

private lemma integral_exp_half_sq_shift (m : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / 2) * (x - m) ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) m,
    integral_gaussian]
  congr 1
  ring

/-- The majorant of the integrand of A(u), after completing the square. -/
private lemma smooth_majorant_eq (C u v : ℝ) :
    Real.exp v * (C * Real.exp (v * -(1 / 2))) * Real.exp (-(v - u) ^ 2 / 2) =
      C * Real.exp (1 / 8) * Real.exp (u / 2) *
        Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) := by
  have e1 : Real.exp v * (C * Real.exp (v * -(1 / 2))) * Real.exp (-(v - u) ^ 2 / 2) =
      C * Real.exp (v + v * -(1 / 2) + -(v - u) ^ 2 / 2) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  have e2 : C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) =
      C * Real.exp (1 / 8 + u / 2 + -(1 / 2) * (v - (u + 1 / 2)) ^ 2) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [e1, e2, show v + v * -(1 / 2) + -(v - u) ^ 2 / 2 =
    1 / 8 + u / 2 + -(1 / 2) * (v - (u + 1 / 2)) ^ 2 by ring]

/-- Gaussian smoothing: if |R(y)| ≤ C y^(−1/2) for y ≥ 1, then |A(u)| ≤ C e^(1/8) e^(u/2) for
every real u. -/
theorem abs_logGaussSmooth_le {R : ℝ → ℝ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |R y| ≤ C * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |logGaussSmooth R u| ≤ C * Real.exp (1 / 8) * Real.exp (u / 2) := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hR 1 le_rfl)
    rwa [Real.one_rpow, mul_one] at h1
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hs' : Real.sqrt (2 * Real.pi) ≠ 0 := hs.ne'
  have hgi : Integrable (fun v : ℝ => C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
      (u + 1 / 2)).const_mul _
  have hpt : ∀ v : ℝ, v ∈ Set.Ioi (0 : ℝ) →
      ‖Real.exp v * R (Real.exp v) * Real.exp (-(v - u) ^ 2 / 2)‖ ≤
        C * Real.exp (1 / 8) * Real.exp (u / 2) *
          Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) := by
    intro v hv
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp (Set.mem_Ioi.1 hv).le
    have h2 := hR _ h1
    rw [← Real.exp_mul] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos v),
      abs_of_pos (Real.exp_pos _), ← smooth_majorant_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos v).le)
      (Real.exp_pos _).le
  have hint : ‖∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) *
      Real.exp (-(v - u) ^ 2 / 2)‖ ≤
      ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (1 / 8) * Real.exp (u / 2) *
        Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) :=
    norm_integral_le_of_norm_le hgi.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt))
  have hle : ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) ≤
      ∫ v : ℝ, C * Real.exp (1 / 8) * Real.exp (u / 2) *
        Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) :=
    setIntegral_le_integral hgi (Eventually.of_forall fun v => mul_nonneg
      (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hval : ∫ v : ℝ, C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) =
      C * Real.exp (1 / 8) * Real.exp (u / 2) * Real.sqrt (2 * Real.pi) := by
    rw [integral_const_mul, integral_exp_half_sq_shift]
  have hbound : |∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) *
      Real.exp (-(v - u) ^ 2 / 2)| ≤
      C * Real.exp (1 / 8) * Real.exp (u / 2) * Real.sqrt (2 * Real.pi) := by
    rw [← Real.norm_eq_abs]
    exact hint.trans (hle.trans hval.le)
  rw [logGaussSmooth, abs_mul, abs_of_pos (inv_pos.2 hs)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * |∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) *
        Real.exp (-(v - u) ^ 2 / 2)|
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          (C * Real.exp (1 / 8) * Real.exp (u / 2) * Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hs.le)
    _ = C * Real.exp (1 / 8) * Real.exp (u / 2) := by
        field_simp

/-- Gaussian smoothing for the inert sums: a bound |R_D(y)| ≤ C y^(−1/2) for y ≥ 1 gives
|A_D(u)| ≤ C e^(1/8) e^(u/2) for every real u (the second half of (6.4)). -/
theorem abs_inertSmooth_le {q D : ℕ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |inertSmooth q D u| ≤ C * Real.exp (1 / 8) * Real.exp (u / 2) :=
  abs_logGaussSmooth_le hR u

/-! ### Finite averages -/

/-- The average of A_D over a finite family is at most the mean of the constants times
e^(1/8) e^(u/2). -/
theorem abs_family_average_le {P : Finset ℕ} {R : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hR : ∀ D ∈ P, ∀ y : ℝ, 1 ≤ y → |R D y| ≤ C D * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |(P.card : ℝ)⁻¹ * ∑ D ∈ P, logGaussSmooth (R D) u| ≤
      ((P.card : ℝ)⁻¹ * ∑ D ∈ P, C D) * Real.exp (1 / 8) * Real.exp (u / 2) := by
  have hsum : |∑ D ∈ P, logGaussSmooth (R D) u| ≤
      (∑ D ∈ P, C D) * (Real.exp (1 / 8) * Real.exp (u / 2)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_)
    rw [← mul_assoc]
    exact abs_logGaussSmooth_le (hR D hD) u
  have hc : (0 : ℝ) ≤ (P.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  calc |(P.card : ℝ)⁻¹ * ∑ D ∈ P, logGaussSmooth (R D) u|
      = (P.card : ℝ)⁻¹ * |∑ D ∈ P, logGaussSmooth (R D) u| := by
        rw [abs_mul, abs_of_nonneg hc]
    _ ≤ (P.card : ℝ)⁻¹ * ((∑ D ∈ P, C D) * (Real.exp (1 / 8) * Real.exp (u / 2))) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = ((P.card : ℝ)⁻¹ * ∑ D ∈ P, C D) * Real.exp (1 / 8) * Real.exp (u / 2) := by
        ring

/-- (6.5) from (6.4): if each remainder in a finite family is O(y^(−1/2)) on y ≥ 1, then the
average of the A_D at u = a n^(2/3) is O(e^(a n^(2/3)/2)), uniformly in a and n. -/
theorem family_average_le_exp {P : Finset ℕ} {R : ℕ → ℝ → ℝ}
    (hR : ∀ D ∈ P, ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → |R D y| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ),
      |(P.card : ℝ)⁻¹ * ∑ D ∈ P, logGaussSmooth (R D) (a * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
        K * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) := by
  choose! C hC using hR
  exact ⟨((P.card : ℝ)⁻¹ * ∑ D ∈ P, C D) * Real.exp (1 / 8), fun a n =>
    abs_family_average_le hC _⟩

/-! ### E7 · Higher prime powers (the paragraph "Removing higher prime powers" of Theorem 6.1)

Source: arXiv:2612.25953v1, proof of Theorem 6.1. The paper bounds ∑_{p^k ≤ y, k ≥ 2} log p by
Chebyshev's estimate, notes that the prime-power constant is absolutely convergent and that the
prime-power part of S_D differs from it by at most
2∑_{p^k > y, k ≥ 2} log p/p^k + (2/y)∑_{p^k ≤ y, k ≥ 2} log p ≪ y^(−1/2), uniformly in D, so the
prime-only remainder has the same bound. Here:

* `higherVonMangoldt n` = Λ(n) on non-primes, that is log p at n = p^k with k ≥ 2 and 0 elsewhere
  (`higherVonMangoldt_prime_pow`, `exists_prime_pow_of_higherVonMangoldt_ne_zero`).
* `sum_higherVonMangoldt_eq`, `sum_higherVonMangoldt_le`: its partial sum up to x is ψ(x) − θ(x)
  (Mathlib's Chebyshev functions) and is at most 3(log 4 + 4)√x for every real x. The constant
  comes from Mathlib's Chebyshev bound ψ(x) ≤ (log 4 + 4)x applied at x^(1/2), x^(1/3), x^(1/5)
  (Costa Pereira's inequality ψ − θ ≤ ψ(x^(1/2)) + ψ(x^(1/3)) + ψ(x^(1/5)), in Mathlib).
* `summable_higherVonMangoldt_div`, `tsum_higherVonMangoldt_tail_le`: by discrete partial
  summation, ∑_n Λ'(n)/n converges and its tail beyond M is at most 6(log 4 + 4)/√(M + 1).
* `summable_div_of_abs_le_higher`, `abs_weightedSum_sub_tsum_le`: for any b with
  |b(n)| ≤ 2Λ'(n), P = ∑ b(n)/n converges absolutely and
  |∑_{1 ≤ n ≤ y} b(n)(1/n − 1/y) − P| ≤ 18(log 4 + 4) y^(−1/2) for every y > 0.
* `inertHigherCoeff` (the coefficients of (6.1) minus their prime-only part) and its properties:
  `inertHigherCoeff_eq`, `inertHigherCoeff_nonneg`, `inertHigherCoeff_le`,
  `abs_inertHigherCoeff_le`, `summable_inertHigherCoeff_div`; the constant `inertHigherConstant`
  P_D = ∑ b(m)/m and `abs_weightedSum_inertHigher_sub_le` (the bound above, with an absolute
  constant, uniform in q and D).
* `inertSum_eq_add`: S_D = S'_D + (prime-power part), with `inertPrimeSum` the prime-only sum.
* `abs_inertPrimeSum_sub_le`, `inertPrimeConstant_eq`, `abs_inertPrimeRemainder_le`,
  `abs_inertPrimeSmooth_le`: if |R_D(y)| ≤ C y^(−1/2) for y ≥ 1, then the prime-only constant
  exists and equals c_D − P_D, the prime-only remainder is at most (C + 18(log 4 + 4)) y^(−1/2)
  for y ≥ 1, and its Gaussian average (6.3) is at most (C + 18(log 4 + 4)) e^(1/8) e^(u/2).

All of this is unconditional. Not proved here: the hypothesis |R_D(y)| ≤ C y^(−1/2) (items E8,
E9, under Dirichlet GRH) and the assembled Theorem 6.1 (item E5). Nothing in the paper was
contradicted or weakened; the paper's y^(1/3) log(2y) term for exponents k ≥ 3 is absorbed into
the explicit √x bound for ψ − θ.
-/

/-- Λ on non-primes: log p at the prime powers p^k with k ≥ 2, and 0 elsewhere. -/
def higherVonMangoldt (n : ℕ) : ℝ := if n.Prime then 0 else Λ n

/-- The higher-prime-power part b = a − a' of the coefficients of (6.1). -/
def inertHigherCoeff (q D m : ℕ) : ℝ := inertCoeff q D m - inertPrimeCoeff q D m

/-- The prime-power constant P_D = ∑_m b(m)/m (absolutely convergent by
`summable_inertHigherCoeff_div`). -/
def inertHigherConstant (q D : ℕ) : ℝ := ∑' m : ℕ, inertHigherCoeff q D m * (m : ℝ)⁻¹

/-- S'_D(y): the sum (6.1) over ordinary primes only. -/
def inertPrimeSum (q D : ℕ) (y : ℝ) : ℝ := weightedSum (inertPrimeCoeff q D) y

/-- c'_D = lim_{y → ∞} (S'_D(y) − log y/φ(q)), when the limit exists. -/
def inertPrimeConstant (q D : ℕ) : ℝ :=
  weightedConstant (inertPrimeCoeff q D) (Nat.totient q : ℝ)⁻¹

/-- R'_D(y) = S'_D(y) − log y/φ(q) − c'_D, the prime-only remainder. -/
def inertPrimeRemainder (q D : ℕ) (y : ℝ) : ℝ :=
  weightedRemainder (inertPrimeCoeff q D) (Nat.totient q : ℝ)⁻¹ y

/-- A'_D(u): the Gaussian average (6.3) of the prime-only remainder. -/
def inertPrimeSmooth (q D : ℕ) (u : ℝ) : ℝ := logGaussSmooth (inertPrimeRemainder q D) u

/-- Λ on non-primes is nonnegative. -/
theorem higherVonMangoldt_nonneg (n : ℕ) : 0 ≤ higherVonMangoldt n := by
  unfold higherVonMangoldt
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- At p^k with k ≥ 2 the value is log p. -/
theorem higherVonMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    higherVonMangoldt (p ^ k) = Real.log p := by
  rw [higherVonMangoldt, if_neg (Nat.Prime.not_prime_pow hk),
    ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The support consists of prime powers p^k with k ≥ 2. -/
theorem exists_prime_pow_of_higherVonMangoldt_ne_zero {n : ℕ} (h : higherVonMangoldt n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n := by
  unfold higherVonMangoldt at h
  by_cases hn : n.Prime
  · rw [if_pos hn] at h
    exact absurd rfl h
  · rw [if_neg hn] at h
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h)
    refine ⟨p, k, hp, ?_, rfl⟩
    by_contra hk2
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hn
    exact hn hp

/-- ∑_{1 ≤ n ≤ x} Λ(n) over non-primes is ψ(x) − θ(x). -/
theorem sum_higherVonMangoldt_eq (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, higherVonMangoldt n = Chebyshev.psi x - Chebyshev.theta x := by
  have hs : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, hs]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime
  · rw [higherVonMangoldt, if_pos hn, if_neg (not_not.2 hn)]
  · rw [higherVonMangoldt, if_neg hn, if_pos hn]

private lemma chebyshev_const_nonneg : 0 ≤ 3 * (Real.log 4 + 4) := by
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

private lemma psi_rpow_inv_le {x : ℝ} (hx : 1 ≤ x) {n : ℝ} (hn : 2 ≤ n) :
    Chebyshev.psi (x ^ n⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  refine (Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 _)).trans ?_
  have hL : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [Real.sqrt_eq_rpow, one_div]
  exact Real.rpow_le_rpow_of_exponent_le hx (inv_anti₀ (by norm_num) hn)

/-- ψ(x) − θ(x) ≤ 3(log 4 + 4)√x for every real x (the argument of Mathlib's
`Chebyshev.psi_sub_theta_le_mul_sqrt`, with the constant kept). -/
private lemma psi_sub_theta_le_explicit (x : ℝ) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
  rcases le_total x 1 with h | h
  · rw [Chebyshev.theta_eq_zero_of_le_one h, Chebyshev.psi_eq_zero_of_le_one h, sub_self]
    exact mul_nonneg chebyshev_const_nonneg (Real.sqrt_nonneg x)
  · have h2 := psi_rpow_inv_le h (n := 2) le_rfl
    have h3 := psi_rpow_inv_le h (n := 3) (by norm_num)
    have h5 := psi_rpow_inv_le h (n := 5) (by norm_num)
    have hb := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    linarith

/-- Chebyshev for higher prime powers: ∑_{p^k ≤ x, k ≥ 2} log p ≤ 3(log 4 + 4)√x. -/
theorem sum_higherVonMangoldt_le (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, higherVonMangoldt n ≤ 3 * (Real.log 4 + 4) * Real.sqrt x := by
  rw [sum_higherVonMangoldt_eq]
  exact psi_sub_theta_le_explicit x

private lemma sum_higherVonMangoldt_le_nat (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, higherVonMangoldt n ≤ 3 * (Real.log 4 + 4) * Real.sqrt N := by
  have h := sum_higherVonMangoldt_le (N : ℝ)
  rwa [Nat.floor_natCast] at h

/-- One step of partial summation: for 0 < x ≤ y, C ≥ 0 and A ≤ C√x,
A(1/x − 1/y) ≤ 2C(1/√x − 1/√y). -/
private lemma mul_inv_sub_inv_le {x y A C : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hC : 0 ≤ C)
    (hA : A ≤ C * Real.sqrt x) :
    A * (x⁻¹ - y⁻¹) ≤ 2 * C * ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hsy : 0 < Real.sqrt y := hsx.trans_le hsxy
  have hx' : x⁻¹ = (Real.sqrt x)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hx.le]
  have hy' : y⁻¹ = (Real.sqrt y)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt (hx.le.trans hxy)]
  have hp : 0 < (Real.sqrt x)⁻¹ := inv_pos.2 hsx
  have hrp : (Real.sqrt y)⁻¹ ≤ (Real.sqrt x)⁻¹ := inv_anti₀ hsx hsxy
  have hr : 0 < (Real.sqrt y)⁻¹ := inv_pos.2 hsy
  have hAp : A * (Real.sqrt x)⁻¹ ≤ C := by
    calc A * (Real.sqrt x)⁻¹ ≤ C * Real.sqrt x * (Real.sqrt x)⁻¹ :=
          mul_le_mul_of_nonneg_right hA hp.le
      _ = C := by rw [mul_assoc, mul_inv_cancel₀ hsx.ne', mul_one]
  rw [hx', hy']
  set p := (Real.sqrt x)⁻¹
  set r := (Real.sqrt y)⁻¹
  have e1 : 0 ≤ (C - A * p) * ((p - r) * (p + r)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have e2 : 0 ≤ C * (p - r) ^ 2 := mul_nonneg hC (sq_nonneg _)
  have h1 : A * (p ^ 2 - r ^ 2) * p ≤ 2 * C * (p - r) * p := by nlinarith [e1, e2]
  exact le_of_mul_le_mul_right h1 hp

/-- Partial summation with the boundary term: if the partial sums A(N) of a are at most C√N,
then for N = M + K + 1,
∑_{M < n ≤ N} a(n)/n − A(N)/N ≤ 2C(1/√(M+1) − 1/√N) − A(M)/(M+1). -/
private lemma tail_partial_le {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, a n ≤ C * Real.sqrt N) (M K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), a (i + (M + 1)) * ((i + (M + 1) : ℕ) : ℝ)⁻¹ -
        (∑ n ∈ Finset.Icc 1 (M + K + 1), a n) * ((M + K + 1 : ℕ) : ℝ)⁻¹ ≤
      2 * C * ((Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹) -
        (∑ n ∈ Finset.Icc 1 M, a n) * ((M + 1 : ℕ) : ℝ)⁻¹ := by
  induction K with
  | zero =>
    simp only [zero_add, add_zero, Finset.sum_range_one]
    rw [Finset.sum_Icc_succ_top (by omega)]
    exact le_of_eq (by ring)
  | succ K ih =>
    rw [Finset.sum_range_succ, show K + 1 + (M + 1) = M + K + 1 + 1 by omega,
      show M + (K + 1) + 1 = M + K + 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    have key := mul_inv_sub_inv_le (x := ((M + K + 1 : ℕ) : ℝ))
      (y := ((M + K + 1 + 1 : ℕ) : ℝ)) (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 (by omega))
      hC (hA (M + K + 1))
    linarith

/-- The tail bound: if a ≥ 0 has partial sums at most C√N, then every partial sum of
∑_{n > M} a(n)/n is at most 2C/√(M+1). -/
private lemma tail_sum_le {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, 0 ≤ a n) (hC : 0 ≤ C)
    (hA : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, a n ≤ C * Real.sqrt N) (M K : ℕ) :
    ∑ i ∈ Finset.range K, a (i + (M + 1)) * ((i + (M + 1) : ℕ) : ℝ)⁻¹ ≤
      2 * C * (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ := by
  rcases K with _ | K
  · rw [Finset.sum_range_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hC) (inv_nonneg.2 (Real.sqrt_nonneg _))
  · have h := tail_partial_le hC hA M K
    have hN : (0 : ℝ) < ((M + K + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hs : 0 < Real.sqrt ((M + K + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hN
    have h1 : (∑ n ∈ Finset.Icc 1 (M + K + 1), a n) * ((M + K + 1 : ℕ) : ℝ)⁻¹ ≤
        C * (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹ := by
      have e : ((M + K + 1 : ℕ) : ℝ)⁻¹ =
          (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hN.le]
      rw [e, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hs.le)
      calc (∑ n ∈ Finset.Icc 1 (M + K + 1), a n) * (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹
          ≤ C * Real.sqrt ((M + K + 1 : ℕ) : ℝ) * (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right (hA _) (inv_nonneg.2 hs.le)
        _ = C := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    have h2 : 0 ≤ (∑ n ∈ Finset.Icc 1 M, a n) * ((M + 1 : ℕ) : ℝ)⁻¹ :=
      mul_nonneg (Finset.sum_nonneg fun n _ => ha n) (inv_nonneg.2 (Nat.cast_nonneg _))
    have h3 : 0 ≤ C * (Real.sqrt ((M + K + 1 : ℕ) : ℝ))⁻¹ :=
      mul_nonneg hC (inv_nonneg.2 hs.le)
    linarith

/-- ∑_n Λ'(n)/n over non-primes (the higher prime powers) converges. -/
theorem summable_higherVonMangoldt_div :
    Summable (fun n : ℕ => higherVonMangoldt n * (n : ℝ)⁻¹) := by
  rw [← summable_nat_add_iff 1]
  exact summable_of_sum_range_le
    (fun i => mul_nonneg (higherVonMangoldt_nonneg _) (inv_nonneg.2 (Nat.cast_nonneg _)))
    (tail_sum_le higherVonMangoldt_nonneg chebyshev_const_nonneg sum_higherVonMangoldt_le_nat 0)

/-- The tail ∑_{p^k > M, k ≥ 2} log p/p^k is at most 6(log 4 + 4)/√(M+1). -/
theorem tsum_higherVonMangoldt_tail_le (M : ℕ) :
    ∑' i : ℕ, higherVonMangoldt (i + (M + 1)) * ((i + (M + 1) : ℕ) : ℝ)⁻¹ ≤
      6 * (Real.log 4 + 4) * (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ :=
  Real.tsum_le_of_sum_range_le
    (fun i => mul_nonneg (higherVonMangoldt_nonneg _) (inv_nonneg.2 (Nat.cast_nonneg _)))
    fun K => (tail_sum_le higherVonMangoldt_nonneg chebyshev_const_nonneg
      sum_higherVonMangoldt_le_nat M K).trans (le_of_eq (by ring))

/-- If |b(n)| ≤ 2Λ'(n), then ∑ b(n)/n converges absolutely. -/
theorem summable_div_of_abs_le_higher {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 2 * higherVonMangoldt n) :
    Summable (fun n : ℕ => b n * (n : ℝ)⁻¹) := by
  refine Summable.of_norm_bounded (summable_higherVonMangoldt_div.mul_left 2) fun n => ?_
  show ‖b n * (n : ℝ)⁻¹‖ ≤ 2 * (higherVonMangoldt n * (n : ℝ)⁻¹)
  rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb n) (inv_nonneg.2 (Nat.cast_nonneg _))

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (hf : f 0 = 0) :
    ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), f i = ∑ n ∈ Finset.Icc 1 N, f n
  | 0 => by simp [hf]
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_range_succ_eq_sum_Icc f hf N,
      Finset.sum_Icc_succ_top (by omega)]

/-- Removing higher prime powers: if |b(n)| ≤ 2Λ'(n), then for every y > 0
|∑_{1 ≤ n ≤ y} b(n)(1/n − 1/y) − ∑_n b(n)/n| ≤ 18(log 4 + 4) y^(−1/2). -/
theorem abs_weightedSum_sub_tsum_le {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 2 * higherVonMangoldt n)
    {y : ℝ} (hy : 0 < y) :
    |weightedSum b y - ∑' n : ℕ, b n * (n : ℝ)⁻¹| ≤
      18 * (Real.log 4 + 4) * y ^ (-(1 / 2 : ℝ)) := by
  have hL : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hsb := summable_div_of_abs_le_higher hb
  have hsplit : ∑ i ∈ Finset.range (⌊y⌋₊ + 1), b i * (i : ℝ)⁻¹ +
      ∑' i : ℕ, b (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹ =
      ∑' n : ℕ, b n * (n : ℝ)⁻¹ :=
    hsb.sum_add_tsum_nat_add (⌊y⌋₊ + 1)
  have hrange : ∑ i ∈ Finset.range (⌊y⌋₊ + 1), b i * (i : ℝ)⁻¹ =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (n : ℝ)⁻¹ :=
    sum_range_succ_eq_sum_Icc (fun n : ℕ => b n * (n : ℝ)⁻¹) (by simp) ⌊y⌋₊
  have hW : weightedSum b y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (n : ℝ)⁻¹ -
      y⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n := by
    rw [weightedSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hfin : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n| ≤ 2 * (3 * (Real.log 4 + 4) * Real.sqrt y) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, |b n| ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, 2 * higherVonMangoldt n :=
          Finset.sum_le_sum fun n _ => hb n
      _ = 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, higherVonMangoldt n := by rw [Finset.mul_sum]
      _ ≤ 2 * (3 * (Real.log 4 + 4) * Real.sqrt y) :=
          mul_le_mul_of_nonneg_left (sum_higherVonMangoldt_le y) zero_le_two
  have hs : Summable (fun i : ℕ => higherVonMangoldt (i + (⌊y⌋₊ + 1)) *
      ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹) :=
    (summable_nat_add_iff (⌊y⌋₊ + 1)).2 summable_higherVonMangoldt_div
  have htail : |∑' i : ℕ, b (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹| ≤
      12 * (Real.log 4 + 4) * (Real.sqrt ((⌊y⌋₊ + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded (hs.hasSum.mul_left 2) fun i => ?_).trans ?_
    · show ‖b (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹‖ ≤
        2 * (higherVonMangoldt (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb _) (inv_nonneg.2 (Nat.cast_nonneg _))
    · have := tsum_higherVonMangoldt_tail_le ⌊y⌋₊
      linarith
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hrp : y ^ (-(1 / 2 : ℝ)) = (Real.sqrt y)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hy.le]
  have hyy : y⁻¹ * Real.sqrt y = (Real.sqrt y)⁻¹ := by
    calc y⁻¹ * Real.sqrt y = (Real.sqrt y * Real.sqrt y)⁻¹ * Real.sqrt y := by
          rw [Real.mul_self_sqrt hy.le]
      _ = (Real.sqrt y)⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsy.ne', mul_one]
  have hNs : (Real.sqrt ((⌊y⌋₊ + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.sqrt y)⁻¹ := by
    refine inv_anti₀ hsy (Real.sqrt_le_sqrt ?_)
    push_cast
    exact (Nat.lt_floor_add_one y).le
  rw [hW, ← hsplit, hrange]
  have e : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (n : ℝ)⁻¹ - y⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n -
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n * (n : ℝ)⁻¹ +
        ∑' i : ℕ, b (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹) =
      -(y⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n +
        ∑' i : ℕ, b (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹) := by ring
  rw [e, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hy), hrp]
  calc y⁻¹ * |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, b n| +
        |∑' i : ℕ, b (i + (⌊y⌋₊ + 1)) * ((i + (⌊y⌋₊ + 1) : ℕ) : ℝ)⁻¹|
      ≤ y⁻¹ * (2 * (3 * (Real.log 4 + 4) * Real.sqrt y)) +
          12 * (Real.log 4 + 4) * (Real.sqrt y)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left hfin (inv_nonneg.2 hy.le))
          (htail.trans (mul_le_mul_of_nonneg_left hNs (by linarith)))
    _ = 18 * (Real.log 4 + 4) * (Real.sqrt y)⁻¹ := by
        rw [← hyy]
        ring

/-! #### The inert coefficients -/

/-- The prime-power part b vanishes at primes and equals the full coefficient elsewhere. -/
theorem inertHigherCoeff_eq (q D m : ℕ) :
    inertHigherCoeff q D m = if m.Prime then 0 else inertCoeff q D m := by
  rw [inertHigherCoeff, inertPrimeCoeff_eq]
  split_ifs <;> ring

/-- The prime-power part is nonnegative. -/
theorem inertHigherCoeff_nonneg (q D m : ℕ) : 0 ≤ inertHigherCoeff q D m := by
  rw [inertHigherCoeff_eq]
  split_ifs
  · exact le_rfl
  · exact inertCoeff_nonneg q D m

/-- The prime-power part is at most 2Λ' (so at most 2 log p at p^k, k ≥ 2, and 0 elsewhere). -/
theorem inertHigherCoeff_le (q D m : ℕ) : inertHigherCoeff q D m ≤ 2 * higherVonMangoldt m := by
  rw [inertHigherCoeff_eq, higherVonMangoldt]
  split_ifs
  · norm_num
  · exact inertCoeff_le q D m

/-- |b(m)| ≤ 2Λ'(m). -/
theorem abs_inertHigherCoeff_le (q D m : ℕ) :
    |inertHigherCoeff q D m| ≤ 2 * higherVonMangoldt m := by
  rw [abs_of_nonneg (inertHigherCoeff_nonneg q D m)]
  exact inertHigherCoeff_le q D m

/-- The prime-power constant ∑ b(m)/m converges absolutely. -/
theorem summable_inertHigherCoeff_div (q D : ℕ) :
    Summable (fun m : ℕ => inertHigherCoeff q D m * (m : ℝ)⁻¹) :=
  summable_div_of_abs_le_higher (abs_inertHigherCoeff_le q D)

/-- The prime-power part of S_D is within 18(log 4 + 4) y^(−1/2) of its constant P_D, uniformly
in q and D. -/
theorem abs_weightedSum_inertHigher_sub_le (q D : ℕ) {y : ℝ} (hy : 0 < y) :
    |weightedSum (inertHigherCoeff q D) y - inertHigherConstant q D| ≤
      18 * (Real.log 4 + 4) * y ^ (-(1 / 2 : ℝ)) :=
  abs_weightedSum_sub_tsum_le (abs_inertHigherCoeff_le q D) hy

/-- S_D = S'_D + (prime-power part). -/
theorem inertSum_eq_add (q D : ℕ) (y : ℝ) :
    inertSum q D y = inertPrimeSum q D y + weightedSum (inertHigherCoeff q D) y := by
  simp only [inertSum, inertPrimeSum, weightedSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inertHigherCoeff]
  ring

/-- A bound C y^(−1/2) for S_D − log y/φ(q) − c gives the bound (C + 18(log 4 + 4)) y^(−1/2) for
S'_D − log y/φ(q) − (c − P_D). -/
theorem abs_inertPrimeSum_sub_le {q D : ℕ} {c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y →
      |inertSum q D y - (Nat.totient q : ℝ)⁻¹ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    |inertPrimeSum q D y - (Nat.totient q : ℝ)⁻¹ * Real.log y - (c - inertHigherConstant q D)| ≤
      (C + 18 * (Real.log 4 + 4)) * y ^ (-(1 / 2 : ℝ)) := by
  have h1 := h y hy
  have h2 := abs_weightedSum_inertHigher_sub_le q D (by linarith : (0 : ℝ) < y)
  rw [inertSum_eq_add] at h1
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Under |R_D(y)| ≤ C y^(−1/2) for y ≥ 1, the prime-only constant exists and equals c_D − P_D. -/
theorem inertPrimeConstant_eq {q D : ℕ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    inertPrimeConstant q D = inertConstant q D - inertHigherConstant q D :=
  weightedConstant_eq_of_bound (fun y hy => abs_inertPrimeSum_sub_le (c := inertConstant q D) hR hy)

/-- Under |R_D(y)| ≤ C y^(−1/2) for y ≥ 1, the prime-only remainder satisfies
|R'_D(y)| ≤ (C + 18(log 4 + 4)) y^(−1/2) for y ≥ 1. -/
theorem abs_inertPrimeRemainder_le {q D : ℕ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ))) {y : ℝ}
    (hy : 1 ≤ y) :
    |inertPrimeRemainder q D y| ≤ (C + 18 * (Real.log 4 + 4)) * y ^ (-(1 / 2 : ℝ)) :=
  abs_weightedRemainder_le_of_bound
    (fun y hy => abs_inertPrimeSum_sub_le (c := inertConstant q D) hR hy) hy

/-- Under |R_D(y)| ≤ C y^(−1/2) for y ≥ 1, the prime-only Gaussian average satisfies
|A'_D(u)| ≤ (C + 18(log 4 + 4)) e^(1/8) e^(u/2) for every real u. -/
theorem abs_inertPrimeSmooth_le {q D : ℕ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |inertPrimeSmooth q D u| ≤
      (C + 18 * (Real.log 4 + 4)) * Real.exp (1 / 8) * Real.exp (u / 2) :=
  abs_logGaussSmooth_le (fun y hy => abs_inertPrimeRemainder_le hR hy) u

end

end Farey
