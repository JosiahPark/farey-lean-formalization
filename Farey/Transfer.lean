import Farey.Mellin
import Farey.PowerSaving
import Farey.MeanSquare
import Mathlib.Analysis.PSeries

/-!
# E23, E24 · Transfer of a Mertens envelope to F, V, V* and J_K (Theorem 5.1, (5.1), (5.3), (5.4))

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 5, Theorem 5.1 and the first paragraph of its
proof. Item E1 (Theorem 5.1) is split into E23 (this file: the transfer to F and V), E24 (the
transfer to V* and J_K under RH), E25 (the energy bound (5.2)), E26 (the two cited envelopes) and
the assembly E1. E24 and E25 are proved below; E26 is planned for this file.

The envelope B is an arbitrary function that is nondecreasing on [1, ∞) with B(1) ≥ 0 (the paper
asks for a positive nondecreasing function), and the Mertens input is the hypothesis
|M(n)| ≤ C √n B(n) for every n ≥ 1. The paper takes it from Balazard–de Roton or from
Bui–Florea–Heycock under RH; here it is only a hypothesis, and RH is not used.
F(x) = ∑_{a ≤ x} M(x/a)/a is `fareyF ⌊x⌋₊`, M(x) is `mertens ⌊x⌋₊` and V is `signedV`.

## Proved here (E23)

With Z = ∑_{a ≥ 1} a^(−3/2) (`zetaThreeHalves`, the value ζ(3/2), which is not computed here):

* `zetaThreeHalves_nonneg`: Z ≥ 0;
* `const_nonneg_of_envelope`: the hypothesis forces C ≥ 0 (since M(1) = 1);
* `abs_fareyF_le_of_envelope`: |F(x)| ≤ Z C √x B(x) for every real x ≥ 1, from
  |F(x)| ≤ ∑_{a ≤ x} |M(x/a)|/a, √⌊x/a⌋ ≤ √x/√a and B(⌊x/a⌋) ≤ B(x);
* `mertens_add_fareyF_le_of_envelope`: (5.1) with explicit constant,
  |M(x)| + |F(x)| ≤ (1 + Z) C √x B(x) for x ≥ 1;
* `abs_signedV_le_of_envelope`: the V half of (5.3), |V(X)| ≤ Z C √X B(X) for X ≥ 1, by
  averaging the bound for F(X/t) over 1 ≤ t ≤ 2 (`signedV_eq_integral`, item B9).

## Proved here (E24)

Assume moreover the 1/4-Lipschitz profile B(x e^z) ≤ e^(z/4) B(x) for x ≥ 1 and z ≥ 0, and let
`transferMoment` be E[e^(Z/2 + Z₊/4)] for a standard Gaussian Z:

* `transferMoment_nonneg`: this moment is nonnegative (and finite: the weight is at most
  e^(3z/4) + e^(z/2));
* `abs_smoothV_le_of_envelope`: the V* half of (5.3), |V*(X)| ≤ C′ √X B(X) for X ≥ 1 with
  C′ = Z C E[e^(Z/2 + Z₊/4)], from |V(X e^z)| ≤ Z C √X B(X) e^(z/2 + z₊/4) (E23, and V = 0
  below 1) and Gaussian averaging;
* `abs_quadJ_le_of_envelope_of_rh`: (5.3) and (5.4) for J_K, under RH and with B(1) > 0: for
  every K ≥ 0 there is C_K with |J_K(X)| ≤ C_K B(X) whenever log X ≥ 1, from Theorem 3.1 under
  RH (H1, `reconstruction_of_rh`).

## Proved here (E25)

* `energy_le_sum_of_envelope`: E(n) ≤ Z²C² n⁻¹ ∑_{d≤n} B(n/d)²/d for n ≥ 1, from Lemma 2.1 in
  the form 12mE(n) + 1 = ∑_{d≤n} w(d) F(n/d)² (B3), w ≤ 1, E23 and n² ≤ 12m (F1);
* `energy_le_log_of_envelope`: hence E(n) ≤ Z²C² B(n)²(1 + log n)/n;
* `energy_le_of_envelope_profile`: (5.2). If B is positive and g(u) = log B(e^u) satisfies, for
  some c > 0, θ < 1, L₀ > 0 and every L ≥ L₀, g(L) > 0, g(L/2) ≤ θ g(L) and
  g(u) − g(v) ≥ c(u − v) g(L)/L for L/2 ≤ v ≤ u ≤ L, then E(n) ≤ A B(n)²(1 + L/g(L))/n for
  L = log n ≥ L₀. The sum over d ≤ √n is compared with ζ(1 + α) ≤ (1 + α)/α for
  α = 2c g(L)/L, and the rest is at most e^(2θ g(L))(1 + L).

## Not proved here

The properties
of the envelopes B_η and B_C (E26), and the cited Mertens bounds themselves, which stay explicit
hypotheses.
-/

namespace Farey
noncomputable section

open Finset

/-- E23. The constant Z = ∑_{a ≥ 1} a^(−3/2) of the proof of Theorem 5.1 (the term a = 0 is
zero in Lean). It equals ζ(3/2); that value is not used. -/
def zetaThreeHalves : ℝ := ∑' a : ℕ, 1 / (a : ℝ) ^ (3 / 2 : ℝ)

private lemma summable_three_halves : Summable (fun a : ℕ => 1 / (a : ℝ) ^ (3 / 2 : ℝ)) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

/-- E23. Z ≥ 0. -/
theorem zetaThreeHalves_nonneg : 0 ≤ zetaThreeHalves :=
  tsum_nonneg fun a => by positivity

private lemma sum_le_zetaThreeHalves (N : ℕ) :
    ∑ a ∈ Icc 1 N, 1 / (a : ℝ) ^ (3 / 2 : ℝ) ≤ zetaThreeHalves :=
  summable_three_halves.sum_le_tsum _ (fun a _ => by positivity)

private lemma rpow_three_halves {a : ℝ} (ha : 0 < a) : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma mertens_one : mertens 1 = 1 := by simp [mertens]

private lemma fareyF_zero : fareyF 0 = 0 := by
  rw [fareyF, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]

private lemma envelope_nonneg {B : ℝ → ℝ} (hB : MonotoneOn B (Set.Ici 1)) (hB1 : 0 ≤ B 1)
    {x : ℝ} (hx : 1 ≤ x) : 0 ≤ B x :=
  hB1.trans (hB (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

/-- C √y B(y) ≤ C √x B(x) for 1 ≤ y ≤ x. -/
private lemma envelope_mono {B : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) {y x : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    C * Real.sqrt y * B y ≤ C * Real.sqrt x * B x := by
  have hBy := envelope_nonneg hB hB1 hy
  have hBxy : B y ≤ B x := hB (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (hy.trans hyx)) hyx
  have hs : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
  have h := mul_le_mul hs hBxy hBy (Real.sqrt_nonneg x)
  calc C * Real.sqrt y * B y = C * (Real.sqrt y * B y) := by ring
    _ ≤ C * (Real.sqrt x * B x) := mul_le_mul_of_nonneg_left h hC
    _ = C * Real.sqrt x * B x := by ring

/-- E23. The hypothesis |M(n)| ≤ C √n B(n) with B(1) ≥ 0 forces C ≥ 0, since M(1) = 1. -/
theorem const_nonneg_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB1 : 0 ≤ B 1)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n) : 0 ≤ C := by
  have h := hM 1 le_rfl
  rw [mertens_one] at h
  norm_num at h
  rcases le_or_gt 0 C with hC | hC
  · exact hC
  · nlinarith [mul_nonneg (neg_nonneg.mpr hC.le) hB1]

/-- E23. Theorem 5.1, first step: if B is nondecreasing on [1, ∞) with B(1) ≥ 0 and
|M(n)| ≤ C √n B(n) for n ≥ 1, then |F(x)| ≤ Z C √x B(x) for every real x ≥ 1, where
F(x) = ∑_{a ≤ x} M(x/a)/a and Z = ∑_{a ≥ 1} a^(−3/2). -/
theorem abs_fareyF_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {x : ℝ} (hx : 1 ≤ x) :
    |fareyF ⌊x⌋₊| ≤ zetaThreeHalves * C * Real.sqrt x * B x := by
  have hC := const_nonneg_of_envelope hB1 hM
  have hx0 : 0 < x := by linarith
  have hBx := envelope_nonneg hB hB1 hx
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hK : 0 ≤ C * Real.sqrt x * B x := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg x)) hBx
  unfold fareyF
  calc |∑ a ∈ Icc 1 ⌊x⌋₊, (mertens (⌊x⌋₊ / a) : ℝ) / a|
      ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, |(mertens (⌊x⌋₊ / a) : ℝ) / a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, 1 / (a : ℝ) ^ (3 / 2 : ℝ) * (C * Real.sqrt x * B x) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨ha1, haN⟩ := mem_Icc.mp ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
        have hq1 : 1 ≤ ⌊x⌋₊ / a := Nat.div_pos haN ha1
        have hq1' : (1 : ℝ) ≤ ((⌊x⌋₊ / a : ℕ) : ℝ) := by exact_mod_cast hq1
        have hqN : ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.div_le_self ⌊x⌋₊ a)).trans hNx
        have hqa : ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ x / a := by
          rw [le_div_iff₀ ha0]
          have h : ((⌊x⌋₊ / a : ℕ) : ℝ) * a ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ a
          exact h.trans hNx
        have hBq := envelope_nonneg hB hB1 hq1'
        have hBqx : B ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ B x :=
          hB (Set.mem_Ici.mpr hq1') (Set.mem_Ici.mpr hx) hqN
        have hsq : Real.sqrt ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ Real.sqrt x / Real.sqrt a := by
          rw [← Real.sqrt_div hx0.le]
          exact Real.sqrt_le_sqrt hqa
        rw [abs_div, abs_of_pos ha0, rpow_three_halves ha0, div_le_iff₀ ha0]
        calc |(mertens (⌊x⌋₊ / a) : ℝ)|
            ≤ C * Real.sqrt ((⌊x⌋₊ / a : ℕ) : ℝ) * B ((⌊x⌋₊ / a : ℕ) : ℝ) := hM _ hq1
          _ ≤ C * (Real.sqrt x / Real.sqrt a) * B x :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq hC) hBqx hBq
                (mul_nonneg hC (div_nonneg (Real.sqrt_nonneg x) hsa.le))
          _ = 1 / (a * Real.sqrt a) * (C * Real.sqrt x * B x) * a := by
              have hane : (a : ℝ) ≠ 0 := ha0.ne'
              have hsne : Real.sqrt a ≠ 0 := hsa.ne'
              field_simp
    _ = (∑ a ∈ Icc 1 ⌊x⌋₊, 1 / (a : ℝ) ^ (3 / 2 : ℝ)) * (C * Real.sqrt x * B x) := by
        rw [sum_mul]
    _ ≤ zetaThreeHalves * (C * Real.sqrt x * B x) :=
        mul_le_mul_of_nonneg_right (sum_le_zetaThreeHalves _) hK
    _ = zetaThreeHalves * C * Real.sqrt x * B x := by ring

/-- E23. Equation (5.1) of Theorem 5.1 with an explicit constant: under the hypotheses of
`abs_fareyF_le_of_envelope`, |M(x)| + |F(x)| ≤ (1 + Z) C √x B(x) for every real x ≥ 1. -/
theorem mertens_add_fareyF_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {x : ℝ} (hx : 1 ≤ x) :
    |(mertens ⌊x⌋₊ : ℝ)| + |fareyF ⌊x⌋₊| ≤ (1 + zetaThreeHalves) * C * Real.sqrt x * B x := by
  have hC := const_nonneg_of_envelope hB1 hM
  have hx0 : 0 < x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hN1' : (1 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN1
  have hm := (hM _ hN1).trans (envelope_mono hC hB hB1 hN1' (Nat.floor_le hx0.le))
  have hf := abs_fareyF_le_of_envelope hB hB1 hM hx
  have he : (1 + zetaThreeHalves) * C * Real.sqrt x * B x =
      C * Real.sqrt x * B x + zetaThreeHalves * C * Real.sqrt x * B x := by ring
  rw [he]
  exact add_le_add hm hf

/-- E23. The V half of (5.3): under the hypotheses of `abs_fareyF_le_of_envelope`,
|V(X)| ≤ Z C √X B(X) for every X ≥ 1, by averaging F(X/t) over 1 ≤ t ≤ 2. -/
theorem abs_signedV_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {X : ℝ} (hX : 1 ≤ X) :
    |signedV X| ≤ zetaThreeHalves * C * Real.sqrt X * B X := by
  have hC := const_nonneg_of_envelope hB1 hM
  have hBX := envelope_nonneg hB hB1 hX
  have hK : 0 ≤ zetaThreeHalves * C * Real.sqrt X * B X :=
    mul_nonneg (mul_nonneg (mul_nonneg zetaThreeHalves_nonneg hC) (Real.sqrt_nonneg X)) hBX
  have h : ∀ t ∈ Set.uIoc (1 : ℝ) 2,
      ‖fareyF ⌊X / t⌋₊‖ ≤ zetaThreeHalves * C * Real.sqrt X * B X := by
    intro t ht
    rw [Set.uIoc_of_le one_le_two] at ht
    obtain ⟨ht1, -⟩ := ht
    rw [Real.norm_eq_abs]
    rcases lt_or_ge (X / t) 1 with hlt | hge
    · rw [Nat.floor_eq_zero.mpr hlt, fareyF_zero, abs_zero]
      exact hK
    · have hXt : X / t ≤ X := div_le_self (by linarith) ht1.le
      refine (abs_fareyF_le_of_envelope hB hB1 hM hge).trans ?_
      have hm := envelope_mono (mul_nonneg zetaThreeHalves_nonneg hC) hB hB1 hge hXt
      exact hm
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [signedV_eq_integral]
  calc |∫ t in (1 : ℝ)..2, fareyF ⌊X / t⌋₊| = ‖∫ t in (1 : ℝ)..2, fareyF ⌊X / t⌋₊‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ zetaThreeHalves * C * Real.sqrt X * B X * |(2 : ℝ) - 1| := hI
    _ = zetaThreeHalves * C * Real.sqrt X * B X := by norm_num


/-! ## E24 · Transfer to V* and J_K -/

section E24

open MeasureTheory ProbabilityTheory

/-- E24. The Gaussian moment E[e^(Z/2 + Z₊/4)] for a standard Gaussian Z, the factor in the
constant C′ = Z C E[e^(Z/2 + Z₊/4)] of the bound for V*. -/
def transferMoment : ℝ :=
  ∫ z, Real.exp (z / 2 + max z 0 / 4) ∂gaussianReal 0 1

private lemma measurable_transferWeight :
    Measurable fun z : ℝ => Real.exp (z / 2 + max z 0 / 4) :=
  Real.measurable_exp.comp
    ((measurable_id.div_const 2).add ((measurable_id.max measurable_const).div_const 4))

private lemma integrable_transferWeight :
    Integrable (fun z : ℝ => Real.exp (z / 2 + max z 0 / 4)) (gaussianReal 0 1) := by
  have hi : Integrable (fun z : ℝ => Real.exp ((3 / 4) * z) + Real.exp ((1 / 2) * z))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (3 / 4)).add (integrable_exp_mul_gaussianReal (1 / 2))
  refine hi.mono' measurable_transferWeight.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  show ‖Real.exp (z / 2 + max z 0 / 4)‖ ≤ Real.exp ((3 / 4) * z) + Real.exp ((1 / 2) * z)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz]
    have : Real.exp (z / 2 + z / 4) = Real.exp ((3 / 4) * z) := by congr 1; ring
    rw [this]
    linarith [Real.exp_pos ((1 / 2) * z)]
  · rw [max_eq_right hz]
    have : Real.exp (z / 2 + 0 / 4) = Real.exp ((1 / 2) * z) := by congr 1; ring
    rw [this]
    linarith [Real.exp_pos ((3 / 4) * z)]

/-- E24. The moment E[e^(Z/2 + Z₊/4)] is nonnegative. -/
theorem transferMoment_nonneg : 0 ≤ transferMoment :=
  integral_nonneg fun z => (Real.exp_pos _).le

/-- √(X e^z) = √X e^(z/2). -/
private lemma sqrt_mul_exp {X : ℝ} (hX : 0 ≤ X) (z : ℝ) :
    Real.sqrt (X * Real.exp z) = Real.sqrt X * Real.exp (z / 2) := by
  have h : Real.exp z = Real.exp (z / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.sqrt_mul hX, h, Real.sqrt_sq (Real.exp_pos _).le]

/-- E24. The V* half of (5.3). Let B be nondecreasing on [1, ∞) with B(1) ≥ 0, with the
1/4-Lipschitz profile B(x e^z) ≤ e^(z/4) B(x) for x ≥ 1 and z ≥ 0, and |M(n)| ≤ C √n B(n) for
n ≥ 1. Then |V*(X)| ≤ C′ √X B(X) for X ≥ 1 with C′ = Z C E[e^(Z/2 + Z₊/4)]: by E23,
|V(X e^z)| ≤ Z C √X B(X) e^(z/2 + z₊/4), and V vanishes below 1. -/
theorem abs_smoothV_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hprof : ∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z → B (x * Real.exp z) ≤ Real.exp (z / 4) * B x)
    {X : ℝ} (hX : 1 ≤ X) :
    |smoothV X| ≤ zetaThreeHalves * C * transferMoment * Real.sqrt X * B X := by
  have hX0 : 0 < X := by linarith
  have hC := const_nonneg_of_envelope hB1 hM
  have hZC : 0 ≤ zetaThreeHalves * C := mul_nonneg zetaThreeHalves_nonneg hC
  have hBX := envelope_nonneg hB hB1 hX
  have hK : 0 ≤ zetaThreeHalves * C * Real.sqrt X * B X :=
    mul_nonneg (mul_nonneg hZC (Real.sqrt_nonneg X)) hBX
  have hm : Measurable (fun z => signedV (X * Real.exp z)) :=
    measurable_signedV.comp (measurable_const.mul Real.measurable_exp)
  have hi : Integrable (fun z => zetaThreeHalves * C * Real.sqrt X * B X *
      Real.exp (z / 2 + max z 0 / 4)) (gaussianReal 0 1) :=
    integrable_transferWeight.const_mul _
  have h (z : ℝ) : ‖signedV (X * Real.exp z)‖ ≤
      zetaThreeHalves * C * Real.sqrt X * B X * Real.exp (z / 2 + max z 0 / 4) := by
    rw [Real.norm_eq_abs]
    rcases lt_or_ge (X * Real.exp z) 1 with hz | hz
    · rw [signedV_eq_zero hz, abs_zero]
      exact mul_nonneg hK (Real.exp_pos _).le
    have hV := abs_signedV_le_of_envelope hB hB1 hM hz
    have hBz : B (X * Real.exp z) ≤ Real.exp (max z 0 / 4) * B X := by
      rcases le_total 0 z with hz0 | hz0
      · rw [max_eq_left hz0]
        exact hprof X hX z hz0
      · rw [max_eq_right hz0, zero_div, Real.exp_zero, one_mul]
        have hle : X * Real.exp z ≤ X :=
          mul_le_of_le_one_right hX0.le ((Real.exp_le_exp.mpr hz0).trans_eq Real.exp_zero)
        exact hB (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr hX) hle
    refine hV.trans ?_
    rw [sqrt_mul_exp hX0.le, Real.exp_add]
    have hs : 0 ≤ zetaThreeHalves * C * (Real.sqrt X * Real.exp (z / 2)) :=
      mul_nonneg hZC (mul_nonneg (Real.sqrt_nonneg X) (Real.exp_pos _).le)
    calc zetaThreeHalves * C * (Real.sqrt X * Real.exp (z / 2)) * B (X * Real.exp z)
        ≤ zetaThreeHalves * C * (Real.sqrt X * Real.exp (z / 2)) *
            (Real.exp (max z 0 / 4) * B X) := mul_le_mul_of_nonneg_left hBz hs
      _ = zetaThreeHalves * C * Real.sqrt X * B X *
            (Real.exp (z / 2) * Real.exp (max z 0 / 4)) := by ring
  rw [smoothV, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ h)).trans (le_of_eq ?_)
  rw [integral_const_mul, transferMoment]
  ring

/-- E24. The J_K half of (5.3) and (5.4). Under RH and the hypotheses of
`abs_smoothV_le_of_envelope` with B(1) > 0, for every K ≥ 0 there is C_K with
|J_K(X)| ≤ C_K B(X) whenever log X ≥ 1, from Theorem 3.1 under RH (H1,
`reconstruction_of_rh`). -/
theorem abs_quadJ_le_of_envelope_of_rh (hrh : RiemannHypothesis) {B : ℝ → ℝ} {C : ℝ}
    (hB : MonotoneOn B (Set.Ici 1)) (hB1 : 0 < B 1)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hprof : ∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z → B (x * Real.exp z) ≤ Real.exp (z / 4) * B x)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ CK : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤ CK * B X := by
  obtain ⟨C0, h0⟩ := reconstruction_of_rh hrh hK
  refine ⟨zetaThreeHalves * C * transferMoment + |C0| / B 1, fun X hX hL => ?_⟩
  have hX1 : 1 ≤ X := by
    by_contra hc
    have := Real.log_neg hX (not_le.mp hc)
    linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hBX : B 1 ≤ B X := hB (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hX1) hX1
  -- the reconstruction error is at most |C0| ≤ (|C0| / B 1) B(X)
  have hr := h0 X hX hL
  have he : Real.exp (-(K * Real.log (Real.log X))) ≤ 1 := by
    have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL
    calc Real.exp (-(K * Real.log (Real.log X))) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have hsl : 1 ≤ Real.sqrt (Real.log X) := by
    have h := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_one] at h
  have hq0 : 0 ≤ Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
    div_nonneg (Real.exp_pos _).le (by linarith)
  have hq1 : Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) ≤ 1 :=
    (div_le_one (by linarith)).mpr (he.trans hsl)
  have herr : C0 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) ≤
      |C0| / B 1 * B X := by
    rw [mul_div_assoc]
    calc C0 * (Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X))
        ≤ |C0| * (Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C0) hq0
      _ ≤ |C0| * 1 := mul_le_mul_of_nonneg_left hq1 (abs_nonneg C0)
      _ = |C0| / B 1 * B 1 := by rw [mul_one, div_mul_cancel₀ _ hB1.ne']
      _ ≤ |C0| / B 1 * B X :=
          mul_le_mul_of_nonneg_left hBX (div_nonneg (abs_nonneg C0) hB1.le)
  -- the smoothed term
  have hV := abs_smoothV_le_of_envelope hB hB1.le hM hprof hX1
  have hw : |smoothV X / Real.sqrt X| ≤ zetaThreeHalves * C * transferMoment * B X := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc |smoothV X| ≤ zetaThreeHalves * C * transferMoment * Real.sqrt X * B X := hV
      _ = zetaThreeHalves * C * transferMoment * B X * Real.sqrt X := by ring
  rw [add_mul, abs_le]
  constructor <;>
    linarith [le_abs_self (quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X),
      neg_abs_le (quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X),
      le_abs_self (smoothV X / Real.sqrt X), neg_abs_le (smoothV X / Real.sqrt X)]

end E24


/-! ## E25 · Energy transfer, (5.2) -/

section E25

/-- ∑_{1 ≤ d ≤ n} d^(−σ) ≤ σ/(σ − 1) for σ > 1, from ζ(σ) ≤ σ/(σ − 1). -/
private lemma sum_one_div_rpow_le {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hσ' : 1 < ((σ : ℂ)).re := by rwa [Complex.ofReal_re]
  have hζ : riemannZeta (σ : ℂ) = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hσ', Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (x := (k : ℝ) + 1) (by positivity)]
    simp
  have hz := norm_zeta_le_of_one_lt_re hσ'
  rw [hζ, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun k => by positivity),
    Complex.ofReal_re] at hz
  have hs : Summable fun d : ℕ => 1 / (d : ℝ) ^ σ := Real.summable_one_div_nat_rpow.mpr hσ
  have h1 : ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ σ ≤ ∑' d : ℕ, 1 / (d : ℝ) ^ σ :=
    hs.sum_le_tsum _ (fun d _ => by positivity)
  have h2 : ∑' d : ℕ, 1 / (d : ℝ) ^ σ = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ σ := by
    rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith), div_zero, zero_add]
    exact tsum_congr fun k => by first | rfl | (push_cast; ring) | simp
  linarith

/-- E25. Lemma 2.1 (B3) with w ≤ 1, E23 and m ≥ n²/12 (F1): for n ≥ 1,
E(n) ≤ Z²C² n⁻¹ ∑_{d≤n} B(n/d)²/d. -/
theorem energy_le_sum_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {n : ℕ} (hn : 1 ≤ n) :
    energy (positiveNodes n).card (node n) ≤
      zetaThreeHalves ^ 2 * C ^ 2 / n * ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d := by
  obtain ⟨h12, hG⟩ := lemma_2_1 n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 ≤
      zetaThreeHalves ^ 2 * C ^ 2 * n * (B ((n : ℝ) / d) ^ 2 / d) := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hx1 : 1 ≤ (n : ℝ) / d := by
      rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hdn
    have hF := abs_fareyF_le_of_envelope hB hB1 hM hx1
    have hfl : ⌊(n : ℝ) / d⌋₊ = n / d := by
      rw [Nat.floor_eq_iff (by positivity)]
      refine ⟨Nat.cast_div_le, ?_⟩
      have h1 : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = n := by
        exact_mod_cast Nat.div_add_mod n d
      have h2 : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt n (by omega)
      rw [div_lt_iff₀ hd0]
      linarith
    rw [hfl] at hF
    have hF2 : fareyF (n / d) ^ 2 ≤
        (zetaThreeHalves * C * Real.sqrt ((n : ℝ) / d) * B ((n : ℝ) / d)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hF 2
    have hsq : (zetaThreeHalves * C * Real.sqrt ((n : ℝ) / d) * B ((n : ℝ) / d)) ^ 2 =
        zetaThreeHalves ^ 2 * C ^ 2 * n * (B ((n : ℝ) / d) ^ 2 / d) := by
      rw [show (zetaThreeHalves * C * Real.sqrt ((n : ℝ) / d) * B ((n : ℝ) / d)) ^ 2 =
          zetaThreeHalves ^ 2 * C ^ 2 * Real.sqrt ((n : ℝ) / d) ^ 2 * B ((n : ℝ) / d) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      ring
    calc weight d * fareyF (n / d) ^ 2 ≤ 1 * fareyF (n / d) ^ 2 :=
          mul_le_mul_of_nonneg_right (weight_le_one d) (sq_nonneg _)
      _ ≤ _ := by rw [one_mul, ← hsq]; exact hF2
  have hsum : gcdForm n ≤
      zetaThreeHalves ^ 2 * C ^ 2 * n * ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d := by
    rw [hG, mul_sum]; exact sum_le_sum hterm
  have hcard : (n : ℝ) ^ 2 ≤ 12 * ((positiveNodes n).card : ℝ) := by
    exact_mod_cast (node_card_bounds n).1
  have hE0 := energy_nonneg (positiveNodes n).card (node n)
  have hprod := mul_le_mul_of_nonneg_right hcard hE0
  have key : (n : ℝ) * (energy (positiveNodes n).card (node n) * n) ≤
      (n : ℝ) * (zetaThreeHalves ^ 2 * C ^ 2 *
        ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  exact le_of_mul_le_mul_left key hn0

/-- E25. With B(n/d) ≤ B(n) and ∑_{d≤n} 1/d ≤ 1 + log n:
E(n) ≤ Z²C² B(n)²(1 + log n)/n for n ≥ 1. -/
theorem energy_le_log_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {n : ℕ} (hn : 1 ≤ n) :
    energy (positiveNodes n).card (node n) ≤
      zetaThreeHalves ^ 2 * C ^ 2 * B n ^ 2 * (1 + Real.log n) / n := by
  have h := energy_le_sum_of_envelope hB hB1 hM hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  have hS : ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤ B n ^ 2 * (1 + Real.log n) := by
    calc ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤ ∑ d ∈ Icc 1 n, B n ^ 2 * (d : ℝ)⁻¹ := by
          refine sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
          have hx1 : 1 ≤ (n : ℝ) / d := by
            rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hdn
          have hxn : (n : ℝ) / d ≤ n := div_le_self hn0.le (by exact_mod_cast hd1)
          have hBx := envelope_nonneg hB hB1 hx1
          have hBle : B ((n : ℝ) / d) ≤ B n :=
            hB (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr (hx1.trans hxn)) hxn
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBx hBle 2) (by positivity)
      _ = B n ^ 2 * ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ B n ^ 2 * (1 + Real.log n) := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
  have hZC : 0 ≤ zetaThreeHalves ^ 2 * C ^ 2 / n := by positivity
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hS hZC) ?_)
  ring

set_option maxHeartbeats 800000 in
/-- E25. Theorem 5.1, (5.2), for a general envelope. Let B be positive and nondecreasing on
[1, ∞) with |M(n)| ≤ C √n B(n), and let g(u) = log B(e^u). Suppose that for some c > 0, θ < 1
and L₀ > 0, every L ≥ L₀ has g(L) > 0, g(L/2) ≤ θ g(L), and
g(u) − g(v) ≥ c(u − v) g(L)/L for L/2 ≤ v ≤ u ≤ L. Then there is A with
E(n) ≤ A B(n)² (1 + L/g(L))/n for L = log n ≥ L₀.

Proof: B(n/d)² ≤ B(n)² d^(−α) with α = 2c g(L)/L when log d ≤ L/2, and B(n/d)² ≤ e^(2θ g(L))
otherwise; ∑ d^(−1−α) ≤ 1 + 1/α (ζ(1 + α) ≤ (1 + α)/α) and ∑ 1/d ≤ 1 + L, and
(1 + L) e^(−2(1−θ) g(L)) ≤ (1 + 1/(2(1 − θ)))(1 + L/g(L)). -/
theorem energy_le_of_envelope_profile {B : ℝ → ℝ} {C c θ L₀ : ℝ}
    (hB : MonotoneOn B (Set.Ici 1)) (hBpos : ∀ x : ℝ, 1 ≤ x → 0 < B x)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hc : 0 < c) (hθ : θ < 1) (hL₀ : 0 < L₀)
    (hg : ∀ L : ℝ, L₀ ≤ L → 0 < Real.log (B (Real.exp L)) ∧
      Real.log (B (Real.exp (L / 2))) ≤ θ * Real.log (B (Real.exp L)) ∧
      ∀ u v : ℝ, L / 2 ≤ v → v ≤ u → u ≤ L →
        c * (u - v) * Real.log (B (Real.exp L)) / L ≤
          Real.log (B (Real.exp u)) - Real.log (B (Real.exp v))) :
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → L₀ ≤ Real.log n →
      energy (positiveNodes n).card (node n) ≤
        A * B n ^ 2 * (1 + Real.log n / Real.log (B n)) / n := by
  refine ⟨zetaThreeHalves ^ 2 * C ^ 2 * ((1 + 1 / (2 * c)) + (1 + 1 / (2 * (1 - θ)))),
    fun n hn hL => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB1 : 0 ≤ B 1 := (hBpos 1 le_rfl).le
  have h := energy_le_sum_of_envelope hB hB1 hM hn
  have hH : ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
  rw [← hLdef] at hL hH ⊢
  have hLpos : 0 < L := by linarith
  have hexpL : Real.exp L = n := by rw [hLdef, Real.exp_log hn0]
  obtain ⟨hG0, hhalf, hprof⟩ := hg L hL
  rw [hexpL] at hG0 hhalf hprof
  obtain ⟨G, hGdef⟩ : ∃ G, G = Real.log (B n) := ⟨_, rfl⟩
  rw [← hGdef] at hG0 hhalf hprof ⊢
  have hBn : B n = Real.exp G := by rw [hGdef, Real.exp_log (hBpos n hn1)]
  obtain ⟨α, hαdef⟩ : ∃ α, α = 2 * c * G / L := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hαdef]; exact div_pos (mul_pos (mul_pos two_pos hc) hG0) hLpos
  -- each term of the sum
  have hterm : ∀ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤
      B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) + Real.exp (2 * θ * G) * (d : ℝ)⁻¹ := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hx1 : 1 ≤ (n : ℝ) / d := by
      rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hdn
    have hx0 : 0 < (n : ℝ) / d := by positivity
    have hBx : 0 < B ((n : ℝ) / d) := hBpos _ hx1
    obtain ⟨u, hudef⟩ : ∃ u, u = Real.log ((n : ℝ) / d) := ⟨_, rfl⟩
    have hexpu : Real.exp u = (n : ℝ) / d := by rw [hudef, Real.exp_log hx0]
    have hu : u = L - Real.log d := by rw [hudef, Real.log_div hn0.ne' hd0.ne', hLdef]
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
    have huL : u ≤ L := by linarith
    have hT1 : 0 ≤ B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) := by positivity
    have hT2 : 0 ≤ Real.exp (2 * θ * G) * (d : ℝ)⁻¹ := by positivity
    rcases le_or_gt (L / 2) u with hu2 | hu2
    · have hp := hprof L u hu2 huL le_rfl
      rw [hexpL, ← hGdef, hexpu] at hp
      have e1 : B ((n : ℝ) / d) ^ 2 / d =
          Real.exp (2 * Real.log (B ((n : ℝ) / d)) - Real.log d) := by
        rw [Real.exp_sub, Real.exp_log hd0, two_mul, Real.exp_add, Real.exp_log hBx, sq]
      have e2 : B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) =
          Real.exp (2 * G - (1 + α) * Real.log d) := by
        rw [Real.exp_sub, two_mul, Real.exp_add, ← hBn, Real.rpow_def_of_pos hd0,
          mul_comm (Real.log d), sq]
        ring
      have hαl : α * Real.log d = 2 * (c * (L - u) * G / L) := by
        rw [hαdef, show L - u = Real.log d by linarith]
        ring
      have hle : B ((n : ℝ) / d) ^ 2 / d ≤ B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) := by
        rw [e1, e2]
        exact Real.exp_le_exp.mpr (by linarith [hp, hαl])
      linarith
    · have hxle : (n : ℝ) / d ≤ Real.exp (L / 2) := by
        rw [← hexpu]; exact Real.exp_le_exp.mpr hu2.le
      have he1 : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
      have hBle : B ((n : ℝ) / d) ≤ B (Real.exp (L / 2)) :=
        hB (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr he1) hxle
      have hBh : B (Real.exp (L / 2)) ≤ Real.exp (θ * G) := by
        have hpos := hBpos _ he1
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hhalf
      have hsq : B ((n : ℝ) / d) ^ 2 ≤ Real.exp (2 * θ * G) := by
        calc B ((n : ℝ) / d) ^ 2 ≤ Real.exp (θ * G) ^ 2 :=
              pow_le_pow_left₀ hBx.le (hBle.trans hBh) 2
          _ = Real.exp (2 * θ * G) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hle : B ((n : ℝ) / d) ^ 2 / d ≤ Real.exp (2 * θ * G) * (d : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      linarith
  -- the two sums
  have hz := sum_one_div_rpow_le (σ := 1 + α) (by linarith) n
  rw [show 1 + α - 1 = α by ring, add_div, div_self hα0.ne'] at hz
  have hinv : 1 / α = 1 / (2 * c) * (L / G) := by rw [hαdef, one_div_div]; ring
  have hP0 : 0 ≤ L / G := div_nonneg hLpos.le hG0.le
  have hq0 : 0 ≤ 1 / (2 * c) := by positivity
  have hS : ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤
      B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) + Real.exp (2 * θ * G) * (1 + L) := by
    calc ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d
        ≤ ∑ d ∈ Icc 1 n, (B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) +
            Real.exp (2 * θ * G) * (d : ℝ)⁻¹) := sum_le_sum hterm
      _ = B n ^ 2 * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ (1 + α) +
            Real.exp (2 * θ * G) * ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) + Real.exp (2 * θ * G) * (1 + L) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  -- the second sum against B(n)²(1 + L/G)
  obtain ⟨a, hadef⟩ : ∃ a, a = 2 * (1 - θ) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; linarith
  have hBn2 : B n ^ 2 = Real.exp (2 * θ * G) * Real.exp (a * G) := by
    rw [hBn, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hadef]; ring
  have hea : 1 + a * G ≤ Real.exp (a * G) := by linarith [Real.add_one_le_exp (a * G)]
  have hGP : G * (L / G) = L := by rw [mul_comm, div_mul_cancel₀ L hG0.ne']
  have ha1 : 1 / a * (a * G) = G := by rw [← mul_assoc, one_div_mul_cancel ha.ne', one_mul]
  have h1 : 1 + L ≤ (1 + G) * (1 + L / G) := by linarith [hGP, hP0, hG0]
  have hia : 0 ≤ 1 / a := by positivity
  have h2 : 1 + G ≤ (1 + 1 / a) * Real.exp (a * G) := by
    have := mul_le_mul_of_nonneg_left hea (by linarith : (0 : ℝ) ≤ 1 + 1 / a)
    linarith [this, ha1, mul_nonneg ha.le hG0.le, hia]
  have h3 : Real.exp (2 * θ * G) * (1 + L) ≤ (1 + 1 / a) * B n ^ 2 * (1 + L / G) := by
    calc Real.exp (2 * θ * G) * (1 + L)
        ≤ Real.exp (2 * θ * G) * ((1 + G) * (1 + L / G)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (2 * θ * G) * ((1 + 1 / a) * Real.exp (a * G) * (1 + L / G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by linarith))
            (Real.exp_pos _).le
      _ = (1 + 1 / a) * B n ^ 2 * (1 + L / G) := by rw [hBn2]; ring
  have h4 : B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) ≤
      (1 + 1 / (2 * c)) * B n ^ 2 * (1 + L / G) := by
    have hq : 1 + 1 / (2 * c) * (L / G) ≤ (1 + 1 / (2 * c)) * (1 + L / G) := by
      linarith [hP0, hq0]
    calc B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) ≤ B n ^ 2 * ((1 + 1 / (2 * c)) * (1 + L / G)) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = (1 + 1 / (2 * c)) * B n ^ 2 * (1 + L / G) := by ring
  have hSfin : ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤
      ((1 + 1 / (2 * c)) + (1 + 1 / (2 * (1 - θ)))) * B n ^ 2 * (1 + L / G) := by
    rw [← hadef]
    linarith [hS, h3, h4]
  have hZC : 0 ≤ zetaThreeHalves ^ 2 * C ^ 2 / n := by positivity
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hSfin hZC) ?_)
  ring

end E25

end
end Farey
