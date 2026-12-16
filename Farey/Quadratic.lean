import Farey.Nodes
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Farey
noncomputable section
open Finset ArithmeticFunction

/-- Integer Mertens function at a natural cutoff. -/
def mertens (N : ℕ) : ℤ := ∑ j ∈ Icc 1 N, moebius j

theorem sum_multiples {R : Type*} [AddCommMonoid R] (n d : ℕ) (hd : 0 < d)
    (f : ℕ → R) :
    (∑ k ∈ (Icc 1 n).filter (fun k => d ∣ k), f k) =
      ∑ j ∈ Icc 1 (n / d), f (j * d) := by
  symm
  apply sum_bij (fun j _ => j * d)
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj₁ hd,
      (Nat.le_div_iff_mul_le hd).mp hj₂⟩, dvd_mul_left _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro k hk
    obtain ⟨hk,hdiv⟩ := mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    have he := Nat.div_mul_cancel hdiv
    refine ⟨k/d,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr (he.le.trans hk₂)⟩,he⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hk₁ hdiv)
  · intro _ _; rfl

theorem mobius_mass (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Icc 1 n, mertens (n / j)) = 1 := by
  have hdiv (k : ℕ) : ∑ j ∈ k.divisors, moebius (k/j) =
      (if k = 1 then (1 : ℤ) else 0) := by
    rw [Nat.sum_div_divisors k moebius, ← coe_zeta_mul_apply,
        coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
  calc
    _ = ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if j ∣ k then moebius (k/j) else 0 := by
      refine sum_congr rfl ?_
      intro j hj
      have h := (mem_Icc.mp hj).1
      rw [← sum_filter, sum_multiples n j h]
      simp only [mertens, Nat.mul_div_cancel _ h]
    _ = ∑ k ∈ Icc 1 n, if k = 1 then (1 : ℤ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro k hk
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
      have he : (Icc 1 n).filter (fun j => j ∣ k) = k.divisors := by
        ext j
        rw [mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
          ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
            (Nat.le_of_dvd hk₁ h.1).trans hk₂⟩,h.1⟩⟩
      rw [← sum_filter, he, hdiv]
    _ = 1 := by simp [show 1 ≤ n from hn]

theorem denominator_weight (n r : ℕ) (hr : 0 < r) (h : r ≤ n) :
    ∑ d ∈ (Icc 1 n).filter (fun d => r ∣ d), mertens (n/d) = 1 := by
  rw [sum_multiples n r hr]
  have hn : 0 < n/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using h : 1*r ≤ n)
  simp_rw [mul_comm _ r, ← Nat.div_div_eq_div_mul]
  exact mobius_mass (n/r) hn

/-- The positive grid j/d, including 1, is the set of nodes with denominator dividing d. -/
theorem grid_reindex (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) (f : ℚ → ℂ) :
    ∑ j ∈ Icc 1 d, f ((j : ℚ)/d) =
      ∑ q ∈ (positiveNodes n).filter (fun q => q.den ∣ d), f q := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  apply sum_bij (fun (j : ℕ) _ => (j : ℚ)/d)
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hv : ((j : ℚ)/d).den ∣ d := by
      have hh := Rat.den_dvd (j : ℤ) (d : ℤ)
      rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hh
      exact_mod_cast hh
    exact mem_filter.mpr ⟨(mem_positiveNodes n _).mpr
      ⟨div_pos (by exact_mod_cast (show 0 < j from hj₁)) hdq,
       (div_le_one hdq).mpr (by exact_mod_cast hj₂), (Nat.le_of_dvd hd hv).trans hdn⟩,hv⟩
  · intro i _ j _ h
    exact_mod_cast (div_left_inj' hdq.ne').mp h
  · intro q hq
    obtain ⟨hq,hdv⟩ := mem_filter.mp hq
    obtain ⟨hpos,hle,_⟩ := (mem_positiveNodes n q).mp hq
    obtain ⟨r,hr⟩ := hdv
    let j := q.num.toNat * r
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hpos.le
    have he : (j : ℚ) / d = q := by
      have hcast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum
      have hrp : r ≠ 0 := by intro hz; simp [hz] at hr; omega
      unfold j
      rw [hr, Nat.cast_mul, Nat.cast_mul, hcast, mul_div_mul_right _ _ (by positivity : (r : ℚ) ≠ 0),
          Rat.num_div_den]
    rw [← he] at hpos hle
    have h₁ : (0 : ℚ) < j := (div_pos_iff_of_pos_right hdq).mp hpos
    have h₂ := (div_le_one hdq).mp hle
    exact ⟨j, mem_Icc.mpr ⟨show 0 < j by exact_mod_cast h₁,by exact_mod_cast h₂⟩, he⟩
  · intro _ _; rfl

theorem farey_grid_decomposition (n : ℕ) (f : ℚ → ℂ) :
    ∑ q ∈ positiveNodes n, f q =
    ∑ d ∈ Icc 1 n, (mertens (n/d) : ℂ) * ∑ j ∈ Icc 1 d, f ((j : ℚ)/d) := by
  symm
  calc
    _ = ∑ d ∈ Icc 1 n, ∑ q ∈ positiveNodes n,
        if q.den ∣ d then (mertens (n/d) : ℂ) * f q else 0 := by
      refine sum_congr rfl ?_
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
      rw [grid_reindex n d h₁ h₂, mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro q hq
      have hw := denominator_weight n q.den q.den_pos ((mem_positiveNodes n q).mp hq).2.2
      rw [← sum_filter, ← sum_mul, ← Int.cast_sum, hw, Int.cast_one, one_mul]


/-- The positive Fourier convention in Lemma 2.1. -/
def phase (h : ℕ) (q : ℚ) : ℂ :=
  Complex.exp (((h : ℂ) * (q : ℂ)) * (2 * Real.pi * Complex.I))

def gridRoot (h d : ℕ) : ℂ :=
  Complex.exp (((h : ℂ) / d) * (2 * Real.pi * Complex.I))

theorem grid_root_one (h d : ℕ) (hd : 0 < d) : gridRoot h d = 1 ↔ d ∣ h := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ht : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [gridRoot, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    have he := (div_eq_iff hn).mp (mul_right_cancel₀ ht hz)
    have hi : (h : ℤ) = z * (d : ℤ) := by exact_mod_cast he
    exact Int.ofNat_dvd.mp ⟨z,by rw [mul_comm]; exact hi⟩
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ),?_⟩
    push_cast
    field_simp

theorem grid_root_pow (h d : ℕ) (hd : 0 < d) : gridRoot h d ^ d = 1 := by
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [gridRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨(h : ℤ),?_⟩
  push_cast
  field_simp

theorem phase_grid (h j d : ℕ) : phase h ((j : ℚ)/d) = gridRoot h d ^ j := by
  rw [phase, gridRoot, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem full_grid_sum (h d : ℕ) (hd : 0 < d) :
    ∑ j ∈ Icc 1 d, phase h ((j : ℚ)/d) = if d ∣ h then (d : ℂ) else 0 := by
  have shift : ∑ j ∈ Icc 1 d, phase h ((j : ℚ)/d) =
      (∑ j ∈ range d, gridRoot h d ^ j) * gridRoot h d := by
    rw [sum_mul]
    symm
    apply sum_bij (fun j _ => j+1)
    · intro j hj
      exact mem_Icc.mpr ⟨by omega,mem_range.mp hj⟩
    · intro i _ j _ he
      omega
    · intro j hj
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro j _
      rw [phase_grid, pow_succ]
  rw [shift]
  split_ifs with hdiv
  · simp [(grid_root_one h d hd).mpr hdiv]
  · have hz := (grid_root_one h d hd).not.mpr hdiv
    have hs := geom_sum_mul (gridRoot h d) d
    rw [grid_root_pow h d hd, sub_self] at hs
    rw [(mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hz), zero_mul]

/-- B1. The ordered positive Farey sum is an integer-valued divisor sum. -/
theorem ramanujan_sum (n h : ℕ) (hh : 0 < h) :
    ∑ i : Fin (positiveNodes n).card, phase h (orderedNodes n i) =
      ∑ d ∈ h.divisors.filter (fun d => d ≤ n), (d : ℂ) * (mertens (n/d) : ℂ) := by
  have he := sum_image (f := phase h) (s := (univ : Finset (Fin (positiveNodes n).card)))
    (g := orderedNodes n) (orderedNodes n).injective.injOn
  have him : image (orderedNodes n) univ = positiveNodes n :=
    Finset.image_orderEmbOfFin_univ (positiveNodes n) rfl
  rw [him] at he
  rw [← he, farey_grid_decomposition]
  have hfilter : h.divisors.filter (fun d => d ≤ n) =
      (Icc 1 n).filter (fun d => d ∣ h) := by
    ext d
    simp only [mem_filter,mem_Icc]
    exact ⟨fun hd => ⟨⟨Nat.pos_of_mem_divisors hd.1,hd.2⟩,Nat.dvd_of_mem_divisors hd.1⟩,
      fun hd => ⟨Nat.mem_divisors.mpr ⟨hd.2,hh.ne'⟩,hd.1.2⟩⟩
  rw [hfilter, sum_filter]
  refine sum_congr rfl ?_
  intro d hd
  rw [full_grid_sum h d (mem_Icc.mp hd).1]
  split_ifs <;> simp [mul_comm]

/-- The same identity in the paper's one-based order, ready for Parseval. -/
theorem node_ramanujan_sum (n h : ℕ) (hh : 0 < h) :
    (∑ k ∈ Icc 1 (positiveNodes n).card,
      Complex.exp (2 * Real.pi * Complex.I * h * (node n k : ℂ))) =
      ∑ d ∈ h.divisors with d ≤ n, (d : ℂ) * (mertens (n / d) : ℂ) := by
  rw [← ramanujan_sum n h hh]
  apply sum_bij (fun k hk =>
    (⟨k - 1, by have := mem_Icc.mp hk; omega⟩ : Fin (positiveNodes n).card))
  · intro k hk
    exact mem_univ _
  · intro a ha b hb he
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    have hv : a - 1 = b - 1 := congrArg Fin.val he
    omega
  · intro i _
    refine ⟨i.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Fin.ext
    simp
  · intro k hk
    have hl : k - 1 < (positiveNodes n).card := by
      have := mem_Icc.mp hk
      omega
    simp only [node, hl, dite_true, Complex.ofReal_ratCast, phase]
    congr 1
    ring

end
end Farey
