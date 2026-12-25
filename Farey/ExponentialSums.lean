import Farey.ZetaGrowth
import Mathlib.Algebra.Order.Chebyshev

/-!
# H4, H5 · Exponential sums: van der Corput's inequality and the second derivative test

Items H4 and H5 of the roadmap, toward the power saving H6–H8 used for Theorem 3.1.

## Proved here (H4)

* `van_der_corput`: for z : ℕ → ℂ and naturals N, H,
    H² |∑_{n<N} z(n)|² ≤ (N + H)(H ∑_{n<N} |z(n)|² + 2 ∑_{h=1}^{H−1} (H − h) |∑_{n<N−h} z(n + h) conj z(n)|).
  The roadmap states it for 1 ≤ H ≤ N; the proof needs neither bound. Extend z by zero, write
  H ∑ z(n) as the sum over m < N + H − 1 of the windows w(m) = ∑_{j<H, j≤m} z(m − j), apply
  Cauchy–Schwarz, and expand ∑_m |w(m)|² as ∑_{j,j'<H} D(j, j') with D(j, j) = ∑ |z(n)|² and
  |D(j, j')| = |∑_{n<N−h} z(n + h) conj z(n)| for h = |j − j'|; there are H − h ordered pairs
  with j' − j = h.

## Proved here (H5)

With e(x) = exp(2πix):

* `second_derivative_test`: if the second differences f(n + 2) − 2f(n + 1) + f(n) lie in [λ, αλ]
  for all n < N, with 0 < λ ≤ 1, then |∑_{n<N} e(f(n))| ≤ 10(αNλ + 1)(λ^(−1/2) + 1).
* `second_derivative_test_neg`: the same when −f has such second differences.
* `exists_second_derivative_test`: the roadmap statement, with an absolute constant A (A = 10)
  and the hypotheses α ≥ 1, 0 < λ ≤ 1.

The first differences dₙ = f(n + 1) − f(n) grow by at least λ per step and by at most αλ, so they
increase by at most αNλ over the sum. With θ = √λ/2 ≤ 1/2, group the indices by k = ⌊dₙ + θ⌋:
there are at most αNλ + 2 groups. In each group the indices with dₙ ∈ [k + θ, k + 1 − θ) form a
block of consecutive integers, where Kusmin–Landau (C38) bounds the sum by 2/θ = 4λ^(−1/2), and
the indices with dₙ within θ of k number at most 2θ/λ + 1 = λ^(−1/2) + 1, because dₙ grows by λ
per step. Hence the sum is at most (αNλ + 2)(5λ^(−1/2) + 1) ≤ 10(αNλ + 1)(λ^(−1/2) + 1).
-/

namespace Farey
noncomputable section

open Finset Real

/-- z extended by zero from [0, N). -/
private def zext (z : ℕ → ℂ) (N k : ℕ) : ℂ := if k < N then z k else 0

/-- The j-th shifted copy, zero below j. -/
private def win (z : ℕ → ℂ) (N j m : ℕ) : ℂ := if j ≤ m then zext z N (m - j) else 0

/-- The window w(m) = ∑_{j<H} (shift j)(m). -/
private def window (z : ℕ → ℂ) (N H m : ℕ) : ℂ := ∑ j ∈ range H, win z N j m

/-- D(j, j') = ∑_{m<M} (shift j)(m) conj (shift j')(m). -/
private def corr (z : ℕ → ℂ) (N M j j' : ℕ) : ℂ :=
  ∑ m ∈ range M, win z N j m * (starRingEnd ℂ) (win z N j' m)

/-- The correlation ∑_{n<N−h} z(n + h) conj z(n). -/
private def corrSum (z : ℕ → ℂ) (N h : ℕ) : ℂ :=
  ∑ n ∈ range (N - h), z (n + h) * (starRingEnd ℂ) (z n)

private lemma sum_range_shift (M j : ℕ) (G : ℕ → ℂ) :
    ∑ m ∈ range M, (if j ≤ m then G (m - j) else 0) = ∑ k ∈ range (M - j), G k := by
  rw [← Finset.sum_filter]
  have hf : (range M).filter (fun m => j ≤ m) = Ico j M := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [hf, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_cancel_left]

private lemma sum_zext_eq (z : ℕ → ℂ) {N K : ℕ} (hK : N ≤ K) :
    ∑ k ∈ range K, zext z N k = ∑ k ∈ range N, z k := by
  rw [← Finset.sum_subset (f := zext z N) (Finset.range_mono hK) (fun k _ hk => by
    rw [Finset.mem_range] at hk
    simp [zext, hk])]
  exact Finset.sum_congr rfl fun k hk => by simp [zext, Finset.mem_range.mp hk]

/-- D(j, j') for j ≤ j' < H is the correlation at h = j' − j. -/
private lemma corr_eq (z : ℕ → ℂ) {N H j j' : ℕ} (hjj : j ≤ j') (hj' : j' < H) :
    corr z N (N + H - 1) j j' = corrSum z N (j' - j) := by
  have hterm : ∀ m, win z N j m * (starRingEnd ℂ) (win z N j' m) =
      if j' ≤ m then zext z N (m - j' + (j' - j)) * (starRingEnd ℂ) (zext z N (m - j')) else 0 := by
    intro m
    by_cases hm : j' ≤ m
    · rw [if_pos hm]
      simp only [win, if_pos (hjj.trans hm), if_pos hm]
      rw [show m - j = m - j' + (j' - j) by omega]
    · rw [if_neg hm]
      simp [win, hm]
  rw [corr, Finset.sum_congr rfl fun m _ => hterm m,
    sum_range_shift (N + H - 1) j'
      (fun k => zext z N (k + (j' - j)) * (starRingEnd ℂ) (zext z N k))]
  have hsub : range (N - (j' - j)) ⊆ range (N + H - 1 - j') :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset (f := fun k => zext z N (k + (j' - j)) * (starRingEnd ℂ) (zext z N k))
    hsub (fun k _ hk => by
    rw [Finset.mem_range] at hk
    have : ¬ (k + (j' - j) < N) := by omega
    simp [zext, this])]
  rw [corrSum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h1 : k + (j' - j) < N := by omega
  have h2 : k < N := by omega
  simp [zext, h1, h2]

private lemma ofReal_norm_sq' (w : ℂ) : (((‖w‖ ^ 2 : ℝ)) : ℂ) = w * (starRingEnd ℂ) w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- ∑_{j,j'<H} f(|j − j'|) = 2 ∑_{h<H} (H − h) f(h) − H f(0). -/
private lemma sum_dist_eq (f : ℕ → ℝ) (H : ℕ) :
    ∑ j ∈ range H, ∑ j' ∈ range H, f (if j ≤ j' then j' - j else j - j') =
      2 * ∑ h ∈ range H, ((H : ℝ) - h) * f h - H * f 0 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hrefl : ∑ j ∈ range H, f (H - j) = ∑ h ∈ range H, f h + f H - f 0 := by
      have h1 := Finset.sum_range_reflect (fun k => f (k + 1)) H
      try simp only at h1
      have h2 : ∑ j ∈ range H, f (H - 1 - j + 1) = ∑ j ∈ range H, f (H - j) :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_range] at hj
          congr 1
          omega
      have h3 := Finset.sum_range_succ' f H
      have h4 := Finset.sum_range_succ f H
      linarith
    have hrow : ∑ j ∈ range H, f (if j ≤ H then H - j else j - H) = ∑ j ∈ range H, f (H - j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        rw [if_pos hj.le]
    have hcol : ∑ j' ∈ range H, f (if H ≤ j' then j' - H else H - j') =
        ∑ j ∈ range H, f (H - j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        rw [if_neg (by omega)]
    have hs : ∑ h ∈ range H, (((H + 1 : ℕ) : ℝ) - h) * f h =
        ∑ h ∈ range H, ((H : ℝ) - h) * f h + ∑ h ∈ range H, f h := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, hrow, hcol, hrefl, hs]
    simp only [le_refl, ↓reduceIte, Nat.sub_self]
    push_cast
    ring

/-- H4. van der Corput's inequality: for z : ℕ → ℂ and naturals N, H,
H² |∑_{n<N} z(n)|² ≤ (N + H)(H ∑_{n<N} |z(n)|² + 2 ∑_{h=1}^{H−1} (H − h) |∑_{n<N−h} z(n + h) conj z(n)|). -/
theorem van_der_corput (z : ℕ → ℂ) (N H : ℕ) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2 ≤
      (N + H) * (H * ∑ n ∈ range N, ‖z n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) *
          ‖∑ n ∈ range (N - h), z (n + h) * (starRingEnd ℂ) (z n)‖) := by
  -- H ∑ z(n) is the sum of the windows
  have hHS : (H : ℂ) * ∑ n ∈ range N, z n = ∑ m ∈ range (N + H - 1), window z N H m := by
    simp only [window]
    rw [Finset.sum_comm]
    have hrow : ∀ j ∈ range H, ∑ m ∈ range (N + H - 1), win z N j m = ∑ n ∈ range N, z n := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [win]
      rw [sum_range_shift (N + H - 1) j (zext z N), sum_zext_eq z (by omega)]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Cauchy–Schwarz
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 := by
    have h1 : (H : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2 =
        ‖∑ m ∈ range (N + H - 1), window z N H m‖ ^ 2 := by
      rw [← hHS, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ‖∑ m ∈ range (N + H - 1), window z N H m‖ ≤
        ∑ m ∈ range (N + H - 1), ‖window z N H m‖ := norm_sum_le _ _
    have h3 := sq_sum_le_card_mul_sum_sq (s := range (N + H - 1))
      (f := fun m => ‖window z N H m‖)
    rw [Finset.card_range] at h3
    rw [h1]
    calc ‖∑ m ∈ range (N + H - 1), window z N H m‖ ^ 2
        ≤ (∑ m ∈ range (N + H - 1), ‖window z N H m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := h3
  -- the expansion of ∑ |w(m)|²
  have hexp : ((∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range H, ∑ j' ∈ range H, corr z N (N + H - 1) j j' := by
    rw [Complex.ofReal_sum]
    simp only [ofReal_norm_sq', window, corr, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := range (N + H - 1)) (t := range H)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hDnorm : ∀ j ∈ range H, ∀ j' ∈ range H,
      ‖corr z N (N + H - 1) j j'‖ = ‖corrSum z N (if j ≤ j' then j' - j else j - j')‖ := by
    intro j hj j' hj'
    rw [Finset.mem_range] at hj hj'
    by_cases h : j ≤ j'
    · rw [if_pos h, corr_eq z h hj']
    · rw [if_neg h]
      have hsym : corr z N (N + H - 1) j j' = (starRingEnd ℂ) (corr z N (N + H - 1) j' j) := by
        simp only [corr, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hsym, Complex.norm_conj, corr_eq (j := j') (j' := j) z (by omega) hj]
  have hdiag : ∀ j ∈ range H,
      corr z N (N + H - 1) j j = ((∑ n ∈ range N, ‖z n‖ ^ 2 : ℝ) : ℂ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [corr_eq z le_rfl hj, Nat.sub_self, corrSum, Nat.sub_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [add_zero, ofReal_norm_sq']
  have hsplit : ∑ j ∈ range H, ∑ j' ∈ range H, corr z N (N + H - 1) j j' =
      ∑ j ∈ range H, corr z N (N + H - 1) j j +
        ∑ j ∈ range H, ∑ j' ∈ (range H).erase j, corr z N (N + H - 1) j j' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => (Finset.add_sum_erase _ _ hj).symm
  have hre : ∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 ≤
      H * ∑ n ∈ range N, ‖z n‖ ^ 2 + ∑ j ∈ range H, ∑ j' ∈ (range H).erase j,
        ‖corrSum z N (if j ≤ j' then j' - j else j - j')‖ := by
    have hreal : (∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 : ℝ) =
        (∑ j ∈ range H, ∑ j' ∈ range H, corr z N (N + H - 1) j j').re := by
      rw [← hexp, Complex.ofReal_re]
    have hd : (∑ j ∈ range H, corr z N (N + H - 1) j j).re =
        H * ∑ n ∈ range N, ‖z n‖ ^ 2 := by
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hc : ((H : ℂ) * ((∑ n ∈ range N, ‖z n‖ ^ 2 : ℝ) : ℂ)) =
          (((H : ℝ) * ∑ n ∈ range N, ‖z n‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hreal, hsplit, Complex.add_re, hd]
    refine add_le_add le_rfl ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j' hj' => ?_
    rw [← hDnorm j hj j' (Finset.mem_of_mem_erase hj')]
    exact Complex.re_le_norm _
  -- the pair count
  have hpairs : ∑ j ∈ range H, ∑ j' ∈ (range H).erase j,
      ‖corrSum z N (if j ≤ j' then j' - j else j - j')‖ =
        2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖corrSum z N h‖ := by
    have hfull := sum_dist_eq (fun h => ‖corrSum z N h‖) H
    try simp only at hfull
    have herase : ∀ j ∈ range H, ∑ j' ∈ (range H).erase j,
        ‖corrSum z N (if j ≤ j' then j' - j else j - j')‖ =
          ∑ j' ∈ range H, ‖corrSum z N (if j ≤ j' then j' - j else j - j')‖ -
            ‖corrSum z N 0‖ := by
      intro j hj
      rw [← Finset.add_sum_erase _ _ hj, if_pos le_rfl, Nat.sub_self]
      ring
    rw [Finset.sum_congr rfl herase, Finset.sum_sub_distrib, hfull, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos H with h0 | hpos
    · subst h0
      simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
      try simp only [Nat.zero_add]
      push_cast
      ring
  rw [hpairs] at hre
  have hM' : ((N + H - 1 : ℕ) : ℝ) ≤ N + H := by
    have : N + H - 1 ≤ N + H := Nat.sub_le _ _
    exact_mod_cast this
  have hR : 0 ≤ ∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  calc (H : ℝ) ^ 2 * ‖∑ n ∈ range N, z n‖ ^ 2
      ≤ ((N + H - 1 : ℕ) : ℝ) * ∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 := hCS
    _ ≤ (N + H) * ∑ m ∈ range (N + H - 1), ‖window z N H m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hM' hR
    _ ≤ (N + H) * (H * ∑ n ∈ range N, ‖z n‖ ^ 2 +
          2 * ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖corrSum z N h‖) :=
        mul_le_mul_of_nonneg_left hre (by positivity)

/-! ## H5 · The second derivative test -/

/-- Kusmin–Landau (C38) on an order-convex set of indices. -/
private lemma kusmin_landau_convex {f : ℕ → ℝ} {S : Finset ℕ} {θ : ℝ} (k : ℤ) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (hd : ∀ n ∈ S, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ k + 1 - θ)
    (hmono : ∀ m n, m ≤ n → n ∈ S → f (m + 1) - f m ≤ f (n + 1) - f n) :
    ‖∑ n ∈ S, Complex.exp (↑(2 * π * f n) * Complex.I)‖ ≤ 2 / θ := by
  by_cases hS : S.Nonempty
  · set a := S.min' hS with ha
    set b := S.max' hS with hb
    have haS : a ∈ S := S.min'_mem hS
    have hbS : b ∈ S := S.max'_mem hS
    have hab : a ≤ b := S.min'_le b hbS
    have hSeq : S = Ico a (b + 1) := by
      ext c
      rw [Finset.mem_Ico]
      constructor
      · intro hc
        exact ⟨S.min'_le c hc, Nat.lt_succ_of_le (S.le_max' c hc)⟩
      · intro hc
        exact hconv a haS b hbS c hc.1 (Nat.le_of_lt_succ hc.2)
    have hmem : ∀ m, m ≤ b - a → a + m ∈ S := by
      intro m hm
      rw [hSeq, Finset.mem_Ico]
      omega
    rw [hSeq, Finset.sum_Ico_eq_sum_range, show b + 1 - a = (b - a) + 1 by omega]
    exact kusmin_landau (f := fun m => f (a + m)) (N := b - a) k hθ hθ2
      (fun m hm => by
        have h := hd (a + m) (hmem m hm.le)
        show (k : ℝ) + θ ≤ f (a + (m + 1)) - f (a + m) ∧ f (a + (m + 1)) - f (a + m) ≤ k + 1 - θ
        rw [← add_assoc]
        exact h)
      (fun m n hmn hn => by
        have h := hmono (a + m) (a + n) (by omega) (hmem n hn.le)
        show f (a + (m + 1)) - f (a + m) ≤ f (a + (n + 1)) - f (a + n)
        rw [← add_assoc, ← add_assoc]
        exact h)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, norm_zero]
    exact div_nonneg (by norm_num) hθ.le

/-- H5. The second derivative test: if the second differences
f(n + 2) − 2f(n + 1) + f(n) lie in [λ, αλ] for all n < N, with 0 < λ ≤ 1, then
|∑_{n<N} e(f(n))| ≤ 10(αNλ + 1)(λ^(−1/2) + 1), where e(x) = exp(2πix). -/
theorem second_derivative_test {f : ℕ → ℝ} {N : ℕ} {l α : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (h2 : ∀ n < N, l ≤ f (n + 2) - 2 * f (n + 1) + f n ∧
      f (n + 2) - 2 * f (n + 1) + f n ≤ α * l) :
    ‖∑ n ∈ range N, Complex.exp (↑(2 * π * f n) * Complex.I)‖ ≤
      10 * (α * N * l + 1) * (l ^ (-(1 / 2 : ℝ)) + 1) := by
  set s := Real.sqrt l with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hl
  have hsne : s ≠ 0 := hs0.ne'
  have hv : 0 < 1 / s := one_div_pos.mpr hs0
  have hss : s * s = l := Real.mul_self_sqrt hl.le
  have hs1 : s ≤ 1 := by
    have := Real.sqrt_le_sqrt hl1
    rwa [Real.sqrt_one] at this
  have hrpow : l ^ (-(1 / 2 : ℝ)) = 1 / s := by
    rw [Real.rpow_neg hl.le, hs, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  rw [hrpow]
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    have h0 : α * ((0 : ℕ) : ℝ) * l + 1 = 1 := by simp
    rw [Finset.range_zero, Finset.sum_empty, norm_zero, h0]
    linarith
  set d : ℕ → ℝ := fun n => f (n + 1) - f n with hd
  have hstep : ∀ n < N, l ≤ d (n + 1) - d n ∧ d (n + 1) - d n ≤ α * l := by
    intro n hn
    obtain ⟨h1, h2'⟩ := h2 n hn
    have e2 : f (n + 1 + 1) = f (n + 2) := rfl
    simp only [hd]
    constructor <;> linarith
  have hαl : l ≤ α * l := by
    obtain ⟨h1, h2'⟩ := hstep 0 hN
    linarith
  -- growth of the first differences
  have hgrow : ∀ m n, m ≤ n → n ≤ N →
      ((n : ℝ) - m) * l ≤ d n - d m ∧ d n - d m ≤ ((n : ℝ) - m) * (α * l) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro _; simp
    | succ n hmn ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨s1, s2⟩ := hstep n (by omega)
      push_cast
      constructor <;> nlinarith
  have hmono : ∀ m n, m ≤ n → n ≤ N → d m ≤ d n := by
    intro m n hmn hn
    have h := (hgrow m n hmn hn).1
    have : (0 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    nlinarith
  -- the cut θ = √λ/2
  set θ := s / 2 with hθ
  have hθ0 : 0 < θ := half_pos hs0
  have hθ2 : θ ≤ 1 / 2 := by rw [hθ]; linarith
  set kf : ℕ → ℤ := fun n => ⌊d n + θ⌋ with hkf
  set K := (range N).image kf with hK
  set e : ℕ → ℂ := fun n => Complex.exp (↑(2 * π * f n) * Complex.I) with he
  have hsplit : ∑ n ∈ range N, e n = ∑ k ∈ K, (∑ n ∈ ((range N).filter (fun n => kf n = k)).filter
      (fun n => (k : ℝ) + θ ≤ d n), e n + ∑ n ∈ ((range N).filter (fun n => kf n = k)).filter
      (fun n => ¬ ((k : ℝ) + θ ≤ d n)), e n) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := kf) (t := K)
      (fun n hn => Finset.mem_image_of_mem kf hn)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  -- the good blocks
  have hgood : ∀ k : ℤ, ‖∑ n ∈ ((range N).filter (fun n => kf n = k)).filter
      (fun n => (k : ℝ) + θ ≤ d n), e n‖ ≤ 2 / θ := by
    intro k
    refine kusmin_landau_convex k hθ0 hθ2 ?_ ?_ ?_
    · intro a ha b hb c hac hcb
      simp only [Finset.mem_filter, Finset.mem_range, hkf, Int.floor_eq_iff] at ha hb ⊢
      have hc : c < N := lt_of_le_of_lt hcb hb.1.1
      have h1 := hmono a c hac hc.le
      have h2 := hmono c b hcb hb.1.1.le
      refine ⟨⟨hc, ?_, ?_⟩, ?_⟩ <;> linarith [ha.1.2.1, ha.2, hb.1.2.2]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, hkf, Int.floor_eq_iff] at hn
      have h3 := hn.1.2.2
      have h4 := hn.2
      simp only [hd] at h3 h4
      exact ⟨h4, by linarith⟩
    · intro m n hmn hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      exact hmono m n hmn hn.1.1.le
  -- the near-integer blocks
  have hbad : ∀ k : ℤ, ‖∑ n ∈ ((range N).filter (fun n => kf n = k)).filter
      (fun n => ¬ ((k : ℝ) + θ ≤ d n)), e n‖ ≤ 2 * θ / l + 1 := by
    intro k
    set B := ((range N).filter (fun n => kf n = k)).filter (fun n => ¬ ((k : ℝ) + θ ≤ d n))
      with hB
    have hnorm : ‖∑ n ∈ B, e n‖ ≤ B.card := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [he, Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine hnorm.trans ?_
    by_cases hBn : B.Nonempty
    · set m := B.min' hBn with hm
      have hmB : m ∈ B := B.min'_mem hBn
      have hrange : ∀ n ∈ B, (k : ℝ) - θ ≤ d n ∧ d n < k + θ ∧ n < N := by
        intro n hn
        simp only [hB, Finset.mem_filter, Finset.mem_range, hkf, Int.floor_eq_iff] at hn
        refine ⟨by linarith [hn.1.2.1], by push_neg at hn; exact hn.2, hn.1.1⟩
      set M := ⌊2 * θ / l⌋₊ with hMdef
      have hsub : B ⊆ Icc m (m + M) := by
        intro n hn
        have hmn : m ≤ n := B.min'_le n hn
        obtain ⟨a1, a2, a3⟩ := hrange n hn
        obtain ⟨b1, b2, b3⟩ := hrange m hmB
        have hg := (hgrow m n hmn a3.le).1
        have hdiff : ((n : ℝ) - m) * l < 2 * θ := by linarith
        have hle : (((n - m : ℕ) : ℝ)) ≤ 2 * θ / l := by
          rw [Nat.cast_sub hmn, le_div_iff₀ hl]
          linarith
        have : n - m ≤ M := Nat.le_floor hle
        rw [Finset.mem_Icc]
        omega
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc, show m + M + 1 - m = M + 1 by omega] at hcard
      have hM : (M : ℝ) ≤ 2 * θ / l := Nat.floor_le (div_nonneg (by linarith) hl.le)
      have : (B.card : ℝ) ≤ M + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBn, Finset.card_empty, Nat.cast_zero]
      have := div_nonneg (by linarith : (0 : ℝ) ≤ 2 * θ) hl.le
      linarith
  -- the number of blocks
  have hKsub : K ⊆ Icc (kf 0) (kf (N - 1)) := by
    intro k hk
    rw [hK, Finset.mem_image] at hk
    obtain ⟨n, hn, rfl⟩ := hk
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    exact ⟨Int.floor_mono (by linarith [hmono 0 n (Nat.zero_le n) hn.le]),
      Int.floor_mono (by linarith [hmono n (N - 1) (by omega) (by omega)])⟩
  have hKcard : (K.card : ℝ) ≤ α * N * l + 2 := by
    have h1 := Finset.card_le_card hKsub
    rw [Int.card_Icc] at h1
    have hk01 : kf 0 ≤ kf (N - 1) :=
      Int.floor_mono (by linarith [hmono 0 (N - 1) (Nat.zero_le _) (by omega)])
    have h2 : (K.card : ℤ) ≤ kf (N - 1) + 1 - kf 0 := by omega
    have h3 : (K.card : ℝ) ≤ (kf (N - 1) : ℝ) + 1 - kf 0 := by exact_mod_cast h2
    have h4 : ((kf (N - 1) : ℤ) : ℝ) ≤ d (N - 1) + θ := Int.floor_le _
    have h5 : d 0 + θ < ((kf 0 : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h6 := (hgrow 0 (N - 1) (Nat.zero_le _) (by omega)).2
    have h7 : (((N - 1 : ℕ) : ℝ)) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have h8 : 0 ≤ α * l := by linarith
    push_cast at h6
    nlinarith
  -- assemble
  have hY : 2 / θ + (2 * θ / l + 1) = 5 * (1 / s) + 1 := by
    rw [hθ, ← hss]
    first
      | (field_simp; ring)
      | field_simp
  have hu : 0 ≤ α * N * l := by
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h8 : 0 ≤ α * l := by linarith
    nlinarith [mul_nonneg h0 h8]
  have hK0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  calc ‖∑ n ∈ range N, e n‖
      ≤ ∑ k ∈ K, (2 / θ + (2 * θ / l + 1)) := by
        rw [hsplit]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (norm_add_le _ _).trans (add_le_add (hgood k) (hbad k))
    _ = K.card * (5 * (1 / s) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hY]
    _ ≤ (α * N * l + 2) * (5 * (1 / s) + 1) :=
        mul_le_mul_of_nonneg_right hKcard (by linarith)
    _ ≤ 10 * (α * N * l + 1) * (1 / s + 1) := by
        nlinarith [mul_nonneg hu hv.le]

/-- H5. The second derivative test for −f: if the second differences of f lie in [−αλ, −λ],
the same bound holds (the sum is conjugated). -/
theorem second_derivative_test_neg {f : ℕ → ℝ} {N : ℕ} {l α : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (h2 : ∀ n < N, l ≤ -f (n + 2) - 2 * -f (n + 1) + -f n ∧
      -f (n + 2) - 2 * -f (n + 1) + -f n ≤ α * l) :
    ‖∑ n ∈ range N, Complex.exp (↑(2 * π * f n) * Complex.I)‖ ≤
      10 * (α * N * l + 1) * (l ^ (-(1 / 2 : ℝ)) + 1) := by
  have h := second_derivative_test (f := fun n => -f n) hl hl1 h2
  have hconj : ∀ n, Complex.exp (↑(2 * π * -f n) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp (↑(2 * π * f n) * Complex.I)) := by
    intro n
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  simp only [hconj, ← map_sum, Complex.norm_conj] at h
  exact h

/-- H5. The second derivative test as stated: there is an absolute constant A such that if f or
−f has second differences in [λ, αλ] for all n < N, with α ≥ 1 and 0 < λ ≤ 1, then
|∑_{n<N} e(f(n))| ≤ A(αNλ + 1)(λ^(−1/2) + 1). One can take A = 10. -/
theorem exists_second_derivative_test : ∃ A : ℝ, ∀ (f : ℕ → ℝ) (N : ℕ) (α l : ℝ),
    1 ≤ α → 0 < l → l ≤ 1 →
    ((∀ n < N, l ≤ f (n + 2) - 2 * f (n + 1) + f n ∧ f (n + 2) - 2 * f (n + 1) + f n ≤ α * l) ∨
      (∀ n < N, l ≤ -f (n + 2) - 2 * -f (n + 1) + -f n ∧
        -f (n + 2) - 2 * -f (n + 1) + -f n ≤ α * l)) →
    ‖∑ n ∈ range N, Complex.exp (↑(2 * π * f n) * Complex.I)‖ ≤
      A * (α * N * l + 1) * (l ^ (-(1 / 2 : ℝ)) + 1) := by
  refine ⟨10, fun f N α l _ hl hl1 h => ?_⟩
  rcases h with h | h
  · exact second_derivative_test hl hl1 h
  · exact second_derivative_test_neg hl hl1 h

end
end Farey
