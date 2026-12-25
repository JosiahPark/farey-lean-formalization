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
-/

namespace Farey
noncomputable section

open Finset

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

end
end Farey
