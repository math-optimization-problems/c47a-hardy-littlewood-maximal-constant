module

public import HardyLittlewoodMaximalUB.BalayageK1


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma sumRange_eq_sum (f : ℕ → ℤ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
      sumRange f (fuel + 1) lo len = ∑ k ∈ Finset.Ico lo (lo + len), f k
  | 0, lo, len, hle => by
      have hlen : len = 0 ∨ len = 1 := by omega
      rcases hlen with rfl | rfl
      · simp [sumRange]
      · simp [sumRange, Nat.Ico_succ_singleton]
  | fuel + 1, lo, len, hle => by
      by_cases h0 : len = 0
      · subst h0; simp [sumRange]
      · by_cases h1 : len = 1
        · subst h1; simp [sumRange, Nat.Ico_succ_singleton]
        · have hhalf : len / 2 ≤ 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          have hrem : len - len / 2 ≤ 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          unfold sumRange
          simp only [beq_iff_eq, h0, h1, ↓reduceIte]
          rw [sumRange_eq_sum f fuel lo (len / 2) hhalf,
            sumRange_eq_sum f fuel (lo + len / 2) (len - len / 2) hrem,
            show lo + len / 2 + (len - len / 2) = lo + len by omega,
            Finset.sum_Ico_consecutive f (by omega) (by omega)]

private lemma sum_Icc_neg_even (N : ℕ) (f : ℤ → ℤ) (heven : ∀ k : ℤ, f (-k) = f k) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) =
      ∑ k ∈ Finset.range (N + 1), (if k = 0 then (1 : ℤ) else 2) * f k := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), heven, ih]
      rw [Finset.sum_range_succ (n := N + 1), ite_eq_right (Nat.add_one_ne_zero N)]
      ring

private lemma d4Mult_formula (i j : ℕ) (hji : j ≤ i) :
    (if i = j then (1 : ℤ) else 2) * (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) =
      d4Mult i j := by
  unfold d4Mult
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi; decide
    · simp [hi]
  · by_cases hij : i = j
    · subst hij; simp [hj]
    · have hi : i ≠ 0 := by omega
      simp [hi, hj, hij]

private lemma sum_sq_symm_eq (N : ℕ) (g : ℕ → ℕ → ℤ) (hgsym : ∀ m n : ℕ, g n m = g m n) :
    (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, g m n) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico j N,
        (if i = j then (1 : ℤ) else 2) * g i j := by
  have h1 : ∀ m ∈ Finset.range N, (∑ n ∈ Finset.range N, g m n) =
      (∑ n ∈ Finset.range m, g m n) + g m m + (∑ n ∈ Finset.Ico (m + 1) N, g m n) := fun m hm => by
    have hm' : m < N := Finset.mem_range.mp hm
    have h_ico : Finset.range N = Finset.Ico 0 N := (Nat.Ico_zero_eq_range N).symm
    rw [h_ico, ← Finset.sum_Ico_consecutive (g m) (Nat.zero_le m) (by omega),
      Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (g m) (Nat.le_succ m) (by omega),
      Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.succ_eq_add_one]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range m, g m n) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico (j + 1) N, g i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro p1 _ p2 _ h
      cases p1; cases p2; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro p _; rfl
  have hsym_hi : (∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico (m + 1) N, g m n) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico (j + 1) N, g i j :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hgsym i j
  rw [hswap, hsym_hi]
  rw [show (∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico (j + 1) N, g i j) +
        (∑ m ∈ Finset.range N, g m m) +
        (∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico (j + 1) N, g i j) =
      ∑ j ∈ Finset.range N, (g j j + 2 * ∑ i ∈ Finset.Ico (j + 1) N, g i j) by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < N := Finset.mem_range.mp hj
  symm
  rw [← Finset.sum_Ico_consecutive (fun i => (if i = j then (1 : ℤ) else 2) * g i j)
    (Nat.le_succ j) (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton,
    Nat.succ_eq_add_one, ite_eq_left rfl, one_mul, Finset.mul_sum]
  exact congrArg (g j j + ·) (Finset.sum_congr rfl fun i hi => by
    have hij : i ≠ j := by have := (Finset.mem_Ico.mp hi).1; omega
    rw [ite_eq_right hij])

lemma sum_coeffScaled_eq :
    (∑ m ∈ Finset.Icc (-160 : ℤ) 160, ∑ n ∈ Finset.Icc (-160 : ℤ) 160, coeffScaled m n) =
      sumCanonWeighted := by
  have hrow : ∀ m : ℤ, (∑ n ∈ Finset.Icc (-160 : ℤ) 160, coeffScaled m n) =
      ∑ n ∈ Finset.range 161, (if n = 0 then (1 : ℤ) else 2) * coeffScaled m n := fun m =>
    sum_Icc_neg_even 160 (fun n => coeffScaled m n) (fun n => coeffScaled_neg_right m n)
  simp_rw [hrow]
  have hout := sum_Icc_neg_even 160
    (fun m => ∑ n ∈ Finset.range 161, (if n = 0 then (1 : ℤ) else 2) * coeffScaled m n)
    (fun m => Finset.sum_congr rfl fun n _ => by rw [coeffScaled_neg_left])
  change (∑ m ∈ Finset.Icc (-((160 : ℕ) : ℤ)) (160 : ℕ),
      ∑ n ∈ Finset.range 161, (if n = 0 then (1 : ℤ) else 2) * coeffScaled m n) = sumCanonWeighted
  rw [hout]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  let g : ℕ → ℕ → ℤ := fun m n =>
    (if m = 0 then (1 : ℤ) else 2) * (if n = 0 then 1 else 2) * coeffScaled m n
  have hgsym : ∀ m n : ℕ, g n m = g m n := fun m n => by
    dsimp [g]; rw [coeffScaled_symm]; ring
  change (∑ m ∈ Finset.range 161, ∑ n ∈ Finset.range 161, g m n) = sumCanonWeighted
  rw [sum_sq_symm_eq 161 g hgsym]
  have hd4 : (∑ j ∈ Finset.range 161, ∑ i ∈ Finset.Ico j 161,
        (if i = j then (1 : ℤ) else 2) * g i j) =
      ∑ j ∈ Finset.range 81, ∑ i ∈ Finset.Ico j (161 - j), d4Mult i j * coeffScaled i j := by
    have hdrop_j : ∀ j ∈ Finset.range 161, j ∉ Finset.range 81 →
        (∑ i ∈ Finset.Ico j 161, (if i = j then (1 : ℤ) else 2) * g i j) = 0 := fun j _ hj => by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hj81 : 81 ≤ j := by simp only [Finset.mem_range] at hj; omega
      have hji : j ≤ i := (Finset.mem_Ico.mp hi).1
      have hgt : (nSup : ℤ) < |(i : ℤ)| + |(j : ℤ)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg i), abs_of_nonneg (Nat.cast_nonneg j)]
        dsimp [nSup]; omega
      dsimp [g]
      rw [coeffScaled_eq_zero_of_sum_gt hgt, mul_zero, mul_zero]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : 81 ≤ 161)) hdrop_j]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj81 : j < 81 := Finset.mem_range.mp hj
    have hdrop_i : ∀ i ∈ Finset.Ico j 161, i ∉ Finset.Ico j (161 - j) →
        (if i = j then (1 : ℤ) else 2) * g i j = 0 := fun i hi hi' => by
      have h1 : j ≤ i := (Finset.mem_Ico.mp hi).1
      have h2 : 161 - j ≤ i := by simp only [Finset.mem_Ico] at hi'; omega
      have hgt : (nSup : ℤ) < |(i : ℤ)| + |(j : ℤ)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg i), abs_of_nonneg (Nat.cast_nonneg j)]
        dsimp [nSup]; omega
      dsimp [g]
      rw [coeffScaled_eq_zero_of_sum_gt hgt, mul_zero, mul_zero]
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) hdrop_i]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_Ico.mp hi).1
    dsimp [g]
    rw [← mul_assoc, ← mul_assoc, d4Mult_formula i j hji]
  rw [hd4]
  unfold sumCanonWeighted
  rw [sumRange_eq_sum _ 8 0 81 (by norm_num), zero_add, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj81 : j < 81 := Finset.mem_range.mp hj
  rw [sumRange_eq_sum _ 9 j (161 - 2 * j) (by omega), show j + (161 - 2 * j) = 161 - j by omega]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hji : j ≤ i := (Finset.mem_Ico.mp hi).1
  have hij : i + j ≤ nSup := by have := (Finset.mem_Ico.mp hi).2; dsimp [nSup]; omega
  dsimp only [coeffScaled]
  simp only [Int.natAbs_natCast, max_eq_left hji, min_eq_right hji, hij, ↓reduceIte]

lemma integral_bspline1D : ∫ t : ℝ, bspline1D t = 1 := by
  have hcont : Continuous bspline1D :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bspline1D t).continuousAt
  have hsupp : ∀ t ∉ Set.Icc (-2 : ℝ) 2, bspline1D t = 0 := fun t ht => by
    refine bspline1D_zero_of_abs_ge_two ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · linarith [neg_le_abs t]
    · exact h.le.trans (le_abs_self t)
  have hfull : (∫ t : ℝ, bspline1D t) = ∫ t in (-2 : ℝ)..2, bspline1D t := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hsupp t ht]
  have hi_neg : IntervalIntegrable bspline1D volume (-2) 0 := hcont.intervalIntegrable _ _
  have hi_01 : IntervalIntegrable bspline1D volume 0 1 := hcont.intervalIntegrable _ _
  have hi_12 : IntervalIntegrable bspline1D volume 1 2 := hcont.intervalIntegrable _ _
  have hi_02 : IntervalIntegrable bspline1D volume 0 2 := hcont.intervalIntegrable _ _
  have hev : (∫ t in (-2 : ℝ)..0, bspline1D t) = ∫ t in (0 : ℝ)..2, bspline1D t := by
    have h := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 0) bspline1D
    simpa [bspline1D_even] using h
  have h01 : (∫ t in (0 : ℝ)..1, bspline1D t) = 11 / 24 := by
    have heq : (∫ t in (0 : ℝ)..1, bspline1D t) =
        ∫ t in (0 : ℝ)..1, (4 - 6 * t ^ 2 + 3 * t ^ 3) / 6 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simpa [cubicBSplinePiece] using bspline1D_piece_eq (m := 1) ht.1 ht.2
    rw [heq]
    let F : ℝ → ℝ := fun t => (4 * t - 2 * t ^ 3 + 3 / 4 * t ^ 4) / 6
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((4 - 6 * t ^ 2 + 3 * t ^ 3) / 6) t := fun t _ => by
      have d1 := ((hasDerivAt_id' t).const_mul 4).sub ((hasDerivAt_pow 3 t).const_mul 2)
      have d2 := (d1.add ((hasDerivAt_pow 4 t).const_mul (3 / 4))).div_const 6
      exact d2.congr_deriv (by ring)
    have hci : IntervalIntegrable (fun t : ℝ => (4 - 6 * t ^ 2 + 3 * t ^ 3) / 6) volume 0 1 :=
      (by continuity : Continuous (fun t : ℝ => (4 - 6 * t ^ 2 + 3 * t ^ 3) / 6)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    dsimp [F]; norm_num
  have h12 : (∫ t in (1 : ℝ)..2, bspline1D t) = 1 / 24 := by
    have heq : (∫ t in (1 : ℝ)..2, bspline1D t) = ∫ t in (1 : ℝ)..2, (2 - t) ^ 3 / 6 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h := bspline1D_piece_eq (m := 0) (t := t - 1) (by linarith [ht.1]) (by linarith [ht.2])
      dsimp only [cubicBSplinePiece] at h
      rw [show t - 1 + 1 = t by ring, show 1 - (t - 1) = 2 - t by ring] at h
      exact h
    rw [heq]
    let F : ℝ → ℝ := fun t => -(2 - t) ^ 4 / 24
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt F ((2 - t) ^ 3 / 6) t := fun t _ => by
      have d1 := (((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).pow 4).neg.div_const 24
      exact d1.congr_deriv (by norm_num; ring)
    have hci : IntervalIntegrable (fun t : ℝ => (2 - t) ^ 3 / 6) volume 1 2 :=
      (by continuity : Continuous (fun t : ℝ => (2 - t) ^ 3 / 6)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    dsimp [F]; norm_num
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_02, hev,
    ← intervalIntegral.integral_add_adjacent_intervals hi_01 hi_12, h01, h12]
  norm_num

lemma integral_bspline1D_shift (m : ℤ) :
    ∫ x : ℝ, bspline1D (x / hVal - m) = hVal := by
  have heq : (fun x : ℝ => bspline1D (x / hVal - m)) =
      fun x : ℝ => bspline1D ((x - m * hVal) / hVal) := by
    ext x; congr 1; field_simp [hVal_pos.ne']
  rw [heq, integral_sub_right_eq_self (fun x : ℝ => bspline1D (x / hVal)) (m * hVal),
    Measure.integral_comp_div bspline1D hVal, abs_of_pos hVal_pos, integral_bspline1D, smul_eq_mul,
    mul_one]

lemma integrable_bspline1D_shift (m : ℤ) :
    Integrable (fun x : ℝ => bspline1D (x / hVal - m)) volume := by
  have hcont : Continuous (fun x : ℝ => bspline1D (x / hVal - m)) :=
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bspline1D t).continuousAt).comp
      ((continuous_id.div_const hVal).sub continuous_const)
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := ((m : ℝ) - 2) * hVal) (b := ((m : ℝ) + 2) * hVal)) ?_
  intro x hx
  by_contra hmem
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
  have hge : 2 ≤ |x / hVal - m| := by
    rcases hmem with h | h
    · have : x / hVal < m - 2 := (div_lt_iff₀ hVal_pos).mpr h
      linarith [neg_le_abs (x / hVal - m)]
    · have : m + 2 < x / hVal := (lt_div_iff₀ hVal_pos).mpr h
      linarith [le_abs_self (x / hVal - m)]
  exact hx (bspline1D_zero_of_abs_ge_two hge)

lemma integral_kSpline :
    ∫ p : ℝ × ℝ, kSpline p.1 p.2 = ((sumCanonWeighted : ℝ) / coeffDen) * hVal ^ 2 := by
  let S : Finset ℤ := Finset.Icc (-160 : ℤ) 160
  have hterm_int : ∀ m ∈ S, ∀ n ∈ S,
      Integrable (fun p : ℝ × ℝ =>
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n))
        volume := fun m _ n _ => by
    have hp : Integrable (fun p : ℝ × ℝ => bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n))
        volume := by
      rw [Measure.volume_eq_prod]
      exact (integrable_bspline1D_shift m).mul_prod (integrable_bspline1D_shift n)
    simpa [mul_assoc] using hp.const_mul ((coeffScaled m n : ℝ) / coeffDen)
  have hrow_int : ∀ m ∈ S,
      Integrable (fun p : ℝ × ℝ => ∑ n ∈ S,
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n))
        volume := fun m hm => integrable_finsetSum S (hterm_int m hm)
  change ∫ p : ℝ × ℝ, ∑ m ∈ S, ∑ n ∈ S,
      ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n) = _
  rw [integral_finsetSum S hrow_int]
  have hinner : ∀ m ∈ S, (∫ p : ℝ × ℝ, ∑ n ∈ S,
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n)) =
      ∑ n ∈ S, ((coeffScaled m n : ℝ) / coeffDen) * hVal ^ 2 := fun m hm => by
    rw [integral_finsetSum S (hterm_int m hm)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmul : (fun p : ℝ × ℝ =>
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n)) =
      fun p : ℝ × ℝ =>
        ((coeffScaled m n : ℝ) / coeffDen) * (bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n)) := by
      ext p; ring
    rw [hmul, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun x => bspline1D (x / hVal - m)) (fun y => bspline1D (y / hVal - n)),
      integral_bspline1D_shift m, integral_bspline1D_shift n, sq]
  rw [Finset.sum_congr rfl hinner]
  have hsum_eq : (∑ m ∈ S, ∑ n ∈ S, ((coeffScaled m n : ℝ) / coeffDen) * hVal ^ 2) =
      (((∑ m ∈ S, ∑ n ∈ S, coeffScaled m n : ℤ) : ℝ) / coeffDen) * hVal ^ 2 := by
    simp only [← Finset.sum_mul, ← Finset.sum_div, Int.cast_sum]
  rw [hsum_eq, sum_coeffScaled_eq]

end C47aHardyLittlewoodUB
