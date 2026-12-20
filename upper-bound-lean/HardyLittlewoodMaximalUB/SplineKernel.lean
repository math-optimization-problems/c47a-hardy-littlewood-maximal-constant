module

public import HardyLittlewoodMaximalUB.SplinePeanoBridge


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma bspline1D_even (t : ℝ) : bspline1D (-t) = bspline1D t := by
  have hpos : ∀ u : ℝ, pos3 (-u) = pos3 u - u ^ 3 := fun u => by
    rcases le_or_gt u 0 with hu | hu
    · rw [pos3_zero_of_nonpos hu, show pos3 (-u) = (-u) ^ 3 by simp [pos3, max_eq_left (neg_nonneg.mpr hu)]]
      ring
    · rw [pos3_zero_of_nonpos (neg_nonpos.mpr hu.le),
        show pos3 u = u ^ 3 by simp [pos3, max_eq_left hu.le]]
      ring
  dsimp only [bspline1D]
  rw [show -t + 2 = -(t - 2) by ring, show -t + 1 = -(t - 1) by ring,
    show -t - 1 = -(t + 1) by ring, show -t - 2 = -(t + 2) by ring,
    hpos (t - 2), hpos (t - 1), hpos t, hpos (t + 1), hpos (t + 2)]
  ring

lemma coeffScaled_symm (m n : ℤ) : coeffScaled n m = coeffScaled m n := by
  simp only [coeffScaled, max_comm, min_comm, add_comm]

lemma coeffScaled_neg_left (m n : ℤ) : coeffScaled (-m) n = coeffScaled m n := by
  simp only [coeffScaled, Int.natAbs_neg]

lemma coeffScaled_neg_right (m n : ℤ) : coeffScaled m (-n) = coeffScaled m n := by
  simp only [coeffScaled, Int.natAbs_neg]

lemma coeffScaled_eq_zero_of_gt {m n : ℤ} (hm : (nSup : ℤ) < |m|) : coeffScaled m n = 0 := by
  dsimp only [coeffScaled]
  have h1 : nSup < m.natAbs := by
    rw [← Int.natCast_natAbs m] at hm; exact_mod_cast hm
  simp only [ite_eq_right_iff]; intro hle; omega

lemma coeffScaled_eq_zero_of_sum_gt {m n : ℤ} (hmn : (nSup : ℤ) < |m| + |n|) : coeffScaled m n = 0 := by
  dsimp only [coeffScaled]
  have hmn' : nSup < m.natAbs + n.natAbs := by
    zify
    have hm : (m.natAbs : ℤ) = |m| := (Int.natCast_natAbs m).symm ▸ rfl
    have hn : (n.natAbs : ℤ) = |n| := (Int.natCast_natAbs n).symm ▸ rfl
    omega
  simp only [ite_eq_right_iff]; intro hle; omega

noncomputable def kSpline (x y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-160 : ℤ) 160, ∑ n ∈ Finset.Icc (-160 : ℤ) 160,
    ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (x / hVal - m) * bspline1D (y / hVal - n)

noncomputable def kCand (x y : ℝ) : ℝ :=
  kSpline x y + ((cRadNum : ℝ) / coeffDen) * kRad x y

lemma kSpline_continuous : Continuous fun p : ℝ × ℝ => kSpline p.1 p.2 := by
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
  have hbs : Continuous bspline1D :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bspline1D t).continuousAt
  exact (continuous_const.mul (hbs.comp ((continuous_fst.div_const hVal).sub continuous_const))).mul
    (hbs.comp ((continuous_snd.div_const hVal).sub continuous_const))

lemma kSpline_swap (x y : ℝ) : kSpline y x = kSpline x y := by
  dsimp only [kSpline]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [coeffScaled_symm]; ring

lemma kSpline_neg_fst (x y : ℝ) : kSpline (-x) y = kSpline x y := by
  dsimp only [kSpline]
  refine (Finset.sum_equiv (Equiv.neg ℤ)
    (fun m => by simp only [Finset.mem_Icc, Equiv.neg_apply]; omega) fun m _ => ?_).symm
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Equiv.neg_apply, coeffScaled_neg_left]
  have harg : -x / hVal - ((-m : ℤ) : ℝ) = -(x / hVal - (m : ℝ)) := by push_cast; ring
  rw [harg, bspline1D_even]

lemma kSpline_neg_snd (x y : ℝ) : kSpline x (-y) = kSpline x y := by
  rw [← kSpline_swap, kSpline_neg_fst, kSpline_swap]

lemma kSpline_zero_of_outside {x y : ℝ} (hgt : 162 * hVal ≤ |x| ∨ 162 * hVal ≤ |y|) :
    kSpline x y = 0 := by
  dsimp only [kSpline]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
  rcases hgt with hx | hy
  · have hmabs : 2 ≤ |x / hVal - m| := by
      have : |x| / hVal ≥ 162 := (le_div_iff₀ hVal_pos).mpr (by linarith)
      have hma : |(m : ℝ)| ≤ 160 := abs_le.mpr ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
      have htri := abs_sub_abs_le_abs_sub (x / hVal) (m : ℝ)
      rw [abs_div, abs_of_pos hVal_pos] at htri
      linarith [le_abs_self (|x| / hVal - |(m : ℝ)|)]
    rw [bspline1D_zero_of_abs_ge_two hmabs, mul_zero, zero_mul]
  · have hnabs : 2 ≤ |y / hVal - n| := by
      have : |y| / hVal ≥ 162 := (le_div_iff₀ hVal_pos).mpr (by linarith)
      have hna : |(n : ℝ)| ≤ 160 := abs_le.mpr ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩
      have htri := abs_sub_abs_le_abs_sub (y / hVal) (n : ℝ)
      rw [abs_div, abs_of_pos hVal_pos] at htri
      linarith [le_abs_self (|y| / hVal - |(n : ℝ)|)]
    rw [bspline1D_zero_of_abs_ge_two hnabs, mul_zero]

lemma sum_coeffScaled_fourthDiff (n : ℤ) (f : ℤ → ℝ) :
    (∑ m ∈ Finset.Icc (-160 : ℤ) 160, (coeffScaled m n : ℝ) *
        (f (m - 2) - 4 * f (m - 1) + 6 * f m - 4 * f (m + 1) + f (m + 2))) =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * f k := by
  have hzero : ∀ {m : ℤ}, 160 < |m| → (coeffScaled m n : ℝ) = 0 := fun h => by
    exact_mod_cast coeffScaled_eq_zero_of_gt (by simpa [nSup] using h)
  let S : Finset ℤ := Finset.Icc (-164 : ℤ) 164
  have hext : (∑ m ∈ Finset.Icc (-160 : ℤ) 160, (coeffScaled m n : ℝ) *
      (f (m - 2) - 4 * f (m - 1) + 6 * f m - 4 * f (m + 1) + f (m + 2))) =
      ∑ m ∈ S, (coeffScaled m n : ℝ) *
        (f (m - 2) - 4 * f (m - 1) + 6 * f m - 4 * f (m + 1) + f (m + 2)) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm => ?_
    rw [hzero (by rw [Finset.mem_Icc] at hm; rw [lt_abs]; omega), zero_mul]
  rw [hext]
  have shift : ∀ c : ℤ, -2 ≤ c → c ≤ 2 →
      (∑ m ∈ S, (coeffScaled m n : ℝ) * f (m + c)) =
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (coeffScaled (k - c) n : ℝ) * f k := by
    intro c hc1 hc2
    have h1 : (∑ m ∈ S, (coeffScaled m n : ℝ) * f (m + c)) =
        ∑ m ∈ Finset.Icc ((-162 : ℤ) - c) (162 - c), (coeffScaled m n : ℝ) * f (m + c) := by
      rcases le_or_gt (162 - c) 164 with _ | _
      · refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun m _ hm => ?_).symm
        rw [hzero (by rw [Finset.mem_Icc] at hm; rw [lt_abs]; omega), zero_mul]
      · omega
    rw [h1]
    refine Finset.sum_equiv (Equiv.addRight c) (by
      intro m; simp only [Finset.mem_Icc, Equiv.coe_addRight]; omega) fun m _ => ?_
    simp [Equiv.coe_addRight]
  have s_m2 := shift (-2) (by omega) (by omega)
  have s_m1 := shift (-1) (by omega) (by omega)
  have s_0 := shift 0 (by omega) (by omega)
  have s_p1 := shift 1 (by omega) (by omega)
  have s_p2 := shift 2 (by omega) (by omega)
  simp only [← sub_eq_add_neg, add_zero, sub_zero, sub_neg_eq_add] at s_m2 s_m1 s_0 s_p1 s_p2
  have hdist : (∑ m ∈ S, (coeffScaled m n : ℝ) *
        (f (m - 2) - 4 * f (m - 1) + 6 * f m - 4 * f (m + 1) + f (m + 2))) =
      (∑ m ∈ S, (coeffScaled m n : ℝ) * f (m - 2)) -
        4 * (∑ m ∈ S, (coeffScaled m n : ℝ) * f (m - 1)) +
        6 * (∑ m ∈ S, (coeffScaled m n : ℝ) * f m) -
        4 * (∑ m ∈ S, (coeffScaled m n : ℝ) * f (m + 1)) +
        (∑ m ∈ S, (coeffScaled m n : ℝ) * f (m + 2)) := by
    symm
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdist, s_m2, s_m1, s_0, s_p1, s_p2]
  symm
  simp only [fourthDiffWeight, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma hxOp_bspline1D_integrable (m : ℤ) (x y : ℝ) :
    IntegrableOn (hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y) (Set.Ioi (0 : ℝ)) := by
  let u : ℝ := x / hVal - m
  have hh : 0 < hVal := hVal_pos
  have hint := (bspline1D_frac_integral u).1.const_mul (hVal ^ (-1 - alphaVal))
  have heq : IntegrableOn
      (fun t => hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y (hVal * t)) (Set.Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hint (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have he1 : (x + hVal * t) / hVal - m = u + t := by dsimp only [u]; field_simp [hh.ne']; ring
    have he2 : (x - hVal * t) / hVal - m = u - t := by dsimp only [u]; field_simp [hh.ne']; ring
    have he0 : x / hVal - m = u := rfl
    dsimp only [hxIntegrand]
    rw [he1, he2, he0, Real.mul_rpow hh.le ht0.le, show (-1 - alphaVal : ℝ) = -(1 + alphaVal) by ring,
      Real.rpow_neg hh.le]
    field_simp [(Real.rpow_pos_of_pos hh _).ne', (Real.rpow_pos_of_pos ht0 _).ne']
  have hiff := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y) 0 hh).mp heq
  simpa [mul_zero] using hiff

private lemma hxIntegrand_kSpline_eq (x y s : ℝ) :
    hxIntegrand (fun a => kSpline a.1 a.2) x y s =
      ∑ n ∈ Finset.Icc (-160 : ℤ) 160, ∑ m ∈ Finset.Icc (-160 : ℤ) 160,
        (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
          hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y s := by
  dsimp only [hxIntegrand, kSpline]
  have hcomm2 : (∑ m ∈ Finset.Icc (-160 : ℤ) 160, ∑ n ∈ Finset.Icc (-160 : ℤ) 160,
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D ((x + s) / hVal - m) * bspline1D (y / hVal - n)) +
      (∑ m ∈ Finset.Icc (-160 : ℤ) 160, ∑ n ∈ Finset.Icc (-160 : ℤ) 160,
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D ((x - s) / hVal - m) * bspline1D (y / hVal - n)) -
      2 * (∑ m ∈ Finset.Icc (-160 : ℤ) 160, ∑ n ∈ Finset.Icc (-160 : ℤ) 160,
        ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (x / hVal - m) * bspline1D (y / hVal - n)) =
      ∑ n ∈ Finset.Icc (-160 : ℤ) 160, ∑ m ∈ Finset.Icc (-160 : ℤ) 160,
        (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
          (bspline1D ((x + s) / hVal - m) + bspline1D ((x - s) / hVal - m) -
            2 * bspline1D (x / hVal - m)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hcomm2, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => by ring

lemma hxOp_kSpline_integrable (x y : ℝ) :
    IntegrableOn (hxIntegrand (fun a => kSpline a.1 a.2) x y) (Set.Ioi (0 : ℝ)) := by
  let S : Finset ℤ := Finset.Icc (-160 : ℤ) 160
  have hinner : ∀ n ∈ S, IntegrableOn (fun s => ∑ m ∈ S,
      (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
        hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y s) (Set.Ioi (0 : ℝ)) := fun n _ =>
    MeasureTheory.integrable_finsetSum S fun m _ =>
      (hxOp_bspline1D_integrable m x y).const_mul _
  exact IntegrableOn.congr_fun (MeasureTheory.integrable_finsetSum S hinner)
    (fun s _ => (hxIntegrand_kSpline_eq x y s).symm) measurableSet_Ioi

theorem hxOp_kSpline_eq (x y : ℝ) :
    hxOp (fun a => kSpline a.1 a.2) x y =
      ∑ n ∈ Finset.Icc (-160 : ℤ) 160,
        bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
          (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
          ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |x / hVal - k| ^ (3 - alphaVal)) := by
  let S : Finset ℤ := Finset.Icc (-160 : ℤ) 160
  have hterm : ∀ n ∈ S, ∀ m ∈ S, IntegrableOn (fun s =>
      (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
        hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y s) (Set.Ioi (0 : ℝ)) := fun n _ m _ =>
    (hxOp_bspline1D_integrable m x y).const_mul _
  have hrow : ∀ n ∈ S, IntegrableOn (fun s => ∑ m ∈ S,
      (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
        hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y s) (Set.Ioi (0 : ℝ)) := fun n hn =>
    MeasureTheory.integrable_finsetSum S (hterm n hn)
  dsimp only [hxOp]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hxIntegrand_kSpline_eq x y s),
    MeasureTheory.integral_finsetSum S hrow]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [MeasureTheory.integral_finsetSum S (hterm n hn)]
  have hsub : ∀ m ∈ S, (∫ s in Set.Ioi (0 : ℝ),
        (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
          hxIntegrand (fun a => bspline1D (a.1 / hVal - m)) x y s) =
      bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
          (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal))) *
        ((coeffScaled m n : ℝ) *
          (|x / hVal - (m - 2 : ℤ)| ^ (3 - alphaVal) - 4 * |x / hVal - (m - 1 : ℤ)| ^ (3 - alphaVal) +
            6 * |x / hVal - (m : ℤ)| ^ (3 - alphaVal) - 4 * |x / hVal - (m + 1 : ℤ)| ^ (3 - alphaVal) +
            |x / hVal - (m + 2 : ℤ)| ^ (3 - alphaVal))) := fun m _ => by
    rw [integral_const_mul]
    change (((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n)) *
        hxOp (fun a => bspline1D (a.1 / hVal - m)) x y = _
    rw [hxOp_bspline1D]
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have ha0 : alphaVal ≠ 0 := alphaVal_pos.ne'
    have ha1 : alphaVal - 1 ≠ 0 := (sub_pos.mpr alphaVal_gt_one).ne'
    have ha2 : 2 - alphaVal ≠ 0 := (sub_pos.mpr alphaVal_lt_two).ne'
    have ha3 : 3 - alphaVal ≠ 0 := by linarith [alphaVal_lt_two]
    field_simp [hcd, ha0, ha1, ha2, ha3]
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum,
    sum_coeffScaled_fourthDiff n (fun k => |x / hVal - (k : ℝ)| ^ (3 - alphaVal))]
  ring

lemma fourthDiffWeight_eq_zero_of_gt {n k : ℤ} (hn : (nSup : ℤ) < |n|) :
    fourthDiffWeight n k = 0 := by
  have hzr : ∀ j : ℤ, coeffScaled j n = 0 := fun j => by
    rw [coeffScaled_symm]; exact coeffScaled_eq_zero_of_gt hn
  simp [fourthDiffWeight, hzr]

lemma bspline1D_eq_zero_of_sub_notMem_Icc {u : ℝ} {j n : ℤ} (hj1 : (j : ℝ) ≤ u) (hj2 : u ≤ j + 1)
    (hn : n ∉ Finset.Icc (j - 1) (j + 2)) : bspline1D (u - n) = 0 := by
  refine bspline1D_zero_of_abs_ge_two ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with h | h
  · have hle : (n : ℝ) ≤ j - 2 := by exact_mod_cast (show n ≤ j - 2 by omega)
    exact le_trans (by linarith) (le_abs_self (u - n))
  · have hge : (j : ℝ) + 3 ≤ n := by exact_mod_cast (show j + 3 ≤ n by omega)
    exact le_trans (by linarith) (neg_le_abs (u - n))

lemma hxOp_kSpline_local {x y : ℝ} {j : ℤ} (hj1 : (j : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ j + 1) :
    hxOp (fun a => kSpline a.1 a.2) x y =
      ∑ n ∈ Finset.Icc (j - 1) (j + 2),
        bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
          (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
          ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |x / hVal - k| ^ (3 - alphaVal)) := by
  rw [hxOp_kSpline_eq]
  let S1 : Finset ℤ := Finset.Icc (-160 : ℤ) 160
  let S2 : Finset ℤ := Finset.Icc (j - 1) (j + 2)
  have hsub1 : (∑ n ∈ S1 ∩ S2, bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
        (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |x / hVal - k| ^ (3 - alphaVal))) =
      ∑ n ∈ S1, bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
        (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |x / hVal - k| ^ (3 - alphaVal)) := by
    refine Finset.sum_subset Finset.inter_subset_left fun n hn1 hn => ?_
    rw [Finset.mem_inter, not_and_or] at hn
    rcases hn with h | h
    · exact absurd hn1 h
    · rw [bspline1D_eq_zero_of_sub_notMem_Icc hj1 hj2 h, zero_mul]
  have hsub2 : (∑ n ∈ S1 ∩ S2, bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
        (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |x / hVal - k| ^ (3 - alphaVal))) =
      ∑ n ∈ S2, bspline1D (y / hVal - n) * (hVal ^ (-alphaVal) /
        (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |x / hVal - k| ^ (3 - alphaVal)) := by
    refine Finset.sum_subset Finset.inter_subset_right fun n _ hn => ?_
    rw [Finset.mem_inter, not_and_or] at hn
    rcases hn with h | h
    · have hgt : (nSup : ℤ) < |n| := by
        dsimp [S1] at h; rw [Finset.mem_Icc] at h; rw [lt_abs]; dsimp [nSup]; omega
      simp [fourthDiffWeight_eq_zero_of_gt hgt]
    · rw [bspline1D_eq_zero_of_sub_notMem_Icc hj1 hj2 h, zero_mul]
  exact hsub1.symm.trans hsub2

lemma hyOp_kSpline_eq (x y : ℝ) :
    hyOp (fun a => kSpline a.1 a.2) x y = hxOp (fun a => kSpline a.1 a.2) y x := by
  dsimp only [hyOp, hxOp, hxIntegrand]
  simp_rw [kSpline_swap]

theorem aOp_kSpline_eq (x y : ℝ) :
    aOp (fun a => kSpline a.1 a.2) x y =
      2 * (hxOp (fun a => kSpline a.1 a.2) x y + hxOp (fun a => kSpline a.1 a.2) y x) := by
  rw [aOp, hyOp_kSpline_eq]

lemma kCand_swap (x y : ℝ) : kCand y x = kCand x y := by
  simp only [kCand, kRad, kSpline_swap, add_comm, and_comm]

lemma kCand_neg_fst (x y : ℝ) : kCand (-x) y = kCand x y := by
  simp only [kCand, kRad, kSpline_neg_fst, abs_neg, neg_eq_zero]

lemma kCand_neg_snd (x y : ℝ) : kCand x (-y) = kCand x y := by
  rw [← kCand_swap, kCand_neg_fst, kCand_swap]

lemma kCand_zero_of_outside {x y : ℝ} (hgt : 162 * hVal ≤ |x| ∨ 162 * hVal ≤ |y|) :
    kCand x y = 0 := by
  have hr : rVal < |x| + |y| := by
    have hrval : rVal < 162 * hVal := by norm_num [rVal, hVal, hInv]
    rcases hgt with h | h <;> linarith [abs_nonneg x, abs_nonneg y]
  dsimp only [kCand, kRad]
  have hnle : ¬(|x| + |y| ≤ rVal) := not_le_of_gt hr
  simp only [kSpline_zero_of_outside hgt, hnle, ↓reduceIte, mul_zero, add_zero]

lemma kRad_eq_max_of_ne {x y : ℝ} (h0 : x ≠ 0 ∨ y ≠ 0) :
    kRad x y = max ((|x| + |y|) ^ (-alphaVal) - rVal ^ (-alphaVal)) 0 := by
  have hpos : 0 < |x| + |y| := by
    rcases h0 with h | h
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_add_of_nonneg_right (abs_nonneg y))
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_add_of_nonneg_left (abs_nonneg x))
  have hnot : ¬(x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => h0.elim (· hx) (· hy)
  dsimp only [kRad]
  by_cases hle : |x| + |y| ≤ rVal
  · have hpow : rVal ^ (-alphaVal) ≤ (|x| + |y|) ^ (-alphaVal) :=
      Real.rpow_le_rpow_of_nonpos hpos hle (by linarith [alphaVal_pos])
    simp only [hle, hnot, ↓reduceIte, max_eq_left (sub_nonneg.mpr hpow)]
  · have hpow : (|x| + |y|) ^ (-alphaVal) ≤ rVal ^ (-alphaVal) :=
      Real.rpow_le_rpow_of_nonpos rVal_pos (not_le.mp hle).le (by linarith [alphaVal_pos])
    simp only [hle, ↓reduceIte, max_eq_right (sub_nonpos.mpr hpow)]

lemma kCand_continuousAt_ne {x y : ℝ} (h0 : x ≠ 0 ∨ y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => kCand p.1 p.2) (x, y) := by
  have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ 0 ∨ p.2 ≠ 0} :=
    isOpen_ne.preimage continuous_fst |>.union (isOpen_ne.preimage continuous_snd)
  have hcont_max : ContinuousAt
      (fun p : ℝ × ℝ => max ((|p.1| + |p.2|) ^ (-alphaVal) - rVal ^ (-alphaVal)) 0) (x, y) := by
    have hpos : 0 < |x| + |y| := by
      rcases h0 with h | h
      · exact lt_of_lt_of_le (abs_pos.mpr h) (le_add_of_nonneg_right (abs_nonneg y))
      · exact lt_of_lt_of_le (abs_pos.mpr h) (le_add_of_nonneg_left (abs_nonneg x))
    exact (((continuous_fst.abs.add continuous_snd.abs).continuousAt.rpow_const (Or.inl hpos.ne')).sub
      continuousAt_const).max continuousAt_const
  have hev : (fun p : ℝ × ℝ => kRad p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p : ℝ × ℝ => max ((|p.1| + |p.2|) ^ (-alphaVal) - rVal ^ (-alphaVal)) 0 := by
    filter_upwards [hopen.mem_nhds h0] with p hp
    exact kRad_eq_max_of_ne hp
  exact kSpline_continuous.continuousAt.add
    (continuousAt_const.mul (hcont_max.congr_of_eventuallyEq hev))

lemma hxOp_kRad_integrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x + y ≠ rVal) :
    IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi (0 : ℝ)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hxOp_kRad_interior_integrable hx hy hlt
  · exact hxOp_kRad_exterior_integrable hx hy hgt

theorem aOp_kCand_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x + y ≠ rVal) :
    aOp (fun a => kCand a.1 a.2) x y =
      aOp (fun a => kSpline a.1 a.2) x y +
        ((cRadNum : ℝ) / coeffDen) * aOp (fun a => kRad a.1 a.2) x y := by
  have hxlin : ∀ u v : ℝ, 0 < u → 0 < v → u + v ≠ rVal →
      hxOp (fun a => kCand a.1 a.2) u v =
        hxOp (fun a => kSpline a.1 a.2) u v +
          ((cRadNum : ℝ) / coeffDen) * hxOp (fun a => kRad a.1 a.2) u v := fun u v hu hv huv => by
    have hsp := hxOp_kSpline_integrable u v
    have hrad := (hxOp_kRad_integrable hu hv huv).const_mul ((cRadNum : ℝ) / coeffDen)
    have hsum : ∀ s : ℝ, hxIntegrand (fun a => kCand a.1 a.2) u v s =
        hxIntegrand (fun a => kSpline a.1 a.2) u v s +
          ((cRadNum : ℝ) / coeffDen) * hxIntegrand (fun a => kRad a.1 a.2) u v s := fun s => by
      dsimp only [hxIntegrand, kCand]; ring
    dsimp only [hxOp]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hsum s),
      integral_add hsp hrad, integral_const_mul]
  have hyc : hyOp (fun a => kCand a.1 a.2) x y = hxOp (fun a => kCand a.1 a.2) y x := by
    dsimp only [hyOp, hxOp, hxIntegrand]; simp_rw [kCand_swap]
  have hyr : hyOp (fun a => kRad a.1 a.2) x y = hxOp (fun a => kRad a.1 a.2) y x := by
    dsimp only [hyOp, hxOp, hxIntegrand]; simp [kRad, add_comm, and_comm]
  rw [aOp, aOp, aOp, hyc, hyOp_kSpline_eq, hyr, hxlin x y hx hy hne,
    hxlin y x hy hx (fun h => hne (by linarith))]
  ring

end C47aHardyLittlewoodUB
