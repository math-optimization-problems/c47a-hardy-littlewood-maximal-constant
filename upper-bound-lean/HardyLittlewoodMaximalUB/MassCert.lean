module

public import HardyLittlewoodMaximalUB.MassCertSpline


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma integral_kRad_quadrant :
    (∫ p in Set.Ioc (0 : ℝ) rVal ×ˢ Set.Ioc (0 : ℝ) rVal, kRad p.1 p.2) =
      (alphaVal / (2 * (2 - alphaVal))) * rVal ^ (2 - alphaVal) := by
  have hint_sq : IntegrableOn (fun p : ℝ × ℝ => kRad p.1 p.2)
      (Set.Ioc (0 : ℝ) rVal ×ˢ Set.Ioc (0 : ℝ) rVal) volume :=
    (kRad_Icc_bound rVal_pos).1.mono_set (Set.prod_mono
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [rVal_pos])))
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [rVal_pos]))))
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_sq]
  have hinner : ∀ x ∈ Set.Ioc (0 : ℝ) rVal,
      (∫ y in Set.Ioc (0 : ℝ) rVal, kRad x y) =
        (x ^ (1 - alphaVal) - rVal ^ (1 - alphaVal)) / (alphaVal - 1) - (rVal - x) * rVal ^ (-alphaVal) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxr : x ≤ rVal := hx.2
    have hrx0 : 0 ≤ rVal - x := sub_nonneg.mpr hxr
    have hsplit : Set.Ioc (0 : ℝ) rVal = Set.Ioc 0 (rVal - x) ∪ Set.Ioc (rVal - x) rVal :=
      (Set.Ioc_union_Ioc_eq_Ioc hrx0 (by linarith)).symm
    have h1 : IntegrableOn (fun y : ℝ => (x + y) ^ (-alphaVal) - rVal ^ (-alphaVal))
        (Set.Ioc 0 (rVal - x)) := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
      exact ((continuous_const.add continuous_id).continuousOn.rpow_const fun y hy =>
        Or.inl (by linarith [hx0, hy.1] : x + y ≠ 0)).sub continuousOn_const
    have h2 : IntegrableOn (fun y : ℝ => kRad x y) (Set.Ioc (rVal - x) rVal) := by
      refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioc
      dsimp only [Pi.zero_apply, kRad]
      have hgt : ¬(|x| + |y| ≤ rVal) := by
        rw [abs_of_pos hx0, abs_of_pos (lt_of_le_of_lt hrx0 hy.1)]; linarith [hy.1]
      simp [hgt]
    have heq1 : Set.EqOn (fun y : ℝ => kRad x y) (fun y : ℝ => (x + y) ^ (-alphaVal) - rVal ^ (-alphaVal))
        (Set.Ioc 0 (rVal - x)) := fun y hy => by
      dsimp only [kRad]
      have hle : |x| + |y| ≤ rVal := by rw [abs_of_pos hx0, abs_of_pos hy.1]; linarith [hy.2]
      have hne : ¬(x = 0 ∧ y = 0) := fun h => hx0.ne' h.1
      rw [ite_eq_left hle, ite_eq_right hne, abs_of_pos hx0, abs_of_pos hy.1]
    have hzero2 : (∫ y in Set.Ioc (rVal - x) rVal, kRad x y) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      dsimp only [kRad]
      have hgt : ¬(|x| + |y| ≤ rVal) := by
        rw [abs_of_pos hx0, abs_of_pos (lt_of_le_of_lt hrx0 hy.1)]; linarith [hy.1]
      simp [hgt]
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (h1.congr_fun (fun y hy => (heq1 hy).symm) measurableSet_Ioc) h2,
      hzero2, add_zero, setIntegral_congr_fun measurableSet_Ioc heq1,
      ← intervalIntegral.integral_of_le hrx0]
    let F : ℝ → ℝ := fun y => (x + y) ^ (1 - alphaVal) / (1 - alphaVal) - y * rVal ^ (-alphaVal)
    have hd : ∀ y ∈ Set.uIcc 0 (rVal - x),
        HasDerivAt F ((x + y) ^ (-alphaVal) - rVal ^ (-alphaVal)) y := fun y hy => by
      rw [Set.uIcc_of_le hrx0] at hy
      have hxy0 : 0 < x + y := by linarith [hx0, hy.1]
      have hne : (1 - alphaVal : ℝ) ≠ 0 := by norm_num [alphaVal]
      have d1 := (((hasDerivAt_id' y).const_add x).rpow_const (p := 1 - alphaVal) (Or.inl hxy0.ne')).div_const
        (1 - alphaVal)
      have d2 := (hasDerivAt_id' y).mul_const (rVal ^ (-alphaVal))
      refine (d1.sub d2).congr_deriv ?_
      rw [show (1 - alphaVal - 1 : ℝ) = -alphaVal by ring, one_mul, mul_div_cancel_left₀ _ hne, one_mul]
    have hcont : ContinuousOn (fun y : ℝ => (x + y) ^ (-alphaVal) - rVal ^ (-alphaVal))
        (Set.uIcc 0 (rVal - x)) := by
      rw [Set.uIcc_of_le hrx0]
      exact ((continuous_const.add continuous_id).continuousOn.rpow_const fun y hy =>
        Or.inl (by linarith [hx0, hy.1] : x + y ≠ 0)).sub continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    dsimp only [F]
    rw [show x + (rVal - x) = rVal by ring, add_zero, zero_mul, sub_zero]
    have ha1 : alphaVal - 1 ≠ 0 := by norm_num [alphaVal]
    have h1a : 1 - alphaVal = -(alphaVal - 1) := by ring
    rw [h1a]; field_simp [ha1]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le rVal_pos.le]
  have hi_x : IntervalIntegrable (fun x : ℝ => x ^ (1 - alphaVal)) volume 0 rVal :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal])
  have hi_c1 : IntervalIntegrable (fun _ : ℝ => rVal ^ (1 - alphaVal)) volume 0 rVal :=
    intervalIntegrable_const
  have hi_lin : IntervalIntegrable (fun x : ℝ => (rVal - x) * rVal ^ (-alphaVal)) volume 0 rVal :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hi_x.sub hi_c1).div_const (alphaVal - 1)) hi_lin,
    intervalIntegral.integral_div, intervalIntegral.integral_sub hi_x hi_c1,
    integral_rpow (Or.inl (by norm_num [alphaVal])),
    Real.zero_rpow (by norm_num [alphaVal]), sub_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hlin_val : (∫ x in (0 : ℝ)..rVal, (rVal - x) * rVal ^ (-alphaVal)) =
      rVal ^ (2 - alphaVal) / 2 := by
    let G : ℝ → ℝ := fun x => -(rVal - x) ^ 2 / 2 * rVal ^ (-alphaVal)
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) rVal, HasDerivAt G ((rVal - x) * rVal ^ (-alphaVal)) x := fun x _ => by
      have d1 := ((((hasDerivAt_const x rVal).sub (hasDerivAt_id' x)).pow 2).neg.div_const 2).mul_const
        (rVal ^ (-alphaVal))
      exact d1.congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_lin]
    dsimp [G]
    rw [sub_self, zero_pow (by norm_num), neg_zero, zero_div, zero_mul, sub_zero, zero_sub, neg_div,
      neg_mul, neg_neg, show (rVal ^ 2 / 2) * rVal ^ (-alphaVal) = (rVal ^ 2 * rVal ^ (-alphaVal)) / 2 by ring,
      show (2 - alphaVal : ℝ) = 2 + (-alphaVal) by ring, Real.rpow_add rVal_pos, Real.rpow_two]
  rw [hlin_val]
  have hprod : rVal * rVal ^ (1 - alphaVal) = rVal ^ (2 - alphaVal) := by
    rw [show (2 - alphaVal : ℝ) = 1 + (1 - alphaVal) by ring, Real.rpow_add rVal_pos, Real.rpow_one]
  rw [show (1 - alphaVal + 1 : ℝ) = 2 - alphaVal by ring, hprod]
  have ha1 : alphaVal - 1 ≠ 0 := by norm_num [alphaVal]
  have h2a : 2 - alphaVal ≠ 0 := by norm_num [alphaVal]
  field_simp [ha1, h2a]; ring

private lemma kRad_continuous_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => kRad x y) := by
  have heq : (fun y : ℝ => kRad x y) = fun y => max ((|x| + |y|) ^ (-alphaVal) - rVal ^ (-alphaVal)) 0 := by
    ext y; exact kRad_eq_max_of_ne (Or.inl hx)
  rw [heq]
  have hpos : ∀ y : ℝ, |x| + |y| ≠ 0 := fun y => ne_of_gt (by linarith [abs_pos.mpr hx, abs_nonneg y])
  exact (((continuous_const.add continuous_abs).rpow_const fun y => Or.inl (hpos y)).sub continuous_const).max
    continuous_const

private lemma integral_kRad :
    ∫ p : ℝ × ℝ, kRad p.1 p.2 = (2 * alphaVal / (2 - alphaVal)) * rVal ^ (2 - alphaVal) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-rVal) rVal ×ˢ Set.Icc (-rVal) rVal
  have hk_zero : ∀ p ∉ S, kRad p.1 p.2 = 0 := fun p hp => by
    have hgt : rVal < |p.1| ∨ rVal < |p.2| := by
      rw [Set.mem_prod, not_and_or, Set.mem_Icc, Set.mem_Icc, not_and_or, not_and_or,
        not_le, not_le, not_le, not_le] at hp
      rcases hp with h | h <;> rcases h with h | h
      · left; linarith [neg_le_abs p.1]
      · left; exact h.trans_le (le_abs_self p.1)
      · right; linarith [neg_le_abs p.2]
      · right; exact h.trans_le (le_abs_self p.2)
    have hr : rVal < |p.1| + |p.2| := by
      rcases hgt with h | h <;> linarith [abs_nonneg p.1, abs_nonneg p.2]
    dsimp [kRad]; simp [not_le_of_gt hr]
  have hfull : (∫ p : ℝ × ℝ, kRad p.1 p.2) = ∫ p in S, kRad p.1 p.2 := by
    rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]; exact hk_zero p hp
  have hIcc_int := (kRad_Icc_bound rVal_pos).1
  rw [hfull, Measure.volume_eq_prod, setIntegral_prod _ hIcc_int]
  have h_even_y : ∀ x : ℝ, x ≠ 0 → (∫ y in Set.Icc (-rVal) rVal, kRad x y) =
      2 * ∫ y in Set.Ioc (0 : ℝ) rVal, kRad x y := fun x hx => by
    have hcont := kRad_continuous_of_ne_zero hx
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [rVal_pos] : -rVal ≤ rVal),
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-rVal) 0) (hcont.intervalIntegrable 0 rVal)]
    have hev : (∫ y in (-rVal)..0, kRad x y) = ∫ y in (0 : ℝ)..rVal, kRad x y := by
      have h := intervalIntegral.integral_comp_neg (a := -rVal) (b := 0) (fun y => kRad x y)
      simpa [kRad, abs_neg, neg_eq_zero] using h
    rw [hev, intervalIntegral.integral_of_le rVal_pos.le]; ring
  let g : ℝ → ℝ := fun x => ∫ y in Set.Ioc (0 : ℝ) rVal, kRad x y
  have hae_eq : (fun x => ∫ y in Set.Icc (-rVal) rVal, kRad x y) =ᵐ[volume.restrict (Set.Icc (-rVal) rVal)]
      fun x => 2 * g x := by
    have hne : ∀ᵐ x ∂(volume.restrict (Set.Icc (-rVal) rVal)), x ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hne] with x hx
    exact h_even_y x hx
  rw [integral_congr_ae hae_eq, integral_const_mul]
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by
    dsimp [g]; refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    simp [kRad, abs_neg, neg_eq_zero]
  have hg_int_Icc : IntegrableOn g (Set.Icc (-rVal) rVal) volume := by
    have hIcc_prod : Integrable (fun p : ℝ × ℝ => kRad p.1 p.2)
        ((volume.restrict (Set.Icc (-rVal) rVal)).prod (volume.restrict (Set.Icc (-rVal) rVal))) := by
      simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hIcc_int
    have h1 : IntegrableOn (fun x => ∫ y in Set.Icc (-rVal) rVal, kRad x y) (Set.Icc (-rVal) rVal) volume :=
      hIcc_prod.integral_prod_left
    have h2 : IntegrableOn (fun x => 2 * g x) (Set.Icc (-rVal) rVal) volume := h1.congr hae_eq
    exact (h2.const_mul (2 : ℝ)⁻¹).congr (Filter.Eventually.of_forall fun x => by ring)
  have hg_int_pos : IntervalIntegrable g volume 0 rVal :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le rVal_pos.le).mpr
      (hg_int_Icc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [rVal_pos]))))
  have hg_int_neg : IntervalIntegrable g volume (-rVal) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [rVal_pos])).mpr
      (hg_int_Icc.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right rVal_pos.le)))
  have hg_split : (∫ x in Set.Icc (-rVal) rVal, g x) = 2 * ∫ x in Set.Ioc (0 : ℝ) rVal, g x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [rVal_pos]),
      ← intervalIntegral.integral_add_adjacent_intervals hg_int_neg hg_int_pos]
    have hev : (∫ x in (-rVal)..0, g x) = ∫ x in (0 : ℝ)..rVal, g x := by
      have h := intervalIntegral.integral_comp_neg (a := -rVal) (b := 0) g
      simpa [hg_even] using h
    rw [hev, intervalIntegral.integral_of_le rVal_pos.le]; ring
  rw [hg_split]
  have hprod_eq : (∫ x in Set.Ioc (0 : ℝ) rVal, g x) =
      ∫ p in Set.Ioc (0 : ℝ) rVal ×ˢ Set.Ioc (0 : ℝ) rVal, kRad p.1 p.2 := by
    have hint_sq : IntegrableOn (fun p : ℝ × ℝ => kRad p.1 p.2)
        (Set.Ioc (0 : ℝ) rVal ×ˢ Set.Ioc (0 : ℝ) rVal) volume :=
      hIcc_int.mono_set (Set.prod_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [rVal_pos])))
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by linarith [rVal_pos]))))
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_sq]
  rw [hprod_eq, integral_kRad_quadrant]
  have h2a : 2 - alphaVal ≠ 0 := by norm_num [alphaVal]
  field_simp [h2a]

theorem kCand_cert_C3 :
    ∫ p : ℝ × ℝ, kCand p.1 p.2 < 2 * ((3589013 : ℝ) / 1000000) := by
  have hk_sp_int : Integrable (fun p : ℝ × ℝ => kSpline p.1 p.2) volume := by
    let S : Finset ℤ := Finset.Icc (-132 : ℤ) 132
    refine integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ => ?_
    have hp : Integrable (fun p : ℝ × ℝ => bspline1D (p.1 / hVal - m) * bspline1D (p.2 / hVal - n))
        volume := by
      rw [Measure.volume_eq_prod]
      exact (integrable_bspline1D_shift m).mul_prod (integrable_bspline1D_shift n)
    simpa [mul_assoc] using hp.const_mul ((coeffScaled m n : ℝ) / coeffDen)
  have hk_rad_int : Integrable (fun p : ℝ × ℝ => ((cRadNum : ℝ) / coeffDen) * kRad p.1 p.2) volume := by
    have hdiff : Integrable (fun p : ℝ × ℝ => kCand p.1 p.2 - kSpline p.1 p.2) volume :=
      kCand_bound_l1.1.sub hk_sp_int
    exact hdiff.congr (Filter.Eventually.of_forall fun p => by dsimp [kCand]; ring)
  have hint_eq : (∫ p : ℝ × ℝ, kCand p.1 p.2) =
      ((sumCanonWeighted : ℝ) / coeffDen) * hVal ^ 2 +
        ((cRadNum : ℝ) / coeffDen) * ((2 * alphaVal / (2 - alphaVal)) * rVal ^ (2 - alphaVal)) := by
    change ∫ p : ℝ × ℝ, (kSpline p.1 p.2 + ((cRadNum : ℝ) / coeffDen) * kRad p.1 p.2) = _
    rw [integral_add hk_sp_int hk_rad_int, integral_kSpline, integral_const_mul, integral_kRad]
  have hr_pow : rVal ^ (2 - alphaVal) ≤ ((rRootNum : ℝ) / rootScale) ^ (33 : ℕ) := by
    have hle40 : rVal ≤ ((rRootNum : ℝ) / rootScale) ^ (40 : ℕ) := by
      rw [rVal, div_pow, div_le_div_iff₀ (by norm_num) (by dsimp [rootScale]; positivity)]
      exact_mod_cast rRoot_upper_valid
    rw [show (2 - alphaVal : ℝ) = ((33 : ℕ) : ℝ) / 40 by norm_num [alphaVal]]
    exact rpow_div40_le_of_le_pow40 rVal_pos.le (by dsimp [rRootNum, rootScale]; positivity) 33 hle40
  have hcr : (0 : ℝ) ≤ ((cRadNum : ℝ) / coeffDen) * (2 * alphaVal / (2 - alphaVal)) := by
    dsimp [cRadNum, coeffDen]; norm_num [alphaVal]
  have hle : (∫ p : ℝ × ℝ, kCand p.1 p.2) ≤
      ((sumCanonWeighted : ℝ) / coeffDen) * hVal ^ 2 +
        ((cRadNum : ℝ) / coeffDen) * ((2 * alphaVal / (2 - alphaVal)) * ((rRootNum : ℝ) / rootScale) ^ (33 : ℕ)) := by
    rw [hint_eq]
    have hm := mul_le_mul_of_nonneg_left hr_pow hcr
    linarith
  refine lt_of_le_of_lt hle ?_
  have hrat : (((cRadNum : ℤ) * 47 * (rRootNum : ℤ) ^ 33 * 8192 +
      sumCanonWeighted * 33 * (rootScale : ℤ) ^ 33) * (boundDen : ℤ) : ℝ) <
      ((boundNum : ℤ) * (coeffDen : ℤ) * 33 * (rootScale : ℤ) ^ 33 * 8192 : ℝ) := by
    exact_mod_cast c3_mass_bound_rat
  have hscale : (0 : ℝ) < (coeffDen : ℝ) * 33 * (rootScale : ℝ) ^ 33 * 8192 * (boundDen : ℝ) := by
    dsimp [coeffDen, rootScale, boundDen]; positivity
  rw [show (3589013 : ℝ) / 1000000 = (boundNum : ℝ) / boundDen by norm_num [boundNum, boundDen]]
  have ha : 2 * alphaVal / (2 - alphaVal) = 2 * (47 / 33 : ℝ) := by norm_num [alphaVal]
  have hh : hVal ^ 2 = (2 : ℝ) / 8192 := by norm_num [hVal, hInv]
  rw [ha, hh]
  have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
  have hrs : (rootScale : ℝ) ≠ 0 := by norm_num [rootScale]
  have hbd : (boundDen : ℝ) ≠ 0 := by norm_num [boundDen]
  rw [← sub_pos]
  have halg : 2 * ((boundNum : ℝ) / boundDen) -
        (((sumCanonWeighted : ℝ) / coeffDen) * (2 / 8192) +
          ((cRadNum : ℝ) / coeffDen) * (2 * (47 / 33) * ((rRootNum : ℝ) / rootScale) ^ 33)) =
      2 * (((boundNum : ℝ) * coeffDen * 33 * (rootScale : ℝ) ^ 33 * 8192) -
        ((cRadNum : ℝ) * 47 * (rRootNum : ℝ) ^ 33 * 8192 +
          sumCanonWeighted * 33 * (rootScale : ℝ) ^ 33) * boundDen) /
        ((coeffDen : ℝ) * 33 * (rootScale : ℝ) ^ 33 * 8192 * boundDen) := by
    field_simp [hcd, hrs, hbd]; ring
  rw [halg]
  refine div_pos ?_ hscale
  push_cast at hrat
  linarith

end C47aHardyLittlewoodUB
