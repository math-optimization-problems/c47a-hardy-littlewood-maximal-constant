module

public import HardyLittlewoodMaximalUB.BalayageSubseq
public import HardyLittlewoodMaximalUB.RadialTailQuad


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma hxIntegrand_kCand_neg_fst (x y s : ℝ) :
    hxIntegrand (fun a => kCand a.1 a.2) (-x) y s =
      hxIntegrand (fun a => kCand a.1 a.2) x y s := by
  simp only [hxIntegrand, show (-x + s : ℝ) = -(x - s) by ring,
    show (-x - s : ℝ) = -(x + s) by ring, kCand_neg_fst]
  ring

lemma hxIntegrand_kCand_neg_snd (x y s : ℝ) :
    hxIntegrand (fun a => kCand a.1 a.2) x (-y) s =
      hxIntegrand (fun a => kCand a.1 a.2) x y s := by
  simp only [hxIntegrand, kCand_neg_snd]

lemma hxIntegrand_kCand_abs (x y s : ℝ) :
    hxIntegrand (fun a => kCand a.1 a.2) x y s =
      hxIntegrand (fun a => kCand a.1 a.2) |x| |y| s := by
  rcases abs_choice x with hx | hx <;> rcases abs_choice y with hy | hy
  · rw [hx, hy]
  · rw [hx, hy, hxIntegrand_kCand_neg_snd]
  · rw [hx, hy, hxIntegrand_kCand_neg_fst]
  · rw [hx, hy, hxIntegrand_kCand_neg_fst, hxIntegrand_kCand_neg_snd]

lemma aOp_kCand_abs (x y : ℝ) :
    aOp (fun a => kCand a.1 a.2) x y = aOp (fun a => kCand a.1 a.2) |x| |y| := by
  dsimp only [aOp, hyOp, hxOp]
  have hy_swap : ∀ u v s, hxIntegrand (fun p : ℝ × ℝ => kCand p.2 p.1) u v s =
      hxIntegrand (fun a : ℝ × ℝ => kCand a.1 a.2) u v s := by
    intro u v s; dsimp only [hxIntegrand]; simp_rw [kCand_swap]
  simp_rw [hy_swap]
  congr 1
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => hxIntegrand_kCand_abs x y s
  · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => hxIntegrand_kCand_abs y x s

lemma hxIntegrand_kCand_integrableOn {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : |x| + |y| ≠ rVal) :
    IntegrableOn (hxIntegrand (fun a => kCand a.1 a.2) x y) (Set.Ioi (0 : ℝ)) := by
  have h1 := hxOp_kSpline_integrable |x| |y|
  have h2 := (hxOp_kRad_integrable (abs_pos.mpr hx) (abs_pos.mpr hy) hne).const_mul
    ((cRadNum : ℝ) / coeffDen)
  refine (h1.add h2).congr_fun (fun s _ => ?_) measurableSet_Ioi
  rw [hxIntegrand_kCand_abs]
  dsimp only [Pi.add_apply, hxIntegrand, kCand]
  ring

lemma kRad_nonneg (x y : ℝ) : 0 ≤ kRad x y := by
  by_cases h0 : x = 0 ∧ y = 0
  · simp [kRad, h0.1, h0.2]
  · rw [not_and_or] at h0
    rw [kRad_eq_max_of_ne h0]
    exact le_max_right _ _

lemma kRad_le_rpow_sum (x y : ℝ) (h0 : x ≠ 0 ∨ y ≠ 0) :
    kRad x y ≤ (|x| + |y|) ^ (-alphaVal) := by
  rw [kRad_eq_max_of_ne h0]
  refine max_le ?_ (Real.rpow_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)) _)
  linarith [Real.rpow_nonneg rVal_pos.le (-alphaVal)]

lemma kRad_le_prod_half {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    kRad x y ≤ (2 : ℝ) ^ (-alphaVal) * |x| ^ (-alphaVal / 2) * |y| ^ (-alphaVal / 2) := by
  have hxp : 0 < |x| := abs_pos.mpr hx
  have hyp : 0 < |y| := abs_pos.mpr hy
  have h2xy : 0 < 2 * √|x| * √|y| := by positivity
  have ham : 2 * √|x| * √|y| ≤ |x| + |y| := by
    nlinarith [sq_nonneg (√|x| - √|y|), Real.mul_self_sqrt hxp.le, Real.mul_self_sqrt hyp.le]
  calc kRad x y ≤ (|x| + |y|) ^ (-alphaVal) := kRad_le_rpow_sum x y (Or.inl hx)
    _ ≤ (2 * √|x| * √|y|) ^ (-alphaVal) :=
        Real.rpow_le_rpow_of_nonpos h2xy ham (by linarith [alphaVal_pos])
    _ = ((2 : ℝ) * |x| ^ (1 / 2 : ℝ)) ^ (-alphaVal) * (|y| ^ (1 / 2 : ℝ)) ^ (-alphaVal) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity)]
    _ = (2 : ℝ) ^ (-alphaVal) * (|x| ^ (1 / 2 : ℝ)) ^ (-alphaVal) *
          (|y| ^ (1 / 2 : ℝ)) ^ (-alphaVal) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
    _ = (2 : ℝ) ^ (-alphaVal) * |x| ^ (-alphaVal / 2) * |y| ^ (-alphaVal / 2) := by
        rw [← Real.rpow_mul hxp.le, ← Real.rpow_mul hyp.le]
        ring_nf

lemma rpow_neg_half_alpha_Icc {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => |t| ^ (-alphaVal / 2)) (Set.Icc (-R) R) volume ∧
      (∫ t in Set.Icc (-R) R, |t| ^ (-alphaVal / 2)) ≤ 8 * R ^ (1 - alphaVal / 2) := by
  have hi_pos : IntervalIntegrable (fun t : ℝ => t ^ (-alphaVal / 2)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal])
  have hi_pos_abs : IntervalIntegrable (fun t : ℝ => |t| ^ (-alphaVal / 2)) volume 0 R :=
    hi_pos.congr fun t ht => by
      rw [Set.uIoc_of_le hR.le, Set.mem_Ioc] at ht
      rw [abs_of_pos ht.1]
  have hi_neg_abs : IntervalIntegrable (fun t : ℝ => |t| ^ (-alphaVal / 2)) volume (-R) 0 := by
    have hcn := hi_pos_abs.comp_sub_left 0
    simp only [sub_zero, zero_sub, abs_neg] at hcn
    exact hcn.symm
  have hi_all : IntervalIntegrable (fun t : ℝ => |t| ^ (-alphaVal / 2)) volume (-R) R :=
    hi_neg_abs.trans hi_pos_abs
  have hint_Icc : IntegrableOn (fun t : ℝ => |t| ^ (-alphaVal / 2)) (Set.Icc (-R) R) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -R ≤ R)).mp hi_all).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have heval_pos : ∫ t in (0 : ℝ)..R, |t| ^ (-alphaVal / 2) = R ^ (1 - alphaVal / 2) / (1 - alphaVal / 2) := by
    have hcongr : ∫ t in (0 : ℝ)..R, |t| ^ (-alphaVal / 2) = ∫ t in (0 : ℝ)..R, t ^ (-alphaVal / 2) :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
        rw [Set.uIoc_of_le hR.le, Set.mem_Ioc] at ht
        rw [abs_of_pos ht.1])
    rw [hcongr, integral_rpow (Or.inl (by norm_num [alphaVal])), Real.zero_rpow (by norm_num [alphaVal]),
      sub_zero, show (-alphaVal / 2 + 1 : ℝ) = 1 - alphaVal / 2 by ring]
  have heval_neg : ∫ t in (-R)..0, |t| ^ (-alphaVal / 2) = R ^ (1 - alphaVal / 2) / (1 - alphaVal / 2) := by
    have hcongr : ∫ t in (-R)..0, |t| ^ (-alphaVal / 2) = ∫ t in (0 : ℝ)..R, |t| ^ (-alphaVal / 2) := by
      have h0 := intervalIntegral.integral_comp_neg (a := -R) (b := 0) (fun t : ℝ => |t| ^ (-alphaVal / 2))
      simpa using h0
    rw [hcongr, heval_pos]
  refine ⟨hint_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals hi_neg_abs hi_pos_abs, heval_neg, heval_pos]
  have h1 : (1 - alphaVal / 2 : ℝ) = 33 / 80 := by norm_num [alphaVal]
  rw [h1]
  have hRp : 0 ≤ R ^ (33 / 80 : ℝ) := Real.rpow_nonneg hR.le _
  linarith

lemma volume_axes_zero :
    volume {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} = 0 := by
  have h1 : volume (({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have h2 : volume ((Set.univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  refine measure_mono_null (fun p hp => ?_) (measure_union_null h1 h2)
  rcases hp with h | h
  · left; exact ⟨h, Set.mem_univ _⟩
  · right; exact ⟨Set.mem_univ _, h⟩

lemma kRad_aestronglyMeasurable :
    AEStronglyMeasurable (fun p : ℝ × ℝ => kRad p.1 p.2) volume := by
  have hm_norm : Measurable (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ (-alphaVal) - rVal ^ (-alphaVal)) :=
    (((continuous_fst.abs.add continuous_snd.abs).measurable.pow_const _).sub measurable_const)
  have hs1 : MeasurableSet {p : ℝ × ℝ | |p.1| + |p.2| ≤ rVal} :=
    measurableSet_le (continuous_fst.abs.add continuous_snd.abs).measurable measurable_const
  have hs0 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} := by
    have heq : {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} = {(0, 0)} := by ext p; simp [Prod.ext_iff]
    rw [heq]
    exact measurableSet_singleton _
  exact (Measurable.ite hs1 (Measurable.ite hs0 measurable_const hm_norm) measurable_const).aestronglyMeasurable

lemma kRad_Icc_bound {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun p : ℝ × ℝ => kRad p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) volume ∧
      (∫ p in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, kRad p.1 p.2) ≤ 64 * R ^ (2 - alphaVal) := by
  obtain ⟨hint1D, hbd1D⟩ := rpow_neg_half_alpha_Icc hR
  let S : Set ℝ := Set.Icc (-R) R
  let f : ℝ → ℝ := fun t => |t| ^ (-alphaVal / 2)
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => f p.1 * f p.2) (S ×ˢ S) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact MeasureTheory.Integrable.mul_prod hint1D hint1D
  have hprod_val : (∫ p in S ×ˢ S, f p.1 * f p.2) ≤ 64 * R ^ (2 - alphaVal) := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul]
    have hnn1 : 0 ≤ ∫ x in S, f x := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ x in S, f x) * (∫ y in S, f y)
        ≤ (8 * R ^ (1 - alphaVal / 2)) * (8 * R ^ (1 - alphaVal / 2)) :=
          mul_le_mul hbd1D hbd1D hnn1 (by positivity)
      _ = 64 * (R ^ (1 - alphaVal / 2) * R ^ (1 - alphaVal / 2)) := by ring
      _ = 64 * R ^ (2 - alphaVal) := by rw [← Real.rpow_add hR]; congr 2; ring
  have h2pow : (2 : ℝ) ^ (-alphaVal) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [alphaVal_pos])
  have hae : ∀ᵐ p ∂(volume.restrict (S ×ˢ S)), ‖kRad p.1 p.2‖ ≤ f p.1 * f p.2 := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr volume_axes_zero)] with p hp
    have hx : p.1 ≠ 0 := fun h => hp (Or.inl h)
    have hy : p.2 ≠ 0 := fun h => hp (Or.inr h)
    rw [Real.norm_of_nonneg (kRad_nonneg p.1 p.2)]
    calc kRad p.1 p.2 ≤ (2 : ℝ) ^ (-alphaVal) * f p.1 * f p.2 := kRad_le_prod_half hx hy
      _ = (2 : ℝ) ^ (-alphaVal) * (f p.1 * f p.2) := by ring
      _ ≤ 1 * (f p.1 * f p.2) := mul_le_mul_of_nonneg_right h2pow
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = f p.1 * f p.2 := one_mul _
  refine ⟨hprod_int.mono' kRad_aestronglyMeasurable.restrict hae, ?_⟩
  refine (setIntegral_mono_ae_restrict (hprod_int.mono' kRad_aestronglyMeasurable.restrict hae)
    hprod_int ?_).trans hprod_val
  filter_upwards [hae] with p hp
  rwa [Real.norm_of_nonneg (kRad_nonneg p.1 p.2)] at hp

lemma kCand_bound_l1 :
    Integrable (fun p : ℝ × ℝ => kCand p.1 p.2) volume ∧
      ∃ C_ball : ℝ, 0 < C_ball ∧ ∀ (z : ℝ × ℝ) (R : ℝ), 0 < R → R ≤ 1 →
        ∫ p in Metric.closedBall z R, |kCand p.1 p.2| ≤ C_ball * R ^ (2 - alphaVal) := by
  have hbox_sp : ∃ M_sp : ℝ, 0 ≤ M_sp ∧ ∀ p : ℝ × ℝ, |kSpline p.1 p.2| ≤ M_sp := by
    let S := Set.Icc (-(134 * hVal)) (134 * hVal) ×ˢ Set.Icc (-(134 * hVal)) (134 * hVal)
    have hne : S.Nonempty := ⟨(0, 0), ⟨⟨by linarith [hVal_pos], by linarith [hVal_pos]⟩,
      ⟨by linarith [hVal_pos], by linarith [hVal_pos]⟩⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne
      (kSpline_continuous.abs.continuousOn)
    refine ⟨|kSpline p₀.1 p₀.2|, abs_nonneg _, fun p => ?_⟩
    by_cases hp : p ∈ S
    · exact hp₀ hp
    · have hgt : 134 * hVal ≤ |p.1| ∨ 134 * hVal ≤ |p.2| := by
        rw [Set.mem_prod, not_and_or, Set.mem_Icc, Set.mem_Icc, not_and_or, not_and_or,
          not_le, not_le, not_le, not_le] at hp
        rcases hp with h | h <;> rcases h with h | h
        · left; linarith [neg_le_abs p.1]
        · left; exact h.le.trans (le_abs_self p.1)
        · right; linarith [neg_le_abs p.2]
        · right; exact h.le.trans (le_abs_self p.2)
      rw [kSpline_zero_of_outside hgt, abs_zero]
      exact abs_nonneg _
  obtain ⟨M_sp, hMsp0, hMsp⟩ := hbox_sp
  let c_rad : ℝ := (cRadNum : ℝ) / coeffDen
  have hcrad0 : 0 ≤ c_rad := by dsimp [c_rad]; positivity
  let R₀ : ℝ := max rVal (134 * hVal)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le rVal_pos (le_max_left _ _)
  let S₀ : Set (ℝ × ℝ) := Set.Icc (-R₀) R₀ ×ˢ Set.Icc (-R₀) R₀
  have hk_zero_out : ∀ p ∉ S₀, kCand p.1 p.2 = 0 := fun p hp => by
    have hgt : R₀ < |p.1| ∨ R₀ < |p.2| := by
      rw [Set.mem_prod, not_and_or, Set.mem_Icc, Set.mem_Icc, not_and_or, not_and_or,
        not_le, not_le, not_le, not_le] at hp
      rcases hp with h | h <;> rcases h with h | h
      · left; linarith [neg_le_abs p.1]
      · left; exact h.trans_le (le_abs_self p.1)
      · right; linarith [neg_le_abs p.2]
      · right; exact h.trans_le (le_abs_self p.2)
    have h134 : 134 * hVal ≤ |p.1| ∨ 134 * hVal ≤ |p.2| := by
      rcases hgt with h | h
      · left; exact le_trans (le_max_right _ _) h.le
      · right; exact le_trans (le_max_right _ _) h.le
    have hr_gt : rVal < |p.1| + |p.2| := by
      rcases hgt with h | h
      · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (le_add_of_nonneg_right (abs_nonneg _)))
      · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (le_add_of_nonneg_left (abs_nonneg _)))
    dsimp only [kCand, kRad]
    rw [kSpline_zero_of_outside h134, ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hr_gt)),
      mul_zero, add_zero]
  have hk_int_S₀ : IntegrableOn (fun p : ℝ × ℝ => kCand p.1 p.2) S₀ volume := by
    have hsp : IntegrableOn (fun p : ℝ × ℝ => kSpline p.1 p.2) S₀ volume :=
      kSpline_continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hrad : IntegrableOn (fun p : ℝ × ℝ => c_rad * kRad p.1 p.2) S₀ volume :=
      (kRad_Icc_bound hR₀).1.const_mul c_rad
    exact hsp.add hrad
  have hk_int : Integrable (fun p : ℝ × ℝ => kCand p.1 p.2) volume := by
    rw [← integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)] at hk_int_S₀
    refine hk_int_S₀.congr (Filter.Eventually.of_forall fun p => ?_)
    change (S₀.indicator fun p => kCand p.1 p.2) p = kCand p.1 p.2
    by_cases hp : p ∈ S₀
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, hk_zero_out p hp]
  refine ⟨hk_int, 4 * M_sp + 576 * c_rad + 4 * c_rad + 1, by linarith, ?_⟩
  intro z R hR hR1
  have hmeas_ball : MeasurableSet (Metric.closedBall z R) := measurableSet_closedBall
  have hvol_ball_lt : volume (Metric.closedBall z R) ≠ ⊤ := by
    rw [← closedSquare_eq_closedBall z hR.le, volume_closedSquare z hR.le]
    exact ENNReal.ofReal_ne_top
  have hvol_ball : volume.real (Metric.closedBall z R) = 4 * R ^ 2 := by
    rw [← closedSquare_eq_closedBall z hR.le, Measure.real,
      volume_closedSquare z hR.le, ENNReal.toReal_ofReal (by positivity)]
  have hR2_le : R ^ 2 ≤ R ^ (2 - alphaVal) := by
    rw [← Real.rpow_natCast R 2,
      show ((2 : ℕ) : ℝ) = (2 - alphaVal) + alphaVal by norm_num, Real.rpow_add hR]
    calc R ^ (2 - alphaVal) * R ^ alphaVal ≤ R ^ (2 - alphaVal) * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one hR.le hR1 alphaVal_pos.le)
            (Real.rpow_nonneg hR.le _)
      _ = R ^ (2 - alphaVal) := mul_one _
  have hk_ball_abs : IntegrableOn (fun p : ℝ × ℝ => |kCand p.1 p.2|) (Metric.closedBall z R) volume :=
    hk_int.abs.integrableOn
  have hsp_ball : (∫ p in Metric.closedBall z R, M_sp) = M_sp * (4 * R ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, hvol_ball, mul_comm]
  have hpt_abs : ∀ p : ℝ × ℝ, |kCand p.1 p.2| ≤ M_sp + c_rad * kRad p.1 p.2 := fun p => by
    calc |kCand p.1 p.2| ≤ |kSpline p.1 p.2| + |c_rad * kRad p.1 p.2| := abs_add_le _ _
      _ ≤ M_sp + c_rad * kRad p.1 p.2 := by
          rw [abs_mul, abs_of_nonneg hcrad0, abs_of_nonneg (kRad_nonneg p.1 p.2)]
          gcongr; exact hMsp p
  by_cases hz : ‖z‖ ≤ 2 * R
  · let S3 : Set (ℝ × ℝ) := Set.Icc (-(3 * R)) (3 * R) ×ˢ Set.Icc (-(3 * R)) (3 * R)
    have hsub : Metric.closedBall z R ⊆ S3 := fun p hp => by
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hp
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
      have hz1 := (le_max_left _ _).trans hz
      have hz2 := (le_max_right _ _).trans hz
      have hp1 := (le_max_left _ _).trans hp
      have hp2 := (le_max_right _ _).trans hp
      change |p.1 - z.1| ≤ R at hp1
      change |p.2 - z.2| ≤ R at hp2
      rw [abs_le] at hz1 hz2 hp1 hp2
      exact ⟨⟨by linarith [hp1.1, hz1.1], by linarith [hp1.2, hz1.2]⟩,
        ⟨by linarith [hp2.1, hz2.1], by linarith [hp2.2, hz2.2]⟩⟩
    have hrad_S3 : IntegrableOn (fun p : ℝ × ℝ => c_rad * kRad p.1 p.2) S3 volume :=
      (kRad_Icc_bound (by positivity : 0 < 3 * R)).1.const_mul c_rad
    have hmsp_ball : IntegrableOn (fun _ : ℝ × ℝ => M_sp) (Metric.closedBall z R) volume :=
      integrableOn_const hvol_ball_lt
    have hrad_ball : IntegrableOn (fun p : ℝ × ℝ => M_sp + c_rad * kRad p.1 p.2)
        (Metric.closedBall z R) volume :=
      hmsp_ball.add (hrad_S3.mono_set hsub)
    have hle1 := setIntegral_mono_on hk_ball_abs hrad_ball hmeas_ball fun p _ => hpt_abs p
    rw [integral_add hmsp_ball (hrad_S3.mono_set hsub), hsp_ball, integral_const_mul] at hle1
    have hmono_r : (∫ p in Metric.closedBall z R, kRad p.1 p.2) ≤ ∫ p in S3, kRad p.1 p.2 :=
      setIntegral_mono_set (kRad_Icc_bound (by positivity : 0 < 3 * R)).1
        (ae_of_all _ fun p => kRad_nonneg p.1 p.2) (Filter.Eventually.of_forall hsub)
    have h3pow : (3 * R) ^ (2 - alphaVal) ≤ 9 * R ^ (2 - alphaVal) := by
      rw [Real.mul_rpow (by norm_num) hR.le]
      have h3 : (3 : ℝ) ^ (2 - alphaVal) ≤ 9 := by
        calc (3 : ℝ) ^ (2 - alphaVal) ≤ (3 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [alphaVal_pos])
          _ = 9 := by norm_num
      exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hR.le _)
    have hrad_bd := (kRad_Icc_bound (by positivity : 0 < 3 * R)).2
    have hrad_s3_le : (∫ p in S3, kRad p.1 p.2) ≤ 64 * (9 * R ^ (2 - alphaVal)) :=
      hrad_bd.trans (mul_le_mul_of_nonneg_left h3pow (by norm_num))
    have hcr := mul_le_mul_of_nonneg_left hmono_r hcrad0
    calc ∫ p in Metric.closedBall z R, |kCand p.1 p.2|
        ≤ 4 * M_sp * R ^ 2 + c_rad * ∫ p in S3, kRad p.1 p.2 := by linarith
      _ ≤ 4 * M_sp * R ^ (2 - alphaVal) + c_rad * (64 * (9 * R ^ (2 - alphaVal))) := by
          gcongr
      _ = (4 * M_sp + 576 * c_rad) * R ^ (2 - alphaVal) := by ring
      _ ≤ (4 * M_sp + 576 * c_rad + 4 * c_rad + 1) * R ^ (2 - alphaVal) := by
          have : 0 ≤ R ^ (2 - alphaVal) := Real.rpow_nonneg hR.le _
          nlinarith
  · push Not at hz
    have hrad_pt : ∀ p ∈ Metric.closedBall z R, kRad p.1 p.2 ≤ R ^ (-alphaVal) := fun p hp => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hp
      have hnp : R ≤ ‖p‖ := by linarith [norm_sub_norm_le z p, norm_sub_rev z p]
      have hsum : R ≤ |p.1| + |p.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnp
        rcases le_max_iff.mp hnp with h | h
        · linarith [abs_nonneg p.2]
        · linarith [abs_nonneg p.1]
      have hp0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra hcon; push Not at hcon; simp [hcon.1, hcon.2] at hsum; linarith
      calc kRad p.1 p.2 ≤ (|p.1| + |p.2|) ^ (-alphaVal) := kRad_le_rpow_sum p.1 p.2 hp0
        _ ≤ R ^ (-alphaVal) := Real.rpow_le_rpow_of_nonpos hR hsum (by linarith [alphaVal_pos])
    have hint_c : IntegrableOn (fun _ : ℝ × ℝ => M_sp + c_rad * R ^ (-alphaVal))
        (Metric.closedBall z R) volume :=
      integrableOn_const hvol_ball_lt
    have hle2 := setIntegral_mono_on hk_ball_abs hint_c hmeas_ball fun p hp =>
      (hpt_abs p).trans (by gcongr; exact hrad_pt p hp)
    rw [setIntegral_const, smul_eq_mul, hvol_ball] at hle2
    have hrr : (4 * R ^ 2) * (M_sp + c_rad * R ^ (-alphaVal)) =
        4 * M_sp * R ^ 2 + 4 * c_rad * R ^ (2 - alphaVal) := by
      rw [show (2 - alphaVal : ℝ) = 2 + (-alphaVal) by ring, Real.rpow_add hR, Real.rpow_two]; ring
    rw [hrr] at hle2
    calc ∫ p in Metric.closedBall z R, |kCand p.1 p.2|
        ≤ 4 * M_sp * R ^ 2 + 4 * c_rad * R ^ (2 - alphaVal) := hle2
      _ ≤ 4 * M_sp * R ^ (2 - alphaVal) + 4 * c_rad * R ^ (2 - alphaVal) := by gcongr
      _ ≤ (4 * M_sp + 576 * c_rad + 4 * c_rad + 1) * R ^ (2 - alphaVal) := by
          have : 0 ≤ R ^ (2 - alphaVal) := Real.rpow_nonneg hR.le _
          nlinarith

end C47aHardyLittlewoodUB
