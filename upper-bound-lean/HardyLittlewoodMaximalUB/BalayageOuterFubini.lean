module

public import HardyLittlewoodMaximalUB.BalayageOuterBounds


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Convolution

namespace C47aHardyLittlewoodUB

private instance volume_prod_isAddHaar_fubini : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance volume_prod_isNegInv_fubini : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

lemma dirDiff_integrableOn_of_contDiff {φ : ℝ × ℝ → ℝ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) (e z : ℝ × ℝ) :
    IntegrableOn (dirDiff φ e z) (Set.Ioi (0 : ℝ)) := by
  have hM0 : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ p, |φ p| ≤ M₀ := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := hsupp.exists_isMaxOn hne hcd.continuous.abs.continuousOn
      refine ⟨|φ p₀|, abs_nonneg _, fun p => ?_⟩
      by_cases hp : p ∈ tsupport φ
      · exact hp₀ hp
      · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact abs_nonneg _
    · refine ⟨0, le_rfl, fun p => ?_⟩
      have hp : p ∉ tsupport φ := fun h => hne ⟨p, h⟩
      rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]
  obtain ⟨M₀, hM0, hb0⟩ := hM0
  let G : ℝ → ℝ := fun t => φ (z + t • e)
  have hGcd : ContDiff ℝ (⊤ : ℕ∞) G :=
    hcd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  let G' : ℝ → ℝ := fun t => fderiv ℝ G t 1
  let G'' : ℝ → ℝ := fun t => fderiv ℝ G' t 1
  have h1 : ∀ t, HasDerivAt G (G' t) t := fun t =>
    (hGcd.differentiable (by simp)).differentiableAt.hasFDerivAt.hasDerivAt
  have hG'cd : ContDiff ℝ (⊤ : ℕ∞) G' :=
    (hGcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h2 : ∀ t, HasDerivAt G' (G'' t) t := fun t =>
    (hG'cd.differentiable (by simp)).differentiableAt.hasFDerivAt.hasDerivAt
  have hc2 : Continuous G'' :=
    ((hG'cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨τ₀, _, hτ₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨(0 : ℝ), by norm_num, by norm_num⟩ hc2.abs.continuousOn
  let M₂ : ℝ := |G'' τ₀|
  have hM2 : 0 ≤ M₂ := abs_nonneg _
  have hline_cont : Continuous fun s : ℝ => φ (z + s • e) + φ (z - s • e) - 2 * φ z :=
    ((hcd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (hcd.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const)))).sub
      continuous_const
  have hcont_dir : ContinuousOn (dirDiff φ e z) (Set.Ioi 0) :=
    ContinuousOn.div hline_cont.continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl hs.ne')
      fun s hs => (Real.rpow_pos_of_pos hs _).ne'
  have hi1 : IntegrableOn (fun s : ℝ => (2 * M₂) * s ^ (1 - alphaVal)) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal])).const_mul _
  have hi2 : IntegrableOn (fun s : ℝ => (4 * M₀) * s ^ (-(1 + alphaVal))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)).const_mul _
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => if h1 : s ≤ 1 then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h => h.elim (fun h1 => h1.1) (fun h2 => lt_trans (by norm_num) h2)⟩
  rw [hun]
  refine IntegrableOn.union ?_ ?_
  · have hmono : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 1),
        ‖dirDiff φ e z s‖ ≤ (2 * M₂) * s ^ (1 - alphaVal) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hsd := second_diff_le_of_deriv2 h1 h2 hc2 (u := 0) hs.1.le hM2 fun τ hτ =>
        hτ₀ ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.2]⟩
      have hsd' : |φ (z + s • e) + φ (z - s • e) - 2 * φ z| ≤ 2 * M₂ * s ^ 2 := by
        simpa [G, sub_eq_add_neg, neg_smul] using hsd
      calc ‖dirDiff φ e z s‖
          = |φ (z + s • e) + φ (z - s • e) - 2 * φ z| / s ^ (1 + alphaVal) := by
            dsimp only [dirDiff]
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        _ ≤ (2 * M₂ * s ^ 2) / s ^ (1 + alphaVal) :=
            div_le_div_of_nonneg_right hsd' (Real.rpow_pos_of_pos hs.1 _).le
        _ = (2 * M₂) * s ^ (1 - alphaVal) := by
            have hs2 : s ^ (2 : ℕ) = s ^ (2 : ℝ) := (Real.rpow_two s).symm
            rw [mul_div_assoc, div_eq_mul_inv, hs2, ← Real.rpow_neg hs.1.le, ← Real.rpow_add hs.1]
            congr 2; ring
    exact hi1.mono' ((hcont_dir.mono (t := Set.Ioc 0 1) fun _ hs => hs.1).aestronglyMeasurable
      measurableSet_Ioc) hmono
  · have hmono : ∀ᵐ s ∂volume.restrict (Set.Ioi 1),
        ‖dirDiff φ e z s‖ ≤ (4 * M₀) * s ^ (-(1 + alphaVal)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := lt_trans (by norm_num) hs
      have hb1 := hb0 (z + s • e); have hb2 := hb0 (z - s • e); have hb3 := hb0 z
      have hnum : |φ (z + s • e) + φ (z - s • e) - 2 * φ z| ≤ 4 * M₀ := by
        have t1 := abs_sub (φ (z + s • e) + φ (z - s • e)) (2 * φ z)
        have t2 := abs_add_le (φ (z + s • e)) (φ (z - s • e))
        have t3 : |2 * φ z| = 2 * |φ z| := by rw [abs_mul, abs_of_pos (by norm_num)]
        linarith
      calc ‖dirDiff φ e z s‖
          = |φ (z + s • e) + φ (z - s • e) - 2 * φ z| / s ^ (1 + alphaVal) := by
            dsimp only [dirDiff]
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
        _ ≤ (4 * M₀) / s ^ (1 + alphaVal) := div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hs0 _).le
        _ = (4 * M₀) * s ^ (-(1 + alphaVal)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]
    exact hi2.mono' ((hcont_dir.mono (t := Set.Ioi 1) fun _ hs => lt_trans (by norm_num) hs).aestronglyMeasurable
      measurableSet_Ioi) hmono

lemma tendsto_aOpTrunc {k : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hx : IntegrableOn (hxIntegrand k z.1 z.2) (Set.Ioi (0 : ℝ)))
    (hy : IntegrableOn (hxIntegrand (fun p => k (p.2, p.1)) z.2 z.1) (Set.Ioi (0 : ℝ))) :
    Tendsto (fun n : ℕ => aOpTrunc (1 / (n + 1 : ℝ)) k z.1 z.2) atTop (𝓝 (aOp k z.1 z.2)) := by
  have htend_dir : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioi (0 : ℝ)) →
      Tendsto (fun n : ℕ => ∫ s in Set.Ioi (1 / (n + 1 : ℝ)), f s) atTop
        (𝓝 (∫ s in Set.Ioi (0 : ℝ), f s)) := fun {f} hf => by
    let g : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Ioi (1 / (n + 1 : ℝ))) f
    have heq : ∀ n : ℕ, ∫ s in Set.Ioi (1 / (n + 1 : ℝ)), f s =
        ∫ s in Set.Ioi (0 : ℝ), g n s := fun n => by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hpos.le)]
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖) ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact Eventually.of_forall fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => by
        dsimp only [g, Set.indicator]; split_ifs <;> simp
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hs
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => Set.indicator_of_mem ?_ _
      have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
      exact lt_of_le_of_lt hle hN
  exact ((htend_dir hx).add (htend_dir hy)).const_mul 2

lemma measurable_kCand : Measurable (fun p : ℝ × ℝ => kCand p.1 p.2) := by
  have hksp : Measurable fun p : ℝ × ℝ => kSpline p.1 p.2 := kSpline_continuous.measurable
  have h1 : MeasurableSet {p : ℝ × ℝ | |p.1| + |p.2| ≤ rVal} :=
    (continuous_fst.abs.add continuous_snd.abs).measurable measurableSet_Iic
  have h0 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurable_fst (measurableSet_singleton 0)).inter (measurable_snd (measurableSet_singleton 0))
  have hkrad : Measurable fun p : ℝ × ℝ => kRad p.1 p.2 :=
    Measurable.ite h1 (Measurable.ite h0 measurable_const (by fun_prop)) measurable_const
  exact hksp.add (measurable_const.mul hkrad)

private lemma dirTrunc_kCandMoll_eq {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (e z : ℝ × ℝ) :
    dirTrunc η (kCandMoll θ) e z =
        ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ,
          moll θ ξ * dirTrunc η (fun a => kCand a.1 a.2) e (z - ξ) ∧
      Integrable (fun ξ => moll θ ξ * dirTrunc η (fun a => kCand a.1 a.2) e (z - ξ))
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) := by
  let Sξ := Metric.closedBall (0 : ℝ × ℝ) θ
  let Ss := Set.Ioi η
  let μξ := volume.restrict Sξ
  let μs := volume.restrict Ss
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => moll θ p.1 * dirDiff (fun a => kCand a.1 a.2) e (z - p.1) p.2
  obtain ⟨ξ₀, _, hξ₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) θ).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hθ.le⟩ (moll_contDiff θ).continuous.abs.continuousOn
  let M_m := |moll θ ξ₀|
  have hm_bd : ∀ ξ ∈ Sξ, |moll θ ξ| ≤ M_m := fun ξ hξ => hξ₀ hξ
  have hk_int := kCand_bound_l1.1
  let I_k := ∫ p : ℝ × ℝ, |kCand p.1 p.2|
  have hshift : ∀ w : ℝ × ℝ, Integrable (fun ξ : ℝ × ℝ => kCand (w.1 - ξ.1) (w.2 - ξ.2)) volume :=
    fun w => (hk_int.comp_sub_left w).congr (Eventually.of_forall fun _ => rfl)
  have hmF : Measurable F := by
    refine (moll_contDiff θ).continuous.measurable.comp measurable_fst |>.mul ?_
    refine Measurable.div ?_ (by fun_prop)
    have hsm : Measurable fun p : (ℝ × ℝ) × ℝ => p.2 • e :=
      (measurable_snd (α := ℝ × ℝ) (β := ℝ)).smul measurable_const
    have hsub_meas : Measurable (fun p : (ℝ × ℝ) × ℝ => z - p.1) := by
      have : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1) := measurable_fst
      exact measurable_const.sub this
    have hk1 := measurable_kCand.comp (hsub_meas.add hsm)
    have hk2 := measurable_kCand.comp (hsub_meas.sub hsm)
    have hk0 := measurable_kCand.comp hsub_meas
    exact (hk1.add hk2).sub (measurable_const.mul hk0)
  let Gp : ℝ × (ℝ × ℝ) → ℝ := fun q => F (q.2, q.1)
  have hmGp : AEStronglyMeasurable Gp (μs.prod μξ) := (hmF.comp measurable_swap).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable F (μξ.prod μs) := hmF.aestronglyMeasurable
  have hinner_int : ∀ s ∈ Ss, Integrable (fun ξ => F (ξ, s)) μξ := fun s _ => by
    have hd_int : Integrable (fun ξ : ℝ × ℝ => dirDiff (fun a => kCand a.1 a.2) e (z - ξ) s) volume := by
      refine ((((hshift (z + s • e)).add (hshift (z - s • e))).sub
        ((hshift z).const_mul 2)).div_const (s ^ (1 + alphaVal))).congr (Eventually.of_forall fun ξ => ?_)
      dsimp only [dirDiff]; simp only [Pi.sub_apply, Pi.add_apply]
      have e1 : z - ξ + s • e = (z + s • e) - ξ := by abel
      have e2 : z - ξ - s • e = (z - s • e) - ξ := by abel
      rw [e1, e2]; rfl
    refine (hd_int.restrict).bdd_mul (moll_contDiff θ).continuous.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_closedBall fun ξ hξ => by rw [Real.norm_eq_abs]; exact hm_bd ξ hξ)
  have houter_bd : ∀ s ∈ Ss, ∫ ξ, ‖F (ξ, s)‖ ∂μξ ≤ (4 * M_m * I_k) * s ^ (-(1 + alphaVal)) := fun s hs => by
    have hs0 : 0 < s := lt_trans hη hs
    have htr : ∀ c : ℝ × ℝ, ∫ ξ, |kCand (c.1 - ξ.1) (c.2 - ξ.2)| ∂μξ ≤ I_k := fun c =>
      (setIntegral_le_integral (hshift c).abs (Eventually.of_forall fun _ => abs_nonneg _)).trans_eq
        (integral_sub_left_eq_self (fun p : ℝ × ℝ => |kCand p.1 p.2|) volume c)
    have hle : ∀ ξ ∈ Sξ, ‖F (ξ, s)‖ ≤ M_m * s ^ (-(1 + alphaVal)) *
        (|kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
         |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)| +
         2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)|) := fun ξ hξ => by
      have e1 : z - ξ + s • e = (z + s • e) - ξ := by abel
      have e2 : z - ξ - s • e = (z - s • e) - ξ := by abel
      have htri : |kCand ((z - ξ + s • e).1) ((z - ξ + s • e).2) +
          kCand ((z - ξ - s • e).1) ((z - ξ - s • e).2) - 2 * kCand (z.1 - ξ.1) (z.2 - ξ.2)| ≤
          |kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
          |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)| +
          2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)| := by
        calc |kCand ((z - ξ + s • e).1) ((z - ξ + s • e).2) +
              kCand ((z - ξ - s • e).1) ((z - ξ - s • e).2) - 2 * kCand (z.1 - ξ.1) (z.2 - ξ.2)|
            ≤ |kCand ((z - ξ + s • e).1) ((z - ξ + s • e).2) +
                kCand ((z - ξ - s • e).1) ((z - ξ - s • e).2)| +
              |2 * kCand (z.1 - ξ.1) (z.2 - ξ.2)| := abs_sub _ _
          _ ≤ (|kCand ((z - ξ + s • e).1) ((z - ξ + s • e).2)| +
                |kCand ((z - ξ - s • e).1) ((z - ξ - s • e).2)|) +
              2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact add_le_add (abs_add_le _ _) le_rfl
          _ = |kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
              |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)| +
              2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)| := by
              rw [e1, e2]; rfl
      calc ‖F (ξ, s)‖
          = |moll θ ξ| * (|kCand ((z - ξ + s • e).1) ((z - ξ + s • e).2) +
              kCand ((z - ξ - s • e).1) ((z - ξ - s • e).2) - 2 * kCand (z.1 - ξ.1) (z.2 - ξ.2)| *
              s ^ (-(1 + alphaVal))) := by
            dsimp only [F, dirDiff]
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
              div_eq_mul_inv, ← Real.rpow_neg hs0.le]
            rfl
        _ ≤ M_m * ((|kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
              |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)| +
              2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)|) * s ^ (-(1 + alphaVal))) :=
            mul_le_mul (hm_bd ξ hξ) (mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg hs0.le _))
              (by positivity) (abs_nonneg _)
        _ = _ := by ring
    have hsum_int : Integrable (fun ξ => M_m * s ^ (-(1 + alphaVal)) *
        (|kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
         |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)| +
         2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)|)) μξ :=
      ((((hshift (z + s • e)).abs.add (hshift (z - s • e)).abs).add
        ((hshift z).abs.const_mul 2)).const_mul _).restrict
    calc ∫ ξ, ‖F (ξ, s)‖ ∂μξ
        ≤ ∫ ξ, M_m * s ^ (-(1 + alphaVal)) *
            (|kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
             |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)| +
             2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)|) ∂μξ :=
          setIntegral_mono_on (hinner_int s hs).norm hsum_int measurableSet_closedBall hle
      _ ≤ M_m * s ^ (-(1 + alphaVal)) * (I_k + I_k + 2 * I_k) := by
          rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hA : Integrable (fun ξ => |kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)|) μξ :=
            (hshift (z + s • e)).abs.restrict
          have hB : Integrable (fun ξ => |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)|) μξ :=
            (hshift (z - s • e)).abs.restrict
          have hAB : Integrable (fun ξ => |kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2)| +
              |kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)|) μξ := hA.add hB
          have hC : Integrable (fun ξ => 2 * |kCand (z.1 - ξ.1) (z.2 - ξ.2)|) μξ :=
            ((hshift z).abs.const_mul 2).restrict
          rw [integral_add hAB hC, integral_add hA hB, integral_const_mul]
          linarith [htr (z + s • e), htr (z - s • e), htr z]
      _ = (4 * M_m * I_k) * s ^ (-(1 + alphaVal)) := by ring
  have houter_int : Integrable (fun s => ∫ ξ, ‖F (ξ, s)‖ ∂μξ) μs := by
    have hdom : Integrable (fun s => (4 * M_m * I_k) * s ^ (-(1 + alphaVal))) μs :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) hη).const_mul _
    refine hdom.mono' (AEStronglyMeasurable.integral_prod_right' hmGp.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact houter_bd s hs
  have hG_prod : Integrable Gp (μs.prod μξ) :=
    (integrable_prod_iff hmGp).mpr ⟨ae_restrict_of_forall_mem measurableSet_Ioi hinner_int, houter_int⟩
  have hf_prod : Integrable F (μξ.prod μs) := hG_prod.swap
  have heq_swap := (integral_prod F hf_prod).symm.trans (integral_prod_symm F hf_prod)
  have hlhs : ∫ s, ∫ ξ, F (ξ, s) ∂μξ ∂μs = dirTrunc η (kCandMoll θ) e z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hkc : ∀ w : ℝ × ℝ, kCandMoll θ w = ∫ ξ in Sξ, moll θ ξ * kCand (w.1 - ξ.1) (w.2 - ξ.2) := fun w => by
      dsimp only [kCandMoll, convolution_def]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
      rw [moll_eq_zero_of_outside hθ hξ, map_zero, zero_apply]
    have hi_k : ∀ w : ℝ × ℝ, Integrable (fun ξ => moll θ ξ * kCand (w.1 - ξ.1) (w.2 - ξ.2)) μξ := fun w =>
      ((hshift w).restrict).bdd_mul (moll_contDiff θ).continuous.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_closedBall fun ξ hξ => by rw [Real.norm_eq_abs]; exact hm_bd ξ hξ)
    have hpt_eq : ∀ ξ, F (ξ, s) = (moll θ ξ * kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2) +
        moll θ ξ * kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2) -
        2 * (moll θ ξ * kCand (z.1 - ξ.1) (z.2 - ξ.2))) / s ^ (1 + alphaVal) := fun ξ => by
      dsimp only [F, dirDiff]
      have e1 : z - ξ + s • e = (z + s • e) - ξ := by abel
      have e2 : z - ξ - s • e = (z - s • e) - ξ := by abel
      rw [e1, e2]
      change moll θ ξ * ((kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2) +
          kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2) - 2 * kCand (z.1 - ξ.1) (z.2 - ξ.2)) /
          s ^ (1 + alphaVal)) = _
      ring
    have hi12 : Integrable (fun ξ => moll θ ξ * kCand ((z + s • e).1 - ξ.1) ((z + s • e).2 - ξ.2) +
        moll θ ξ * kCand ((z - s • e).1 - ξ.1) ((z - s • e).2 - ξ.2)) μξ :=
      (hi_k (z + s • e)).add (hi_k (z - s • e))
    have hi3 : Integrable (fun ξ => 2 * (moll θ ξ * kCand (z.1 - ξ.1) (z.2 - ξ.2))) μξ :=
      (hi_k z).const_mul 2
    simp_rw [hpt_eq]
    rw [integral_div, integral_sub hi12 hi3, integral_add (hi_k (z + s • e)) (hi_k (z - s • e)),
      integral_const_mul]
    dsimp only [μξ]
    simp_rw [← hkc]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← hlhs, ← heq_swap]
    dsimp only [μξ, μs, Sξ, Ss, dirTrunc, F]
    exact setIntegral_congr_fun measurableSet_closedBall fun ξ _ => integral_const_mul _ _
  · refine hf_prod.integral_prod_left.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [μs, Ss, dirTrunc, F]
    exact integral_const_mul _ _

lemma aOpTrunc_kCandMoll_eq {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) (z : ℝ × ℝ) :
    aOpTrunc η (kCandMoll θ) z.1 z.2 =
        ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ,
          moll θ ξ * aOpTrunc η (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2) ∧
      Integrable (fun ξ => moll θ ξ * aOpTrunc η (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2))
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) := by
  obtain ⟨hx_eq, hx_int⟩ := dirTrunc_kCandMoll_eq hθ hη (1, 0) z
  obtain ⟨hy_eq, hy_int⟩ := dirTrunc_kCandMoll_eq hθ hη (0, 1) z
  have hx' : hxTrunc η (kCandMoll θ) z.1 z.2 = ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ,
      moll θ ξ * hxTrunc η (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2) := by
    rw [hxTrunc_eq_dirTrunc, show (z.1, z.2) = z from rfl, hx_eq]
    refine setIntegral_congr_fun measurableSet_closedBall fun ξ _ => ?_
    rw [hxTrunc_eq_dirTrunc]; rfl
  have hy' : hyTrunc η (kCandMoll θ) z.1 z.2 = ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ,
      moll θ ξ * hyTrunc η (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2) := by
    rw [hyTrunc_eq_dirTrunc, show (z.1, z.2) = z from rfl, hy_eq]
    refine setIntegral_congr_fun measurableSet_closedBall fun ξ _ => ?_
    rw [hyTrunc_eq_dirTrunc]; rfl
  have hxi : Integrable (fun ξ => moll θ ξ * hxTrunc η (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2))
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) :=
    hx_int.congr (Eventually.of_forall fun ξ => by dsimp only; rw [hxTrunc_eq_dirTrunc]; rfl)
  have hyi : Integrable (fun ξ => moll θ ξ * hyTrunc η (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2))
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) :=
    hy_int.congr (Eventually.of_forall fun ξ => by dsimp only; rw [hyTrunc_eq_dirTrunc]; rfl)
  refine ⟨?_, ?_⟩
  · dsimp only [aOpTrunc]; rw [hx', hy', ← integral_add hxi hyi, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_closedBall fun ξ _ => by ring
  · exact ((hxi.add hyi).const_mul 2).congr
      (Eventually.of_forall fun ξ => by dsimp only [aOpTrunc, Pi.add_apply]; ring)

end C47aHardyLittlewoodUB
