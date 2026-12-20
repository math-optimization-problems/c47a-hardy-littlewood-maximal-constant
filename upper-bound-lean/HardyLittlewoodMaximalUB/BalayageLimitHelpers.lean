module

public import HardyLittlewoodMaximalUB.BalayageOuter


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Convolution

namespace C47aHardyLittlewoodUB

private instance volume_prod_isAddHaar_helpers : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance volume_prod_isNegInv_helpers : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

noncomputable def c47TargetConst : ℝ := (3588453 : ℝ) / 1000000

noncomputable def phiScaled (θ r : ℝ) (x₀ x : ℝ × ℝ) : ℝ :=
  kCandMoll θ (r⁻¹ • (x - x₀))

lemma phiScaled_contDiff {θ r : ℝ} (hθ : 0 < θ) (x₀ : ℝ × ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (phiScaled θ r x₀) :=
  (kCandMoll_contDiff hθ).comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

lemma phiScaled_hasCompactSupport {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) (x₀ : ℝ × ℝ) :
    HasCompactSupport (phiScaled θ r x₀) := by
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun x => r⁻¹ • (x - x₀)
      invFun := fun y => x₀ + r • y
      left_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hr.ne']
      right_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hr.ne']
      continuous_toFun := (continuous_id.sub continuous_const).const_smul r⁻¹
      continuous_invFun := continuous_const.add (continuous_id.const_smul r) }
  exact (kCandMoll_hasCompactSupport hθ).comp_homeomorph h

lemma integral_add_smul_prod {F : ℝ × ℝ → ℝ} (hF : Integrable F volume) (x₀ : ℝ × ℝ)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ × ℝ => F (x₀ + r • y)) volume ∧
      ∫ x : ℝ × ℝ, F x = r ^ 2 * ∫ y : ℝ × ℝ, F (x₀ + r • y) := by
  have htr_int : Integrable (fun y : ℝ × ℝ => F (x₀ + y)) volume :=
    ((measurePreserving_add_left (volume : Measure (ℝ × ℝ)) x₀).integrable_comp_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding).mpr hF
  have hsm_int : Integrable (fun y : ℝ × ℝ => F (x₀ + r • y)) volume :=
    htr_int.comp_smul hr.ne'
  refine ⟨hsm_int, ?_⟩
  rw [← integral_add_left_eq_self F x₀, Measure.integral_comp_smul volume (fun y => F (x₀ + y)) r]
  have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [hfr, smul_eq_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)),
    mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')]

lemma dirOp_phiScaled_eq {θ r : ℝ} (hr : 0 < r) (e x₀ y : ℝ × ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), dirDiff (phiScaled θ r x₀) e (x₀ + r • y) s) =
      r ^ (-alphaVal) * ∫ s in Set.Ioi (0 : ℝ), dirDiff (kCandMoll θ) e y s := by
  have hshift : ∀ t : ℝ, phiScaled θ r x₀ (x₀ + r • y + (r * t) • e) = kCandMoll θ (y + t • e) :=
    fun t => by
      dsimp only [phiScaled]; congr 1
      rw [add_sub_right_comm, add_sub_cancel_left]
      simp [smul_add, smul_smul, hr.ne']
  have hshift_m : ∀ t : ℝ, phiScaled θ r x₀ (x₀ + r • y - (r * t) • e) = kCandMoll θ (y - t • e) :=
    fun t => by
      dsimp only [phiScaled]; congr 1
      rw [sub_sub, add_comm ((r * t) • e) x₀, ← sub_sub, add_sub_cancel_left]
      simp [sub_eq_add_neg, smul_add, smul_smul, hr.ne']
  have hshift_0 : phiScaled θ r x₀ (x₀ + r • y) = kCandMoll θ y := by
    dsimp only [phiScaled]; congr 1; simp [smul_smul, hr.ne']
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (dirDiff (phiScaled θ r x₀) e (x₀ + r • y)) 0 hr
  rw [mul_zero, smul_eq_mul] at hcomp
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), dirDiff (phiScaled θ r x₀) e (x₀ + r • y) (r * t) =
      r ^ (-(1 + alphaVal)) * ∫ t in Set.Ioi (0 : ℝ), dirDiff (kCandMoll θ) e y t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    dsimp only [dirDiff]
    rw [hshift t, hshift_m t, hshift_0, Real.mul_rpow hr.le ht.le, Real.rpow_neg hr.le]
    ring
  rw [hint_eq] at hcomp
  have heq : ∫ s in Set.Ioi (0 : ℝ), dirDiff (phiScaled θ r x₀) e (x₀ + r • y) s =
      r * (r ^ (-(1 + alphaVal)) * ∫ t in Set.Ioi (0 : ℝ), dirDiff (kCandMoll θ) e y t) := by
    calc ∫ s in Set.Ioi (0 : ℝ), dirDiff (phiScaled θ r x₀) e (x₀ + r • y) s
        = r * (r⁻¹ * ∫ s in Set.Ioi (0 : ℝ), dirDiff (phiScaled θ r x₀) e (x₀ + r • y) s) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      _ = r * (r ^ (-(1 + alphaVal)) * ∫ t in Set.Ioi (0 : ℝ), dirDiff (kCandMoll θ) e y t) := by
            rw [hcomp]
  rw [heq, ← mul_assoc]
  congr 1
  calc r * r ^ (-(1 + alphaVal)) = r ^ (1 : ℝ) * r ^ (-(1 + alphaVal)) := by rw [Real.rpow_one]
    _ = r ^ ((1 : ℝ) + -(1 + alphaVal)) := (Real.rpow_add hr _ _).symm
    _ = r ^ (-alphaVal) := by congr 1; ring

lemma aOp_phiScaled_eq {θ r : ℝ} (hr : 0 < r) (x₀ y : ℝ × ℝ) :
    aOp (phiScaled θ r x₀) (x₀ + r • y).1 (x₀ + r • y).2 =
      r ^ (-alphaVal) * aOp (kCandMoll θ) y.1 y.2 := by
  have hx_eq : hxOp (phiScaled θ r x₀) (x₀ + r • y).1 (x₀ + r • y).2 =
      r ^ (-alphaVal) * hxOp (kCandMoll θ) y.1 y.2 := by
    have h1 := dirOp_phiScaled_eq (θ := θ) hr (1, 0) x₀ y
    have hdir : ∀ (k : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
        hxOp k z.1 z.2 = ∫ s in Set.Ioi (0 : ℝ), dirDiff k (1, 0) z s := fun k z => by
      rcases z with ⟨zx, zy⟩
      dsimp only [hxOp, dirDiff, hxIntegrand]
      congr 1; funext s; simp [Prod.smul_mk]
    rw [hdir (phiScaled θ r x₀) (x₀ + r • y), hdir (kCandMoll θ) y, h1]
  have hy_eq : hyOp (phiScaled θ r x₀) (x₀ + r • y).1 (x₀ + r • y).2 =
      r ^ (-alphaVal) * hyOp (kCandMoll θ) y.1 y.2 := by
    have h1 := dirOp_phiScaled_eq (θ := θ) hr (0, 1) x₀ y
    have hdir : ∀ (k : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
        hyOp k z.1 z.2 = ∫ s in Set.Ioi (0 : ℝ), dirDiff k (0, 1) z s := fun k z => by
      rcases z with ⟨zx, zy⟩
      dsimp only [hyOp, hxOp, dirDiff, hxIntegrand]
      congr 1; funext s; simp [Prod.smul_mk]
    rw [hdir (phiScaled θ r x₀) (x₀ + r • y), hdir (kCandMoll θ) y, h1]
  dsimp only [aOp]; rw [hx_eq, hy_eq]; ring

private lemma pairing_prod_integrable {k : ℝ × ℝ → ℝ} (hk_meas : Measurable k) (hk_int : Integrable k volume)
    {f : ℝ × ℝ → ℝ} {M_f θ : ℝ} (hf_cont : Continuous f) (hf_bd : ∀ y, |f y| ≤ M_f) (hθ : 0 < θ) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.2 * (moll θ p.1 * k (p.2 - p.1)))
      ((volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)).prod volume) := by
  obtain ⟨ξ₀, _, hξ₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) θ).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hθ.le⟩ (moll_contDiff θ).continuous.abs.continuousOn
  have hM_f : 0 ≤ M_f := le_trans (abs_nonneg _) (hf_bd 0)
  have hmF : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.2 * (moll θ p.1 * k (p.2 - p.1))) :=
    (hf_cont.measurable.comp measurable_snd).mul
      (((moll_contDiff θ).continuous.measurable.comp measurable_fst).mul
        (hk_meas.comp (measurable_snd.sub measurable_fst)))
  have hF_meas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f p.2 * (moll θ p.1 * k (p.2 - p.1)))
      ((volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)).prod volume) := hmF.aestronglyMeasurable
  have hinner : ∀ ξ ∈ Metric.closedBall (0 : ℝ × ℝ) θ, Integrable (fun y : ℝ × ℝ =>
      f y * (moll θ ξ * k (y - ξ))) volume := fun ξ _ => by
    refine ((hk_int.comp_sub_right ξ).const_mul (moll θ ξ)).bdd_mul (c := M_f)
      hf_cont.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hf_bd y)
  let C_bd : ℝ := (M_f * |moll θ ξ₀|) * ∫ p : ℝ × ℝ, |k p|
  have houter : Integrable (fun ξ : ℝ × ℝ =>
      ∫ y : ℝ × ℝ, ‖f y * (moll θ ξ * k (y - ξ))‖)
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) := by
    refine (integrableOn_const (C := C_bd)
      (hs := (isCompact_closedBall (0 : ℝ × ℝ) θ).measure_lt_top.ne)).mono'
      hF_meas.norm.integral_prod_right' (ae_restrict_of_forall_mem measurableSet_closedBall fun ξ hξ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hshift_abs : Integrable (fun y : ℝ × ℝ => |k (y - ξ)|) volume := (hk_int.comp_sub_right ξ).abs
    have hle : ∫ y : ℝ × ℝ, ‖f y * (moll θ ξ * k (y - ξ))‖ ≤
        ∫ y : ℝ × ℝ, (M_f * |moll θ ξ₀|) * |k (y - ξ)| := by
      refine integral_mono (hinner ξ hξ).norm (hshift_abs.const_mul _) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |f y| * (|moll θ ξ| * |k (y - ξ)|)
          ≤ M_f * (|moll θ ξ₀| * |k (y - ξ)|) :=
            mul_le_mul (hf_bd y) (mul_le_mul_of_nonneg_right (hξ₀ hξ) (abs_nonneg _))
              (by positivity) hM_f
        _ = (M_f * |moll θ ξ₀|) * |k (y - ξ)| := by ring
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun p : ℝ × ℝ => |k p|) ξ]
  exact (integrable_prod_iff hF_meas).mpr ⟨ae_restrict_of_forall_mem measurableSet_closedBall hinner, houter⟩

private lemma pairing_fubini {k : ℝ × ℝ → ℝ} (hk_meas : Measurable k) (hk_int : Integrable k volume)
    {f : ℝ × ℝ → ℝ} {M_f θ : ℝ} (hf_cont : Continuous f) (hf_bd : ∀ y, |f y| ≤ M_f) (hθ : 0 < θ) :
    Integrable (fun ξ : ℝ × ℝ => moll θ ξ * ∫ y : ℝ × ℝ, f (y + ξ) * k y)
        (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) ∧
      ∫ y : ℝ × ℝ, f y * (convolution (moll θ) k (ContinuousLinearMap.mul ℝ ℝ) volume y) =
        ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ * ∫ y : ℝ × ℝ, f (y + ξ) * k y := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => f p.2 * (moll θ p.1 * k (p.2 - p.1))
  have hf_prod : Integrable F ((volume.restrict (Metric.closedBall 0 θ)).prod volume) :=
    pairing_prod_integrable hk_meas hk_int hf_cont hf_bd hθ
  have heq_in : ∀ ξ : ℝ × ℝ, ∫ y : ℝ × ℝ, F (ξ, y) = moll θ ξ * ∫ y : ℝ × ℝ, f (y + ξ) * k y :=
    fun ξ => by
      rw [← integral_add_right_eq_self (fun y => F (ξ, y)) ξ]
      have hcongr : ∫ y : ℝ × ℝ, F (ξ, y + ξ) = ∫ y : ℝ × ℝ, moll θ ξ * (f (y + ξ) * k y) :=
        integral_congr_ae (Eventually.of_forall fun y => by dsimp only [F]; simp [add_sub_cancel_right]; ring)
      rw [hcongr, integral_const_mul]
  refine ⟨hf_prod.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_closedBall
    fun ξ _ => heq_in ξ), ?_⟩
  have hswap := (integral_prod F hf_prod).symm.trans (integral_prod_symm F hf_prod)
  have hrhs_eq : ∫ y : ℝ × ℝ, ∫ ξ : ℝ × ℝ, F (ξ, y) ∂volume.restrict (Metric.closedBall 0 θ) =
      ∫ y : ℝ × ℝ, f y * (convolution (moll θ) k (ContinuousLinearMap.mul ℝ ℝ) volume y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hkc : convolution (moll θ) k (ContinuousLinearMap.mul ℝ ℝ) volume y =
        ∫ ξ in Metric.closedBall 0 θ, moll θ ξ * k (y - ξ) := by
      dsimp only [convolution_def]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
      rw [moll_eq_zero_of_outside hθ hξ, map_zero, zero_apply]
    rw [hkc]; dsimp only [F]; exact integral_const_mul _ _
  have hlhs_eq : ∫ ξ in Metric.closedBall 0 θ, ∫ y : ℝ × ℝ, F (ξ, y) =
      ∫ ξ in Metric.closedBall 0 θ, moll θ ξ * ∫ y : ℝ × ℝ, f (y + ξ) * k y :=
    setIntegral_congr_fun measurableSet_closedBall fun ξ _ => heq_in ξ
  rw [← hrhs_eq, ← hswap, hlhs_eq]

lemma kCandMoll_pairing_diff_le {f : ℝ × ℝ → ℝ} {M_f ε δ θ : ℝ}
    (hf_cont : Continuous f) (hf_bd : ∀ y, |f y| ≤ M_f)
    (hθ : 0 < θ) (hθδ : θ ≤ δ) (huc : ∀ y ξ : ℝ × ℝ, ‖ξ‖ ≤ δ → |f (y + ξ) - f y| ≤ ε) :
    |(∫ y : ℝ × ℝ, f y * kCandMoll θ y) - (∫ y : ℝ × ℝ, f y * kCand y.1 y.2)| ≤
      ε * ∫ p : ℝ × ℝ, |kCand p.1 p.2| := by
  let k : ℝ × ℝ → ℝ := fun p => kCand p.1 p.2
  have hk_int : Integrable k volume := kCand_bound_l1.1
  obtain ⟨hi_left, hfub⟩ := pairing_fubini measurable_kCand hk_int hf_cont hf_bd hθ
  have hm_int_S : ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => moll_eq_zero_of_outside hθ hξ]
    exact moll_integral hθ
  have hconst_eq : ∫ y : ℝ × ℝ, f y * k y =
      ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ * ∫ y : ℝ × ℝ, f y * k y := by
    rw [integral_mul_const, hm_int_S, one_mul]
  have hi_right : Integrable (fun ξ => moll θ ξ * ∫ y : ℝ × ℝ, f y * k y)
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) θ)) := (moll_integrable hθ).restrict.mul_const _
  have hsub_eq : (∫ y : ℝ × ℝ, f y * kCandMoll θ y) - (∫ y : ℝ × ℝ, f y * kCand y.1 y.2) =
      (∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ * ∫ y : ℝ × ℝ, f (y + ξ) * k y) -
        (∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ * ∫ y : ℝ × ℝ, f y * k y) :=
    congrArg₂ (· - ·) hfub hconst_eq
  rw [hsub_eq, ← integral_sub hi_left hi_right]
  calc |∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ * (∫ y : ℝ × ℝ, f (y + ξ) * k y) -
        moll θ ξ * (∫ y : ℝ × ℝ, f y * k y)|
      ≤ ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, |moll θ ξ * (∫ y : ℝ × ℝ, f (y + ξ) * k y) -
          moll θ ξ * (∫ y : ℝ × ℝ, f y * k y)| := by
        rw [← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ξ => moll θ ξ * (∫ y : ℝ × ℝ, f (y + ξ) * k y) - moll θ ξ * (∫ y : ℝ × ℝ, f y * k y))
    _ ≤ ∫ ξ in Metric.closedBall (0 : ℝ × ℝ) θ, moll θ ξ * (ε * ∫ p : ℝ × ℝ, |k p|) := by
        refine setIntegral_mono_on (hi_left.sub hi_right).abs ((moll_integrable hθ).restrict.mul_const _)
          measurableSet_closedBall fun ξ hξ => ?_
        have hdiff : (∫ y : ℝ × ℝ, f (y + ξ) * k y) - (∫ y : ℝ × ℝ, f y * k y) =
            ∫ y : ℝ × ℝ, (f (y + ξ) - f y) * k y := by
          have hi1 : Integrable (fun y => f (y + ξ) * k y) volume :=
            hk_int.bdd_mul (hf_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
              (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hf_bd _)
          have hi2 : Integrable (fun y => f y * k y) volume :=
            hk_int.bdd_mul hf_cont.aestronglyMeasurable
              (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hf_bd _)
          rw [← integral_sub hi1 hi2]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        rw [← mul_sub, abs_mul, abs_of_nonneg (moll_nonneg hθ ξ), hdiff]
        refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg hθ ξ)
        have hxi_norm : ‖ξ‖ ≤ δ := by
          rw [← dist_zero_right ξ]; exact (Metric.mem_closedBall.mp hξ).trans hθδ
        calc |∫ y : ℝ × ℝ, (f (y + ξ) - f y) * k y|
            ≤ ∫ y : ℝ × ℝ, |(f (y + ξ) - f y) * k y| := by
              rw [← Real.norm_eq_abs]
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun y => (f (y + ξ) - f y) * k y)
          _ ≤ ∫ y : ℝ × ℝ, ε * |k y| := by
              have hia : Integrable (fun y : ℝ × ℝ => (f (y + ξ) - f y) * k y) volume :=
                hk_int.bdd_mul ((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont).aestronglyMeasurable
                  (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact huc y ξ hxi_norm)
              refine integral_mono hia.abs (hk_int.abs.const_mul ε) fun y => ?_
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (huc y ξ hxi_norm) (abs_nonneg _)
          _ = ε * ∫ p : ℝ × ℝ, |k p| := integral_const_mul _ _
    _ = ε * ∫ p : ℝ × ℝ, |k p| := by rw [integral_mul_const, hm_int_S, one_mul]

end C47aHardyLittlewoodUB
