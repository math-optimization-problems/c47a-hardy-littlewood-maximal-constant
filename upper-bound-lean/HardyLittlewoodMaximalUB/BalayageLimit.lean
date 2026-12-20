module

public import HardyLittlewoodMaximalUB.BalayageLimitHelpers


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Convolution

namespace C47aHardyLittlewoodUB

private lemma operator_term_lower_bound
    (hC1 : ∀ x y : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 ≤ aOp (fun a => kCand a.1 a.2) x y)
    {u₀ : ℝ × ℝ → ℝ} {M_V C_Lip C_A : ℝ} (hCL : 0 ≤ C_Lip)
    (hu_bd : ∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ M_V) (hu_lip : ∀ x y, |u₀ y - u₀ x| ≤ C_Lip * ‖y - x‖)
    {x₀ : ℝ × ℝ} (hu0 : u₀ x₀ = 0) {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hCA_bd : ∀ θ', 0 < θ' → θ' ≤ 1 → ∀ z : ℝ × ℝ, |aOp (kCandMoll θ') z.1 z.2| ≤ C_A * θ' ^ (-2 * alphaVal)) :
    -(32 * C_Lip * C_A * r ^ (3 - alphaVal) * θ ^ (3 - 2 * alphaVal)) ≤
      ∫ x : ℝ × ℝ, u₀ x * aOp (phiScaled θ r x₀) x.1 x.2 := by
  have haop_ha := aOp_contDiff_heatAdm (phiScaled_contDiff hθ x₀) (phiScaled_hasCompactSupport hθ hr x₀)
  have hu_cont : Continuous u₀ := Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / (C_Lip + 1), by positivity, fun y hy => by
      rw [Real.dist_eq]
      have h1 : |u₀ y - u₀ x| ≤ C_Lip * ‖y - x‖ := hu_lip x y
      have h2 : C_Lip * ‖y - x‖ ≤ C_Lip * (ε / (C_Lip + 1)) :=
        mul_le_mul_of_nonneg_left hy.le hCL
      have h3 : C_Lip * (ε / (C_Lip + 1)) < ε := by
        have hlt : C_Lip / (C_Lip + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc C_Lip * (ε / (C_Lip + 1)) = (C_Lip / (C_Lip + 1)) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right hlt hε
          _ = ε := one_mul ε
      linarith⟩
  have hint_x : Integrable (fun x : ℝ × ℝ => u₀ x * aOp (phiScaled θ r x₀) x.1 x.2) volume :=
    haop_ha.2.1.bdd_mul hu_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hu_bd x).1]; exact (hu_bd x).2)
  obtain ⟨_, hcov⟩ := integral_add_smul_prod hint_x x₀ hr
  have heq_y : ∫ y : ℝ × ℝ, u₀ (x₀ + r • y) * aOp (phiScaled θ r x₀) (x₀ + r • y).1 (x₀ + r • y).2 =
      r ^ (-alphaVal) * ∫ y : ℝ × ℝ, u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [aOp_phiScaled_eq hr x₀ y]; ring)
  have haop_m := aOp_contDiff_heatAdm (kCandMoll_contDiff hθ) (kCandMoll_hasCompactSupport hθ)
  have hint_m : Integrable (fun y : ℝ × ℝ => u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2) volume :=
    haop_m.2.1.bdd_mul (hu_cont.comp (continuous_const.add (continuous_id.const_smul r))).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hu_bd _).1]; exact (hu_bd _).2)
  let S := Metric.closedBall (0 : ℝ × ℝ) (2 * θ)
  have hsplit := integral_add_compl (s := S) measurableSet_closedBall hint_m
  have hcompl_nn : 0 ≤ ∫ y in Sᶜ, u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2 :=
    setIntegral_nonneg measurableSet_closedBall.compl fun y hy => by
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact mul_nonneg (hu_bd _).1 (aOp_kCandMoll_nonneg_of_outer hC1 hθ hy.le)
  have hS_vol : (volume S).toReal = 16 * θ ^ 2 := by
    have hS_box : S = Set.Icc (-(2 * θ)) (2 * θ) ×ˢ Set.Icc (-(2 * θ)) (2 * θ) := by
      ext y; simp only [S, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Set.mem_prod, Set.mem_Icc, max_le_iff, abs_le]
    rw [hS_box, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hS_bd : |∫ y in S, u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2| ≤
      32 * C_Lip * C_A * r * θ ^ (3 - 2 * alphaVal) := by
    have hpt : ∀ y ∈ S, ‖u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2‖ ≤
        2 * C_Lip * r * C_A * θ ^ (1 - 2 * alphaVal) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hu_y : |u₀ (x₀ + r • y)| ≤ 2 * C_Lip * r * θ := by
        have hl := hu_lip x₀ (x₀ + r • y)
        rw [hu0, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at hl
        exact hl.trans (by nlinarith [mul_nonneg hCL hr.le])
      have ha_y := hCA_bd θ hθ hθ1 y
      rw [Real.norm_eq_abs, abs_mul]
      calc |u₀ (x₀ + r • y)| * |aOp (kCandMoll θ) y.1 y.2|
          ≤ (2 * C_Lip * r * θ) * (C_A * θ ^ (-2 * alphaVal)) :=
            mul_le_mul hu_y ha_y (abs_nonneg _) (by positivity)
        _ = 2 * C_Lip * r * C_A * (θ ^ (1 : ℝ) * θ ^ (-2 * alphaVal)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * C_Lip * r * C_A * θ ^ (1 - 2 * alphaVal) := by
            rw [← Real.rpow_add hθ]; congr 2; ring
    have hnorm := norm_setIntegral_le_of_norm_le_const
      ((isCompact_closedBall (0 : ℝ × ℝ) (2 * θ)).measure_lt_top (μ := volume)) (fun y hy => hpt y hy)
    rw [Real.norm_eq_abs, Measure.real_def, hS_vol] at hnorm
    refine hnorm.trans_eq ?_
    have hθ2 : θ ^ (2 : ℕ) = θ ^ (2 : ℝ) := (Real.rpow_two θ).symm
    rw [mul_assoc, hθ2]
    calc 2 * C_Lip * r * C_A * (θ ^ (1 - 2 * alphaVal) * (16 * θ ^ (2 : ℝ)))
        = 32 * C_Lip * C_A * r * (θ ^ (1 - 2 * alphaVal) * θ ^ (2 : ℝ)) := by ring
      _ = 32 * C_Lip * C_A * r * θ ^ (3 - 2 * alphaVal) := by
          rw [← Real.rpow_add hθ]; congr 2; ring
  have hS_lb : -(32 * C_Lip * C_A * r * θ ^ (3 - 2 * alphaVal)) ≤
      ∫ y in S, u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2 := (abs_le.mp hS_bd).1
  have hy_lb : -(32 * C_Lip * C_A * r * θ ^ (3 - 2 * alphaVal)) ≤
      ∫ y : ℝ × ℝ, u₀ (x₀ + r • y) * aOp (kCandMoll θ) y.1 y.2 := by linarith
  have hcov_nn := mul_le_mul_of_nonneg_left hy_lb (Real.rpow_nonneg hr.le (-alphaVal))
  rw [hcov, heq_y]
  have hmul := mul_le_mul_of_nonneg_left hcov_nn (by positivity : 0 ≤ r ^ 2)
  refine hmul.trans' ?_
  have hr_exp : r ^ 2 * (r ^ (-alphaVal) * r) = r ^ (3 - alphaVal) := by
    calc r ^ 2 * (r ^ (-alphaVal) * r) = r ^ (2 : ℝ) * (r ^ (-alphaVal) * r ^ (1 : ℝ)) := by
          rw [Real.rpow_two, Real.rpow_one]
      _ = r ^ ((2 : ℝ) + (-alphaVal + 1)) := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      _ = r ^ (3 - alphaVal) := by congr 1; ring
  exact le_of_eq (by rw [← hr_exp]; ring)

theorem weakType11_of_kCand_certs
    (hC1 : ∀ x y : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 ≤ aOp (fun a => kCand a.1 a.2) x y)
    (hC2 : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 ≤ kCand x y)
    (hC3 : ∫ p : ℝ × ℝ, kCand p.1 p.2 < 2 * ((3588453 : ℝ) / 1000000))
    (hC4 : ∀ x y : ℝ, (x, y) ∈ diamondBall (0 : ℝ × ℝ) 1 → (x ≠ 0 ∨ y ≠ 0) → 1 ≤ kCand x y) :
    IsWeakType11Const ((3588453 : ℝ) / 1000000) := by
  have hB_pos : 0 < c47TargetConst := by norm_num [c47TargetConst]
  refine isWeakType11Const_of_contDiff_nonneg_rot hB_pos.le fun g hg_cd hg_supp hg0 α hα => ?_
  let rhs : ℝ × ℝ → ℝ := fun y => (c47TargetConst / α) * g y
  have hrhs_cd : ContDiff ℝ (⊤ : ℕ∞) rhs := contDiff_const.mul hg_cd
  have hrhs_supp : HasCompactSupport rhs := hg_supp.comp_left (mul_zero _)
  have hrhs0 : ∀ x, 0 ≤ rhs x := fun x => mul_nonneg (div_nonneg hB_pos.le hα.le) (hg0 x)
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_supp
  have hrhs_int : Integrable rhs volume := hg_int.const_mul (c47TargetConst / α)
  obtain ⟨u₀, M_V, C_Lip, _, hCL, hu_bd, hu_lip, hvol_u0, hvar⟩ :=
    obstacleW_subseq_limit hrhs_cd hrhs_supp hrhs0
  obtain ⟨C_A, hCA, hCA_bd⟩ := aOp_kCandMoll_bound
  have hM_rhs : ∃ M_rhs : ℝ, 0 ≤ M_rhs ∧ ∀ x, |rhs x| ≤ M_rhs := by
    by_cases hne : (tsupport rhs).Nonempty
    · obtain ⟨x₁, _, hx₁⟩ := hrhs_supp.exists_isMaxOn hne hrhs_cd.continuous.abs.continuousOn
      refine ⟨|rhs x₁|, abs_nonneg _, fun x => by
        by_cases hx : x ∈ tsupport rhs
        · exact hx₁ hx
        · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact abs_nonneg _⟩
    · refine ⟨0, le_rfl, fun x => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hne ⟨x, h⟩, abs_zero]⟩
  obtain ⟨M_rhs, hMrhs0, hMrhs_bd⟩ := hM_rhs
  have hpt : ∀ x₀ : ℝ × ℝ, ENNReal.ofReal α ≤ M_diamond g x₀ → 0 < u₀ x₀ := fun x₀ hx₀ => by
    by_contra hnot
    have hu0 : u₀ x₀ = 0 := le_antisymm (not_lt.mp hnot) (hu_bd x₀).1
    have hsing0 : volume ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = 0 :=
      measure_mono_null (fun _ h => Or.inl (congrArg Prod.fst h)) volume_axes_zero
    have hk_ae_nn : ∀ᵐ p : ℝ × ℝ ∂volume, 0 ≤ kCand p.1 p.2 := by
      filter_upwards [compl_mem_ae_iff.mpr hsing0] with p hp
      have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by_contra fun h => by
        push Not at h; exact hp (Prod.ext h.1 h.2)
      exact hC2 p.1 p.2 hne
    let I_k : ℝ := ∫ p : ℝ × ℝ, kCand p.1 p.2
    have hIk0 : 0 ≤ I_k := integral_nonneg_of_ae hk_ae_nn
    have hIk_lt : I_k < 2 * c47TargetConst := hC3
    have hIk_abs : ∫ p : ℝ × ℝ, |kCand p.1 p.2| = I_k :=
      integral_congr_ae (hk_ae_nn.mono fun p hp => abs_of_nonneg hp)
    let κ : ℝ := (I_k + 2 * c47TargetConst) / (4 * c47TargetConst)
    have hκI : I_k < κ * (2 * c47TargetConst) := by
      dsimp only [κ]; have hBne : c47TargetConst ≠ 0 := hB_pos.ne'
      have heq : (I_k + 2 * c47TargetConst) / (4 * c47TargetConst) * (2 * c47TargetConst) =
          (I_k + 2 * c47TargetConst) / 2 := by field_simp [hBne]; ring
      rw [heq]; linarith [hIk_lt]
    have hlt_sup : ENNReal.ofReal (κ * α) < M_diamond g x₀ := by
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hα).mpr ?_) hx₀
      have hκ1 : κ < 1 := by dsimp only [κ]; rw [div_lt_one (by positivity)]; linarith [hIk_lt]
      nlinarith
    obtain ⟨r_sub, hr_lt⟩ := lt_iSup_iff.mp hlt_sup
    let r : ℝ := r_sub.1
    have hr : 0 < r := r_sub.2
    have hr2_pos : (0 : ENNReal) < ENNReal.ofReal (2 * r ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
    have hr_mul : ENNReal.ofReal (κ * α * (2 * r ^ 2)) <
        ∫⁻ w in diamondBall x₀ r, ENNReal.ofReal |g w| := by
      have hm := (ENNReal.mul_lt_mul_left hr2_pos.ne' ENNReal.ofReal_lt_top.ne) hr_lt
      have hlhs : ENNReal.ofReal (κ * α) * ENNReal.ofReal (2 * r ^ 2) =
          ENNReal.ofReal (κ * α * (2 * r ^ 2)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      have hrhs : (ENNReal.ofReal (2 * r ^ 2))⁻¹ * (∫⁻ w in diamondBall x₀ r, ENNReal.ofReal |g w|) *
            ENNReal.ofReal (2 * r ^ 2) =
          ∫⁻ w in diamondBall x₀ r, ENNReal.ofReal |g w| := by
        rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hr2_pos.ne' ENNReal.ofReal_lt_top.ne, one_mul]
      rw [hlhs, hrhs] at hm; exact hm
    have hdiag_meas : MeasurableSet (diamondBall x₀ r) :=
      (isClosed_le ((continuous_fst.sub continuous_const).abs.add
        ((continuous_snd.sub continuous_const).abs)) continuous_const).measurableSet
    have hdiag_g : ∫⁻ w in diamondBall x₀ r, ENNReal.ofReal |g w| =
        ENNReal.ofReal (∫ w in diamondBall x₀ r, g w) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (Eventually.of_forall fun w => hg0 w)]
      exact lintegral_congr fun w => by rw [abs_of_nonneg (hg0 w)]
    have hg_pos : 0 < ∫ w in diamondBall x₀ r, g w := by
      by_contra hle; push Not at hle
      have h0 : ENNReal.ofReal (∫ w in diamondBall x₀ r, g w) = 0 := ENNReal.ofReal_of_nonpos hle
      have hm0 := hdiag_g ▸ hr_mul
      rw [h0] at hm0; exact not_lt_zero hm0
    have hg_diag : κ * α * (2 * r ^ 2) < ∫ w in diamondBall x₀ r, g w :=
      (ENNReal.ofReal_lt_ofReal_iff hg_pos).mp (hdiag_g ▸ hr_mul)
    have hrhs_diag : κ * (2 * c47TargetConst) * r ^ 2 < ∫ w in diamondBall x₀ r, rhs w := by
      rw [show ∫ w in diamondBall x₀ r, rhs w = (c47TargetConst / α) * ∫ w in diamondBall x₀ r, g w from
        integral_const_mul _ _]
      have hm := mul_lt_mul_of_pos_left hg_diag (div_pos hB_pos hα)
      have hid : c47TargetConst / α * (κ * α * (2 * r ^ 2)) = κ * (2 * c47TargetConst) * r ^ 2 := by
        field_simp [hα.ne']
      linarith
    have hdiag_cov : ∫ w in diamondBall x₀ r, rhs w =
        r ^ 2 * ∫ y in diamondBall (0 : ℝ × ℝ) 1, rhs (x₀ + r • y) := by
      obtain ⟨_, hind_cov⟩ := integral_add_smul_prod (hrhs_int.indicator hdiag_meas) x₀ hr
      have hind_eq : ∀ y : ℝ × ℝ, (diamondBall x₀ r).indicator rhs (x₀ + r • y) =
          (diamondBall (0 : ℝ × ℝ) 1).indicator (fun y => rhs (x₀ + r • y)) y := fun y => by
        have hmem : x₀ + r • y ∈ diamondBall x₀ r ↔ y ∈ diamondBall (0 : ℝ × ℝ) 1 := by
          simp only [diamondBall, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul, add_sub_cancel_left, Prod.fst_zero, Prod.snd_zero, sub_zero]
          rw [abs_mul, abs_mul, abs_of_pos hr, ← mul_add]
          exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        by_cases hy : y ∈ diamondBall (0 : ℝ × ℝ) 1
        · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
      rw [← integral_indicator hdiag_meas, hind_cov]; simp_rw [hind_eq]
      have hd1_m : MeasurableSet (diamondBall (0 : ℝ × ℝ) 1) :=
        (isClosed_le ((continuous_fst.sub continuous_const).abs.add
          ((continuous_snd.sub continuous_const).abs)) continuous_const).measurableSet
      rw [integral_indicator hd1_m]
    have hrhs_d1 : I_k < ∫ y in diamondBall (0 : ℝ × ℝ) 1, rhs (x₀ + r • y) := by
      rw [hdiag_cov] at hrhs_diag
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hrhs_diag' : r ^ 2 * (κ * (2 * c47TargetConst)) <
          r ^ 2 * ∫ y in diamondBall (0 : ℝ × ℝ) 1, rhs (x₀ + r • y) := by linarith
      exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_left hκI hr2).trans hrhs_diag') hr2.le
    let f : ℝ × ℝ → ℝ := fun y => rhs (x₀ + r • y) - 1
    have hf_cont : Continuous f := (hrhs_cd.continuous.comp
      (continuous_const.add (continuous_id.const_smul r))).sub continuous_const
    have hf_bd : ∀ y, |f y| ≤ M_rhs + 1 := fun y =>
      (abs_sub _ _).trans (add_le_add (hMrhs_bd _) (by simp))
    have hk_int := kCand_bound_l1.1
    have hrk_int : Integrable (fun y : ℝ × ℝ => rhs (x₀ + r • y) * kCand y.1 y.2) volume :=
      hk_int.bdd_mul (hrhs_cd.continuous.comp
        (continuous_const.add (continuous_id.const_smul r))).aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hMrhs_bd _)
    have hc0 : 0 < ∫ y : ℝ × ℝ, f y * kCand y.1 y.2 := by
      have hd1_meas : MeasurableSet (diamondBall (0 : ℝ × ℝ) 1) :=
        (isClosed_le ((continuous_fst.sub continuous_const).abs.add
          ((continuous_snd.sub continuous_const).abs)) continuous_const).measurableSet
      have hsing_null : volume ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = 0 :=
        measure_mono_null (fun _ h => Or.inl (congrArg Prod.fst h)) volume_axes_zero
      have hrs_int := (integral_add_smul_prod hrhs_int x₀ hr).1
      have hmono_d1 : ∫ y in diamondBall (0 : ℝ × ℝ) 1, rhs (x₀ + r • y) ≤
          ∫ y in diamondBall (0 : ℝ × ℝ) 1, rhs (x₀ + r • y) * kCand y.1 y.2 := by
        refine setIntegral_mono_ae_restrict hrs_int.integrableOn hrk_int.integrableOn ?_
        filter_upwards [ae_restrict_mem hd1_meas, ae_restrict_of_ae (compl_mem_ae_iff.mpr hsing_null)] with
          y hyd1 hy0
        have hne0 : y.1 ≠ 0 ∨ y.2 ≠ 0 := by_contra fun h => by
          push Not at h; exact hy0 (Prod.ext h.1 h.2)
        exact le_mul_of_one_le_right (hrhs0 _) (hC4 y.1 y.2 hyd1 hne0)
      have hle_all : ∫ y in diamondBall (0 : ℝ × ℝ) 1, rhs (x₀ + r • y) * kCand y.1 y.2 ≤
          ∫ y : ℝ × ℝ, rhs (x₀ + r • y) * kCand y.1 y.2 :=
        setIntegral_le_integral hrk_int (hk_ae_nn.mono fun y hy => mul_nonneg (hrhs0 _) hy)
      have hsub_eq : ∫ y : ℝ × ℝ, f y * kCand y.1 y.2 =
          (∫ y : ℝ × ℝ, rhs (x₀ + r • y) * kCand y.1 y.2) - I_k := by
        rw [← integral_sub hrk_int hk_int]
        exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [f]; ring)
      linarith
    let c₀ := ∫ y : ℝ × ℝ, f y * kCand y.1 y.2
    let ε := c₀ / (2 * (I_k + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨δ₀, hδ₀, huc_rhs⟩ := Metric.uniformContinuous_iff.mp
      (hrhs_supp.uniformContinuous_of_continuous hrhs_cd.continuous) ε hε
    let L_op : ℝ := 32 * C_Lip * C_A * r ^ (3 - alphaVal)
    obtain ⟨δ₁, hδ₁, h_small⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (rpow_tendsto_zero (by norm_num [alphaVal] : (0 : ℝ) < 3 - 2 * alphaVal))
      (r ^ 2 * c₀ / (4 * (L_op + 1))) (by positivity)
    let δ : ℝ := min (δ₀ / (2 * r)) 1
    let θ : ℝ := min δ (δ₁ / 2)
    have hθ : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hθδ : θ ≤ δ := min_le_left _ _
    have hop_lt : -(r ^ 2 * (c₀ / 4)) ≤ ∫ x : ℝ × ℝ, u₀ x * aOp (phiScaled θ r x₀) x.1 x.2 := by
      have hsm := h_small hθ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₁))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hθ.le _)] at hsm
      have hL_bd : L_op * θ ^ (3 - 2 * alphaVal) ≤ r ^ 2 * (c₀ / 4) := by
        have hL0 : 0 ≤ L_op := by dsimp [L_op]; positivity
        have hm := mul_le_mul_of_nonneg_left hsm.le hL0
        have hd : L_op / (L_op + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hstep : L_op * (r ^ 2 * c₀ / (4 * (L_op + 1))) = (L_op / (L_op + 1)) * (r ^ 2 * (c₀ / 4)) := by
          field_simp [(by positivity : L_op + 1 ≠ 0)]
        have hle1 : (L_op / (L_op + 1)) * (r ^ 2 * (c₀ / 4)) ≤ 1 * (r ^ 2 * (c₀ / 4)) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
        linarith
      linarith [operator_term_lower_bound hC1 hCL hu_bd hu_lip hu0 hr hθ hθ1 hCA_bd]
    have hdata_ge : r ^ 2 * (c₀ / 2) ≤ ∫ x : ℝ × ℝ, (rhs x - 1) * phiScaled θ r x₀ x := by
      have huc : ∀ y ξ : ℝ × ℝ, ‖ξ‖ ≤ δ → |f (y + ξ) - f y| ≤ ε := fun y ξ hξ => by
        dsimp only [f]; rw [sub_sub_sub_cancel_right]
        have hdist : dist (x₀ + r • (y + ξ)) (x₀ + r • y) < δ₀ := by
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hr.le]
          have h1 : ‖ξ‖ ≤ δ₀ / (2 * r) := hξ.trans (min_le_left _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 hr.le
          have heq : r * (δ₀ / (2 * r)) = δ₀ / 2 := by field_simp [hr.ne']
          linarith
        exact (huc_rhs hdist).le
      have hdiff := kCandMoll_pairing_diff_le hf_cont hf_bd hθ hθδ huc
      rw [hIk_abs] at hdiff
      have hε_bd : ε * I_k ≤ c₀ / 2 := by
        dsimp only [ε]
        have hd : I_k / (I_k + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hstep : c₀ / (2 * (I_k + 1)) * I_k = (I_k / (I_k + 1)) * (c₀ / 2) := by
          field_simp [(by positivity : I_k + 1 ≠ 0)]
        have hle1 : (I_k / (I_k + 1)) * (c₀ / 2) ≤ 1 * (c₀ / 2) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
        linarith
      have hdy : c₀ / 2 ≤ ∫ y : ℝ × ℝ, f y * kCandMoll θ y := by linarith [(abs_le.mp hdiff).1]
      have hphi_int : Integrable (fun x : ℝ × ℝ => (rhs x - 1) * phiScaled θ r x₀ x) volume :=
        ((phiScaled_contDiff hθ x₀).continuous.integrable_of_hasCompactSupport
          (phiScaled_hasCompactSupport hθ hr x₀)).bdd_mul (c := M_rhs + 1)
          (hrhs_cd.continuous.sub continuous_const).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans (add_le_add (hMrhs_bd _) (by simp)))
      obtain ⟨_, hphi_cov⟩ := integral_add_smul_prod hphi_int x₀ hr
      have hphi_eq : ∫ y : ℝ × ℝ, (rhs (x₀ + r • y) - 1) * phiScaled θ r x₀ (x₀ + r • y) =
          ∫ y : ℝ × ℝ, f y * kCandMoll θ y := integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [f, phiScaled]; congr 2; simp [smul_smul, hr.ne'])
      rw [hphi_cov, hphi_eq]
      exact mul_le_mul_of_nonneg_left hdy (by positivity)
    have hcontra := hvar (phiScaled θ r x₀) (phiScaled_contDiff hθ x₀)
      (phiScaled_hasCompactSupport hθ hr x₀) fun x => kCandMoll_nonneg hθ hC2 _
    linarith [show (0 : ℝ) < r ^ 2 * (c₀ / 4) by positivity]
  have hsub_meas : {x : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond g x} ⊆ {x : ℝ × ℝ | 0 < u₀ x} := hpt
  calc ENNReal.ofReal α * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond g x}
      ≤ ENNReal.ofReal α * volume {x : ℝ × ℝ | 0 < u₀ x} := by gcongr
    _ ≤ ENNReal.ofReal α * ENNReal.ofReal (∫ y : ℝ × ℝ, rhs y) := by gcongr
    _ = ENNReal.ofReal α * (ENNReal.ofReal (c47TargetConst / α) * ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (g y)) := by
        rw [show ∫ y : ℝ × ℝ, rhs y = (c47TargetConst / α) * ∫ y : ℝ × ℝ, g y from integral_const_mul _ _,
          ENNReal.ofReal_mul (div_nonneg hB_pos.le hα.le),
          ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg0)]
    _ = ENNReal.ofReal ((3588453 : ℝ) / 1000000) * ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (g y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hα.le, mul_div_cancel₀ _ hα.ne']; rfl

end C47aHardyLittlewoodUB
