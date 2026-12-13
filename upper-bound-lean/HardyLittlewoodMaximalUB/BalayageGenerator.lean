module

public import HardyLittlewoodMaximalUB.BalayageObstacle


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma contDiff_hasCompactSupport_d2 {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x v : ℝ × ℝ, |φ (x + v) + φ (x - v) - 2 * φ x| ≤ 2 * H * ‖v‖ ^ 2 := by
  let g₁ : ℝ × ℝ → ℝ := fun z => fderiv ℝ φ z (1, 0)
  let g₂ : ℝ × ℝ → ℝ := fun z => fderiv ℝ φ z (0, 1)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hcd.fderiv_right (by simp)
  have hF_supp : HasCompactSupport (fderiv ℝ φ) := hsupp.fderiv ℝ
  have hg1_cd : ContDiff ℝ (⊤ : ℕ∞) g₁ := hF_cd.clm_apply contDiff_const
  have hg2_cd : ContDiff ℝ (⊤ : ℕ∞) g₂ := hF_cd.clm_apply contDiff_const
  have hg1_supp : HasCompactSupport g₁ := by
    change HasCompactSupport ((fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) ∘ fderiv ℝ φ)
    exact hF_supp.comp_left rfl
  have hg2_supp : HasCompactSupport g₂ := by
    change HasCompactSupport ((fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) ∘ fderiv ℝ φ)
    exact hF_supp.comp_left rfl
  obtain ⟨_, L₁, _, hL1, _, hLip1⟩ := contDiff_hasCompactSupport_lip hg1_cd hg1_supp
  obtain ⟨_, L₂, _, hL2, _, hLip2⟩ := contDiff_hasCompactSupport_lip hg2_cd hg2_supp
  let H : ℝ := L₁ + L₂
  have hH0 : 0 ≤ H := add_nonneg hL1 hL2
  refine ⟨H, hH0, fun x v => ?_⟩
  let g : ℝ → ℝ := fun t => φ (x + t • v) + φ (x - t • v)
  let g' : ℝ → ℝ := fun t => (fderiv ℝ φ (x + t • v) - fderiv ℝ φ (x - t • v)) v
  have hdiff : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have ht1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have ht2 : HasDerivAt (fun s : ℝ => x - s • v) (-v) t := by
      simpa [sub_eq_add_neg] using (((hasDerivAt_id' t).smul_const v).neg).const_add x
    have hd1 := (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht1
    have hd2 := (hcd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht2
    exact (hd1.add hd2).congr_deriv (by simp only [g', sub_apply, map_neg]; ring)
  have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hv_decomp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h_lin : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L v = v.1 * L (1, 0) + v.2 * L (0, 1) := fun L => by
    conv_lhs => rw [hv_decomp]
    simp only [map_add, map_smul, smul_eq_mul]
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ 2 * H * ‖v‖ ^ 2 := fun t ht => by
    have hlin : g' t = v.1 * (g₁ (x + t • v) - g₁ (x - t • v)) +
        v.2 * (g₂ (x + t • v) - g₂ (x - t • v)) := by
      simp only [g', sub_apply, h_lin, g₁, g₂]
    have hsub : ‖(x + t • v) - (x - t • v)‖ ≤ 2 * ‖v‖ := by
      rw [show (x + t • v) - (x - t • v) = (2 * t) • v by module, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left ht.2.le zero_le_two).trans_eq (mul_one 2)) (norm_nonneg _)
    have hb1 : |g₁ (x + t • v) - g₁ (x - t • v)| ≤ L₁ * (2 * ‖v‖) := by
      simpa [sub_self] using (hLip1 (x - t • v) (x + t • v)).trans
        (mul_le_mul_of_nonneg_left hsub hL1)
    have hb2 : |g₂ (x + t • v) - g₂ (x - t • v)| ≤ L₂ * (2 * ‖v‖) := by
      simpa [sub_self] using (hLip2 (x - t • v) (x + t • v)).trans
        (mul_le_mul_of_nonneg_left hsub hL2)
    rw [Real.norm_eq_abs, hlin]
    calc |v.1 * (g₁ (x + t • v) - g₁ (x - t • v)) + v.2 * (g₂ (x + t • v) - g₂ (x - t • v))|
        ≤ |v.1| * |g₁ (x + t • v) - g₁ (x - t • v)| +
            |v.2| * |g₂ (x + t • v) - g₂ (x - t • v)| := by
          rw [← abs_mul v.1, ← abs_mul v.2]; exact abs_add_le _ _
      _ ≤ ‖v‖ * (L₁ * (2 * ‖v‖)) + ‖v‖ * (L₂ * (2 * ‖v‖)) :=
          add_le_add (mul_le_mul hv1 hb1 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hv2 hb2 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * H * ‖v‖ ^ 2 := by dsimp [H]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hdiff t).hasDerivWithinAt) hbd
  have h1 : g 1 - g 0 = φ (x + v) + φ (x - v) - 2 * φ x := by
    simp only [g, one_smul, zero_smul, add_zero, sub_zero]; ring
  calc |φ (x + v) + φ (x - v) - 2 * φ x|
      = ‖g 1 - g 0‖ := by rw [← h1, Real.norm_eq_abs]
    _ ≤ 2 * H * ‖v‖ ^ 2 := hmv

lemma boxAvg_swap (r : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    boxAvg r (fun p => g (p.2, p.1)) x = boxAvg r g (x.2, x.1) := by
  simp only [boxAvg]
  congr 1
  rw [← integral_indicator (measurableSet_boxSet r), ← integral_indicator (measurableSet_boxSet r),
    ← integral_swap_eq (f := fun z : ℝ × ℝ => (boxSet r).indicator (fun w => g ((x.2, x.1) + w)) z)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hmem : (z.2, z.1) ∈ boxSet r ↔ z ∈ boxSet r := by simp only [boxSet, Set.mem_prod, and_comm]
  by_cases hz : z ∈ boxSet r
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]; rfl
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (hmem.mp h))]

lemma boxAvg_add {r : ℝ} (_hr : 0 < r) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (x : ℝ × ℝ) : boxAvg r (fun y => u y + v y) x = boxAvg r u x + boxAvg r v x := by
  have : IsFiniteMeasure (volume.restrict (boxSet r)) := isFiniteMeasure_boxSet r
  have hi1 : Integrable (fun z => u (x + z)) (volume.restrict (boxSet r)) :=
    (integrable_const hu.2.2.choose).mono' (hu.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hu.2.2.choose_spec.2 _)
  have hi2 : Integrable (fun z => v (x + z)) (volume.restrict (boxSet r)) :=
    (integrable_const hv.2.2.choose).mono' (hv.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hv.2.2.choose_spec.2 _)
  simp only [boxAvg]; rw [integral_add hi1 hi2, mul_add]

lemma boxAvg_smul (r c : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    boxAvg r (fun y => c * u y) x = c * boxAvg r u x := by
  simp only [boxAvg, integral_const_mul]; ring

lemma boxAvg_l1_le {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, |boxAvg r u x| ≤ ∫ x : ℝ × ℝ, |u x| :=
  (integral_mono (boxAvg_heatAdm hr hu).abs.2.1 (boxAvg_heatAdm hr hu.abs).2.1
    (fun x => by
      have h1 := boxAvg_mono hr hu hu.abs (fun y => le_abs_self (u y)) x
      have h2 := boxAvg_mono hr (hu.smul (-1)) hu.abs (fun y => by simp [neg_le_abs]) x
      rw [boxAvg_smul] at h2; exact abs_le.mpr ⟨by linarith, h1⟩)).trans_eq (integral_boxAvg hr hu.abs)

lemma axialJumpX_add {ε : ℝ} (hε : 0 < ε) {a b : ℝ × ℝ → ℝ} (ha : HeatAdm a) (hb : HeatAdm b)
    (y : ℝ × ℝ) : axialJumpX ε (fun z => a z + b z) y = axialJumpX ε a y + axialJumpX ε b y := by
  have hi : ∀ {f : ℝ × ℝ → ℝ}, HeatAdm f →
      Integrable (fun s => jumpKernel ε s * (f (y.1 + s, y.2) + f (y.1 - s, y.2))) volume := by
    intro f hf
    refine ((jumpKernel_integrable hε).mul_const (2 * hf.2.2.choose)).mono' ?_ ?_
    · exact ((jumpKernel_measurable ε).aestronglyMeasurable.mul
        ((hf.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
          (hf.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
        linarith [hf.2.2.choose_spec.2 (y.1 + s, y.2), hf.2.2.choose_spec.2 (y.1 - s, y.2)]))
        (jumpKernel_nonneg hε s)
  simp only [axialJumpX]
  rw [show (fun s => jumpKernel ε s * ((a (y.1 + s, y.2) + b (y.1 + s, y.2)) +
      (a (y.1 - s, y.2) + b (y.1 - s, y.2)))) = fun s =>
      jumpKernel ε s * (a (y.1 + s, y.2) + a (y.1 - s, y.2)) +
      jumpKernel ε s * (b (y.1 + s, y.2) + b (y.1 - s, y.2)) from funext fun s => by ring,
    integral_add (hi ha) (hi hb)]

lemma markovM_add {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (x : ℝ × ℝ) : markovM ε (fun y => u y + v y) x = markovM ε u x + markovM ε v x := by
  unfold markovM
  rw [axialJumpX_add hε hu hv x,
    show axialJumpY ε (fun y => u y + v y) x = axialJumpY ε u x + axialJumpY ε v x from
      axialJumpX_add hε hu.swap hv.swap (x.2, x.1)]
  ring

lemma markovM_smul (ε c : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    markovM ε (fun y => c * u y) x = c * markovM ε u x := by
  have hx : ∀ w y, axialJumpX ε (fun z => c * w z) y = c * axialJumpX ε w y := fun w y => by
    simp only [axialJumpX, show ∀ s, jumpKernel ε s * (c * w (y.1 + s, y.2) + c * w (y.1 - s, y.2)) =
      c * (jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))) from fun s => by ring,
      integral_const_mul]
  unfold markovM
  rw [hx u x, show axialJumpY ε (fun y => c * u y) x = c * axialJumpY ε u x from hx _ (x.2, x.1)]
  ring

lemma boxAvg_sub_bound {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H) {ψ : ℝ × ℝ → ℝ} (hψ : HeatAdm ψ)
    (hd2 : ∀ x v : ℝ × ℝ, |ψ (x + v) + ψ (x - v) - 2 * ψ x| ≤ 2 * H * ‖v‖ ^ 2)
    (x : ℝ × ℝ) : |boxAvg r ψ x - ψ x| ≤ H * r ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (boxSet r)) := isFiniteMeasure_boxSet r
  have : Measure.IsNegInvariant (volume : Measure (ℝ × ℝ)) := by rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨M, _, hMb⟩ := hψ.2.2
  have hi_p : Integrable (fun z => ψ (x + z)) (volume.restrict (boxSet r)) :=
    (integrable_const M).mono' (hψ.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hMb _)
  have hi_m : Integrable (fun z => ψ (x - z)) (volume.restrict (boxSet r)) :=
    (integrable_const M).mono' (hψ.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hMb _)
  have hi_pm : Integrable (fun z => ψ (x + z) + ψ (x - z)) (volume.restrict (boxSet r)) :=
    hi_p.add hi_m
  have hneg : ∫ z in boxSet r, ψ (x - z) = ∫ z in boxSet r, ψ (x + z) := by
    rw [← integral_indicator (measurableSet_boxSet r), ← integral_indicator (measurableSet_boxSet r),
      ← integral_neg_eq_self (fun z : ℝ × ℝ => (boxSet r).indicator (fun w => ψ (x + w)) z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ boxSet r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mem_boxSet_neg.mpr hz), sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (mem_boxSet_neg.mp h))]
  have h2eq : 2 * (boxAvg r ψ x - ψ x) =
      (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, (ψ (x + z) + ψ (x - z) - 2 * ψ x) := by
    have hc : ∫ _ in boxSet r, (2 * ψ x) = (4 * r ^ 2) * (2 * ψ x) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_boxSet' hr.le]
    have hi_pm' : Integrable (fun z => ψ (x + z) + ψ (x - z)) (volume.restrict (boxSet r)) := hi_pm
    have hsum : ∫ z in boxSet r, (ψ (x + z) + ψ (x - z) - 2 * ψ x) =
        (2 * ∫ z in boxSet r, ψ (x + z)) - (4 * r ^ 2) * (2 * ψ x) := by
      rw [integral_sub hi_pm' (integrable_const _), integral_add hi_p hi_m, hneg, hc]; ring
    simp only [boxAvg, hsum]
    have h4 : (4 * r ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h4]
  have hbox_le : |∫ z in boxSet r, (ψ (x + z) + ψ (x - z) - 2 * ψ x)| ≤
      (4 * r ^ 2) * (2 * H * r ^ 2) := by
    have hint := hi_pm.sub (integrable_const (2 * ψ x))
    have hpt : ∀ z ∈ boxSet r, ‖ψ (x + z) + ψ (x - z) - 2 * ψ x‖ ≤ 2 * H * r ^ 2 := fun z hz => by
      have hzn : ‖z‖ ≤ r := by rw [Prod.norm_def]; exact max_le (abs_le.mpr hz.1) (abs_le.mpr hz.2)
      rw [Real.norm_eq_abs]; exact (hd2 x z).trans (by gcongr)
    have hbox_fin : volume (boxSet r) < ⊤ := by rw [volume_boxSet hr.le]; exact ENNReal.ofReal_lt_top
    calc |∫ z in boxSet r, (ψ (x + z) + ψ (x - z) - 2 * ψ x)|
        ≤ ∫ z in boxSet r, ‖ψ (x + z) + ψ (x - z) - 2 * ψ x‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (boxSet r)) (fun z => ψ (x + z) + ψ (x - z) - 2 * ψ x)
      _ ≤ ∫ _ in boxSet r, (2 * H * r ^ 2) :=
          setIntegral_mono_on hint.norm ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr hbox_fin))
            (measurableSet_boxSet r) hpt
      _ = (4 * r ^ 2) * (2 * H * r ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_boxSet' hr.le]
  calc |boxAvg r ψ x - ψ x|
      = |2 * (boxAvg r ψ x - ψ x)| / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    _ = ((4 * r ^ 2)⁻¹ * |∫ z in boxSet r, (ψ (x + z) + ψ (x - z) - 2 * ψ x)|) / 2 := by
        rw [h2eq, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((4 * r ^ 2)⁻¹ * ((4 * r ^ 2) * (2 * H * r ^ 2))) / 2 := by gcongr
    _ = H * r ^ 2 := by
        have h4 : (4 * r ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [h4]

lemma balayageP_sub_markovM_unif {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) {φ : ℝ × ℝ → ℝ}
    (hφ : HeatAdm φ) (hd2 : ∀ x v : ℝ × ℝ, |φ (x + v) + φ (x - v) - 2 * φ x| ≤ 2 * H * ‖v‖ ^ 2)
    (x : ℝ × ℝ) : |balayageP ε φ x - markovM ε φ x| ≤ (H / 2) * ε ^ 2 := by
  have hb_sub : ∀ y : ℝ × ℝ, |boxAvg (ε / 2) φ y - φ y| ≤ H * (ε / 2) ^ 2 :=
    boxAvg_sub_bound (half_pos hε) hH hφ hd2
  have hM_d2 : ∀ y v : ℝ × ℝ, |markovM ε φ (y + v) + markovM ε φ (y - v) - 2 * markovM ε φ y| ≤
      2 * H * ‖v‖ ^ 2 := fun y v => by
    have hshift : markovM ε φ (y + v) + markovM ε φ (y - v) - 2 * markovM ε φ y =
        markovM ε (fun z => (φ (z + v) + φ (z + -v)) + (-2 : ℝ) * φ z) y := by
      rw [markovM_add hε ((hφ.shift v).add (hφ.shift (-v))) (hφ.smul (-2)) y,
        markovM_add hε (hφ.shift v) (hφ.shift (-v)) y, markovM_smul,
        markovM_shift, markovM_shift, sub_eq_add_neg y v]; ring
    rw [hshift]
    have hadm : HeatAdm (fun z => (φ (z + v) + φ (z + -v)) + (-2 : ℝ) * φ z) :=
      ((hφ.shift v).add (hφ.shift (-v))).add (hφ.smul (-2))
    exact markovM_bound hε hadm (fun z => by
      have hsub : (φ (z + v) + φ (z + -v)) + (-2 : ℝ) * φ z = φ (z + v) + φ (z - v) - 2 * φ z := by
        rw [sub_eq_add_neg z v]; ring
      rw [hsub]; exact hd2 z v) y
  have hbM : |boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x| ≤ H * (ε / 2) ^ 2 :=
    boxAvg_sub_bound (half_pos hε) hH (markovM_heatAdm hε hφ) hM_d2 x
  let err : ℝ × ℝ → ℝ := fun y => boxAvg (ε / 2) φ y - φ y
  have herr : HeatAdm err := (boxAvg_heatAdm (half_pos hε) hφ).sub hφ
  have hBM_sub : balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x =
      boxAvg (ε / 2) (markovM ε err) x := by
    have heq1 : boxAvg (ε / 2) φ = fun y => φ y + err y := funext fun y => by simp [err]
    have heq2 : markovM ε (fun y => φ y + err y) = fun y => markovM ε φ y + markovM ε err y :=
      funext fun y => markovM_add hε hφ herr y
    unfold balayageP
    rw [heq1, heq2, boxAvg_add (half_pos hε) (markovM_heatAdm hε hφ) (markovM_heatAdm hε herr) x]; ring
  have h1 : |balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x| ≤ H * (ε / 2) ^ 2 := by
    rw [hBM_sub]
    have hm1 := fun y => markovM_bound hε herr hb_sub y
    exact boxAvg_bound (half_pos hε) (markovM_heatAdm hε herr) hm1 x
  calc |balayageP ε φ x - markovM ε φ x|
      ≤ |balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x| +
          |boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x| := abs_sub_le _ _ _
    _ ≤ H * (ε / 2) ^ 2 + H * (ε / 2) ^ 2 := add_le_add h1 hbM
    _ = (H / 2) * ε ^ 2 := by ring

lemma strip_inv_rpow_integrable (B C D : ℝ) (_hBC : 0 ≤ B) (hD0 : 0 ≤ D) (hCD : C + 1 ≤ D) :
    Integrable (fun x : ℝ × ℝ =>
      if |x.2| ≤ B ∧ D < |x.1| then (|x.1| - C) ^ (-1 - alphaVal) else 0) volume := by
  rw [Measure.volume_eq_prod]
  let f1 : ℝ → ℝ := fun u => if D < |u| then (|u| - C) ^ (-1 - alphaVal) else 0
  let f2 : ℝ → ℝ := fun v => if |v| ≤ B then 1 else 0
  have hf1_pos : Integrable (fun u => if D < u then (u - C) ^ (-1 - alphaVal) else 0) volume := by
    have hdom : IntegrableOn (fun w : ℝ => w ^ (-1 - alphaVal)) (Set.Ioi (D - C)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) (by linarith)
    have hshift : Integrable (fun u : ℝ =>
        (Set.Ioi (D - C)).indicator (fun w => w ^ (-1 - alphaVal)) (u - C)) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hdom).comp_sub_right C
    exact hshift.congr (Filter.Eventually.of_forall fun u => by
      have hiff : D < u ↔ D - C < u - C := by constructor <;> intro h <;> linarith
      simp only [Set.indicator, Set.mem_Ioi, hiff])
  have hf1 : Integrable f1 volume := (hf1_pos.add hf1_pos.comp_neg).congr (Filter.Eventually.of_forall fun u => by
    simp only [f1, Pi.add_apply]
    rcases le_or_gt 0 u with hu | hu
    · have h1 : ¬(D < -u) := by linarith
      simp [abs_of_nonneg hu, h1]
    · have h1 : ¬(D < u) := by linarith
      simp [abs_of_neg hu, h1])
  have hf2 : Integrable f2 volume := by
    have heq : f2 = (Set.Icc (-B) B).indicator (fun _ => (1 : ℝ)) := funext fun v => by
      by_cases hv : |v| ≤ B
      · simp [f2, hv, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hv))]
      · simp [f2, hv, Set.indicator_of_notMem (fun h => hv (abs_le.mpr (Set.mem_Icc.mp h)))]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
  exact (hf1.mul_prod hf2).congr (Filter.Eventually.of_forall fun x => by
    by_cases h1 : |x.2| ≤ B <;> by_cases h2 : D < |x.1| <;> simp [f1, f2, h1, h2])

private lemma axialJumpX_sub_div_eq {ε : ℝ} (hε : 0 < ε) {φ : ℝ × ℝ → ℝ} (hφ : HeatAdm φ)
    (x : ℝ × ℝ) :
    axialJumpX ε φ x - φ x = (alphaVal * ε ^ alphaVal / 2) * ∫ s in Set.Ioi ε, hxIntegrand φ x.1 x.2 s := by
  obtain ⟨M, _, hMb⟩ := hφ.2.2
  have hhi : Integrable (fun s => jumpKernel ε s * (φ (x.1 + s, x.2) + φ (x.1 - s, x.2))) volume :=
    ((jumpKernel_integrable hε).mul_const (2 * M)).mono'
      ((jumpKernel_measurable ε).aestronglyMeasurable.mul
        ((hφ.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
          (hφ.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hMb (x.1 + s, x.2), hMb (x.1 - s, x.2)]))
          (jumpKernel_nonneg hε s))
  have hid : φ x = ∫ s : ℝ, jumpKernel ε s * (2 * φ x) := by
    rw [integral_mul_const, jumpKernel_integral hε]; ring
  rw [axialJumpX, hid, ← integral_sub hhi ((jumpKernel_integrable hε).mul_const _),
    show (∫ s : ℝ, jumpKernel ε s * (φ (x.1 + s, x.2) + φ (x.1 - s, x.2)) - jumpKernel ε s * (2 * φ x)) =
      ∫ s in Set.Ioi ε, jumpKernel ε s * (φ (x.1 + s, x.2) + φ (x.1 - s, x.2) - 2 * φ x) from by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : ε < s
      · rw [Set.indicator_of_mem hs]; ring
      · rw [Set.indicator_of_notMem hs]; simp [jumpKernel, jumpWeight, hs]]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := lt_trans hε hs
  have hsp : s ^ (1 + alphaVal) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
  have hs' : ε < s := hs
  simp only [jumpKernel, jumpWeight, hs', ↓reduceIte, hxIntegrand]
  rw [show (-1 - alphaVal : ℝ) = -(1 + alphaVal) by ring, Real.rpow_neg hs0.le]
  field_simp [hsp]

lemma markovM_sub_div_tStep_eq {ε : ℝ} (hε : 0 < ε) {φ : ℝ × ℝ → ℝ} (hφ : HeatAdm φ)
    (x : ℝ × ℝ) :
    (markovM ε φ x - φ x) / tStep ε =
      2 * ((∫ s in Set.Ioi ε, hxIntegrand φ x.1 x.2 s) +
        ∫ s in Set.Ioi ε, hxIntegrand (fun p => φ (p.2, p.1)) x.2 x.1 s) := by
  have h1 : markovM ε φ x - φ x = (1 / 4) * ((axialJumpX ε φ x - φ x) + (axialJumpY ε φ x - φ x)) := by
    unfold markovM; ring
  rw [h1, axialJumpX_sub_div_eq hε hφ x, show axialJumpY ε φ x - φ x =
    (alphaVal * ε ^ alphaVal / 2) * ∫ s in Set.Ioi ε, hxIntegrand (fun p => φ (p.2, p.1)) x.2 x.1 s from
      axialJumpX_sub_div_eq hε hφ.swap (x.2, x.1)]
  have ha0 : alphaVal ≠ 0 := alphaVal_pos.ne'
  have he0 : ε ^ alphaVal ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  dsimp [tStep]; field_simp [ha0, he0]; ring

end C47aHardyLittlewoodUB
