module

public import HardyLittlewoodMaximalUB.SmoothDensity
public import HardyLittlewoodMaximalUB.RadialIntegrals


@[expose] public section

open MeasureTheory Metric Set
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def tStep (ε : ℝ) : ℝ := alphaVal * ε ^ alphaVal / 16

lemma tStep_pos {ε : ℝ} (hε : 0 < ε) : 0 < tStep ε := by
  unfold tStep; have := alphaVal_pos; positivity

def boxSet (r : ℝ) : Set (ℝ × ℝ) := Set.Icc (-r) r ×ˢ Set.Icc (-r) r

lemma measurableSet_boxSet (r : ℝ) : MeasurableSet (boxSet r) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma mem_boxSet_neg {r : ℝ} {z : ℝ × ℝ} : -z ∈ boxSet r ↔ z ∈ boxSet r := by
  simp only [boxSet, Set.mem_prod, Set.mem_Icc, Prod.fst_neg, Prod.snd_neg, neg_le_neg_iff]
  exact and_congr ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

private lemma volume_prod_isAddHaar : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private lemma volume_prod_isNegInv : Measure.IsNegInvariant (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

lemma volume_boxSet {r : ℝ} (hr : 0 ≤ r) : volume (boxSet r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [boxSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ r - -r)]
  congr 1; ring

lemma isFiniteMeasure_boxSet (r : ℝ) : IsFiniteMeasure (volume.restrict (boxSet r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  rcases le_or_gt 0 r with hr | hr
  · rw [volume_boxSet hr]; exact ENNReal.ofReal_lt_top
  · rw [show boxSet r = ∅ by
      ext ⟨a, b⟩; simp only [boxSet, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.1.2], measure_empty]
    exact ENNReal.zero_lt_top

lemma volume_real_boxSet' {r : ℝ} (hr : 0 ≤ r) :
    volume.real (boxSet r) = 4 * r ^ 2 := by
  rw [Measure.real_def, volume_boxSet hr, ENNReal.toReal_ofReal (by positivity)]

lemma volume_real_boxSet {r : ℝ} (hr : 0 ≤ r) :
    (volume.restrict (boxSet r)).real Set.univ = 4 * r ^ 2 := by
  rw [Measure.real, Measure.restrict_apply_univ, volume_boxSet hr, ENNReal.toReal_ofReal (by positivity)]

noncomputable def boxAvg (r : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, u (x + z)

noncomputable def jumpWeight (ε s : ℝ) : ℝ := if ε < s then s ^ (-1 - alphaVal) else 0

noncomputable def jumpKernel (ε s : ℝ) : ℝ := (alphaVal * ε ^ alphaVal / 2) * jumpWeight ε s

noncomputable def axialJumpX (ε : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ s : ℝ, jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))

noncomputable def axialJumpY (ε : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  axialJumpX ε (fun p => u (p.2, p.1)) (x.2, x.1)

noncomputable def markovM (ε : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / 2) * u x + (1 / 4) * axialJumpX ε u x + (1 / 4) * axialJumpY ε u x

noncomputable def balayageP (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  boxAvg (ε / 2) (markovM ε (boxAvg (ε / 2) u))

def HeatAdm (u : ℝ × ℝ → ℝ) : Prop :=
  Continuous u ∧ Integrable u volume ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |u x| ≤ M

lemma HeatAdm.zero : HeatAdm (fun _ : ℝ × ℝ => (0 : ℝ)) :=
  ⟨continuous_const, integrable_zero _ _ _, 0, le_rfl, fun _ => by simp⟩

lemma HeatAdm.add {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) : HeatAdm (fun x => u x + v x) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, hu.2.2.choose + hv.2.2.choose,
    add_nonneg hu.2.2.choose_spec.1 hv.2.2.choose_spec.1,
    fun x => (abs_add_le _ _).trans (add_le_add (hu.2.2.choose_spec.2 x) (hv.2.2.choose_spec.2 x))⟩

lemma HeatAdm.sub {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) : HeatAdm (fun x => u x - v x) :=
  ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hu.2.2.choose + hv.2.2.choose,
    add_nonneg hu.2.2.choose_spec.1 hv.2.2.choose_spec.1,
    fun x => (abs_sub _ _).trans (add_le_add (hu.2.2.choose_spec.2 x) (hv.2.2.choose_spec.2 x))⟩

lemma HeatAdm.smul (c : ℝ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) : HeatAdm (fun x => c * u x) :=
  ⟨continuous_const.mul hu.1, hu.2.1.const_mul c, |c| * hu.2.2.choose,
    mul_nonneg (abs_nonneg _) hu.2.2.choose_spec.1,
    fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu.2.2.choose_spec.2 x) (abs_nonneg _)⟩

lemma HeatAdm.abs {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) : HeatAdm (fun x => |u x|) :=
  ⟨hu.1.abs, hu.2.1.abs, hu.2.2.choose, hu.2.2.choose_spec.1,
    fun x => by simpa [abs_abs] using hu.2.2.choose_spec.2 x⟩

lemma HeatAdm.sq {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) : HeatAdm (fun x => u x ^ 2) := by
  rcases hu with ⟨hc, hi, M, hM0, hM⟩
  refine ⟨hc.pow 2, (hi.norm.const_mul M).mono' (hc.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, pow_two, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)),
    M ^ 2, by positivity, fun y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2⟩

lemma HeatAdm.shift {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) (h : ℝ × ℝ) :
    HeatAdm (fun x => u (x + h)) := by
  have := volume_prod_isAddHaar
  exact ⟨hu.1.comp (continuous_id.add continuous_const),
    (measurePreserving_add_right volume h).integrable_comp_emb
      (Homeomorph.addRight h).measurableEmbedding |>.mpr hu.2.1,
    hu.2.2.choose, hu.2.2.choose_spec.1, fun x => hu.2.2.choose_spec.2 (x + h)⟩

lemma HeatAdm.swap {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) : HeatAdm (fun p => u (p.2, p.1)) := by
  refine ⟨hu.1.comp continuous_swap, ?_, hu.2.2.choose, hu.2.2.choose_spec.1,
    fun x => hu.2.2.choose_spec.2 (x.2, x.1)⟩
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding |>.mpr (by simpa [← Measure.volume_eq_prod] using hu.2.1)

lemma HeatAdm.mul {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) : HeatAdm (fun x => u x * v x) := by
  rcases hu with ⟨hcu, _, Mu, hMu0, hMu⟩
  rcases hv with ⟨hcv, hiv, Mv, hMv0, hMv⟩
  refine ⟨hcu.mul hcv, (hiv.norm.const_mul Mu).mono' (hcu.mul hcv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hMu x) (abs_nonneg _)),
    Mu * Mv, mul_nonneg hMu0 hMv0,
    fun x => by rw [abs_mul]; exact mul_le_mul (hMu x) (hMv x) (abs_nonneg _) hMu0⟩

lemma integral_swap_eq {f : ℝ × ℝ → ℝ} : ∫ x : ℝ × ℝ, f (x.2, x.1) = ∫ x : ℝ × ℝ, f x := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding f

lemma integral_shift_x_eq {f : ℝ × ℝ → ℝ} (s : ℝ) :
    ∫ x : ℝ × ℝ, f (x.1 + s, x.2) = ∫ x : ℝ × ℝ, f x := by
  have := volume_prod_isAddHaar
  rw [← integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) f (s, 0)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    congrArg f (Prod.ext (by simp) (by simp)))

lemma jumpWeight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) : 0 ≤ jumpWeight ε s := by
  unfold jumpWeight; split_ifs with h
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

lemma jumpKernel_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ jumpKernel ε s :=
  mul_nonneg (by have := alphaVal_pos; positivity) (jumpWeight_nonneg hε.le s)

lemma jumpKernel_measurable (ε : ℝ) : Measurable (jumpKernel ε) :=
  (Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const).const_mul _

lemma jumpWeight_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (jumpWeight ε) volume := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) hε
  rw [← integrable_indicator_iff measurableSet_Ioi] at hi
  exact hi.congr (Filter.Eventually.of_forall fun s => by simp [Set.indicator_apply, jumpWeight])

lemma jumpWeight_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, jumpWeight ε s = ε ^ (-alphaVal) / alphaVal := by
  have h1 : (∫ s : ℝ, jumpWeight ε s) = ∫ s in Set.Ioi ε, s ^ (-1 - alphaVal) := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp [Set.indicator_apply, jumpWeight])
  rw [h1, integral_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) hε,
    show (-1 - alphaVal + 1 : ℝ) = -alphaVal by ring]
  have ha : alphaVal ≠ 0 := alphaVal_pos.ne'
  field_simp [ha]

lemma jumpKernel_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (jumpKernel ε) volume :=
  (jumpWeight_integrable hε).const_mul _

lemma jumpKernel_two_integral {ε : ℝ} (hε : 0 < ε) : 2 * ∫ s : ℝ, jumpKernel ε s = 1 := by
  unfold jumpKernel; rw [integral_const_mul, jumpWeight_integral hε]
  have ha : alphaVal ≠ 0 := alphaVal_pos.ne'
  have hrp : ε ^ alphaVal * ε ^ (-alphaVal) = 1 := by
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  calc 2 * (alphaVal * ε ^ alphaVal / 2 * (ε ^ (-alphaVal) / alphaVal))
      = (alphaVal / alphaVal) * (ε ^ alphaVal * ε ^ (-alphaVal)) := by ring
    _ = 1 := by rw [div_self ha, hrp, one_mul]

lemma sq_integral_le_mul_integral_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun z => f z ^ 2) μ) :
    (∫ z, f z ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ z, f z ^ 2 ∂μ := by
  set I := ∫ z, f z ∂μ
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.mp h0, I]
  · have hm_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos h0 (measure_ne_top μ Set.univ)
    set c := I / μ.real Set.univ
    have hrhs : Integrable (fun z => c ^ 2 + f z ^ 2) μ := (integrable_const (c ^ 2)).add hf2
    have hint := integral_mono (hf.const_mul (2 * c)) hrhs fun z => by
      have hsq : 0 ≤ (c - f z) ^ 2 := sq_nonneg _
      linarith [show (c - f z) ^ 2 = c ^ 2 - 2 * c * f z + f z ^ 2 by ring]
    rw [integral_const_mul, integral_add (integrable_const (c ^ 2)) hf2, integral_const, smul_eq_mul] at hint
    change 2 * c * I ≤ μ.real Set.univ * c ^ 2 + ∫ z, f z ^ 2 ∂μ at hint
    have hc : 2 * c * I - μ.real Set.univ * c ^ 2 = I ^ 2 / μ.real Set.univ := by
      dsimp [c]; field_simp [hm_pos.ne']; ring
    rw [mul_comm]
    exact (div_le_iff₀ hm_pos).mp (by linarith)

lemma sq_integral_weighted_le {w g : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hw1 : ∫ s, w s = 1)
    (hw : Integrable w volume) (hwg : Integrable (fun s => w s * g s) volume)
    (hwg2 : Integrable (fun s => w s * g s ^ 2) volume) :
    (∫ s, w s * g s) ^ 2 ≤ ∫ s, w s * g s ^ 2 := by
  set I := ∫ s, w s * g s
  have hrhs : Integrable (fun s => w s * I ^ 2 + w s * g s ^ 2) volume := (hw.mul_const (I ^ 2)).add hwg2
  have hint := integral_mono (hwg.const_mul (2 * I)) hrhs fun s => by
    have hsq : 0 ≤ w s * (I - g s) ^ 2 := mul_nonneg (hw0 s) (sq_nonneg _)
    linarith [show w s * (I - g s) ^ 2 = w s * I ^ 2 - 2 * I * (w s * g s) + w s * g s ^ 2 by ring]
  rw [integral_const_mul, integral_add (hw.mul_const (I ^ 2)) hwg2, integral_mul_const, hw1, one_mul] at hint
  nlinarith [sq_nonneg I]


lemma boxAvg_prod_integrable_gen (r : ℝ) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u p.2 * v (p.2 + p.1))
      ((volume.restrict (boxSet r)).prod volume) := by
  have := isFiniteMeasure_boxSet r
  have ⟨hcu, hiu, Mu, hMu0, hMu⟩ := hu
  have ⟨hcv, hiv, Mv, hMv0, hMv⟩ := hv
  have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u p.2 * v (p.2 + p.1))
      ((volume.restrict (boxSet r)).prod volume) :=
    (hcu.comp continuous_snd |>.mul (hcv.comp (continuous_snd.add continuous_fst))).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun z => (hu.mul (hv.shift z)).2.1, ?_⟩
  refine (integrable_const (Mv * ∫ x : ℝ × ℝ, |u x|)).mono' (AEStronglyMeasurable.integral_prod_right' hm.norm)
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h1 : Integrable (fun x => Mv * |u x|) volume := hiu.abs.const_mul Mv
  exact (integral_mono (hu.mul (hv.shift z)).2.1.abs h1 fun x => by
    rw [abs_mul, mul_comm Mv]
    exact mul_le_mul_of_nonneg_left (hMv _) (abs_nonneg _)).trans_eq (integral_const_mul _ _)

lemma boxAvg_prod_integrable (r : ℝ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u (p.2 + p.1))
      ((volume.restrict (boxSet r)).prod volume) := by
  have := isFiniteMeasure_boxSet r
  have := volume_prod_isAddHaar
  have hm : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u (p.2 + p.1))
      ((volume.restrict (boxSet r)).prod volume) :=
    (hu.1.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun z => (hu.shift z).2.1, ?_⟩
  exact (integrable_const (∫ x : ℝ × ℝ, ‖u x‖)).congr
    (Filter.Eventually.of_forall fun z =>
      (integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun x => ‖u x‖) z).symm)

lemma boxAvg_heatAdm {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    HeatAdm (boxAvg r u) := by
  have := isFiniteMeasure_boxSet r
  have hp := (boxAvg_prod_integrable r hu).swap
  rcases hu with ⟨hc, _, M, hM0, hM⟩
  refine ⟨continuous_const.mul (continuous_of_dominated (bound := fun _ => M)
    (fun x => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hM (x + z))
    (integrable_const M) (Filter.Eventually.of_forall fun z => hc.comp (continuous_id.add continuous_const))),
    hp.integral_prod_left.const_mul _, M, hM0, fun x => ?_⟩
  have h1 : |∫ z in boxSet r, u (x + z)| ≤ (4 * r ^ 2) * M := by
    have hb : Integrable (fun z => ‖u (x + z)‖) (volume.restrict (boxSet r)) :=
      (integrable_const M).mono'
        (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable.norm
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hM (x + z))
    calc |∫ z in boxSet r, u (x + z)|
        ≤ ∫ z in boxSet r, ‖u (x + z)‖ := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z => u (x + z)) (μ := volume.restrict (boxSet r))
      _ ≤ ∫ _ in boxSet r, M :=
          integral_mono hb (integrable_const M) fun z => by simpa [Real.norm_eq_abs] using hM (x + z)
      _ = (4 * r ^ 2) * M := by rw [setIntegral_const, volume_real_boxSet' hr.le, smul_eq_mul]
  rw [boxAvg, abs_mul, abs_of_nonneg (by positivity)]
  calc (4 * r ^ 2)⁻¹ * |∫ z in boxSet r, u (x + z)|
      ≤ (4 * r ^ 2)⁻¹ * ((4 * r ^ 2) * M) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M := by field_simp [hr.ne']

lemma boxAvg_nonneg {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ boxAvg r u x :=
  mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_boxSet r) fun z _ => hu (x + z))

lemma boxAvg_mono {r : ℝ} (hr : 0 < r) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (huv : ∀ x, u x ≤ v x) (x : ℝ × ℝ) : boxAvg r u x ≤ boxAvg r v x := by
  have := isFiniteMeasure_boxSet r
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun z => huv (x + z)) (by positivity)
  · exact (integrable_const hu.2.2.choose).mono'
      (hu.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hu.2.2.choose_spec.2 (x + z))
  · exact (integrable_const hv.2.2.choose).mono'
      (hv.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hv.2.2.choose_spec.2 (x + z))

lemma boxAvg_shift (r : ℝ) (u : ℝ × ℝ → ℝ) (h x : ℝ × ℝ) :
    boxAvg r (fun y => u (y + h)) x = boxAvg r u (x + h) := by
  simp only [boxAvg, add_assoc, add_comm h]

lemma integral_boxAvg {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, boxAvg r u x = ∫ x : ℝ × ℝ, u x := by
  have := isFiniteMeasure_boxSet r
  have := volume_prod_isAddHaar
  have hp : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u (p.1 + p.2))
      (volume.prod (volume.restrict (boxSet r))) := (boxAvg_prod_integrable r hu).swap
  simp_rw [boxAvg]
  rw [integral_const_mul, integral_integral_swap hp]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z =>
      integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) u z),
    setIntegral_const, smul_eq_mul, volume_real_boxSet' hr.le]
  field_simp [hr.ne']

lemma boxAvg_linf_le {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) (x : ℝ × ℝ) :
    |boxAvg r u x| ≤ (4 * r ^ 2)⁻¹ * ∫ y : ℝ × ℝ, |u y| := by
  have := isFiniteMeasure_boxSet r
  have := volume_prod_isAddHaar
  rw [boxAvg, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnorm : ∫ z in boxSet r, ‖u (x + z)‖ = ∫ z in boxSet r, |u (x + z)| := by simp [Real.norm_eq_abs]
  have hix : Integrable (fun z => |u (x + z)|) volume :=
    (hu.shift x).abs.2.1.congr (Filter.Eventually.of_forall fun z => by simp [add_comm])
  calc |∫ z in boxSet r, u (x + z)|
      ≤ ∫ z in boxSet r, ‖u (x + z)‖ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z => u (x + z)) (μ := volume.restrict (boxSet r))
    _ = ∫ z in boxSet r, |u (x + z)| := hnorm
    _ ≤ ∫ z : ℝ × ℝ, |u (x + z)| :=
        setIntegral_le_integral hix (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ = ∫ y : ℝ × ℝ, |u y| := by
        simpa [add_comm x] using integral_add_left_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun z => |u z|) x

lemma integral_sq_boxAvg_le {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, boxAvg r u x ^ 2 ≤ ∫ x : ℝ × ℝ, u x ^ 2 := by
  have := isFiniteMeasure_boxSet r
  have := volume_prod_isAddHaar
  have hsq_prod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u (p.1 + p.2) ^ 2)
      (volume.prod (volume.restrict (boxSet r))) := (boxAvg_prod_integrable r hu.sq).swap
  have ⟨hc, hi, M, hM0, hM⟩ := hu
  have hpt : ∀ x, boxAvg r u x ^ 2 ≤ (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, u (x + z) ^ 2 := fun x => by
    have hf : Integrable (fun z => u (x + z)) (volume.restrict (boxSet r)) :=
      (integrable_const M).mono' (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hM (x + z))
    have hf2 : Integrable (fun z => u (x + z) ^ 2) (volume.restrict (boxSet r)) :=
      (integrable_const (M ^ 2)).mono' ((hc.pow 2).comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2)
    have hcs := sq_integral_le_mul_integral_sq (volume.restrict (boxSet r)) hf hf2
    rw [volume_real_boxSet hr.le] at hcs
    have hp : 0 < 4 * r ^ 2 := by positivity
    rw [boxAvg, mul_pow]
    calc ((4 * r ^ 2)⁻¹) ^ 2 * (∫ z in boxSet r, u (x + z)) ^ 2
        ≤ ((4 * r ^ 2)⁻¹) ^ 2 * ((4 * r ^ 2) * ∫ z in boxSet r, u (x + z) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, u (x + z) ^ 2 := by field_simp [hp.ne']
  calc ∫ x : ℝ × ℝ, boxAvg r u x ^ 2
      ≤ ∫ x : ℝ × ℝ, (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, u (x + z) ^ 2 :=
        integral_mono (boxAvg_heatAdm hr hu).sq.2.1 (hsq_prod.integral_prod_left.const_mul _) hpt
    _ = (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, ∫ x : ℝ × ℝ, u (x + z) ^ 2 := by
        rw [integral_const_mul, integral_integral_swap hsq_prod]
    _ = ∫ x : ℝ × ℝ, u x ^ 2 := by
        rw [integral_congr_ae (Filter.Eventually.of_forall fun z =>
            integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun x => u x ^ 2) z),
          setIntegral_const, volume_real_boxSet' hr.le, smul_eq_mul]
        field_simp [hr.ne']

lemma integral_sq_boxAvg_half_le_l1 {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, boxAvg (ε / 2) u x ^ 2 ≤ ε⁻¹ ^ 2 * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by
  have hb := boxAvg_heatAdm (half_pos hε) hu
  have hl1 : ∫ x : ℝ × ℝ, |boxAvg (ε / 2) u x| ≤ ∫ y : ℝ × ℝ, |u y| := by
    calc ∫ x : ℝ × ℝ, |boxAvg (ε / 2) u x|
        ≤ ∫ x : ℝ × ℝ, boxAvg (ε / 2) (fun y => |u y|) x :=
          integral_mono hb.abs.2.1 (boxAvg_heatAdm (half_pos hε) hu.abs).2.1 fun x => by
            rw [boxAvg, boxAvg, abs_mul, abs_of_nonneg (by positivity)]
            have hnm : |∫ z in boxSet (ε / 2), u (x + z)| ≤ ∫ z in boxSet (ε / 2), |u (x + z)| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => u (x + z))
                (μ := volume.restrict (boxSet (ε / 2)))
            exact mul_le_mul_of_nonneg_left hnm (by positivity)
      _ = ∫ y : ℝ × ℝ, |u y| := integral_boxAvg (half_pos hε) hu.abs
  have hlinf : ∀ x, |boxAvg (ε / 2) u x| ≤ ε ^ (-2 : ℤ) * ∫ y : ℝ × ℝ, |u y| := fun x => by
    have h1 := boxAvg_linf_le (half_pos hε) hu x
    rwa [show (4 * (ε / 2) ^ 2)⁻¹ = ε ^ (-2 : ℤ) by field_simp [hε.ne']; ring] at h1
  calc ∫ x : ℝ × ℝ, boxAvg (ε / 2) u x ^ 2
      ≤ ∫ x : ℝ × ℝ, (ε ^ (-2 : ℤ) * ∫ y : ℝ × ℝ, |u y|) * |boxAvg (ε / 2) u x| :=
        integral_mono hb.sq.2.1 (hb.abs.2.1.const_mul _) fun x => by
          rw [pow_two, ← abs_mul_abs_self (boxAvg (ε / 2) u x)]
          exact mul_le_mul_of_nonneg_right (hlinf x) (abs_nonneg _)
    _ = (ε ^ (-2 : ℤ) * ∫ y : ℝ × ℝ, |u y|) * ∫ x : ℝ × ℝ, |boxAvg (ε / 2) u x| := integral_const_mul _ _
    _ ≤ (ε ^ (-2 : ℤ) * ∫ y : ℝ × ℝ, |u y|) * ∫ y : ℝ × ℝ, |u y| :=
        mul_le_mul_of_nonneg_left hl1 (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
    _ = ε⁻¹ ^ 2 * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by rw [zpow_neg, zpow_two, mul_inv]; ring

lemma integral_mul_boxAvg {r : ℝ} (_hr : 0 < r) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) :
    ∫ x : ℝ × ℝ, u x * boxAvg r v x = ∫ x : ℝ × ℝ, boxAvg r u x * v x := by
  have := isFiniteMeasure_boxSet r
  have := volume_prod_isAddHaar
  have := volume_prod_isNegInv
  have hp1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => u p.1 * v (p.1 + p.2))
      (volume.prod (volume.restrict (boxSet r))) := (boxAvg_prod_integrable_gen r hu hv).swap
  have hp2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => v p.1 * u (p.1 + p.2))
      (volume.prod (volume.restrict (boxSet r))) := (boxAvg_prod_integrable_gen r hv hu).swap
  have h1 : ∫ x : ℝ × ℝ, u x * boxAvg r v x = (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, ∫ x : ℝ × ℝ, u x * v (x + z) := by
    have hfun : (fun x => u x * boxAvg r v x) = fun x => (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, u x * v (x + z) := by
      ext x; simp only [boxAvg]; rw [mul_left_comm, ← integral_const_mul]
    rw [hfun, integral_const_mul, integral_integral_swap hp1]
  have h2 : ∫ x : ℝ × ℝ, boxAvg r u x * v x = (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, ∫ x : ℝ × ℝ, v x * u (x + z) := by
    have hfun : (fun x => boxAvg r u x * v x) = fun x => (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, v x * u (x + z) := by
      ext x; simp only [boxAvg, mul_comm _ (v x)]; rw [mul_left_comm, ← integral_const_mul]
    rw [hfun, integral_const_mul, integral_integral_swap hp2]
  rw [h1, h2]; congr 1
  have hch : ∀ z : ℝ × ℝ, ∫ x : ℝ × ℝ, u x * v (x + z) = ∫ x : ℝ × ℝ, v x * u (x + (-z)) := fun z => by
    rw [← integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ))) (fun x => v x * u (x + (-z))) z]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
  simp_rw [hch, ← integral_indicator (measurableSet_boxSet r)]
  rw [← integral_neg_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (fun z => (boxSet r).indicator (fun w => ∫ x, v x * u (x + w)) z)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    by_cases hz : z ∈ boxSet r
    · simp [hz, mem_boxSet_neg.mpr hz]
    · simp [hz, mt mem_boxSet_neg.mp hz])

end C47aHardyLittlewoodUB
