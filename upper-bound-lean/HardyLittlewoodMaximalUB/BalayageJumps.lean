module

public import HardyLittlewoodMaximalUB.BalayageOperators


@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma jumpKernel_integral {ε : ℝ} (hε : 0 < ε) : ∫ s : ℝ, jumpKernel ε s = 1 / 2 := by
  linarith [jumpKernel_two_integral hε]

lemma integral_shift_neg_x_eq {f : ℝ × ℝ → ℝ} (s : ℝ) :
    ∫ x : ℝ × ℝ, f (x.1 - s, x.2) = ∫ x : ℝ × ℝ, f x := by
  simpa [sub_eq_add_neg] using integral_shift_x_eq (-s) (f := f)

lemma HeatAdm.shiftX {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) (s : ℝ) :
    HeatAdm (fun x : ℝ × ℝ => u (x.1 + s, x.2)) := by
  have hs := hu.shift (s, 0)
  have hfun : (fun x : ℝ × ℝ => u (x.1 + s, x.2)) = fun x => u (x + (s, 0)) := by
    ext x; exact congrArg u (Prod.ext rfl (add_zero _).symm)
  rwa [hfun]

lemma HeatAdm.shiftNegX {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) (s : ℝ) :
    HeatAdm (fun x : ℝ × ℝ => u (x.1 - s, x.2)) := by
  simpa [sub_eq_add_neg] using hu.shiftX (-s)

lemma jump_prod_signed_integrable (sgn : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * u (p.2.1 + sgn * p.1, p.2.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * u (p.2.1 + sgn * p.1, p.2.2))
      (volume.prod volume) :=
    ((jumpKernel_measurable ε).comp measurable_fst).aestronglyMeasurable.mul
      (hu.1.comp (((continuous_fst.comp continuous_snd).add
        (continuous_const.mul continuous_fst)).prodMk
          (continuous_snd.comp continuous_snd))).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun s => ((hu.shiftX (sgn * s)).smul (jumpKernel ε s)).2.1, ?_⟩
  refine ((jumpKernel_integrable hε).mul_const (∫ x : ℝ × ℝ, |u x|)).congr
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s),
    integral_const_mul, integral_shift_x_eq (f := fun x => |u x|) (sgn * s)]

lemma jump_prod_integrable {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    Integrable
      (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * (u (p.2.1 + p.1, p.2.2) + u (p.2.1 - p.1, p.2.2)))
      (volume.prod volume) := by
  have h1 : Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * u (p.2.1 + p.1, p.2.2))
      (volume.prod volume) :=
    (jump_prod_signed_integrable 1 hε hu).congr (Filter.Eventually.of_forall fun p => by simp)
  have h2 : Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * u (p.2.1 - p.1, p.2.2))
      (volume.prod volume) :=
    (jump_prod_signed_integrable (-1) hε hu).congr
      (Filter.Eventually.of_forall fun p => by simp [sub_eq_add_neg])
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun p => by simp [mul_add])

lemma jump_prod_mul_signed_integrable (sgn : ℝ) {ε : ℝ} (hε : 0 < ε)
    {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) :
    Integrable
      (fun p : ℝ × (ℝ × ℝ) => u p.2 * (jumpKernel ε p.1 * v (p.2.1 + sgn * p.1, p.2.2)))
      (volume.prod volume) := by
  have ⟨hcu, hiu, _, _, _⟩ := hu
  have ⟨hcv, _, Mv, hMv0, hMv⟩ := hv
  have hm : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × ℝ) => u p.2 * (jumpKernel ε p.1 * v (p.2.1 + sgn * p.1, p.2.2)))
      (volume.prod volume) :=
    (hcu.comp continuous_snd).aestronglyMeasurable.mul
      (((jumpKernel_measurable ε).comp measurable_fst).aestronglyMeasurable.mul
        (hcv.comp (((continuous_fst.comp continuous_snd).add
          (continuous_const.mul continuous_fst)).prodMk
            (continuous_snd.comp continuous_snd))).aestronglyMeasurable)
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun s =>
    (hu.mul ((hv.shiftX (sgn * s)).smul (jumpKernel ε s))).2.1, ?_⟩
  refine ((jumpKernel_integrable hε).mul_const (Mv * ∫ x : ℝ × ℝ, |u x|)).mono'
    (AEStronglyMeasurable.integral_prod_right' hm.norm)
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hbound : Integrable (fun x : ℝ × ℝ => jumpKernel ε s * (Mv * |u x|)) volume :=
    (hiu.abs.const_mul Mv).const_mul (jumpKernel ε s)
  have hest := integral_mono (hu.mul ((hv.shiftX (sgn * s)).smul (jumpKernel ε s))).2.1.abs hbound
    fun x => by
      rw [abs_mul, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
      have hmv := mul_le_mul_of_nonneg_left (hMv (x.1 + sgn * s, x.2)) (abs_nonneg (u x))
      have hk := jumpKernel_nonneg hε s
      nlinarith
  refine hest.trans_eq ?_
  rw [integral_const_mul, integral_const_mul]

lemma jump_prod_mul_sum_integrable {ε : ℝ} (hε : 0 < ε)
    {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v) :
    Integrable (fun p : ℝ × (ℝ × ℝ) =>
        u p.2 * (jumpKernel ε p.1 * (v (p.2.1 + p.1, p.2.2) + v (p.2.1 - p.1, p.2.2))))
      (volume.prod volume) := by
  have h1 : Integrable (fun p : ℝ × (ℝ × ℝ) => u p.2 * (jumpKernel ε p.1 * v (p.2.1 + p.1, p.2.2)))
      (volume.prod volume) :=
    (jump_prod_mul_signed_integrable 1 hε hu hv).congr (Filter.Eventually.of_forall fun p => by simp)
  have h2 : Integrable (fun p : ℝ × (ℝ × ℝ) => u p.2 * (jumpKernel ε p.1 * v (p.2.1 - p.1, p.2.2)))
      (volume.prod volume) :=
    (jump_prod_mul_signed_integrable (-1) hε hu hv).congr
      (Filter.Eventually.of_forall fun p => by simp [sub_eq_add_neg])
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun p => by simp [mul_add])


lemma axialJumpX_heatAdm {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    HeatAdm (axialJumpX ε u) := by
  have hp := (jump_prod_integrable hε hu).swap
  have ⟨hc, _, M, hM0, hM⟩ := hu
  refine ⟨continuous_of_dominated (bound := fun s => jumpKernel ε s * (2 * M))
    (fun x => ((jumpKernel_measurable ε).aestronglyMeasurable.mul
      ((hc.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
        (hc.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable))
    (fun x => Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
      refine mul_le_mul_of_nonneg_left ?_ (jumpKernel_nonneg hε s)
      exact (abs_add_le _ _).trans (by linarith [hM (x.1 + s, x.2), hM (x.1 - s, x.2)]))
    ((jumpKernel_integrable hε).mul_const (2 * M))
    (Filter.Eventually.of_forall fun s =>
      continuous_const.mul ((hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).add
        (hc.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)))),
    hp.integral_prod_left, M, hM0, fun x => ?_⟩
  have hnorm : Integrable (fun s => ‖jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))‖) volume := by
    refine ((jumpKernel_integrable hε).mul_const (2 * M)).mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · exact (((jumpKernel_measurable ε).aestronglyMeasurable.mul
        ((hc.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
          (hc.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)).norm
    · rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (by linarith [hM (x.1 + s, x.2), hM (x.1 - s, x.2)]))
        (jumpKernel_nonneg hε s)
  calc |axialJumpX ε u x|
      ≤ ∫ s : ℝ, ‖jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))‖ := by
        unfold axialJumpX
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun s => jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2)))
    _ ≤ ∫ s : ℝ, jumpKernel ε s * (2 * M) :=
        integral_mono hnorm ((jumpKernel_integrable hε).mul_const (2 * M)) fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
          exact mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (by linarith [hM (x.1 + s, x.2), hM (x.1 - s, x.2)]))
            (jumpKernel_nonneg hε s)
    _ = M := by rw [integral_mul_const, jumpKernel_integral hε]; ring

lemma axialJumpY_heatAdm {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    HeatAdm (axialJumpY ε u) :=
  (axialJumpX_heatAdm hε hu.swap).swap

lemma markovM_heatAdm {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    HeatAdm (markovM ε u) := by
  change HeatAdm (fun x => (1 / 2) * u x + (1 / 4) * axialJumpX ε u x + (1 / 4) * axialJumpY ε u x)
  exact ((hu.smul (1 / 2)).add ((axialJumpX_heatAdm hε hu).smul (1 / 4))).add
    ((axialJumpY_heatAdm hε hu).smul (1 / 4))

lemma balayageP_heatAdm {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    HeatAdm (balayageP ε u) :=
  boxAvg_heatAdm (half_pos hε) (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hu))

lemma axialJumpX_nonneg {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ axialJumpX ε u x :=
  integral_nonneg fun s => mul_nonneg (jumpKernel_nonneg hε s) (add_nonneg (hu _) (hu _))

lemma axialJumpY_nonneg {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ axialJumpY ε u x :=
  axialJumpX_nonneg hε (fun p => hu (p.2, p.1)) (x.2, x.1)

lemma markovM_nonneg {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ markovM ε u x := by
  unfold markovM
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hu x))
    (mul_nonneg (by norm_num) (axialJumpX_nonneg hε hu x)))
    (mul_nonneg (by norm_num) (axialJumpY_nonneg hε hu x))

lemma balayageP_nonneg {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) :
    0 ≤ balayageP ε u x :=
  boxAvg_nonneg (half_pos hε) (markovM_nonneg hε (boxAvg_nonneg (half_pos hε) hu)) x

private lemma axialJumpX_integrable_at {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u)
    (x : ℝ × ℝ) :
    Integrable (fun s => jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))) volume := by
  have ⟨hc, _, M, _, hM⟩ := hu
  refine ((jumpKernel_integrable hε).mul_const (2 * M)).mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
  · exact (jumpKernel_measurable ε).aestronglyMeasurable.mul
      ((hc.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
        (hc.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by linarith [hM (x.1 + s, x.2), hM (x.1 - s, x.2)]))
      (jumpKernel_nonneg hε s)

lemma axialJumpX_mono {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (huv : ∀ x, u x ≤ v x) (x : ℝ × ℝ) : axialJumpX ε u x ≤ axialJumpX ε v x :=
  integral_mono (axialJumpX_integrable_at hε hu x) (axialJumpX_integrable_at hε hv x) fun s =>
    mul_le_mul_of_nonneg_left (add_le_add (huv _) (huv _)) (jumpKernel_nonneg hε s)

lemma markovM_mono {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (huv : ∀ x, u x ≤ v x) (x : ℝ × ℝ) : markovM ε u x ≤ markovM ε v x := by
  unfold markovM
  have hx := axialJumpX_mono hε hu hv huv x
  have hy : axialJumpY ε u x ≤ axialJumpY ε v x :=
    axialJumpX_mono hε hu.swap hv.swap (fun p => huv (p.2, p.1)) (x.2, x.1)
  linarith [huv x]

lemma balayageP_mono {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (huv : ∀ x, u x ≤ v x) (x : ℝ × ℝ) : balayageP ε u x ≤ balayageP ε v x :=
  boxAvg_mono (half_pos hε)
    (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hu))
    (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hv))
    (markovM_mono hε (boxAvg_heatAdm (half_pos hε) hu) (boxAvg_heatAdm (half_pos hε) hv)
      (boxAvg_mono (half_pos hε) hu hv huv)) x

lemma axialJumpX_shift (ε : ℝ) (u : ℝ × ℝ → ℝ) (h x : ℝ × ℝ) :
    axialJumpX ε (fun y => u (y + h)) x = axialJumpX ε u (x + h) := by
  simp only [axialJumpX]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine congrArg (jumpKernel ε s * ·) (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg u (Prod.ext (by change x.1 + s + h.1 = x.1 + h.1 + s; ring) rfl)
  · exact congrArg u (Prod.ext (by change x.1 - s + h.1 = x.1 + h.1 - s; ring) rfl)

lemma axialJumpY_shift (ε : ℝ) (u : ℝ × ℝ → ℝ) (h x : ℝ × ℝ) :
    axialJumpY ε (fun y => u (y + h)) x = axialJumpY ε u (x + h) :=
  axialJumpX_shift ε (fun p => u (p.2, p.1)) (h.2, h.1) (x.2, x.1)

lemma markovM_shift (ε : ℝ) (u : ℝ × ℝ → ℝ) (h x : ℝ × ℝ) :
    markovM ε (fun y => u (y + h)) x = markovM ε u (x + h) := by
  simp only [markovM, axialJumpX_shift, axialJumpY_shift]

lemma balayageP_shift (ε : ℝ) (u : ℝ × ℝ → ℝ) (h x : ℝ × ℝ) :
    balayageP ε (fun y => u (y + h)) x = balayageP ε u (x + h) := by
  unfold balayageP
  have h1 : boxAvg (ε / 2) (fun y => u (y + h)) = fun y => boxAvg (ε / 2) u (y + h) := by
    ext y; exact boxAvg_shift (ε / 2) u h y
  rw [h1]
  have h2 : markovM ε (fun y => boxAvg (ε / 2) u (y + h)) = fun y => markovM ε (boxAvg (ε / 2) u) (y + h) := by
    ext y; exact markovM_shift ε (boxAvg (ε / 2) u) h y
  rw [h2, boxAvg_shift]


lemma integral_axialJumpX {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, axialJumpX ε u x = ∫ x : ℝ × ℝ, u x := by
  have hp : Integrable
      (fun p : (ℝ × ℝ) × ℝ => jumpKernel ε p.2 * (u (p.1.1 + p.2, p.1.2) + u (p.1.1 - p.2, p.1.2)))
      (volume.prod volume) := (jump_prod_integrable hε hu).swap
  simp_rw [axialJumpX]
  rw [integral_integral_swap hp]
  have hinner : ∀ s : ℝ, ∫ x : ℝ × ℝ, jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2)) =
      jumpKernel ε s * (2 * ∫ x : ℝ × ℝ, u x) := fun s => by
    rw [integral_const_mul, integral_add (HeatAdm.shiftX hu s).2.1 (HeatAdm.shiftNegX hu s).2.1,
      integral_shift_x_eq s, integral_shift_neg_x_eq s]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_mul_const, jumpKernel_integral hε]
  ring

lemma integral_axialJumpY {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, axialJumpY ε u x = ∫ x : ℝ × ℝ, u x := by
  unfold axialJumpY
  rw [integral_swap_eq (f := fun p => axialJumpX ε (fun q => u (q.2, q.1)) p),
    integral_axialJumpX hε hu.swap, integral_swap_eq (f := u)]

lemma integral_markovM {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, markovM ε u x = ∫ x : ℝ × ℝ, u x := by
  have h1 : Integrable (fun x => (1 / 2) * u x) volume := hu.2.1.const_mul _
  have h2 : Integrable (fun x => (1 / 4) * axialJumpX ε u x) volume := (axialJumpX_heatAdm hε hu).2.1.const_mul _
  have h3 : Integrable (fun x => (1 / 4) * axialJumpY ε u x) volume := (axialJumpY_heatAdm hε hu).2.1.const_mul _
  have h12 : Integrable (fun x => (1 / 2) * u x + (1 / 4) * axialJumpX ε u x) volume := h1.add h2
  change ∫ x, (1 / 2) * u x + (1 / 4) * axialJumpX ε u x + (1 / 4) * axialJumpY ε u x = _
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_axialJumpX hε hu, integral_axialJumpY hε hu]
  ring

lemma integral_balayageP {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, balayageP ε u x = ∫ x : ℝ × ℝ, u x := by
  unfold balayageP
  rw [integral_boxAvg (half_pos hε) (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hu)),
    integral_markovM hε (boxAvg_heatAdm (half_pos hε) hu), integral_boxAvg (half_pos hε) hu]

lemma balayageP_l1_le {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, |balayageP ε u x| ≤ ∫ x : ℝ × ℝ, |u x| := by
  have h1 : ∀ x, |balayageP ε u x| ≤ balayageP ε (fun y => |u y|) x := fun x => by
    have hp := balayageP_mono hε hu hu.abs (fun y => le_abs_self (u y)) x
    have hn : -balayageP ε u x ≤ balayageP ε (fun y => |u y|) x := by
      have hneg := balayageP_mono hε (hu.smul (-1)) hu.abs (fun y => by simp [neg_le_abs]) x
      have hm1 : ∀ (r : ℝ) (w : ℝ × ℝ → ℝ) (y : ℝ × ℝ), boxAvg r (fun z => -w z) y = -boxAvg r w y := by
        intro r w y; simp only [boxAvg, integral_neg, mul_neg]
      have hm2 : ∀ (w : ℝ × ℝ → ℝ) (y : ℝ × ℝ), markovM ε (fun z => -w z) y = -markovM ε w y := by
        intro w y
        have hx : axialJumpX ε (fun z => -w z) y = -axialJumpX ε w y := by
          simp only [axialJumpX, show ∀ s, jumpKernel ε s * (-w (y.1 + s, y.2) + -w (y.1 - s, y.2)) =
            -(jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))) by intro s; ring, integral_neg]
        have hy : axialJumpY ε (fun z => -w z) y = -axialJumpY ε w y := by
          simp only [axialJumpY, axialJumpX,
            show ∀ s, jumpKernel ε s * (-w (y.1, y.2 + s) + -w (y.1, y.2 - s)) =
              -(jumpKernel ε s * (w (y.1, y.2 + s) + w (y.1, y.2 - s))) by intro s; ring, integral_neg]
        simp only [markovM, hx, hy]; ring
      have heq : balayageP ε (fun y => (-1 : ℝ) * u y) x = -balayageP ε u x := by
        unfold balayageP
        simp only [neg_one_mul]
        rw [show boxAvg (ε / 2) (fun y => -u y) = fun y => -boxAvg (ε / 2) u y from funext (hm1 _ _),
          show markovM ε (fun y => -boxAvg (ε / 2) u y) = fun y => -markovM ε (boxAvg (ε / 2) u) y from
            funext (hm2 _), hm1]
      linarith
    exact abs_le.mpr ⟨by linarith, hp⟩
  exact (integral_mono (balayageP_heatAdm hε hu).abs.2.1 (balayageP_heatAdm hε hu.abs).2.1 h1).trans_eq
    (integral_balayageP hε hu.abs)

lemma integral_mul_axialJumpX {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ}
    (hu : HeatAdm u) (hv : HeatAdm v) :
    ∫ x : ℝ × ℝ, u x * axialJumpX ε v x = ∫ x : ℝ × ℝ, axialJumpX ε u x * v x := by
  have hp1 : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      u p.1 * (jumpKernel ε p.2 * (v (p.1.1 + p.2, p.1.2) + v (p.1.1 - p.2, p.1.2)))) (volume.prod volume) :=
    (jump_prod_mul_sum_integrable hε hu hv).swap
  have hp2 : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      v p.1 * (jumpKernel ε p.2 * (u (p.1.1 + p.2, p.1.2) + u (p.1.1 - p.2, p.1.2)))) (volume.prod volume) :=
    (jump_prod_mul_sum_integrable hε hv hu).swap
  have h1 : ∫ x : ℝ × ℝ, u x * axialJumpX ε v x =
      ∫ s : ℝ, jumpKernel ε s *
        ((∫ x : ℝ × ℝ, u x * v (x.1 + s, x.2)) + (∫ x : ℝ × ℝ, u x * v (x.1 - s, x.2))) := by
    rw [show (fun x => u x * axialJumpX ε v x) = fun x =>
        ∫ s, u x * (jumpKernel ε s * (v (x.1 + s, x.2) + v (x.1 - s, x.2))) by
      ext x; simp only [axialJumpX, ← integral_const_mul]]
    rw [integral_integral_swap hp1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have heq : ∀ x : ℝ × ℝ, u x * (jumpKernel ε s * (v (x.1 + s, x.2) + v (x.1 - s, x.2))) =
        jumpKernel ε s * (u x * v (x.1 + s, x.2) + u x * v (x.1 - s, x.2)) := fun x => by ring
    simp_rw [heq, integral_const_mul]
    rw [integral_add (hu.mul (HeatAdm.shiftX hv s)).2.1 (hu.mul (HeatAdm.shiftNegX hv s)).2.1]
  have h2 : ∫ x : ℝ × ℝ, axialJumpX ε u x * v x =
      ∫ s : ℝ, jumpKernel ε s *
        ((∫ x : ℝ × ℝ, v x * u (x.1 + s, x.2)) + (∫ x : ℝ × ℝ, v x * u (x.1 - s, x.2))) := by
    rw [show (fun x => axialJumpX ε u x * v x) = fun x =>
        ∫ s, v x * (jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))) by
      ext x; rw [mul_comm]; simp only [axialJumpX, ← integral_const_mul]]
    rw [integral_integral_swap hp2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have heq : ∀ x : ℝ × ℝ, v x * (jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))) =
        jumpKernel ε s * (v x * u (x.1 + s, x.2) + v x * u (x.1 - s, x.2)) := fun x => by ring
    simp_rw [heq, integral_const_mul]
    rw [integral_add (hv.mul (HeatAdm.shiftX hu s)).2.1 (hv.mul (HeatAdm.shiftNegX hu s)).2.1]
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  congr 1
  have ha : ∫ x : ℝ × ℝ, u x * v (x.1 + s, x.2) = ∫ x : ℝ × ℝ, v x * u (x.1 - s, x.2) := by
    rw [← integral_shift_neg_x_eq (f := fun x => u x * v (x.1 + s, x.2)) s]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
  have hb : ∫ x : ℝ × ℝ, u x * v (x.1 - s, x.2) = ∫ x : ℝ × ℝ, v x * u (x.1 + s, x.2) := by
    rw [← integral_shift_x_eq (f := fun x => u x * v (x.1 - s, x.2)) s]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
  rw [ha, hb, add_comm]

lemma integral_mul_axialJumpY {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ}
    (hu : HeatAdm u) (hv : HeatAdm v) :
    ∫ x : ℝ × ℝ, u x * axialJumpY ε v x = ∫ x : ℝ × ℝ, axialJumpY ε u x * v x := by
  unfold axialJumpY
  rw [← integral_swap_eq (f := fun x => u x * axialJumpX ε (fun q => v (q.2, q.1)) (x.2, x.1)),
    ← integral_swap_eq (f := fun x => axialJumpX ε (fun q => u (q.2, q.1)) (x.2, x.1) * v x)]
  exact integral_mul_axialJumpX hε hu.swap hv.swap

lemma integral_mul_markovM {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ}
    (hu : HeatAdm u) (hv : HeatAdm v) :
    ∫ x : ℝ × ℝ, u x * markovM ε v x = ∫ x : ℝ × ℝ, markovM ε u x * v x := by
  have hfx : (fun x => u x * markovM ε v x) = fun x =>
      (1 / 2) * (u x * v x) + (1 / 4) * (u x * axialJumpX ε v x) + (1 / 4) * (u x * axialJumpY ε v x) := by
    ext x; unfold markovM; ring
  have hfy : (fun x => markovM ε u x * v x) = fun x =>
      (1 / 2) * (u x * v x) + (1 / 4) * (axialJumpX ε u x * v x) + (1 / 4) * (axialJumpY ε u x * v x) := by
    ext x; unfold markovM; ring
  have i1 : Integrable (fun x => (1 / 2) * (u x * v x)) volume := (hu.mul hv).2.1.const_mul _
  have i2 : Integrable (fun x => (1 / 4) * (u x * axialJumpX ε v x)) volume :=
    (hu.mul (axialJumpX_heatAdm hε hv)).2.1.const_mul _
  have i3 : Integrable (fun x => (1 / 4) * (u x * axialJumpY ε v x)) volume :=
    (hu.mul (axialJumpY_heatAdm hε hv)).2.1.const_mul _
  have j2 : Integrable (fun x => (1 / 4) * (axialJumpX ε u x * v x)) volume :=
    ((axialJumpX_heatAdm hε hu).mul hv).2.1.const_mul _
  have j3 : Integrable (fun x => (1 / 4) * (axialJumpY ε u x * v x)) volume :=
    ((axialJumpY_heatAdm hε hu).mul hv).2.1.const_mul _
  have i12 : Integrable (fun x => (1 / 2) * (u x * v x) + (1 / 4) * (u x * axialJumpX ε v x)) volume :=
    i1.add i2
  have j12 : Integrable (fun x => (1 / 2) * (u x * v x) + (1 / 4) * (axialJumpX ε u x * v x)) volume :=
    i1.add j2
  rw [hfx, hfy,
    integral_add i12 i3, integral_add i1 i2,
    integral_add j12 j3, integral_add i1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_mul_axialJumpX hε hu hv, integral_mul_axialJumpY hε hu hv]

lemma integral_mul_balayageP {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ}
    (hu : HeatAdm u) (hv : HeatAdm v) :
    ∫ x : ℝ × ℝ, u x * balayageP ε v x = ∫ x : ℝ × ℝ, balayageP ε u x * v x := by
  unfold balayageP
  rw [integral_mul_boxAvg (half_pos hε) hu (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hv)),
    integral_mul_markovM hε (boxAvg_heatAdm (half_pos hε) hu) (boxAvg_heatAdm (half_pos hε) hv),
    integral_mul_boxAvg (half_pos hε) (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hu)) hv]

end C47aHardyLittlewoodUB
