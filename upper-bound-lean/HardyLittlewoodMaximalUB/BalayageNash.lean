module

public import HardyLittlewoodMaximalUB.BalayageEnergy


@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def nashConst : ℝ := 32 * 4 ^ alphaVal

lemma nashConst_pos : 0 < nashConst := by unfold nashConst; positivity

private lemma axialDispX_le_four_sq (u : ℝ × ℝ → ℝ) (hu : HeatAdm u) (h : ℝ) :
    axialDispX u h ≤ 4 * ∫ x : ℝ × ℝ, u x ^ 2 := by
  have hx := HeatAdm.shiftX hu h
  have h1 : Integrable (fun x : ℝ × ℝ => 2 * u (x.1 + h, x.2) ^ 2 + 2 * u x ^ 2) volume :=
    (hx.sq.2.1.const_mul 2).add (hu.sq.2.1.const_mul 2)
  have h0 : Integrable (fun x : ℝ × ℝ => (u (x.1 + h, x.2) - u x) ^ 2) volume :=
    (hx.sub hu).sq.2.1
  calc axialDispX u h
      ≤ ∫ x : ℝ × ℝ, (2 * u (x.1 + h, x.2) ^ 2 + 2 * u x ^ 2) :=
        integral_mono h0 h1 fun x => by nlinarith [sq_nonneg (u (x.1 + h, x.2) + u x)]
    _ = (2 * ∫ x : ℝ × ℝ, u (x.1 + h, x.2) ^ 2) + 2 * ∫ x : ℝ × ℝ, u x ^ 2 := by
        rw [integral_add (hx.sq.2.1.const_mul 2) (hu.sq.2.1.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ = 4 * ∫ x : ℝ × ℝ, u x ^ 2 := by
        rw [integral_shift_x_eq (f := fun x => u x ^ 2) h]; ring

private lemma axialDispX_integrableOn_Ioo (a b : ℝ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    Integrable (axialDispX u) (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hm : AEStronglyMeasurable
      (fun p : ℝ × (ℝ × ℝ) => (u (p.2.1 + p.1, p.2.2) - u p.2) ^ 2)
      ((volume.restrict (Ioo a b)).prod volume) :=
    (((hu.1.comp (((continuous_fst.comp continuous_snd).add continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))).sub (hu.1.comp continuous_snd)).pow 2).aestronglyMeasurable
  have hp : Integrable (fun p : ℝ × (ℝ × ℝ) => (u (p.2.1 + p.1, p.2.2) - u p.2) ^ 2)
      ((volume.restrict (Ioo a b)).prod volume) := by
    rw [integrable_prod_iff hm]
    refine ⟨Filter.Eventually.of_forall fun s => ((HeatAdm.shiftX hu s).sub hu).sq.2.1, ?_⟩
    refine (integrable_const (4 * ∫ x : ℝ × ℝ, u x ^ 2)).mono'
      (AEStronglyMeasurable.integral_prod_right' hm.norm)
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [Real.norm_eq_abs]
    have hnn : ∀ y : ℝ × ℝ, |(u (y.1 + s, y.2) - u y) ^ 2| = (u (y.1 + s, y.2) - u y) ^ 2 :=
      fun _ => abs_of_nonneg (sq_nonneg _)
    simp_rw [hnn]
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact axialDispX_le_four_sq u hu s
  exact hp.integral_prod_left

private lemma axialDispX_Ioo_le_dirEnergyX {ε r a b : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (ha : ε ≤ a) (hb : b ≤ 4 * r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ s in Ioo a b, axialDispX u s ≤
      (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) * dirEnergyX ε u := by
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have hc_nonneg : 0 ≤ (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) := by positivity
  have hdisp_int : Integrable (fun s => jumpKernel ε s * axialDispX u s) volume :=
    (jump_prod_disp_integrable hε hu).integral_prod_left.congr
      (Filter.Eventually.of_forall fun s => by dsimp [axialDispX]; rw [integral_const_mul])
  have hsub : Integrable (fun s => jumpKernel ε s * axialDispX u s) (volume.restrict (Ioo a b)) :=
    hdisp_int.integrableOn
  have hrhs_int : Integrable
      (fun s => (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) *
        (jumpKernel ε s * axialDispX u s))
      (volume.restrict (Ioo a b)) := hsub.const_mul _
  have hmono : ∫ s in Ioo a b, axialDispX u s ≤
      ∫ s in Ioo a b, (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) *
        (jumpKernel ε s * axialDispX u s) := by
    refine setIntegral_mono_on (axialDispX_integrableOn_Ioo a b hu) hrhs_int
      measurableSet_Ioo fun s hs => ?_
    have hs_gt : ε < s := lt_of_le_of_lt ha hs.1
    have hs_lt : s ≤ 4 * r := (le_of_lt hs.2).trans hb
    have hs_pos : 0 < s := lt_of_lt_of_le hε hs_gt.le
    have hw : (4 * r) ^ (-1 - alphaVal) ≤ jumpWeight ε s := by
      unfold jumpWeight; rw [ite_eq_left hs_gt]
      exact Real.rpow_le_rpow_of_nonpos hs_pos hs_lt (by linarith)
    have hrp : (4 * r) ^ (1 + alphaVal) * (4 * r) ^ (-1 - alphaVal) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 4 * r), show 1 + alphaVal + (-1 - alphaVal) = 0 by ring,
        Real.rpow_zero]
    have hk : 1 ≤ (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) * jumpKernel ε s := by
      unfold jumpKernel
      have h1 : (2 / (alphaVal * ε ^ alphaVal)) * (alphaVal * ε ^ alphaVal / 2) *
          ((4 * r) ^ (1 + alphaVal) * (4 * r) ^ (-1 - alphaVal)) = 1 := by
        rw [hrp, mul_one]; field_simp [ha_pos.ne', hε.ne']
      calc (1 : ℝ)
          = (2 / (alphaVal * ε ^ alphaVal)) * (alphaVal * ε ^ alphaVal / 2) *
              ((4 * r) ^ (1 + alphaVal) * (4 * r) ^ (-1 - alphaVal)) := h1.symm
        _ ≤ (2 / (alphaVal * ε ^ alphaVal)) * (alphaVal * ε ^ alphaVal / 2) *
              ((4 * r) ^ (1 + alphaVal) * jumpWeight ε s) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
        _ = (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) *
              ((alphaVal * ε ^ alphaVal / 2) * jumpWeight ε s) := by ring
    calc axialDispX u s
        = 1 * axialDispX u s := (one_mul _).symm
      _ ≤ ((2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) * jumpKernel ε s) * axialDispX u s :=
          mul_le_mul_of_nonneg_right hk (axialDispX_nonneg u s)
      _ = _ := by ring
  calc ∫ s in Ioo a b, axialDispX u s
      ≤ ∫ s in Ioo a b, (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) *
          (jumpKernel ε s * axialDispX u s) := hmono
    _ = (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) *
          ∫ s in Ioo a b, jumpKernel ε s * axialDispX u s := integral_const_mul _ _
    _ ≤ (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) *
          ∫ s : ℝ, jumpKernel ε s * axialDispX u s :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hdisp_int
          (Filter.Eventually.of_forall fun s => mul_nonneg (jumpKernel_nonneg hε s) (axialDispX_nonneg u s)))
          hc_nonneg
    _ = (2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) * dirEnergyX ε u := by
        rw [dirEnergyX_eq_integral_axialDispX hε hu]

lemma axialDispX_two_hop_le {ε r t : ℝ} (hε : 0 < ε) (hr : ε ≤ r) (ht : |t| ≤ r)
    {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    axialDispX u t ≤ (32 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergyX ε u := by
  have hr_pos : 0 < r := lt_of_lt_of_le hε hr
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have : IsFiniteMeasure (volume.restrict (Ioo (2 * r) (3 * r))) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hvol_oo : volume.real (Ioo (2 * r) (3 * r)) = r := by
    rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hshift_eq : ∀ s : ℝ, ∫ x : ℝ × ℝ, (u (x.1 + s, x.2) - u (x.1 + t, x.2)) ^ 2 = axialDispX u (s - t) := by
    intro s
    rw [axialDispX, ← integral_shift_x_eq (f := fun x => (u (x.1 + (s - t), x.2) - u x) ^ 2) t]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only
      have hx1 : (x.1 + s, x.2) = (x.1 + t + (s - t), x.2) := Prod.ext (by ring) rfl
      rw [hx1])
  have hpt : ∀ s : ℝ, axialDispX u t ≤ 2 * axialDispX u s + 2 * axialDispX u (s - t) := fun s => by
    have i1 : Integrable (fun x : ℝ × ℝ => (u (x.1 + t, x.2) - u x) ^ 2) volume :=
      ((HeatAdm.shiftX hu t).sub hu).sq.2.1
    have i2 : Integrable (fun x : ℝ × ℝ => (u (x.1 + s, x.2) - u x) ^ 2) volume :=
      ((HeatAdm.shiftX hu s).sub hu).sq.2.1
    have i3 : Integrable (fun x : ℝ × ℝ => (u (x.1 + s, x.2) - u (x.1 + t, x.2)) ^ 2) volume :=
      ((HeatAdm.shiftX hu s).sub (HeatAdm.shiftX hu t)).sq.2.1
    have i23 : Integrable
        (fun x : ℝ × ℝ => 2 * (u (x.1 + s, x.2) - u x) ^ 2 + 2 * (u (x.1 + s, x.2) - u (x.1 + t, x.2)) ^ 2)
        volume := (i2.const_mul 2).add (i3.const_mul 2)
    have hsplit_int : axialDispX u t ≤
        (2 * ∫ x : ℝ × ℝ, (u (x.1 + s, x.2) - u x) ^ 2) +
          2 * ∫ x : ℝ × ℝ, (u (x.1 + s, x.2) - u (x.1 + t, x.2)) ^ 2 := by
      calc axialDispX u t
          ≤ ∫ x : ℝ × ℝ, (2 * (u (x.1 + s, x.2) - u x) ^ 2 +
              2 * (u (x.1 + s, x.2) - u (x.1 + t, x.2)) ^ 2) :=
            integral_mono i1 i23 fun x => by
              have hid : u (x.1 + t, x.2) - u x =
                  (u (x.1 + s, x.2) - u x) - (u (x.1 + s, x.2) - u (x.1 + t, x.2)) := by ring
              rw [hid]
              nlinarith [sq_nonneg ((u (x.1 + s, x.2) - u x) + (u (x.1 + s, x.2) - u (x.1 + t, x.2)))]
        _ = (2 * ∫ x : ℝ × ℝ, (u (x.1 + s, x.2) - u x) ^ 2) +
              2 * ∫ x : ℝ × ℝ, (u (x.1 + s, x.2) - u (x.1 + t, x.2)) ^ 2 := by
            rw [integral_add (i2.const_mul 2) (i3.const_mul 2), integral_const_mul, integral_const_mul]
    rw [hshift_eq s] at hsplit_int
    exact hsplit_int
  have hint_sub : Integrable (fun s => axialDispX u (s - t)) (volume.restrict (Ioo (2 * r) (3 * r))) := by
    have hs : IntegrableOn (axialDispX u) (Ioo (2 * r - t) (3 * r - t)) volume :=
      axialDispX_integrableOn_Ioo (2 * r - t) (3 * r - t) hu
    change IntegrableOn (fun s => axialDispX u (s - t)) (Ioo (2 * r) (3 * r)) volume
    rw [← integrable_indicator_iff measurableSet_Ioo] at hs ⊢
    have hiff : ∀ s : ℝ, (2 * r < s ∧ s < 3 * r) ↔ (2 * r - t < s - t ∧ s - t < 3 * r - t) :=
      fun s => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    have heq : (Ioo (2 * r) (3 * r)).indicator (fun y => axialDispX u (y - t)) =
        fun s => (Ioo (2 * r - t) (3 * r - t)).indicator (axialDispX u) (s - t) := by
      ext s; simp only [Set.indicator_apply, Set.mem_Ioo, hiff s]
    rw [heq]
    exact ((measurePreserving_sub_right (volume : Measure ℝ) t).integrable_comp_emb
      (Homeomorph.subRight t).measurableEmbedding).mpr hs
  have hsub_val : ∫ s in Ioo (2 * r) (3 * r), axialDispX u (s - t) =
      ∫ s in Ioo (2 * r - t) (3 * r - t), axialDispX u s := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun s => (Ioo (2 * r - t) (3 * r - t)).indicator (axialDispX u) s) t]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
      simp only [Set.indicator_apply, Set.mem_Ioo]
      have hiff : (2 * r < s ∧ s < 3 * r) ↔ (2 * r - t < s - t ∧ s - t < 3 * r - t) :=
        ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
      simp only [hiff])
  have havg : r * axialDispX u t ≤
      (2 * ∫ s in Ioo (2 * r) (3 * r), axialDispX u s) +
        2 * ∫ s in Ioo (2 * r - t) (3 * r - t), axialDispX u s := by
    have h1 := axialDispX_integrableOn_Ioo (2 * r) (3 * r) hu
    calc r * axialDispX u t
        = ∫ _ in Ioo (2 * r) (3 * r), axialDispX u t := by
          rw [setIntegral_const, hvol_oo, smul_eq_mul]
      _ ≤ ∫ s in Ioo (2 * r) (3 * r), (2 * axialDispX u s + 2 * axialDispX u (s - t)) :=
          integral_mono (integrable_const _) ((h1.const_mul 2).add (hint_sub.const_mul 2)) hpt
      _ = (2 * ∫ s in Ioo (2 * r) (3 * r), axialDispX u s) +
            2 * ∫ s in Ioo (2 * r) (3 * r), axialDispX u (s - t) := by
          rw [integral_add (h1.const_mul 2) (hint_sub.const_mul 2), integral_const_mul, integral_const_mul]
      _ = (2 * ∫ s in Ioo (2 * r) (3 * r), axialDispX u s) +
            2 * ∫ s in Ioo (2 * r - t) (3 * r - t), axialDispX u s := by rw [hsub_val]
  have ⟨ht1, ht2⟩ := abs_le.mp ht
  have hb1 := axialDispX_Ioo_le_dirEnergyX (a := 2 * r) (b := 3 * r) hε hr_pos (by linarith) (by linarith) hu
  have hb2 := axialDispX_Ioo_le_dirEnergyX (a := 2 * r - t) (b := 3 * r - t)
    hε hr_pos (by linarith) (by linarith) hu
  have hrp : (4 * r) ^ (1 + alphaVal) = 4 * r * (4 ^ alphaVal * r ^ alphaVal) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by positivity) hr_pos.le]
  calc axialDispX u t
      = r⁻¹ * (r * axialDispX u t) := by field_simp [hr_pos.ne']
    _ ≤ r⁻¹ * (2 * ((2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) * dirEnergyX ε u) +
          2 * ((2 / (alphaVal * ε ^ alphaVal)) * (4 * r) ^ (1 + alphaVal) * dirEnergyX ε u)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (32 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergyX ε u := by
        rw [hrp, Real.rpow_neg hε.le]; field_simp [hr_pos.ne', ha_pos.ne', hε.ne']; ring

lemma nash_balayageP_step {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, balayageP ε u x ^ 2 ≤
      (2 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |u y|) ^ 2 +
        nashConst * r ^ alphaVal *
          (((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, balayageP ε u x ^ 2) / tStep ε) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hε hr
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have hv := boxAvg_heatAdm (half_pos hε) hu
  set v := boxAvg (ε / 2) u
  have hp_le_v : ∫ x : ℝ × ℝ, balayageP ε u x ^ 2 ≤ ∫ x : ℝ × ℝ, v x ^ 2 := by
    calc ∫ x : ℝ × ℝ, balayageP ε u x ^ 2
        ≤ ∫ x : ℝ × ℝ, markovM ε v x ^ 2 := integral_sq_boxAvg_le (half_pos hε) (markovM_heatAdm hε hv)
      _ ≤ ∫ x : ℝ × ℝ, v x ^ 2 := by linarith [integral_sq_sub_markovM_ge hε hv, dirEnergy_nonneg hε v]
  have hvl1 : ∫ y : ℝ × ℝ, |v y| ≤ ∫ y : ℝ × ℝ, |u y| := by
    calc ∫ y : ℝ × ℝ, |boxAvg (ε / 2) u y|
        ≤ ∫ y : ℝ × ℝ, boxAvg (ε / 2) (fun z => |u z|) y := by
          refine integral_mono hv.abs.2.1 (boxAvg_heatAdm (half_pos hε) hu.abs).2.1 fun x => ?_
          rw [boxAvg, boxAvg, abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z => u (x + z)) (μ := volume.restrict (boxSet (ε / 2)))
      _ = ∫ y : ℝ × ℝ, |u y| := integral_boxAvg (half_pos hε) hu.abs
  have hbox_l2 : 2 * ∫ x : ℝ × ℝ, boxAvg r v x ^ 2 ≤ (2 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by
    have hb := boxAvg_heatAdm hr_pos hv
    have hl1_b : ∫ x : ℝ × ℝ, |boxAvg r v x| ≤ ∫ y : ℝ × ℝ, |u y| := by
      refine le_trans ?_ hvl1
      calc ∫ x : ℝ × ℝ, |boxAvg r v x|
          ≤ ∫ x : ℝ × ℝ, boxAvg r (fun y => |v y|) x := by
            refine integral_mono hb.abs.2.1 (boxAvg_heatAdm hr_pos hv.abs).2.1 fun x => ?_
            rw [boxAvg, boxAvg, abs_mul, abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z => v (x + z)) (μ := volume.restrict (boxSet r))
        _ = ∫ y : ℝ × ℝ, |v y| := integral_boxAvg hr_pos hv.abs
    have hsq_b : ∫ x : ℝ × ℝ, boxAvg r v x ^ 2 ≤ (4 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by
      calc ∫ x : ℝ × ℝ, boxAvg r v x ^ 2
          ≤ ∫ x : ℝ × ℝ, ((4 * r ^ 2)⁻¹ * ∫ y : ℝ × ℝ, |u y|) * |boxAvg r v x| := by
            refine integral_mono hb.sq.2.1 (hb.abs.2.1.const_mul _) fun x => ?_
            rw [pow_two, ← abs_mul_abs_self (boxAvg r v x)]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact (boxAvg_linf_le hr_pos hv x).trans (mul_le_mul_of_nonneg_left hvl1 (by positivity))
        _ = ((4 * r ^ 2)⁻¹ * ∫ y : ℝ × ℝ, |u y|) * ∫ x : ℝ × ℝ, |boxAvg r v x| := integral_const_mul _ _
        _ ≤ ((4 * r ^ 2)⁻¹ * ∫ y : ℝ × ℝ, |u y|) * ∫ y : ℝ × ℝ, |u y| :=
            mul_le_mul_of_nonneg_left hl1_b (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
        _ = (4 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by ring
    calc 2 * ∫ x : ℝ × ℝ, boxAvg r v x ^ 2
        ≤ 2 * ((4 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |u y|) ^ 2) := by linarith
      _ = (2 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by field_simp [hr_pos.ne']; ring
  have hdiff_l2 : 2 * ∫ x : ℝ × ℝ, (v x - boxAvg r v x) ^ 2 ≤
      (128 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergy ε v := by
    have := isFiniteMeasure_boxSet r
    have ⟨hcv, _, Mv, _, hMv⟩ := hv
    have hp_diff : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (v p.1 - v (p.1 + p.2)) ^ 2)
        (volume.prod (volume.restrict (boxSet r))) := by
      have hp1 := (boxAvg_prod_integrable_gen r hv hv).swap
      have hp2 := (boxAvg_prod_integrable r hv.sq).swap
      have hp0 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => v p.1 ^ 2)
          (volume.prod (volume.restrict (boxSet r))) :=
        hv.sq.2.1.mul_prod (integrable_const (1 : ℝ)) |>.congr (Filter.Eventually.of_forall fun p => by simp)
      exact ((hp0.add hp2).sub (hp1.const_mul 2)).congr (Filter.Eventually.of_forall fun p => by simp; ring)
    have hpt_x : ∀ x : ℝ × ℝ, (v x - boxAvg r v x) ^ 2 ≤
        (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, (v x - v (x + z)) ^ 2 := fun x => by
      have hf : Integrable (fun z => v x - v (x + z)) (volume.restrict (boxSet r)) :=
        (integrable_const (2 * Mv)).mono'
          (continuous_const.sub (hcv.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith [hMv x, hMv (x + z)]))
      have hf2 : Integrable (fun z => (v x - v (x + z)) ^ 2) (volume.restrict (boxSet r)) :=
        (integrable_const ((2 * Mv) ^ 2)).mono'
          (((continuous_const.sub (hcv.comp (continuous_const.add continuous_id))).pow 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hMv x, hMv (x + z)])) 2)
      have hcs := sq_integral_le_mul_integral_sq (volume.restrict (boxSet r)) hf hf2
      rw [volume_real_boxSet hr_pos.le] at hcs
      have hdiff_eq : v x - boxAvg r v x = (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, (v x - v (x + z)) := by
        have hvx : ∫ z in boxSet r, v (x + z) = (4 * r ^ 2) * boxAvg r v x := by
          rw [boxAvg]; field_simp [hr_pos.ne']
        have hi_xz : Integrable (fun z => v (x + z)) (volume.restrict (boxSet r)) :=
          (integrable_const Mv).mono' (hcv.comp (continuous_const.add continuous_id)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hMv (x + z))
        rw [integral_sub (integrable_const (v x)) hi_xz,
          setIntegral_const, volume_real_boxSet' hr_pos.le, smul_eq_mul, hvx]
        field_simp [hr_pos.ne']
      rw [hdiff_eq, mul_pow]
      have hp4 : 0 < 4 * r ^ 2 := by positivity
      calc ((4 * r ^ 2)⁻¹) ^ 2 * (∫ z in boxSet r, (v x - v (x + z))) ^ 2
          ≤ ((4 * r ^ 2)⁻¹) ^ 2 * ((4 * r ^ 2) * ∫ z in boxSet r, (v x - v (x + z)) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, (v x - v (x + z)) ^ 2 := by field_simp [hp4.ne']
    have hz_bound : ∀ z : ℝ × ℝ, z ∈ boxSet r →
        ∫ x : ℝ × ℝ, (v x - v (x + z)) ^ 2 ≤
          (64 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergy ε v := by
      intro z hz
      have hz1 : |z.1| ≤ r := abs_le.mpr ⟨hz.1.1, hz.1.2⟩
      have hz2 : |z.2| ≤ r := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
      have iA : Integrable (fun x : ℝ × ℝ => (v (x.1 + z.1, x.2) - v x) ^ 2) volume :=
        ((HeatAdm.shiftX hv z.1).sub hv).sq.2.1
      have iB : Integrable (fun x : ℝ × ℝ => (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)) ^ 2) volume :=
        ((hv.shift z).sub (HeatAdm.shiftX hv z.1)).sq.2.1
      have hsplit : ∫ x : ℝ × ℝ, (v x - v (x + z)) ^ 2 ≤
          (2 * axialDispX v z.1) +
            2 * ∫ x : ℝ × ℝ, (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)) ^ 2 := by
        calc ∫ x : ℝ × ℝ, (v x - v (x + z)) ^ 2
            ≤ ∫ x : ℝ × ℝ, (2 * (v (x.1 + z.1, x.2) - v x) ^ 2 +
                2 * (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)) ^ 2) :=
              integral_mono (hv.sub (hv.shift z)).sq.2.1 ((iA.const_mul 2).add (iB.const_mul 2)) fun x => by
                have hadd : v x - v (x + z) =
                    -(v (x.1 + z.1, x.2) - v x) - (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)) := by
                  change v x - v (x.1 + z.1, x.2 + z.2) = _; ring
                rw [hadd]
                nlinarith [sq_nonneg ((v (x.1 + z.1, x.2) - v x) -
                  (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)))]
          _ = (2 * axialDispX v z.1) +
                2 * ∫ x : ℝ × ℝ, (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)) ^ 2 := by
              rw [integral_add (iA.const_mul 2) (iB.const_mul 2), integral_const_mul, integral_const_mul]; rfl
      have hy_eq : ∫ x : ℝ × ℝ, (v (x.1 + z.1, x.2 + z.2) - v (x.1 + z.1, x.2)) ^ 2 =
          axialDispX (fun p => v (p.2, p.1)) z.2 := by
        rw [integral_shift_x_eq (f := fun x => (v (x.1, x.2 + z.2) - v x) ^ 2) z.1, axialDispX,
          ← integral_swap_eq (f := fun x => (v (x.1, x.2 + z.2) - v x) ^ 2)]
      rw [hy_eq] at hsplit
      have bx := axialDispX_two_hop_le hε hr hz1 hv
      have byy := axialDispX_two_hop_le hε hr hz2 hv.swap
      calc ∫ x : ℝ × ℝ, (v x - v (x + z)) ^ 2
          ≤ 2 * axialDispX v z.1 + 2 * axialDispX (fun p => v (p.2, p.1)) z.2 := hsplit
        _ ≤ 2 * ((32 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergyX ε v) +
              2 * ((32 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal *
                dirEnergyX ε (fun p => v (p.2, p.1))) := add_le_add (by linarith) (by linarith)
        _ = (64 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergy ε v := by
            unfold dirEnergy; ring
    calc 2 * ∫ x : ℝ × ℝ, (v x - boxAvg r v x) ^ 2
        ≤ 2 * ∫ x : ℝ × ℝ, (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, (v x - v (x + z)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (integral_mono (hv.sub (boxAvg_heatAdm hr_pos hv)).sq.2.1
              (hp_diff.integral_prod_left.const_mul _) hpt_x) (by norm_num)
      _ = 2 * ((4 * r ^ 2)⁻¹ * ∫ z in boxSet r, ∫ x : ℝ × ℝ, (v x - v (x + z)) ^ 2) := by
          rw [integral_const_mul, integral_integral_swap hp_diff]
      _ ≤ 2 * ((4 * r ^ 2)⁻¹ * ∫ _ in boxSet r,
            ((64 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergy ε v)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          exact integral_mono_ae hp_diff.integral_prod_right (integrable_const _)
            (ae_restrict_of_forall_mem (measurableSet_boxSet r) hz_bound)
      _ = (128 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergy ε v := by
          rw [setIntegral_const, volume_real_boxSet' hr_pos.le, smul_eq_mul]
          field_simp [hr_pos.ne']; ring
  have hv_split : ∫ x : ℝ × ℝ, v x ^ 2 ≤
      (2 * ∫ x : ℝ × ℝ, (v x - boxAvg r v x) ^ 2) + 2 * ∫ x : ℝ × ℝ, boxAvg r v x ^ 2 := by
    have hb := boxAvg_heatAdm hr_pos hv
    have hsum_v : Integrable (fun x : ℝ × ℝ => 2 * (v x - boxAvg r v x) ^ 2 + 2 * boxAvg r v x ^ 2) volume :=
      ((hv.sub hb).sq.2.1.const_mul 2).add (hb.sq.2.1.const_mul 2)
    calc ∫ x : ℝ × ℝ, v x ^ 2
        ≤ ∫ x : ℝ × ℝ, (2 * (v x - boxAvg r v x) ^ 2 + 2 * boxAvg r v x ^ 2) :=
          integral_mono hv.sq.2.1 hsum_v fun x => by
            nlinarith [sq_nonneg (v x - 2 * boxAvg r v x)]
      _ = (2 * ∫ x : ℝ × ℝ, (v x - boxAvg r v x) ^ 2) + 2 * ∫ x : ℝ × ℝ, boxAvg r v x ^ 2 := by
          rw [integral_add ((hv.sub hb).sq.2.1.const_mul 2) (hb.sq.2.1.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hdiss := integral_sq_sub_balayageP_ge hε hu
  have ht_id : (128 * 4 ^ alphaVal / alphaVal) * ε ^ (-alphaVal) * r ^ alphaVal * dirEnergy ε v =
      nashConst * r ^ alphaVal * ((dirEnergy ε v / 4) / tStep ε) := by
    unfold nashConst tStep
    rw [Real.rpow_neg hε.le]
    field_simp [ha_pos.ne', hε.ne']
    ring
  have hest : nashConst * r ^ alphaVal * ((dirEnergy ε v / 4) / tStep ε) ≤
      nashConst * r ^ alphaVal * (((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, balayageP ε u x ^ 2) / tStep ε) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) (tStep_pos hε).le)
      (mul_nonneg nashConst_pos.le (Real.rpow_nonneg hr_pos.le _))
  linarith

end C47aHardyLittlewoodUB
