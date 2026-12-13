module

public import HardyLittlewoodMaximalUB.BalayageConvergence


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma axialJumpX_tail_l1 {R H ε : ℝ} (_hR : 0 ≤ R) (hH : 0 ≤ H) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ψ : ℝ × ℝ → ℝ} (hψ : HeatAdm ψ) (hzero : ∀ x ∉ boxSet R, ψ x = 0)
    (hd2 : ∀ x v : ℝ × ℝ, |ψ (x + v) + ψ (x - v) - 2 * ψ x| ≤ 2 * H * ‖v‖ ^ 2) :
    ∫ x : ℝ × ℝ, (if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x) / tStep ε| else 0) ≤
      ((2 * (R + 1) * H) * ∫ x : ℝ × ℝ,
        (if |x.2| ≤ R + 1 ∧ R + 3 < |x.1| then (|x.1| - (R + 1)) ^ (-1 - alphaVal) else 0)) * ε ^ 2 := by
  classical
  let strip : ℝ × ℝ → ℝ := fun x =>
    if |x.2| ≤ R + 1 ∧ R + 3 < |x.1| then (|x.1| - (R + 1)) ^ (-1 - alphaVal) else 0
  have hstrip_int : Integrable strip volume := strip_inv_rpow_integrable (R + 1) (R + 1) (R + 3)
    (by linarith) (by linarith) (by linarith)
  have hM_adm := markovM_heatAdm hε hψ
  have hDiff_int : Integrable (fun x =>
      |(boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x) / tStep ε|) volume :=
    ((((boxAvg_heatAdm (half_pos hε) hM_adm).sub hM_adm).smul (tStep ε)⁻¹).abs.2.1).congr
      (Filter.Eventually.of_forall fun x => by simp [div_eq_inv_mul])
  have hLhs_int : Integrable (fun x : ℝ × ℝ =>
      if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x) / tStep ε| else 0) volume := by
    have hm : MeasurableSet {x : ℝ × ℝ | R + 3 < |x.1|} :=
      measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable
    exact ((integrable_indicator_iff hm).mpr hDiff_int.integrableOn).congr
      (Filter.Eventually.of_forall fun x => by simp [Set.indicator_apply])
  have hpt : ∀ x : ℝ × ℝ,
      (if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x) / tStep ε| else 0) ≤
        ((2 * (R + 1) * H) * ε ^ 2) * strip x := fun x => by
    dsimp only [strip]
    by_cases hx1 : R + 3 < |x.1|
    · simp only [hx1, ↓reduceIte]
      have hM_onlyX : ∀ y : ℝ × ℝ, R + 2 < |y.1| → markovM ε ψ y = (1 / 4) * axialJumpX ε ψ y := fun y hy1 => by
        have hp0 : ψ y = 0 := hzero y fun hm => by linarith [abs_le.mpr hm.1]
        have hy0 : axialJumpY ε ψ y = 0 := integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => by
          have h1 : ψ (y.1, y.2 + s) = 0 := hzero _ fun hm => by linarith [abs_le.mpr hm.1]
          have h2 : ψ (y.1, y.2 - s) = 0 := hzero _ fun hm => by linarith [abs_le.mpr hm.1]
          dsimp; rw [h1, h2, add_zero, mul_zero])
        unfold markovM; rw [hp0, hy0]; ring
      have axX_zero_y : ∀ y : ℝ × ℝ, R < |y.2| → axialJumpX ε ψ y = 0 := fun y hy =>
        integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => by
          have h1 : ψ (y.1 + s, y.2) = 0 := hzero _ fun hm => by linarith [abs_le.mpr hm.2]
          have h2 : ψ (y.1 - s, y.2) = 0 := hzero _ fun hm => by linarith [abs_le.mpr hm.2]
          dsimp; rw [h1, h2, add_zero, mul_zero])
      rcases lt_or_ge (R + 1) |x.2| with hy2 | hy2
      · have hx0 : markovM ε ψ x = 0 := by rw [hM_onlyX x (by linarith), axX_zero_y x (by linarith), mul_zero]
        have hbx0 : boxAvg (ε / 2) (markovM ε ψ) x = 0 := by
          unfold boxAvg
          have hz : ∫ z in boxSet (ε / 2), markovM ε ψ (x + z) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
              have hxz1 : R + 2 < |(x + z).1| := by
                change R + 2 < |x.1 + z.1|
                linarith [abs_sub_abs_le_abs_add x.1 z.1, abs_le.mpr hz.1]
              have hxz2 : R < |(x + z).2| := by
                change R < |x.2 + z.2|
                linarith [abs_sub_abs_le_abs_add x.2 z.2, abs_le.mpr hz.2]
              rw [hM_onlyX (x + z) hxz1, axX_zero_y (x + z) hxz2, mul_zero]
          rw [hz, mul_zero]
        rw [hbx0, hx0, sub_self, zero_div, abs_zero]
        split_ifs with hs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hH) (sq_nonneg ε))
            (Real.rpow_nonneg (by linarith [hs.2]) _)
        · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hH) (sq_nonneg ε)) le_rfl
      · simp only [hy2, and_self, ↓reduceIte]
        have hxR1 : 0 < |x.1| - (R + 1) := by linarith
        have hsym := boxAvg_sub_eq_symm (half_pos hε) hM_adm x
        have : IsFiniteMeasure (volume.restrict (boxSet (ε / 2))) := isFiniteMeasure_boxSet (ε / 2)
        obtain ⟨Mm, _, hMmb⟩ := hM_adm.2.2
        have hint_z : Integrable (fun z => markovM ε ψ (x + z) + markovM ε ψ (x - z) - 2 * markovM ε ψ x)
            (volume.restrict (boxSet (ε / 2))) :=
          ((integrable_const (4 * Mm)).mono'
            (((hM_adm.1.comp (continuous_const.add continuous_id)).add
              (hM_adm.1.comp (continuous_const.sub continuous_id))).sub continuous_const).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs]
              have h2m : |2 * markovM ε ψ x| ≤ 2 * Mm := by
                rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hMmb x]
              exact (abs_sub _ _).trans (by linarith [(abs_add_le _ _).trans (add_le_add (hMmb (x + z)) (hMmb (x - z)))])))
        let stripCoef : ℝ := 2 * (R + 1) * H * ε ^ 2 * (|x.1| - (R + 1)) ^ (-1 - alphaVal)
        have hpt_z : ∀ z ∈ boxSet (ε / 2),
            ‖markovM ε ψ (x + z) + markovM ε ψ (x - z) - 2 * markovM ε ψ x‖ ≤
              (alphaVal * ε ^ alphaVal / 8) * stripCoef := fun z hz => by
          rw [Real.norm_eq_abs]
          have hxp1 : R + 2 < |(x + z).1| := by
            change R + 2 < |x.1 + z.1|; linarith [abs_sub_abs_le_abs_add x.1 z.1, abs_le.mpr hz.1]
          have hxm1 : R + 2 < |(x - z).1| := by
            change R + 2 < |x.1 - z.1|; linarith [abs_sub_abs_le_abs_sub x.1 z.1, abs_le.mpr hz.1]
          rw [hM_onlyX (x + z) hxp1, hM_onlyX (x - z) hxm1, hM_onlyX x (by linarith),
            show (1 / 4) * axialJumpX ε ψ (x + z) + (1 / 4) * axialJumpX ε ψ (x - z) -
              2 * ((1 / 4) * axialJumpX ε ψ x) =
              (1 / 4) * (axialJumpX ε ψ (x + z) + axialJumpX ε ψ (x - z) - 2 * axialJumpX ε ψ x) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          obtain ⟨hax_eq, hi_tot⟩ := axDiff_eq hε hψ x z
          let bndS : ℝ → ℝ := (Set.Icc (|x.1| - (R + 1)) (|x.1| + (R + 1))).indicator
            (fun _ => (alphaVal * ε ^ alphaVal / 2) * (|x.1| - (R + 1)) ^ (-1 - alphaVal) * (H * ε ^ 2))
          have hbi : Integrable bndS volume := (integrable_indicator_iff measurableSet_Icc).mpr
            ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
          have hzn : ‖z‖ ≤ ε / 2 := by rw [Prod.norm_def]; exact max_le (abs_le.mpr hz.1) (abs_le.mpr hz.2)
          have hpt_s : ∀ s : ℝ, ‖axDiff ε ψ x z s‖ ≤ bndS s := fun s => by
            rw [Real.norm_eq_abs]; dsimp only [axDiff, bndS]
            by_cases hs : ε < s
            · by_cases hmem : s ∈ Set.Icc (|x.1| - (R + 1)) (|x.1| + (R + 1))
              · rw [Set.indicator_of_mem hmem, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
                have hs_pos : 0 < s := lt_trans hε hs
                have hpow := Real.rpow_le_rpow hxR1.le hmem.1 (by have := alphaVal_pos; positivity : 0 ≤ 1 + alphaVal)
                have hjk : jumpKernel ε s ≤ (alphaVal * ε ^ alphaVal / 2) * (|x.1| - (R + 1)) ^ (-1 - alphaVal) := by
                  simp only [jumpKernel, jumpWeight, hs, ↓reduceIte,
                    show (-1 - alphaVal : ℝ) = -(1 + alphaVal) by ring,
                    Real.rpow_neg hs_pos.le, Real.rpow_neg hxR1.le]
                  exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hxR1 (1 + alphaVal)) hpow)
                    (by have := alphaVal_pos; positivity)
                have hd_pair : ∀ w : ℝ, |ψ (w + z.1, x.2 + z.2) + ψ (w - z.1, x.2 - z.2) - 2 * ψ (w, x.2)| ≤
                    (H / 2) * ε ^ 2 := fun w => by
                  have h1 := hd2 (w, x.2) z
                  rw [show (w, x.2) + z = (w + z.1, x.2 + z.2) from Prod.ext rfl rfl,
                    show (w, x.2) - z = (w - z.1, x.2 - z.2) from Prod.ext rfl rfl] at h1
                  calc _ ≤ 2 * H * ‖z‖ ^ 2 := h1
                    _ ≤ 2 * H * (ε / 2) ^ 2 := by gcongr
                    _ = (H / 2) * ε ^ 2 := by ring
                calc jumpKernel ε s * |_|
                    ≤ ((alphaVal * ε ^ alphaVal / 2) * (|x.1| - (R + 1)) ^ (-1 - alphaVal)) * (H * ε ^ 2) :=
                      mul_le_mul hjk ((abs_add_le _ _).trans (by linarith [hd_pair (x.1 + s), hd_pair (x.1 - s)]))
                        (abs_nonneg _) (by
                          have := alphaVal_pos; exact mul_nonneg (by positivity) (Real.rpow_nonneg hxR1.le _))
                  _ = _ := by ring
              · rw [Set.indicator_of_notMem hmem]
                have hs_abs : |s| = s := abs_of_pos (lt_trans hε hs)
                have hout : ∀ w : ℝ, R + 1 < |w| → ψ (w + z.1, x.2 + z.2) = 0 ∧
                    ψ (w - z.1, x.2 - z.2) = 0 ∧ ψ (w, x.2) = 0 := fun w hw =>
                  ⟨hzero _ fun hm => by linarith [abs_sub_abs_le_abs_add w z.1, abs_le.mpr hz.1, abs_le.mpr hm.1],
                   hzero _ fun hm => by linarith [abs_sub_abs_le_abs_sub w z.1, abs_le.mpr hz.1, abs_le.mpr hm.1],
                   hzero _ fun hm => by linarith [abs_le.mpr hm.1]⟩
                have hwp : R + 1 < |x.1 + s| := by
                  by_contra hle; apply hmem
                  have := not_lt.mp hle
                  exact ⟨by linarith [abs_sub_abs_le_abs_add x.1 s, hs_abs],
                    by linarith [abs_sub (x.1 + s) x.1, show |(x.1 + s) - x.1| = s by rw [add_sub_cancel_left, hs_abs]]⟩
                have hwm : R + 1 < |x.1 - s| := by
                  by_contra hle; apply hmem
                  have := not_lt.mp hle
                  exact ⟨by linarith [abs_sub_abs_le_abs_sub x.1 s, hs_abs],
                    by linarith [abs_sub x.1 (x.1 - s), show |x.1 - (x.1 - s)| = s by rw [sub_sub_cancel, hs_abs]]⟩
                rcases hout _ hwp with ⟨a1, a2, a3⟩
                rcases hout _ hwm with ⟨b1, b2, b3⟩
                simp [a1, a2, a3, b1, b2, b3]
            · have hjk0 : jumpKernel ε s = 0 := by simp [jumpKernel, jumpWeight, hs]
              rw [hjk0, zero_mul, abs_zero, Set.indicator_apply]; split_ifs
              · have := alphaVal_pos; exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hxR1.le _)) (by positivity)
              · exact le_rfl
          have hI1 : |∫ s : ℝ, axDiff ε ψ x z s| ≤ ∫ s : ℝ, bndS s :=
            (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (integral_mono hi_tot.norm hbi hpt_s)
          have hbi_eq : ∫ s : ℝ, bndS s = (alphaVal * ε ^ alphaVal / 2) * stripCoef := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            dsimp [stripCoef]; ring
          rw [hax_eq]; calc (1 / 4 : ℝ) * |∫ s : ℝ, axDiff ε ψ x z s|
              ≤ (1 / 4 : ℝ) * ((alphaVal * ε ^ alphaVal / 2) * stripCoef) :=
                mul_le_mul_of_nonneg_left (hI1.trans_eq hbi_eq) (by norm_num)
            _ = (alphaVal * ε ^ alphaVal / 8) * stripCoef := by ring
        have hbox_vol : volume.real (boxSet (ε / 2)) = 4 * (ε / 2) ^ 2 := volume_real_boxSet' (half_pos hε).le
        have hint_abs : |∫ z in boxSet (ε / 2), (markovM ε ψ (x + z) + markovM ε ψ (x - z) - 2 * markovM ε ψ x)| ≤
            (4 * (ε / 2) ^ 2) * ((alphaVal * ε ^ alphaVal / 8) * stripCoef) :=
          calc |∫ z in boxSet (ε / 2), _|
              ≤ ∫ z in boxSet (ε / 2), ‖markovM ε ψ (x + z) + markovM ε ψ (x - z) - 2 * markovM ε ψ x‖ := by
                rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
            _ ≤ ∫ _ in boxSet (ε / 2), ((alphaVal * ε ^ alphaVal / 8) * stripCoef) :=
                setIntegral_mono_on hint_z.norm ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by
                  rw [volume_boxSet (half_pos hε).le]; exact ENNReal.ofReal_lt_top)))
                  (measurableSet_boxSet (ε / 2)) hpt_z
            _ = (4 * (ε / 2) ^ 2) * ((alphaVal * ε ^ alphaVal / 8) * stripCoef) := by
                rw [setIntegral_const, smul_eq_mul, hbox_vol]
        have h2abs : 2 * |boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x| ≤
            2 * ((alphaVal * ε ^ alphaVal / 16) * stripCoef) := by
          have h2eq : 2 * |boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x| =
              |2 * (boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x)| := by
            rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg zero_le_two]
          rw [h2eq, hsym, abs_mul, abs_of_nonneg (by positivity)]
          have hdiv_eq : (4 * (ε / 2) ^ 2)⁻¹ * ((4 * (ε / 2) ^ 2) * ((alphaVal * ε ^ alphaVal / 8) * stripCoef)) =
              2 * ((alphaVal * ε ^ alphaVal / 16) * stripCoef) := by
            have hnz : (4 * (ε / 2) ^ 2 : ℝ) ≠ 0 := by positivity
            field_simp [hnz]; ring
          exact (mul_le_mul_of_nonneg_left hint_abs (by positivity)).trans_eq hdiv_eq
        have ht2 : 2 * ((alphaVal * ε ^ alphaVal / 16) * stripCoef) = 2 * (tStep ε * stripCoef) := rfl
        have hmain : |boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x| ≤ stripCoef * tStep ε := by
          linarith [h2abs, ht2]
        rw [abs_div, abs_of_pos (tStep_pos hε)]
        exact (div_le_iff₀ (tStep_pos hε)).mpr hmain
    · simp only [hx1, ↓reduceIte, and_false, mul_zero, le_rfl]
  calc ∫ x : ℝ × ℝ, (if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε ψ) x - markovM ε ψ x) / tStep ε| else 0)
      ≤ ∫ x : ℝ × ℝ, ((2 * (R + 1) * H) * ε ^ 2) * strip x :=
        integral_mono hLhs_int (hstrip_int.const_mul _) hpt
    _ = ((2 * (R + 1) * H) * ∫ x : ℝ × ℝ, strip x) * ε ^ 2 := by
        rw [integral_const_mul]; ring

lemma balayageP_sub_markovM_div_tStep_tendsto_zero {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x : ℝ × ℝ, |(balayageP ε φ x - markovM ε φ x) / tStep ε|)
      (𝓝[>] 0) (𝓝 0) := by
  classical
  obtain ⟨R, _, H, hR0, _, hH0, hφ, hzero, _, hd2⟩ := contDiff_hasCompactSupport_data hcd hsupp
  let φS : ℝ × ℝ → ℝ := fun p => φ (p.2, p.1)
  have hφS_cd : ContDiff ℝ (⊤ : ℕ∞) φS := hcd.comp (contDiff_snd.prodMk contDiff_fst)
  have hφS_supp : HasCompactSupport φS := by
    change HasCompactSupport (φ ∘ Homeomorph.prodComm ℝ ℝ)
    exact hsupp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  obtain ⟨_, _, HS, _, _, hHS0, hφS, _, _, hd2S⟩ := contDiff_hasCompactSupport_data hφS_cd hφS_supp
  let strip : ℝ × ℝ → ℝ := fun x =>
    if |x.2| ≤ R + 1 ∧ R + 3 < |x.1| then (|x.1| - (R + 1)) ^ (-1 - alphaVal) else 0
  have hstrip_int : Integrable strip volume := strip_inv_rpow_integrable (R + 1) (R + 1) (R + 3)
    (by linarith) (by linarith) (by linarith)
  let Istrip : ℝ := ∫ x : ℝ × ℝ, strip x
  let C_A : ℝ := (16 / alphaVal) * ((R + 1) ^ 2 * H + (R + 3) ^ 2 * H)
  let C_B : ℝ := 2 * (R + 1) * (H + HS) * Istrip
  have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∫ x : ℝ × ℝ, |(balayageP ε φ x - markovM ε φ x) / tStep ε| ≤
        C_A * ε ^ (2 - alphaVal) + C_B * ε ^ 2 := by
    intro ε ⟨hε, hε1⟩
    let η : ℝ × ℝ → ℝ := fun y => boxAvg (ε / 2) φ y - φ y
    have hη_adm : HeatAdm η := (boxAvg_heatAdm (half_pos hε) hφ).sub hφ
    have hη_zero : ∀ y ∉ boxSet (R + 1), η y = 0 := fun y hy => by
      have hp0 : φ y = 0 := hzero y fun hm => hy (Set.mem_prod.mpr
        ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩⟩)
      have hb0 : boxAvg (ε / 2) φ y = 0 := by
        unfold boxAvg
        have hz : ∫ z in boxSet (ε / 2), φ (y + z) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
          hzero _ fun hm => by
            have hyz1 : (y + z).1 = y.1 + z.1 := rfl
            have hyz2 : (y + z).2 = y.2 + z.2 := rfl
            exact hy (Set.mem_prod.mpr
              ⟨⟨by linarith [hm.1.1, hyz1, hz.1.1, hz.1.2], by linarith [hm.1.2, hyz1, hz.1.1, hz.1.2]⟩,
               ⟨by linarith [hm.2.1, hyz2, hz.2.1, hz.2.2], by linarith [hm.2.2, hyz2, hz.2.1, hz.2.2]⟩⟩)
        rw [hz, mul_zero]
      simp [η, hp0, hb0]
    have hη_bd : ∀ y, |η y| ≤ H * (ε / 2) ^ 2 := boxAvg_sub_bound (half_pos hε) hH0 hφ hd2
    have hη_int : ∫ y : ℝ × ℝ, |η y| ≤ (R + 1) ^ 2 * H * ε ^ 2 := by
      let bndη : ℝ × ℝ → ℝ := (boxSet (R + 1)).indicator (fun _ => H * (ε / 2) ^ 2)
      have hbi : Integrable bndη volume := (integrable_indicator_iff (measurableSet_boxSet (R + 1))).mpr
        ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by
          rw [volume_boxSet (by linarith)]; exact ENNReal.ofReal_lt_top)))
      calc ∫ y : ℝ × ℝ, |η y|
          ≤ ∫ y : ℝ × ℝ, bndη y := integral_mono hη_adm.abs.2.1 hbi fun y => by
            dsimp only [bndη]; by_cases hy : y ∈ boxSet (R + 1)
            · rw [Set.indicator_of_mem hy]; exact hη_bd y
            · rw [Set.indicator_of_notMem hy, hη_zero y hy, abs_zero]
        _ = (R + 1) ^ 2 * H * ε ^ 2 := by
            rw [integral_indicator (measurableSet_boxSet (R + 1)), setIntegral_const, smul_eq_mul,
              volume_real_boxSet' (by linarith)]; ring
    have hBM_sub : ∀ x, balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x =
        boxAvg (ε / 2) (markovM ε η) x := fun x => by
      have heq1 : boxAvg (ε / 2) φ = fun y => φ y + η y := funext fun y => by simp [η]
      have heq2 : markovM ε (fun y => φ y + η y) = fun y => markovM ε φ y + markovM ε η y :=
        funext fun y => markovM_add hε hφ hη_adm y
      unfold balayageP
      rw [heq1, heq2, boxAvg_add (half_pos hε) (markovM_heatAdm hε hφ) (markovM_heatAdm hε hη_adm) x]; ring
    have he2a : ε ^ 2 * (ε ^ alphaVal)⁻¹ = ε ^ (2 - alphaVal) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le, ← Real.rpow_add hε,
        show ((2 : ℕ) : ℝ) + -alphaVal = 2 - alphaVal by ring]
    have hPieceA : ∫ x : ℝ × ℝ, |(balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x) / tStep ε| ≤
        ((16 / alphaVal) * ((R + 1) ^ 2 * H)) * ε ^ (2 - alphaVal) := by
      have heq : (fun x => |(balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x) / tStep ε|) =
          fun x => (tStep ε)⁻¹ * |boxAvg (ε / 2) (markovM ε η) x| := funext fun x => by
        rw [hBM_sub x, abs_div, abs_of_pos (tStep_pos hε), div_eq_inv_mul]
      rw [heq, integral_const_mul]
      have hl1 := (boxAvg_l1_le (half_pos hε) (markovM_heatAdm hε hη_adm)).trans (markovM_l1_le hε hη_adm)
      calc (tStep ε)⁻¹ * ∫ x, |boxAvg (ε / 2) (markovM ε η) x|
          ≤ (tStep ε)⁻¹ * ((R + 1) ^ 2 * H * ε ^ 2) :=
            mul_le_mul_of_nonneg_left (hl1.trans hη_int) (by positivity [tStep_pos hε])
        _ = _ := by
            dsimp [tStep]
            rw [show (alphaVal * ε ^ alphaVal / 16)⁻¹ * ((R + 1) ^ 2 * H * ε ^ 2) =
              (16 / alphaVal) * ((R + 1) ^ 2 * H) * (ε ^ 2 * (ε ^ alphaVal)⁻¹) by ring, he2a]
    have hM_d2 : ∀ y v : ℝ × ℝ, |markovM ε φ (y + v) + markovM ε φ (y - v) - 2 * markovM ε φ y| ≤
        2 * H * ‖v‖ ^ 2 := fun y v => by
      have hshift : markovM ε φ (y + v) + markovM ε φ (y - v) - 2 * markovM ε φ y =
          markovM ε (fun z => (φ (z + v) + φ (z + -v)) + (-2 : ℝ) * φ z) y := by
        rw [markovM_add hε ((hφ.shift v).add (hφ.shift (-v))) (hφ.smul (-2)) y,
          markovM_add hε (hφ.shift v) (hφ.shift (-v)) y, markovM_smul,
          markovM_shift, markovM_shift, sub_eq_add_neg y v]; ring
      rw [hshift]
      exact markovM_bound hε (((hφ.shift v).add (hφ.shift (-v))).add (hφ.smul (-2))) (fun z => by
        rw [show (φ (z + v) + φ (z + -v)) + (-2 : ℝ) * φ z = φ (z + v) + φ (z - v) - 2 * φ z by
          rw [sub_eq_add_neg z v]; ring]
        exact hd2 z v) y
    have hM_adm := markovM_heatAdm hε hφ
    have hbM_unif : ∀ x, |boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x| ≤ H * (ε / 2) ^ 2 :=
      boxAvg_sub_bound (half_pos hε) hH0 hM_adm hM_d2
    let fbox : ℝ × ℝ → ℝ := (boxSet (R + 3)).indicator (fun _ => (H * (ε / 2) ^ 2) / tStep ε)
    let ftx : ℝ × ℝ → ℝ := fun x =>
      if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| else 0
    let fty : ℝ × ℝ → ℝ := fun x =>
      if R + 3 < |x.2| then |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| else 0
    have hfbox_int : Integrable fbox volume := (integrable_indicator_iff (measurableSet_boxSet (R + 3))).mpr
      ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by
        rw [volume_boxSet (by linarith)]; exact ENNReal.ofReal_lt_top)))
    have hDiffB_int : Integrable (fun x =>
        |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε|) volume :=
      ((((boxAvg_heatAdm (half_pos hε) hM_adm).sub hM_adm).smul (tStep ε)⁻¹).abs.2.1).congr
        (Filter.Eventually.of_forall fun x => by simp [div_eq_inv_mul])
    have hftx_int : Integrable ftx volume := by
      have hm : MeasurableSet {x : ℝ × ℝ | R + 3 < |x.1|} :=
        measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable
      exact ((integrable_indicator_iff hm).mpr hDiffB_int.integrableOn).congr
        (Filter.Eventually.of_forall fun x => by simp [ftx, Set.indicator_apply])
    have hfty_int : Integrable fty volume := by
      have hm : MeasurableSet {x : ℝ × ℝ | R + 3 < |x.2|} :=
        measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
      exact ((integrable_indicator_iff hm).mpr hDiffB_int.integrableOn).congr
        (Filter.Eventually.of_forall fun x => by simp [fty, Set.indicator_apply])
    have hPieceB_pt : ∀ x, |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| ≤
        fbox x + ftx x + fty x := fun x => by
      by_cases hx : x ∈ boxSet (R + 3)
      · have h1 : |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| ≤ fbox x := by
          dsimp only [fbox]; rw [Set.indicator_of_mem hx, abs_div, abs_of_pos (tStep_pos hε)]
          exact div_le_div_of_nonneg_right (hbM_unif x) (tStep_pos hε).le
        have hx0 : 0 ≤ ftx x := by dsimp [ftx]; split_ifs <;> positivity
        have hy0 : 0 ≤ fty x := by dsimp [fty]; split_ifs <;> positivity
        linarith
      · have hfb : 0 ≤ fbox x := by
          dsimp [fbox]; rw [Set.indicator_apply]; split_ifs
          · positivity [tStep_pos hε]
        have hor : R + 3 < |x.1| ∨ R + 3 < |x.2| := by
          by_contra hno; push Not at hno
          exact hx ⟨abs_le.mp hno.1, abs_le.mp hno.2⟩
        rcases hor with hx1 | hx2
        · have hy0 : 0 ≤ fty x := by dsimp [fty]; split_ifs <;> positivity
          have hx_eq : ftx x = |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| := by
            simp [ftx, hx1]
          linarith
        · have hx0 : 0 ≤ ftx x := by dsimp [ftx]; split_ifs <;> positivity
          have hy_eq : fty x = |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| := by
            simp [fty, hx2]
          linarith
    have hfty_swap : ∫ x : ℝ × ℝ, fty x =
        ∫ x : ℝ × ℝ, (if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε φS) x - markovM ε φS x) / tStep ε| else 0) := by
      rw [← integral_swap_eq (f := fun x : ℝ × ℝ =>
        if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε φS) x - markovM ε φS x) / tStep ε| else 0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hm : markovM ε φS (x.2, x.1) = markovM ε φ x := by
        simpa [φS] using markovM_swap ε φ (x.2, x.1)
      have hb : boxAvg (ε / 2) (markovM ε φS) (x.2, x.1) = boxAvg (ε / 2) (markovM ε φ) x := by
        have hsw : markovM ε φS = fun p => markovM ε φ (p.2, p.1) := funext (markovM_swap ε φ)
        rw [hsw, boxAvg_swap]
      dsimp only [fty]; rw [hm, hb]
    have hTailX := axialJumpX_tail_l1 hR0 hH0 hε hε1 hφ hzero hd2
    have hTailY := axialJumpX_tail_l1 hR0 hHS0 hε hε1 hφS (fun y hy => hzero (y.2, y.1) fun hm =>
      hy (Set.mem_prod.mpr ⟨hm.2, hm.1⟩)) hd2S
    have hBoxInt : ∫ x : ℝ × ℝ, fbox x = ((16 / alphaVal) * ((R + 3) ^ 2 * H)) * ε ^ (2 - alphaVal) := by
      dsimp only [fbox]
      rw [integral_indicator (measurableSet_boxSet (R + 3)), setIntegral_const, smul_eq_mul,
        volume_real_boxSet' (by linarith)]
      dsimp [tStep]
      rw [show 4 * (R + 3) ^ 2 * (H * (ε / 2) ^ 2 / (alphaVal * ε ^ alphaVal / 16)) =
        (16 / alphaVal) * ((R + 3) ^ 2 * H) * (ε ^ 2 * (ε ^ alphaVal)⁻¹) by ring, he2a]
    have hMain_int : Integrable (fun x : ℝ × ℝ => |(balayageP ε φ x - markovM ε φ x) / tStep ε|) volume :=
      ((((balayageP_heatAdm hε hφ).sub hM_adm).smul (tStep ε)⁻¹).abs.2.1).congr
        (Filter.Eventually.of_forall fun x => by simp [div_eq_inv_mul])
    have hPieceA_int : Integrable (fun x : ℝ × ℝ =>
        |(balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x) / tStep ε|) volume :=
      ((((balayageP_heatAdm hε hφ).sub (boxAvg_heatAdm (half_pos hε) hM_adm)).smul (tStep ε)⁻¹).abs.2.1).congr
        (Filter.Eventually.of_forall fun x => by simp [div_eq_inv_mul])
    have hTri : ∫ x : ℝ × ℝ, |(balayageP ε φ x - markovM ε φ x) / tStep ε| ≤
        (∫ x : ℝ × ℝ, |(balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x) / tStep ε|) +
        (∫ x : ℝ × ℝ, |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε|) := by
      rw [← integral_add hPieceA_int hDiffB_int]
      refine integral_mono hMain_int (hPieceA_int.add hDiffB_int) fun x => ?_
      rw [show (balayageP ε φ x - markovM ε φ x) / tStep ε =
        (balayageP ε φ x - boxAvg (ε / 2) (markovM ε φ) x) / tStep ε +
        (boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε by ring]
      exact abs_add_le _ _
    have hB_le : ∫ x : ℝ × ℝ, |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| ≤
        (∫ x : ℝ × ℝ, fbox x) + (∫ x : ℝ × ℝ, ftx x) + (∫ x : ℝ × ℝ, fty x) := by
      have hm := integral_mono hDiffB_int ((hfbox_int.add hftx_int).add hfty_int) hPieceB_pt
      calc ∫ x : ℝ × ℝ, |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε|
          ≤ ∫ x : ℝ × ℝ, (fbox + ftx) x + fty x := hm
        _ = (∫ x : ℝ × ℝ, (fbox + ftx) x) + ∫ x : ℝ × ℝ, fty x :=
            integral_add (hfbox_int.add hftx_int) hfty_int
        _ = (∫ x : ℝ × ℝ, fbox x) + (∫ x : ℝ × ℝ, ftx x) + (∫ x : ℝ × ℝ, fty x) := by
            congr 1; exact integral_add hfbox_int hftx_int
    have hftx_eq : ∫ x : ℝ × ℝ, ftx x = ∫ x : ℝ × ℝ,
        (if R + 3 < |x.1| then |(boxAvg (ε / 2) (markovM ε φ) x - markovM ε φ x) / tStep ε| else 0) := rfl
    have hcomb : ((16 / alphaVal) * ((R + 1) ^ 2 * H)) * ε ^ (2 - alphaVal) +
          (((16 / alphaVal) * ((R + 3) ^ 2 * H)) * ε ^ (2 - alphaVal) +
            (((2 * (R + 1) * H) * Istrip) * ε ^ 2 + ((2 * (R + 1) * HS) * Istrip) * ε ^ 2)) =
        C_A * ε ^ (2 - alphaVal) + C_B * ε ^ 2 := by dsimp [C_A, C_B]; ring
    linarith [hTri, hB_le, hPieceA, hBoxInt, hTailX, hTailY, hfty_swap, hftx_eq, hcomb]
  have hrhs_tend : Tendsto (fun ε : ℝ => C_A * ε ^ (2 - alphaVal) + C_B * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (rpow_tendsto_zero (by norm_num [alphaVal] : (0 : ℝ) < 2 - alphaVal)).const_mul C_A
    have h2 : Tendsto (fun ε : ℝ => C_B * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).const_mul C_B
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (eventually_nhdsWithin_of_forall fun ε _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact hbound ε ⟨hε.1, hε.2.le⟩

theorem balayageP_sub_div_tStep_tendsto_aOp {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x : ℝ × ℝ, |(balayageP ε φ x - φ x) / tStep ε - aOp φ x.1 x.2|)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := balayageP_sub_markovM_div_tStep_tendsto_zero hcd hsupp
  have h2 := markovM_sub_div_tStep_tendsto_aOp hcd hsupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h1.add h2)
    (eventually_nhdsWithin_of_forall fun ε _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε, _⟩
  obtain ⟨_, _, _, _, _, _, hφ, _, _, _⟩ := contDiff_hasCompactSupport_data hcd hsupp
  have ha : Integrable (fun x : ℝ × ℝ => |(balayageP ε φ x - markovM ε φ x) / tStep ε|) volume :=
    ((((balayageP_heatAdm hε hφ).sub (markovM_heatAdm hε hφ)).smul (tStep ε)⁻¹).abs.2.1).congr
      (Filter.Eventually.of_forall fun x => by dsimp; rw [div_eq_inv_mul])
  have hb : Integrable (fun x : ℝ × ℝ => |(markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2|) volume :=
    (((((markovM_heatAdm hε hφ).sub hφ).smul (tStep ε)⁻¹).sub
      (aOp_contDiff_heatAdm hcd hsupp)).abs.2.1).congr
      (Filter.Eventually.of_forall fun x => by dsimp; rw [div_eq_inv_mul])
  have hc : Integrable (fun x : ℝ × ℝ => |(balayageP ε φ x - φ x) / tStep ε - aOp φ x.1 x.2|) volume :=
    (((((balayageP_heatAdm hε hφ).sub hφ).smul (tStep ε)⁻¹).sub
      (aOp_contDiff_heatAdm hcd hsupp)).abs.2.1).congr
      (Filter.Eventually.of_forall fun x => by dsimp; rw [div_eq_inv_mul])
  rw [← integral_add ha hb]
  refine integral_mono hc (ha.add hb) fun x => ?_
  rw [show (balayageP ε φ x - φ x) / tStep ε - aOp φ x.1 x.2 =
    (balayageP ε φ x - markovM ε φ x) / tStep ε +
    ((markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2) by ring]
  exact abs_add_le _ _

end C47aHardyLittlewoodUB
