module

public import HardyLittlewoodMaximalUB.BalayageGenerator


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma contDiff_hasCompactSupport_data {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    ∃ R M H : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ 0 ≤ H ∧ HeatAdm φ ∧
      (∀ x : ℝ × ℝ, x ∉ boxSet R → φ x = 0) ∧
      (∀ x : ℝ × ℝ, |φ x| ≤ M) ∧
      (∀ x v : ℝ × ℝ, |φ (x + v) + φ (x - v) - 2 * φ x| ≤ 2 * H * ‖v‖ ^ 2) := by
  obtain ⟨R, _, hR0, _, hzero, _⟩ := contDiff_hasCompactSupport_lip hcd hsupp
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  obtain ⟨H, hH0, hd2⟩ := contDiff_hasCompactSupport_d2 hcd hsupp
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x, |φ x| ≤ M := fun x => (hM₀ x).trans (le_max_left M₀ 0)
  have hφ : HeatAdm φ := ⟨hcd.continuous, hcd.continuous.integrable_of_hasCompactSupport hsupp, M, hM0, hM⟩
  exact ⟨R, M, H, hR0, hM0, hH0, hφ, hzero, hM, hd2⟩

private lemma integrableOn_Ioc_rpow_one_sub {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => s ^ (1 - alphaVal)) (Set.Ioc 0 t) volume :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num [alphaVal])).congr_set_ae
    Ioo_ae_eq_Ioc.symm

private lemma setIntegral_Ioc_rpow_one_sub {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Set.Ioc 0 t, s ^ (1 - alphaVal) = t ^ (2 - alphaVal) / (2 - alphaVal) := by
  rw [← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl (by norm_num [alphaVal] : (-1 : ℝ) < 1 - alphaVal)),
    show (1 - alphaVal + 1 : ℝ) = 2 - alphaVal by ring,
    Real.zero_rpow (by norm_num [alphaVal]), sub_zero]

private lemma hxIntegrand_meas {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) (x : ℝ × ℝ) :
    AEStronglyMeasurable (hxIntegrand φ x.1 x.2) (volume.restrict (Set.Ioi 0)) := by
  have hc1 : ContinuousOn (fun s : ℝ => φ (x.1 + s, x.2) + φ (x.1 - s, x.2) - 2 * φ x) (Set.Ioi 0) :=
    (((hφ.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
      (hφ.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).sub
      continuous_const).continuousOn
  have hc2 : ContinuousOn (fun s : ℝ => s ^ (1 + alphaVal)) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs)
  exact (hc1.div hc2 fun _ hs => (Real.rpow_pos_of_pos hs _).ne').aestronglyMeasurable measurableSet_Ioi

private lemma hxIntegrand_small_le {H : ℝ} (_hH : 0 ≤ H) {φ : ℝ × ℝ → ℝ}
    (hd2 : ∀ x v : ℝ × ℝ, |φ (x + v) + φ (x - v) - 2 * φ x| ≤ 2 * H * ‖v‖ ^ 2)
    (x : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    |hxIntegrand φ x.1 x.2 s| ≤ 2 * H * s ^ (1 - alphaVal) := by
  have hpos : 0 < s ^ (1 + alphaVal) := Real.rpow_pos_of_pos hs _
  have hxp : (x.1 + s, x.2) = x + (s, 0) := Prod.ext rfl (by simp)
  have hxm : (x.1 - s, x.2) = x - (s, 0) := Prod.ext rfl (by simp)
  have hnrm : ‖((s : ℝ), (0 : ℝ))‖ = s := by
    rw [Prod.norm_def, Real.norm_of_nonneg hs.le, norm_zero, max_eq_left hs.le]
  have hnum := hd2 x (s, 0)
  rw [← hxp, ← hxm, hnrm] at hnum
  rw [hxIntegrand, abs_div, abs_of_pos hpos]
  calc |φ (x.1 + s, x.2) + φ (x.1 - s, x.2) - 2 * φ x| / s ^ (1 + alphaVal)
      ≤ (2 * H * s ^ 2) / s ^ (1 + alphaVal) := div_le_div_of_nonneg_right hnum hpos.le
    _ = 2 * H * (s ^ (2 : ℝ) / s ^ (1 + alphaVal)) := by rw [Real.rpow_two]; ring
    _ = 2 * H * s ^ (1 - alphaVal) := by
        rw [← Real.rpow_sub hs, show (2 : ℝ) - (1 + alphaVal) = 1 - alphaVal by ring]

private lemma hxIntegrand_large_le {M : ℝ} (_hM0 : 0 ≤ M) {φ : ℝ × ℝ → ℝ} (hM : ∀ y, |φ y| ≤ M)
    (x : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    |hxIntegrand φ x.1 x.2 s| ≤ 4 * M * s ^ (-1 - alphaVal) := by
  have hpos : 0 < s ^ (1 + alphaVal) := Real.rpow_pos_of_pos hs _
  have h2m : |2 * φ x| ≤ 2 * M := by
    rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hM x]
  have hnum : |φ (x.1 + s, x.2) + φ (x.1 - s, x.2) - 2 * φ x| ≤ 4 * M := by
    have h1 := abs_sub (φ (x.1 + s, x.2) + φ (x.1 - s, x.2)) (2 * φ x)
    have h2 := (abs_add_le (φ (x.1 + s, x.2)) (φ (x.1 - s, x.2))).trans (add_le_add (hM _) (hM _))
    linarith
  rw [hxIntegrand, abs_div, abs_of_pos hpos,
    show (-1 - alphaVal : ℝ) = -(1 + alphaVal) by ring, Real.rpow_neg hs.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hpos.le)

private noncomputable def hxDom (H M s : ℝ) : ℝ :=
  if s ≤ 1 then 2 * H * s ^ (1 - alphaVal) else 4 * M * s ^ (-1 - alphaVal)

private lemma hxDom_integrableOn {H M : ℝ} (_hH : 0 ≤ H) (_hM : 0 ≤ M) :
    IntegrableOn (hxDom H M) (Set.Ioi 0) volume := by
  have hsep : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext s; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioc]
    constructor <;> intro h
    · rcases le_or_gt s 1 with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1]
    · rcases h with ⟨h0, _⟩ | h1 <;> linarith
  have hi1 : IntegrableOn (hxDom H M) (Set.Ioc 0 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_Ioc_rpow_one_sub zero_lt_one).const_mul (2 * H))
      (fun s hs => by simp [hxDom, hs.2]) measurableSet_Ioc
  have hi2 : IntegrableOn (hxDom H M) (Set.Ioi 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : (-1 - alphaVal : ℝ) < -1)
      zero_lt_one).const_mul (4 * M)) (fun s hs => by simp [hxDom, not_le.mpr hs]) measurableSet_Ioi
  rw [hsep]; exact hi1.union hi2

lemma hxOp_contDiff_integrableOn {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ)
    (x : ℝ × ℝ) : IntegrableOn (hxIntegrand φ x.1 x.2) (Set.Ioi 0) volume := by
  obtain ⟨_, M, H, _, hM0, hH0, hφ, _, hM, hd2⟩ := contDiff_hasCompactSupport_data hcd hsupp
  refine (hxDom_integrableOn hH0 hM0).mono' (hxIntegrand_meas hφ.1 x) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
  rw [Real.norm_eq_abs]; dsimp only [hxDom]
  split_ifs with hs1
  · exact hxIntegrand_small_le hH0 hd2 x hs
  · exact hxIntegrand_large_le hM0 hM x hs

lemma hxOp_contDiff_heatAdm {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    HeatAdm (fun x : ℝ × ℝ => hxOp φ x.1 x.2) := by
  obtain ⟨R, M, H, hR0, hM0, hH0, hφ, hzero, hM, hd2⟩ := contDiff_hasCompactSupport_data hcd hsupp
  have hg0_int : IntegrableOn (hxDom H M) (Set.Ioi 0) volume := hxDom_integrableOn hH0 hM0
  have hdom : ∀ (x : ℝ × ℝ), ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)),
      ‖hxIntegrand φ x.1 x.2 s‖ ≤ hxDom H M s := fun x =>
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs]; dsimp only [hxDom]
      split_ifs with hs1
      · exact hxIntegrand_small_le hH0 hd2 x hs
      · exact hxIntegrand_large_le hM0 hM x hs
  have hcont : Continuous (fun x : ℝ × ℝ => hxOp φ x.1 x.2) := by
    refine continuous_of_dominated (fun x => hxIntegrand_meas hφ.1 x) hdom hg0_int ?_
    refine Filter.Eventually.of_forall fun s => ?_
    exact (((hφ.1.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).add
      (hφ.1.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))).sub
      (continuous_const.mul hφ.1)).div_const _
  let Mg : ℝ := ∫ s in Set.Ioi 0, hxDom H M s
  have hMg0 : 0 ≤ Mg := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    dsimp only [hxDom]; split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_two hH0) (Real.rpow_nonneg (Set.mem_Ioi.mp hs).le _)
    · exact mul_nonneg (mul_nonneg (by norm_num) hM0) (Real.rpow_nonneg (Set.mem_Ioi.mp hs).le _)
  have hMg_bd : ∀ x : ℝ × ℝ, |hxOp φ x.1 x.2| ≤ Mg := fun x => by
    have hi := hxOp_contDiff_integrableOn hcd hsupp x
    calc |hxOp φ x.1 x.2|
        = ‖∫ s in Set.Ioi 0, hxIntegrand φ x.1 x.2 s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in Set.Ioi 0, ‖hxIntegrand φ x.1 x.2 s‖ := norm_integral_le_integral_norm _
      _ ≤ Mg := integral_mono_ae hi.norm hg0_int (hdom x)
  let tail : ℝ × ℝ → ℝ := fun x =>
    (boxSet (R + 2)).indicator (fun _ => Mg) x +
      if |x.2| ≤ R + 2 ∧ R + 2 < |x.1| then 4 * R * M * (|x.1| - R) ^ (-1 - alphaVal) else 0
  have hbox_int : Integrable ((boxSet (R + 2)).indicator (fun _ => Mg)) volume :=
    (integrable_indicator_iff (measurableSet_boxSet (R + 2))).mpr
      ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by
        rw [volume_boxSet (by linarith)]; exact ENNReal.ofReal_lt_top)))
  have hstrip_int : Integrable (fun x : ℝ × ℝ =>
      if |x.2| ≤ R + 2 ∧ R + 2 < |x.1| then 4 * R * M * (|x.1| - R) ^ (-1 - alphaVal) else 0) volume :=
    ((strip_inv_rpow_integrable (R + 2) R (R + 2) (by linarith) (by linarith) (by linarith)).const_mul
      (4 * R * M)).congr (Filter.Eventually.of_forall fun x => by dsimp only; split_ifs with h <;> simp)
  have hpt_tail : ∀ x : ℝ × ℝ, ‖hxOp φ x.1 x.2‖ ≤ tail x := fun x => by
    rw [Real.norm_eq_abs]; dsimp only [tail]
    by_cases hx : x ∈ boxSet (R + 2)
    · rw [Set.indicator_of_mem hx]
      have hnn : 0 ≤ if |x.2| ≤ R + 2 ∧ R + 2 < |x.1| then 4 * R * M * (|x.1| - R) ^ (-1 - alphaVal) else 0 := by
        split_ifs with hc
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0) hM0)
            (Real.rpow_nonneg (by linarith [hc.2]) _)
        · exact le_rfl
      linarith [hMg_bd x]
    · rw [Set.indicator_of_notMem hx]
      rcases lt_or_ge (R + 2) |x.2| with hy | hy
      · have hxop0 : hxOp φ x.1 x.2 = 0 := by
          unfold hxOp
          refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
          have hp0 : φ (x.1 + s, x.2) = 0 := hzero _ fun h => by linarith [abs_le.mpr h.2]
          have hm0 : φ (x.1 - s, x.2) = 0 := hzero _ fun h => by linarith [abs_le.mpr h.2]
          have hc0 : φ x = 0 := hzero _ fun h => by linarith [abs_le.mpr h.2]
          simp [hxIntegrand, hp0, hm0, hc0]
        rw [hxop0, abs_zero, zero_add]
        split_ifs with hc
        · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0) hM0)
            (Real.rpow_nonneg (by linarith [hc.2]) _)
        · exact le_rfl
      · have hx1 : R + 2 < |x.1| := by
          by_contra hle; exact hx ⟨abs_le.mp (not_lt.mp hle), abs_le.mp hy⟩
        rw [zero_add]
        simp only [hy, hx1, and_self, ↓reduceIte]
        have hxR_pos : 0 < |x.1| - R := by linarith
        have hI := hxOp_contDiff_integrableOn hcd hsupp x
        let bnd : ℝ → ℝ := (Set.Icc (|x.1| - R) (|x.1| + R)).indicator
          (fun _ => 2 * M * (|x.1| - R) ^ (-1 - alphaVal))
        have hbnd_int : Integrable bnd volume :=
          (integrable_indicator_iff measurableSet_Icc).mpr
            ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by
              rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
        have hpt_s : ∀ s ∈ Set.Ioi (0 : ℝ), ‖hxIntegrand φ x.1 x.2 s‖ ≤ bnd s := fun s hs => by
          rw [Real.norm_eq_abs]; dsimp only [bnd]
          have hc0 : φ x = 0 := hzero x fun h => by linarith [abs_le.mpr h.1]
          by_cases hmem : s ∈ Set.Icc (|x.1| - R) (|x.1| + R)
          · rw [Set.indicator_of_mem hmem]
            have hpow := Real.rpow_le_rpow hxR_pos.le hmem.1 (by have := alphaVal_pos; positivity : 0 ≤ 1 + alphaVal)
            have hnum : |φ (x.1 + s, x.2) + φ (x.1 - s, x.2) - 2 * φ x| ≤ 2 * M := by
              rw [hc0, mul_zero, sub_zero]
              exact (abs_add_le _ _).trans (by linarith [hM (x.1 + s, x.2), hM (x.1 - s, x.2)])
            rw [hxIntegrand, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs _),
              show (-1 - alphaVal : ℝ) = -(1 + alphaVal) by ring, Real.rpow_neg hxR_pos.le,
              div_eq_mul_inv]
            exact mul_le_mul hnum (inv_anti₀ (Real.rpow_pos_of_pos hxR_pos (1 + alphaVal)) hpow)
              (inv_nonneg.mpr (Real.rpow_pos_of_pos hs _).le) (by positivity)
          · rw [Set.indicator_of_notMem hmem]
            have hs_abs : |s| = s := abs_of_pos hs
            have hp0 : φ (x.1 + s, x.2) = 0 := hzero _ fun hm => hmem
              ⟨by linarith [abs_sub_abs_le_abs_add x.1 s, hs_abs, abs_le.mpr hm.1],
               by linarith [abs_sub (x.1 + s) x.1,
                 show |(x.1 + s) - x.1| = s by rw [add_sub_cancel_left, hs_abs], abs_le.mpr hm.1]⟩
            have hm0 : φ (x.1 - s, x.2) = 0 := hzero _ fun hm => hmem
              ⟨by linarith [abs_sub_abs_le_abs_sub x.1 s, hs_abs, abs_le.mpr hm.1],
               by linarith [abs_sub x.1 (x.1 - s),
                 show |x.1 - (x.1 - s)| = s by rw [sub_sub_cancel, hs_abs], abs_le.mpr hm.1]⟩
            simp [hxIntegrand, hp0, hm0, hc0]
        calc |hxOp φ x.1 x.2|
            = ‖∫ s in Set.Ioi 0, hxIntegrand φ x.1 x.2 s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ s in Set.Ioi 0, ‖hxIntegrand φ x.1 x.2 s‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ s in Set.Ioi 0, bnd s := setIntegral_mono_on hI.norm hbnd_int.integrableOn measurableSet_Ioi hpt_s
          _ ≤ ∫ s : ℝ, bnd s := setIntegral_le_integral hbnd_int (Filter.Eventually.of_forall fun s => by
              dsimp only [bnd]; rw [Set.indicator_apply]; split_ifs
              · exact mul_nonneg (mul_nonneg zero_le_two hM0) (Real.rpow_nonneg hxR_pos.le _)
              · exact le_rfl)
          _ = 4 * R * M * (|x.1| - R) ^ (-1 - alphaVal) := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                Real.volume_real_Icc_of_le (by linarith)]; ring
  exact ⟨hcont, (hbox_int.add hstrip_int).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hpt_tail), Mg, hMg0, hMg_bd⟩

lemma aOp_contDiff_heatAdm {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    HeatAdm (fun x : ℝ × ℝ => aOp φ x.1 x.2) := by
  have h1 := hxOp_contDiff_heatAdm hcd hsupp
  have hsw : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have hsw_supp : HasCompactSupport (fun p : ℝ × ℝ => φ (p.2, p.1)) := by
    change HasCompactSupport (φ ∘ Homeomorph.prodComm ℝ ℝ)
    exact hsupp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  have h2 := (hxOp_contDiff_heatAdm (hcd.comp hsw) hsw_supp).swap
  change HeatAdm (fun x : ℝ × ℝ => 2 * (hxOp φ x.1 x.2 + hxOp (fun p => φ (p.2, p.1)) x.2 x.1))
  exact (h1.add h2).smul 2

lemma rpow_tendsto_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  have hc : ContinuousAt (fun ε : ℝ => ε ^ p) 0 := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  simpa [h0] using hc.continuousWithinAt.tendsto

lemma markovM_sub_div_tStep_tendsto_aOp {φ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x : ℝ × ℝ, |(markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2|)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, _, H, _, _, hH0, hφ, hzero, _, hd2⟩ := contDiff_hasCompactSupport_data hcd hsupp
  let φS : ℝ × ℝ → ℝ := fun p => φ (p.2, p.1)
  have hφS_cd : ContDiff ℝ (⊤ : ℕ∞) φS := hcd.comp (contDiff_snd.prodMk contDiff_fst)
  have hφS_supp : HasCompactSupport φS := by
    change HasCompactSupport (φ ∘ Homeomorph.prodComm ℝ ℝ)
    exact hsupp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  obtain ⟨_, _, HS, _, _, hHS0, _, hzeroS, _, hd2S⟩ := contDiff_hasCompactSupport_data hφS_cd hφS_supp
  let H' : ℝ := max H HS
  have hH'0 : 0 ≤ H' := le_max_of_le_left hH0
  have hd2_both : ∀ ψ : ℝ × ℝ → ℝ, (∀ x v, |ψ (x + v) + ψ (x - v) - 2 * ψ x| ≤ 2 * H' * ‖v‖ ^ 2) →
      (∀ x ∉ boxSet R, ψ x = 0) →
      ∀ ε, 0 < ε → ε ≤ 1 → ∀ x, IntegrableOn (hxIntegrand ψ x.1 x.2) (Set.Ioi 0) volume →
        |(∫ s in Set.Ioi ε, hxIntegrand ψ x.1 x.2 s) - hxOp ψ x.1 x.2| ≤
          (boxSet (R + 1)).indicator (fun _ => (2 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x := by
    intro ψ hψd2 hψzero ε hε hε1 x hI
    have hsep : Set.Ioi (0 : ℝ) = Set.Ioc 0 ε ∪ Set.Ioi ε := by
      ext s; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioc]
      constructor <;> intro h
      · rcases le_or_gt s ε with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1]
      · rcases h with ⟨h0, _⟩ | h1 <;> linarith
    have hunion : hxOp ψ x.1 x.2 =
        (∫ s in Set.Ioc 0 ε, hxIntegrand ψ x.1 x.2 s) + ∫ s in Set.Ioi ε, hxIntegrand ψ x.1 x.2 s := by
      unfold hxOp
      rw [hsep, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hI.mono_set Set.Ioc_subset_Ioi_self) (hI.mono_set (Set.Ioi_subset_Ioi hε.le))]
    rw [show (∫ s in Set.Ioi ε, hxIntegrand ψ x.1 x.2 s) - hxOp ψ x.1 x.2 =
      -∫ s in Set.Ioc 0 ε, hxIntegrand ψ x.1 x.2 s by linarith, abs_neg]
    by_cases hx : x ∈ boxSet (R + 1)
    · rw [Set.indicator_of_mem hx]
      calc |∫ s in Set.Ioc 0 ε, hxIntegrand ψ x.1 x.2 s|
          ≤ ∫ s in Set.Ioc 0 ε, ‖hxIntegrand ψ x.1 x.2 s‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 ε, 2 * H' * s ^ (1 - alphaVal) :=
            setIntegral_mono_on (hI.mono_set Set.Ioc_subset_Ioi_self).norm
              ((integrableOn_Ioc_rpow_one_sub hε).const_mul (2 * H')) measurableSet_Ioc fun s hs => by
                rw [Real.norm_eq_abs]; exact hxIntegrand_small_le hH'0 hψd2 x hs.1
        _ = (2 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal) := by
            rw [integral_const_mul, setIntegral_Ioc_rpow_one_sub hε.le]; ring
    · rw [Set.indicator_of_notMem hx]
      have hz0 : ∫ s in Set.Ioc 0 ε, hxIntegrand ψ x.1 x.2 s = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hnout : ∀ u : ℝ, |u - x.1| ≤ 1 → (u, x.2) ∉ boxSet R := fun u hu hmem => hx
          ⟨abs_le.mp (by linarith [abs_sub_abs_le_abs_sub x.1 u, abs_sub_comm u x.1, abs_le.mpr hmem.1]),
           ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩⟩
        have h1 : ψ (x.1 + s, x.2) = 0 := hψzero _ (hnout (x.1 + s) (by
          rw [add_sub_cancel_left, abs_of_pos hs.1]; exact hs.2.trans hε1))
        have h2 : ψ (x.1 - s, x.2) = 0 := hψzero _ (hnout (x.1 - s) (by
          rw [show (x.1 - s) - x.1 = -s by ring, abs_neg, abs_of_pos hs.1]; exact hs.2.trans hε1))
        have h3 : ψ x = 0 := hψzero x (hnout x.1 (by simp))
        simp [hxIntegrand, h1, h2, h3]
      rw [hz0, abs_zero]
  let C₁ : ℝ := (8 * H' / (2 - alphaVal)) * (4 * (R + 1) ^ 2)
  have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∫ x : ℝ × ℝ, |(markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2| ≤ C₁ * ε ^ (2 - alphaVal) := by
    intro ε ⟨hε, hε1⟩
    have hi_M : Integrable (fun x : ℝ × ℝ => |(markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2|) volume :=
      ((((markovM_heatAdm hε hφ).sub hφ).smul (tStep ε)⁻¹).sub (aOp_contDiff_heatAdm hcd hsupp)).abs.2.1.congr
        (Filter.Eventually.of_forall fun x => by simp [div_eq_inv_mul])
    have hi_ind : Integrable (fun x : ℝ × ℝ =>
        (boxSet (R + 1)).indicator (fun _ => (8 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x) volume :=
      (integrable_indicator_iff (measurableSet_boxSet (R + 1))).mpr
        ((integrableOn_const_iff eNorm_ne_top).mpr (Or.inr (by
          rw [volume_boxSet (by linarith)]; exact ENNReal.ofReal_lt_top)))
    have hpt : ∀ x : ℝ × ℝ, |(markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2| ≤
        (boxSet (R + 1)).indicator (fun _ => (8 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x := fun x => by
      have ha1 := hd2_both φ (fun y v => (hd2 y v).trans (by gcongr; exact le_max_left _ _))
        hzero ε hε hε1 x (hxOp_contDiff_integrableOn hcd hsupp x)
      have ha2 := hd2_both φS (fun y v => (hd2S y v).trans (by gcongr; exact le_max_right _ _))
        (fun y hy => hzero (y.2, y.1) fun hm => hy (Set.mem_prod.mpr ⟨hm.2, hm.1⟩)) ε hε hε1 (x.2, x.1)
        (hxOp_contDiff_integrableOn hφS_cd hφS_supp (x.2, x.1))
      have heq : (markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2 =
          2 * (((∫ s in Set.Ioi ε, hxIntegrand φ x.1 x.2 s) - hxOp φ x.1 x.2) +
            ((∫ s in Set.Ioi ε, hxIntegrand φS x.2 x.1 s) - hxOp φS x.2 x.1)) := by
        rw [markovM_sub_div_tStep_eq hε hφ x]
        change 2 * ((∫ s in Set.Ioi ε, hxIntegrand φ x.1 x.2 s) +
            ∫ s in Set.Ioi ε, hxIntegrand φS x.2 x.1 s) -
          2 * (hxOp φ x.1 x.2 + hxOp φS x.2 x.1) = _
        ring
      rw [heq, abs_mul, abs_of_pos zero_lt_two]
      have hsw : (boxSet (R + 1)).indicator (fun _ => (2 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) (x.2, x.1) =
          (boxSet (R + 1)).indicator (fun _ => (2 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x := by
        by_cases hx : x ∈ boxSet (R + 1)
        · have hx' : (x.2, x.1) ∈ boxSet (R + 1) := Set.mem_prod.mpr ⟨hx.2, hx.1⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : (x.2, x.1) ∉ boxSet (R + 1) :=
            fun (h : (x.2, x.1) ∈ boxSet (R + 1)) => hx (Set.mem_prod.mpr ⟨h.2, h.1⟩)
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hsw] at ha2
      calc 2 * |(∫ s in Set.Ioi ε, hxIntegrand φ x.1 x.2 s) - hxOp φ x.1 x.2 +
              ((∫ s in Set.Ioi ε, hxIntegrand φS x.2 x.1 s) - hxOp φS x.2 x.1)|
          ≤ 2 * (|(∫ s in Set.Ioi ε, hxIntegrand φ x.1 x.2 s) - hxOp φ x.1 x.2| +
              |(∫ s in Set.Ioi ε, hxIntegrand φS x.2 x.1 s) - hxOp φS x.2 x.1|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two
        _ ≤ 2 * (2 * (boxSet (R + 1)).indicator (fun _ => (2 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x) :=
            mul_le_mul_of_nonneg_left (by linarith [ha1, ha2]) zero_le_two
        _ = (boxSet (R + 1)).indicator (fun _ => (8 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x := by
            by_cases hx : x ∈ boxSet (R + 1) <;> simp [hx]; ring
    calc ∫ x : ℝ × ℝ, |(markovM ε φ x - φ x) / tStep ε - aOp φ x.1 x.2|
        ≤ ∫ x : ℝ × ℝ, (boxSet (R + 1)).indicator
            (fun _ => (8 * H' / (2 - alphaVal)) * ε ^ (2 - alphaVal)) x := integral_mono hi_M hi_ind hpt
      _ = C₁ * ε ^ (2 - alphaVal) := by
          rw [integral_indicator (measurableSet_boxSet (R + 1)), setIntegral_const, smul_eq_mul,
            volume_real_boxSet' (by linarith)]
          dsimp [C₁]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (rpow_tendsto_zero (by norm_num [alphaVal] : (0 : ℝ) < 2 - alphaVal)).const_mul C₁)
    (eventually_nhdsWithin_of_forall fun ε _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact hbound ε ⟨hε.1, hε.2.le⟩

lemma boxAvg_sub_eq_symm {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u)
    (x : ℝ × ℝ) :
    2 * (boxAvg r u x - u x) =
      (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, (u (x + z) + u (x - z) - 2 * u x) := by
  have : IsFiniteMeasure (volume.restrict (boxSet r)) := isFiniteMeasure_boxSet r
  have : Measure.IsNegInvariant (volume : Measure (ℝ × ℝ)) := by rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨M, _, hMb⟩ := hu.2.2
  have hi_p : Integrable (fun z => u (x + z)) (volume.restrict (boxSet r)) :=
    (integrable_const M).mono' (hu.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hMb _)
  have hi_m : Integrable (fun z => u (x - z)) (volume.restrict (boxSet r)) :=
    (integrable_const M).mono' (hu.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hMb _)
  have hi_pm : Integrable (fun z => u (x + z) + u (x - z)) (volume.restrict (boxSet r)) := hi_p.add hi_m
  have hneg : ∫ z in boxSet r, u (x - z) = ∫ z in boxSet r, u (x + z) := by
    rw [← integral_indicator (measurableSet_boxSet r), ← integral_indicator (measurableSet_boxSet r),
      ← integral_neg_eq_self (fun z : ℝ × ℝ => (boxSet r).indicator (fun w => u (x + w)) z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ boxSet r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mem_boxSet_neg.mpr hz), sub_eq_add_neg]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (mem_boxSet_neg.mp h))]
  have hc : ∫ _ in boxSet r, (2 * u x) = (4 * r ^ 2) * (2 * u x) := by
    rw [setIntegral_const, smul_eq_mul, volume_real_boxSet' hr.le]
  have hsum : ∫ z in boxSet r, (u (x + z) + u (x - z) - 2 * u x) =
      (2 * ∫ z in boxSet r, u (x + z)) - (4 * r ^ 2) * (2 * u x) := by
    rw [integral_sub hi_pm (integrable_const _), integral_add hi_p hi_m, hneg, hc]; ring
  simp only [boxAvg, hsum]
  have h4 : (4 * r ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h4]

lemma markovM_swap (ε : ℝ) (ψ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    markovM ε (fun p => ψ (p.2, p.1)) x = markovM ε ψ (x.2, x.1) := by
  have hx : axialJumpX ε (fun p => ψ (p.2, p.1)) x = axialJumpY ε ψ (x.2, x.1) := rfl
  have hy : axialJumpY ε (fun p => ψ (p.2, p.1)) x = axialJumpX ε ψ (x.2, x.1) := rfl
  unfold markovM; rw [hx, hy]; ring

noncomputable def axDiff (ε : ℝ) (ψ : ℝ × ℝ → ℝ) (x z : ℝ × ℝ) (s : ℝ) : ℝ :=
  jumpKernel ε s *
    ((ψ (x.1 + s + z.1, x.2 + z.2) + ψ (x.1 + s - z.1, x.2 - z.2) - 2 * ψ (x.1 + s, x.2)) +
     (ψ (x.1 - s + z.1, x.2 + z.2) + ψ (x.1 - s - z.1, x.2 - z.2) - 2 * ψ (x.1 - s, x.2)))

lemma axDiff_eq {ε : ℝ} (hε : 0 < ε) {ψ : ℝ × ℝ → ℝ} (hψ : HeatAdm ψ) (x z : ℝ × ℝ) :
    axialJumpX ε ψ (x + z) + axialJumpX ε ψ (x - z) - 2 * axialJumpX ε ψ x =
        ∫ s : ℝ, axDiff ε ψ x z s ∧
      Integrable (axDiff ε ψ x z) volume := by
  obtain ⟨Mψ, _, hMψ⟩ := hψ.2.2
  have hi_ax : ∀ y : ℝ × ℝ,
      Integrable (fun s => jumpKernel ε s * (ψ (y.1 + s, y.2) + ψ (y.1 - s, y.2))) volume :=
    fun y => ((jumpKernel_integrable hε).mul_const (2 * Mψ)).mono'
      ((jumpKernel_measurable ε).aestronglyMeasurable.mul
        ((hψ.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
          (hψ.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (by linarith [hMψ (y.1 + s, y.2), hMψ (y.1 - s, y.2)]))
          (jumpKernel_nonneg hε s))
  have hpt : ∀ s : ℝ,
      (((fun s => jumpKernel ε s * (ψ ((x + z).1 + s, (x + z).2) + ψ ((x + z).1 - s, (x + z).2))) +
        (fun s => jumpKernel ε s * (ψ ((x - z).1 + s, (x - z).2) + ψ ((x - z).1 - s, (x - z).2)))) -
        ((2 : ℝ) • fun s => jumpKernel ε s * (ψ (x.1 + s, x.2) + ψ (x.1 - s, x.2)))) s =
          axDiff ε ψ x z s := fun s => by
    have hp1 : ((x + z).1 + s, (x + z).2) = (x.1 + s + z.1, x.2 + z.2) := Prod.ext (by dsimp; ring) rfl
    have hm1 : ((x - z).1 + s, (x - z).2) = (x.1 + s - z.1, x.2 - z.2) := Prod.ext (by dsimp; ring) rfl
    have hp2 : ((x + z).1 - s, (x + z).2) = (x.1 - s + z.1, x.2 + z.2) := Prod.ext (by dsimp; ring) rfl
    have hm2 : ((x - z).1 - s, (x - z).2) = (x.1 - s - z.1, x.2 - z.2) := Prod.ext (by dsimp; ring) rfl
    dsimp only [axDiff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hp1, hm1, hp2, hm2]; ring
  have hint : Integrable (axDiff ε ψ x z) volume :=
    (((hi_ax (x + z)).add (hi_ax (x - z))).sub ((hi_ax x).smul 2)).congr
      (Filter.Eventually.of_forall hpt)
  have heq : axialJumpX ε ψ (x + z) + axialJumpX ε ψ (x - z) - 2 * axialJumpX ε ψ x =
      ∫ s : ℝ, axDiff ε ψ x z s := by
    let f1 : ℝ → ℝ := fun s => jumpKernel ε s * (ψ ((x + z).1 + s, (x + z).2) + ψ ((x + z).1 - s, (x + z).2))
    let f2 : ℝ → ℝ := fun s => jumpKernel ε s * (ψ ((x - z).1 + s, (x - z).2) + ψ ((x - z).1 - s, (x - z).2))
    let f3 : ℝ → ℝ := fun s => jumpKernel ε s * (ψ (x.1 + s, x.2) + ψ (x.1 - s, x.2))
    have hf12 : Integrable (fun s => f1 s + f2 s) volume := (hi_ax (x + z)).add (hi_ax (x - z))
    have hf3 : Integrable (fun s => 2 * f3 s) volume := (hi_ax x).const_mul 2
    have heq0 : (∫ s, f1 s + f2 s - 2 * f3 s) =
        (∫ s, f1 s) + (∫ s, f2 s) - 2 * (∫ s, f3 s) := by
      rw [integral_sub hf12 hf3, integral_add (hi_ax (x + z)) (hi_ax (x - z)), integral_const_mul]
    calc axialJumpX ε ψ (x + z) + axialJumpX ε ψ (x - z) - 2 * axialJumpX ε ψ x
        = (∫ s, f1 s) + (∫ s, f2 s) - 2 * (∫ s, f3 s) := rfl
      _ = ∫ s, f1 s + f2 s - 2 * f3 s := heq0.symm
      _ = ∫ s : ℝ, axDiff ε ψ x z s := integral_congr_ae (Filter.Eventually.of_forall hpt)
  exact ⟨heq, hint⟩

end C47aHardyLittlewoodUB
