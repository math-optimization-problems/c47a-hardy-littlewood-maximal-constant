module

public import HardyLittlewoodMaximalUB.BalayageOuterFubini


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private instance volume_prod_isAddHaar_outer : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance volume_prod_isNegInv_outer : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

private lemma volume_diamond_eq_zero :
    volume {w : ℝ × ℝ | |w.1| + |w.2| = rVal} = 0 := by
  let S : Set (ℝ × ℝ) := {w | |w.1| + |w.2| = rVal}
  have hm : MeasurableSet S :=
    (isClosed_eq ((continuous_fst.abs).add (continuous_snd.abs)) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := fun x => by
    have hsub : Prod.mk x ⁻¹' S ⊆ ({rVal - |x|, -(rVal - |x|)} : Set ℝ) := fun y hy => by
      change |x| + |y| = rVal at hy
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases abs_choice y with h | h <;> [left; right] <;> linarith
    refine measure_mono_null hsub ?_
    rw [Set.insert_eq]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  simp_rw [hslice]; simp

private lemma integrableOn_abs_sub_rpow_Icc (c θ : ℝ) (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ => |c - t| ^ (1 - alphaVal)) (Set.Icc (-θ) θ) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -θ ≤ θ)).mp
    (intervalIntegrable_abs_sub_rpow (a := -θ) (b := θ) (u := c) (by linarith))
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact hi.congr_fun (fun t _ => by rw [abs_sub_comm]) measurableSet_Ioc

private lemma integrableOn_abs_sub_rpow_closedBall (c₁ c₂ θ : ℝ) (hθ : 0 < θ) :
    IntegrableOn (fun ξ : ℝ × ℝ => |c₁ - ξ.1| ^ (1 - alphaVal) + |c₂ - ξ.2| ^ (1 - alphaVal))
      (Metric.closedBall (0 : ℝ × ℝ) θ) := by
  have hsub : Metric.closedBall (0 : ℝ × ℝ) θ ⊆ Set.Icc (-θ) θ ×ˢ Set.Icc (-θ) θ := fun ξ hξ => by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hξ
    simp only [Real.norm_eq_abs] at hξ
    exact ⟨abs_le.mp ((le_max_left _ _).trans hξ), abs_le.mp ((le_max_right _ _).trans hξ)⟩
  have h1 := integrableOn_abs_sub_rpow_Icc c₁ θ hθ
  have h2 := integrableOn_abs_sub_rpow_Icc c₂ θ hθ
  have h1c : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-θ) θ) :=
    continuousOn_const.integrableOn_Icc
  have h1' : IntegrableOn (fun ξ : ℝ × ℝ => |c₁ - ξ.1| ^ (1 - alphaVal)) (Set.Icc (-θ) θ ×ˢ Set.Icc (-θ) θ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (MeasureTheory.Integrable.mul_prod h1 h1c).congr
      (Eventually.of_forall fun _ => mul_one _)
  have h2' : IntegrableOn (fun ξ : ℝ × ℝ => |c₂ - ξ.2| ^ (1 - alphaVal)) (Set.Icc (-θ) θ ×ˢ Set.Icc (-θ) θ) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (MeasureTheory.Integrable.mul_prod h1c h2).congr
      (Eventually.of_forall fun _ => one_mul _)
  exact (h1'.add h2').mono_set hsub

private lemma aOpTrunc_kCand_lower_bound {θ : ℝ} (_hθ : 0 < θ) {C_sp C₁ C₀ : ℝ}
    (hb_sp : ∀ η : ℝ, 0 < η → ∀ x y : ℝ, |hxTrunc η (fun a => kSpline a.1 a.2) x y| ≤ C_sp)
    (hb_rad : ∀ x y η : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 < η → (θ ≤ x ∨ θ ≤ y) →
      -(C₁ * x ^ (1 - alphaVal) + C₀) ≤ hxTrunc η (fun a => kRad a.1 a.2) x y)
    {w : ℝ × ℝ} (hw1 : w.1 ≠ 0) (hw2 : w.2 ≠ 0) (hwsum : |w.1| + |w.2| ≠ rVal)
    (hθ_side : θ ≤ |w.1| ∨ θ ≤ |w.2|) {η : ℝ} (hη : 0 < η) :
    -(2 * (2 * C_sp + ((cRadNum : ℝ) / coeffDen) *
        (C₁ * (|w.1| ^ (1 - alphaVal) + |w.2| ^ (1 - alphaVal)) + 2 * C₀))) ≤
      aOpTrunc η (fun a => kCand a.1 a.2) w.1 w.2 := by
  let c : ℝ := (cRadNum : ℝ) / coeffDen
  have hc0 : 0 ≤ c := by positivity
  have hx_split : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → |u| + |v| ≠ rVal →
      hxTrunc η (fun a => kCand a.1 a.2) u v =
        hxTrunc η (fun a => kSpline a.1 a.2) |u| |v| + c * hxTrunc η (fun a => kRad a.1 a.2) |u| |v| :=
    fun u v hu hv huv => by
      dsimp only [hxTrunc]
      have hi_sp := (hxOp_kSpline_integrable |u| |v|).mono_set (Set.Ioi_subset_Ioi hη.le)
      have hi_rd := (hxOp_kRad_integrable (abs_pos.mpr hu) (abs_pos.mpr hv) huv).mono_set
        (Set.Ioi_subset_Ioi hη.le)
      rw [setIntegral_congr_fun measurableSet_Ioi (fun s _ => hxIntegrand_kCand_abs u v s)]
      have hpt : ∀ s, hxIntegrand (fun a => kCand a.1 a.2) |u| |v| s =
          hxIntegrand (fun a => kSpline a.1 a.2) |u| |v| s +
          c * hxIntegrand (fun a => kRad a.1 a.2) |u| |v| s := fun s => by
        dsimp only [hxIntegrand, kCand, c]; ring
      simp_rw [hpt]
      rw [integral_add hi_sp (hi_rd.const_mul c), integral_const_mul]
  have hy_eq : hyTrunc η (fun a => kCand a.1 a.2) w.1 w.2 =
      hxTrunc η (fun a => kCand a.1 a.2) w.2 w.1 := by
    have hk_sw : (fun p : ℝ × ℝ => kCand p.2 p.1) = fun a => kCand a.1 a.2 := by
      funext p; exact kCand_swap p.1 p.2
    dsimp only [hyTrunc]; rw [hk_sw]
  have hs1 := (abs_le.mp (hb_sp η hη |w.1| |w.2|)).1
  have hs2 := (abs_le.mp (hb_sp η hη |w.2| |w.1|)).1
  have hr1 := mul_le_mul_of_nonneg_left
    (hb_rad |w.1| |w.2| η (abs_pos.mpr hw1) (abs_pos.mpr hw2) hwsum hη hθ_side) hc0
  have hr2 := mul_le_mul_of_nonneg_left
    (hb_rad |w.2| |w.1| η (abs_pos.mpr hw2) (abs_pos.mpr hw1) (by rw [add_comm]; exact hwsum) hη hθ_side.symm) hc0
  have hx_eq := hx_split w.1 w.2 hw1 hw2 hwsum
  have hy_eq' := hx_split w.2 w.1 hw2 hw1 (by rw [add_comm]; exact hwsum)
  dsimp only [aOpTrunc]; rw [hx_eq, hy_eq, hy_eq']; linarith

private lemma moll_term_add_nonneg {m M_m B a g : ℝ} (hm0 : 0 ≤ m) (hmM : m ≤ M_m)
    (hB0 : 0 ≤ B) (hlb : -B ≤ a) (hg : 1 + M_m * B ≤ g) : 0 ≤ m * a + g := by
  have h1 : -(m * B) ≤ m * a := by
    calc -(m * B) = m * (-B) := by ring
      _ ≤ m * a := mul_le_mul_of_nonneg_left hlb hm0
  have h2 : m * B ≤ M_m * B := mul_le_mul_of_nonneg_right hmM hB0
  linarith

private lemma moll_liminf_ge_ofReal
    (hC1 : ∀ x y : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 ≤ aOp (fun a => kCand a.1 a.2) x y)
    {m g : ℝ} (hm0 : 0 ≤ m) {w : ℝ × ℝ} (hw1 : w.1 ≠ 0) (hw2 : w.2 ≠ 0) (hwsum : |w.1| + |w.2| ≠ rVal) :
    ENNReal.ofReal g ≤ Filter.liminf (fun n : ℕ =>
      ENNReal.ofReal (m * aOpTrunc (1 / (n + 1 : ℝ)) (fun a => kCand a.1 a.2) w.1 w.2 + g)) atTop := by
  have hix := hxIntegrand_kCand_integrableOn hw1 hw2 hwsum
  have hk_sw : (fun p : ℝ × ℝ => kCand p.2 p.1) = fun a => kCand a.1 a.2 := by
    funext p; exact kCand_swap p.1 p.2
  have hiy : IntegrableOn (hxIntegrand (fun p => kCand p.2 p.1) w.2 w.1) (Set.Ioi (0 : ℝ)) := by
    rw [hk_sw]; exact hxIntegrand_kCand_integrableOn hw2 hw1 (by rw [add_comm]; exact hwsum)
  have htend := ((tendsto_aOpTrunc hix hiy).const_mul m).add_const g
  have hlim := ((ENNReal.continuous_ofReal.tendsto _).comp htend).liminf_eq
  simp only [Function.comp_def] at hlim
  rw [hlim]
  refine ENNReal.ofReal_le_ofReal ?_
  have haop_nn : 0 ≤ aOp (fun a => kCand a.1 a.2) w.1 w.2 := by
    rw [aOp_kCand_abs]; exact hC1 _ _ (abs_pos.mpr hw1) (abs_pos.mpr hw2) hwsum
  linarith [mul_nonneg hm0 haop_nn]

theorem aOp_kCandMoll_nonneg_of_outer
    (hC1 : ∀ x y : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 ≤ aOp (fun a => kCand a.1 a.2) x y)
    {θ : ℝ} (hθ : 0 < θ) {z : ℝ × ℝ} (hz : 2 * θ ≤ ‖z‖) :
    0 ≤ aOp (kCandMoll θ) z.1 z.2 := by
  let Sξ := Metric.closedBall (0 : ℝ × ℝ) θ
  let μξ := volume.restrict Sξ
  obtain ⟨ξ₀, _, hξ₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) θ).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hθ.le⟩ (moll_contDiff θ).continuous.abs.continuousOn
  let M_m := |moll θ ξ₀|
  have hm_bd : ∀ ξ ∈ Sξ, |moll θ ξ| ≤ M_m := fun ξ hξ => hξ₀ hξ
  obtain ⟨C_sp, hCsp, hb_sp⟩ := hxTrunc_kSpline_abs_le
  obtain ⟨C₁, C₀, hC1', hC0, hb_rad⟩ := hxTrunc_kRad_lower_bound hθ
  let c : ℝ := (cRadNum : ℝ) / coeffDen
  have hc0 : 0 ≤ c := by positivity
  let B : ℝ × ℝ → ℝ := fun w => 2 * (2 * C_sp + c * (C₁ * (|w.1| ^ (1 - alphaVal) + |w.2| ^ (1 - alphaVal)) + 2 * C₀))
  let G : ℝ × ℝ → ℝ := fun ξ => 1 + M_m * B (z - ξ)
  have hB0 : ∀ w, 0 ≤ B w := fun w => by
    have hnn : 0 ≤ |w.1| ^ (1 - alphaVal) + |w.2| ^ (1 - alphaVal) :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have h1 : 0 ≤ C₁ * (|w.1| ^ (1 - alphaVal) + |w.2| ^ (1 - alphaVal)) + 2 * C₀ :=
      add_nonneg (mul_nonneg hC1' hnn) (by linarith)
    dsimp only [B]; linarith [mul_nonneg hc0 h1]
  have hG1 : ∀ ξ, 1 ≤ G ξ := fun ξ => by
    dsimp only [G]; linarith [mul_nonneg (abs_nonneg (moll θ ξ₀)) (hB0 (z - ξ))]
  have hS_lt : volume Sξ < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) θ).measure_lt_top
  have h1_int : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) μξ := integrableOn_const (hs := hS_lt.ne)
  have hG_int : Integrable G μξ := by
    have hpow : Integrable (fun ξ : ℝ × ℝ => |z.1 - ξ.1| ^ (1 - alphaVal) + |z.2 - ξ.2| ^ (1 - alphaVal)) μξ :=
      integrableOn_abs_sub_rpow_closedBall z.1 z.2 θ hθ
    have hB_int : Integrable (fun ξ : ℝ × ℝ => B (z - ξ)) μξ := by
      have hb1 := (((h1_int.const_mul (2 * C_sp)).add
        (((hpow.const_mul C₁).add (h1_int.const_mul (2 * C₀))).const_mul c)).const_mul 2)
      refine hb1.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only [B, Pi.add_apply]; simp only [mul_one]; rfl
    exact (h1_int.add (hB_int.const_mul M_m)).congr (Eventually.of_forall fun ξ => by dsimp only [G, Pi.add_apply])
  have hG_pos : 0 < ∫ ξ, G ξ ∂μξ := by
    have hvol : 0 < (volume Sξ).toReal :=
      ENNReal.toReal_pos ((Metric.measure_ball_pos volume 0 hθ).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
        hS_lt.ne
    have hle : ∫ ξ, (1 : ℝ) ∂μξ ≤ ∫ ξ, G ξ ∂μξ := integral_mono h1_int hG_int fun ξ => hG1 ξ
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def] at hle
    dsimp only [μξ] at hle; rw [Measure.restrict_apply_univ] at hle
    exact hvol.trans_le hle
  let η : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  let Bad : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 = 0 ∨ w.2 = 0} ∪ {w : ℝ × ℝ | |w.1| + |w.2| = rVal}
  have hBad_meas : MeasurableSet Bad :=
    ((isClosed_eq continuous_fst continuous_const).union (isClosed_eq continuous_snd continuous_const)).measurableSet.union
      (isClosed_eq (continuous_fst.abs.add continuous_snd.abs) continuous_const).measurableSet
  have hpre_null : volume ((fun ξ : ℝ × ℝ => z - ξ) ⁻¹' Bad) = 0 := by
    have hmp : MeasurePreserving (fun ξ : ℝ × ℝ => z - ξ) volume volume := by
      have heq : (fun ξ : ℝ × ℝ => z - ξ) = (fun w => z + w) ∘ (fun ξ => -ξ) := by
        ext ξ <;> simp [sub_eq_add_neg]
      rw [heq]
      exact (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) z).comp (Measure.measurePreserving_neg volume)
    rw [hmp.measure_preimage hBad_meas.nullMeasurableSet]
    exact measure_union_null volume_axes_zero volume_diamond_eq_zero
  have hae : ∀ᵐ ξ ∂μξ, ξ ∈ Sξ ∧ z - ξ ∉ Bad :=
    (ae_restrict_mem measurableSet_closedBall).and (ae_restrict_of_ae (compl_mem_ae_iff.mpr hpre_null))
  let F : ℕ → ℝ × ℝ → ℝ := fun n ξ =>
    moll θ ξ * aOpTrunc (η n) (fun a => kCand a.1 a.2) (z.1 - ξ.1) (z.2 - ξ.2)
  let H : ℕ → ℝ × ℝ → ℝ := fun n ξ => F n ξ + G ξ
  have hH_int : ∀ n, Integrable (H n) μξ := fun n =>
    (aOpTrunc_kCandMoll_eq hθ (hη n) z).2.add hG_int
  have hH_ae : ∀ᵐ ξ ∂μξ, (∀ n, 0 ≤ H n ξ) ∧
      ENNReal.ofReal (G ξ) ≤ Filter.liminf (fun n => ENNReal.ofReal (H n ξ)) atTop := by
    filter_upwards [hae] with ξ ⟨hξS, hξB⟩
    have hw1 : (z - ξ).1 ≠ 0 := fun h => hξB (Or.inl (Or.inl h))
    have hw2 : (z - ξ).2 ≠ 0 := fun h => hξB (Or.inl (Or.inr h))
    have hwsum : |(z - ξ).1| + |(z - ξ).2| ≠ rVal := fun h => hξB (Or.inr h)
    have hθ_side : θ ≤ |(z - ξ).1| ∨ θ ≤ |(z - ξ).2| := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hξS
      rw [Prod.norm_def] at hz
      simp only [Real.norm_eq_abs] at hξS hz
      have hξ1 := (le_max_left _ _).trans hξS
      have hξ2 := (le_max_right _ _).trans hξS
      change θ ≤ |z.1 - ξ.1| ∨ θ ≤ |z.2 - ξ.2|
      rcases le_max_iff.mp hz with h | h
      · left; linarith [abs_sub_abs_le_abs_sub z.1 ξ.1]
      · right; linarith [abs_sub_abs_le_abs_sub z.2 ξ.2]
    constructor
    · intro n
      have hlb := aOpTrunc_kCand_lower_bound hθ hb_sp hb_rad hw1 hw2 hwsum hθ_side (hη n)
      exact moll_term_add_nonneg (g := G ξ) (moll_nonneg hθ ξ) (abs_le.mp (hm_bd ξ hξS)).2
        (hB0 (z - ξ)) hlb le_rfl
    · have hml := moll_liminf_ge_ofReal hC1 (g := G ξ) (w := (z.1 - ξ.1, z.2 - ξ.2))
        (moll_nonneg hθ ξ) hw1 hw2 hwsum
      simpa only [H, F, η] using hml
  have hG_nn : ∀ᵐ ξ ∂μξ, 0 ≤ G ξ := Eventually.of_forall fun ξ => le_trans (by norm_num) (hG1 ξ)
  have hfatou : ENNReal.ofReal (∫ ξ, G ξ ∂μξ) ≤
      Filter.liminf (fun n => ∫⁻ ξ, ENNReal.ofReal (H n ξ) ∂μξ) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hG_int hG_nn]
    calc ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂μξ
        ≤ ∫⁻ ξ, Filter.liminf (fun n => ENNReal.ofReal (H n ξ)) atTop ∂μξ :=
          lintegral_mono_ae (hH_ae.mono fun _ h => h.2)
      _ ≤ Filter.liminf (fun n => ∫⁻ ξ, ENNReal.ofReal (H n ξ) ∂μξ) atTop :=
          lintegral_liminf_le' fun n =>
            ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hH_int n).aestronglyMeasurable.aemeasurable
  have hlim_rhs : Filter.liminf (fun n => ∫⁻ ξ, ENNReal.ofReal (H n ξ) ∂μξ) atTop =
      ENNReal.ofReal (aOp (kCandMoll θ) z.1 z.2 + ∫ ξ, G ξ ∂μξ) := by
    have heq_n : ∀ n, ∫⁻ ξ, ENNReal.ofReal (H n ξ) ∂μξ =
        ENNReal.ofReal (aOpTrunc (η n) (kCandMoll θ) z.1 z.2 + ∫ ξ, G ξ ∂μξ) := fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hH_int n) (hH_ae.mono fun _ h => h.1 n)]
      congr 1; dsimp only [H]
      rw [integral_add (aOpTrunc_kCandMoll_eq hθ (hη n) z).2 hG_int,
        ← (aOpTrunc_kCandMoll_eq hθ (hη n) z).1]
    simp_rw [heq_n]
    have hixm : IntegrableOn (hxIntegrand (kCandMoll θ) z.1 z.2) (Set.Ioi (0 : ℝ)) :=
      (dirDiff_integrableOn_of_contDiff (kCandMoll_contDiff hθ) (kCandMoll_hasCompactSupport hθ) (1, 0) z).congr_fun
        (fun s _ => by
          dsimp only [hxIntegrand, dirDiff]
          rw [show z + s • (1, 0) = (z.1 + s, z.2) by ext <;> simp,
            show z - s • (1, 0) = (z.1 - s, z.2) by ext <;> simp,
            show z = (z.1, z.2) by ext <;> rfl]) measurableSet_Ioi
    have hiym : IntegrableOn (hxIntegrand (fun p => kCandMoll θ (p.2, p.1)) z.2 z.1) (Set.Ioi (0 : ℝ)) :=
      (dirDiff_integrableOn_of_contDiff (kCandMoll_contDiff hθ) (kCandMoll_hasCompactSupport hθ) (0, 1) z).congr_fun
        (fun s _ => by
          dsimp only [hxIntegrand, dirDiff]
          rw [show z + s • (0, 1) = (z.1, z.2 + s) by ext <;> simp,
            show z - s • (0, 1) = (z.1, z.2 - s) by ext <;> simp,
            show z = (z.1, z.2) by ext <;> rfl]) measurableSet_Ioi
    have hlim := ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_aOpTrunc hixm hiym).add_const (∫ ξ, G ξ ∂μξ))).liminf_eq
    simpa only [Function.comp_def] using hlim
  rw [hlim_rhs] at hfatou
  have hsum_pos : 0 < aOp (kCandMoll θ) z.1 z.2 + ∫ ξ, G ξ ∂μξ :=
    ENNReal.ofReal_pos.mp (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hG_pos) hfatou)
  linarith [(ENNReal.ofReal_le_ofReal_iff hsum_pos.le).mp hfatou]

end C47aHardyLittlewoodUB
