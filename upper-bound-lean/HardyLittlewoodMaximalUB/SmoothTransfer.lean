module

public import HardyLittlewoodMaximalUB.WeakTypeVitali


@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise

namespace C47aHardyLittlewoodUB

lemma lintegral_closedSquare_eq_shift (x : ℝ × ℝ) (r : ℝ) (φ : ℝ × ℝ → ENNReal)
    (hφ : Measurable φ) :
    ∫⁻ y in closedSquare x r, φ y =
      ∫⁻ z in closedSquare (0 : ℝ × ℝ) r, φ (x + z) := by
  rw [← lintegral_indicator (measurableSet_closedSquare x r),
      ← lintegral_indicator (measurableSet_closedSquare (0 : ℝ × ℝ) r),
      Measure.volume_eq_prod]
  have hm1 : Measurable (fun y : ℝ × ℝ => (closedSquare x r).indicator φ y) :=
    hφ.indicator (measurableSet_closedSquare x r)
  have hm2 : Measurable (fun z : ℝ × ℝ => (closedSquare (0 : ℝ × ℝ) r).indicator (fun w => φ (x + w)) z) :=
    (hφ.comp (measurable_const.add measurable_id)).indicator (measurableSet_closedSquare (0 : ℝ × ℝ) r)
  rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  rw [← lintegral_add_left_eq_self (μ := volume)
    (fun y1 : ℝ => ∫⁻ y2 : ℝ, (closedSquare x r).indicator φ (y1, y2) ∂volume) x.1]
  refine lintegral_congr fun z1 => ?_
  rw [← lintegral_add_left_eq_self (μ := volume)
    (fun y2 : ℝ => (closedSquare x r).indicator φ (x.1 + z1, y2)) x.2]
  refine lintegral_congr fun z2 => ?_
  have hmem : (x.1 + z1, x.2 + z2) ∈ closedSquare x r ↔ (z1, z2) ∈ closedSquare (0 : ℝ × ℝ) r := by
    simp only [closedSquare, Set.mem_prod, Set.mem_Icc, Prod.fst_zero, Prod.snd_zero]
    constructor <;> rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  by_cases hz : (z1, z2) ∈ closedSquare (0 : ℝ × ℝ) r
  · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]; rfl
  · rw [Set.indicator_of_notMem (fun h => hz (hmem.mp h)), Set.indicator_of_notMem hz]

lemma M2_eq_iSup_rat (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    M2 g x = ⨆ q : {q : ℚ // 0 < q},
      (volume (closedSquare x (q.1 : ℝ)))⁻¹ *
        ∫⁻ y in closedSquare x (q.1 : ℝ), ENNReal.ofReal |g y| := by
  refine le_antisymm ?_ (iSup_le fun q => le_iSup
    (fun r : {r : ℝ // 0 < r} => (volume (closedSquare x r.1))⁻¹ *
      ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|) ⟨q.1, Rat.cast_pos.mpr q.2⟩)
  refine iSup_le fun r => ?_
  have hr : 0 < r.1 := r.2
  have hest : ∀ n : ℕ, (ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))⁻¹ *
      ((volume (closedSquare x r.1))⁻¹ * ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|) ≤
      ⨆ q : {q : ℚ // 0 < q},
        (volume (closedSquare x (q.1 : ℝ)))⁻¹ *
          ∫⁻ y in closedSquare x (q.1 : ℝ), ENNReal.ofReal |g y| := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let ε : ℝ := min r.1 (δ * r.1 ^ 2 / (3 * r.1 + 1))
    have hε : 0 < ε := lt_min hr (by positivity)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (lt_add_of_pos_right r.1 hε)
    have hq_pos : 0 < q := Rat.cast_pos.mp (lt_trans hr hq_lo)
    have hq_le : (q : ℝ) ≤ 2 * r.1 := by
      have : ε ≤ r.1 := min_le_left _ _
      linarith
    have hq_sq : (q : ℝ) ^ 2 ≤ (1 + δ) * r.1 ^ 2 := by
      have h1 : (q : ℝ) - r.1 ≤ δ * r.1 ^ 2 / (3 * r.1 + 1) :=
        le_trans (by linarith) (min_le_right _ _)
      have h2 : (q : ℝ) + r.1 ≤ 3 * r.1 + 1 := by linarith
      have hdiff : ((q : ℝ) - r.1) * ((q : ℝ) + r.1) ≤ δ * r.1 ^ 2 := by
        calc ((q : ℝ) - r.1) * ((q : ℝ) + r.1)
            ≤ (δ * r.1 ^ 2 / (3 * r.1 + 1)) * (3 * r.1 + 1) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = δ * r.1 ^ 2 := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have hsub : closedSquare x r.1 ⊆ closedSquare x (q : ℝ) := by
      intro y hy
      simp only [closedSquare, Set.mem_prod, Set.mem_Icc] at hy ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hv_le : volume (closedSquare x (q : ℝ)) ≤
        ENNReal.ofReal (1 + δ) * volume (closedSquare x r.1) := by
      rw [volume_closedSquare _ (Rat.cast_pos.mpr hq_pos).le, volume_closedSquare _ hr.le,
          ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have hinv_le : (ENNReal.ofReal (1 + δ))⁻¹ * (volume (closedSquare x r.1))⁻¹ ≤
        (volume (closedSquare x (q : ℝ)))⁻¹ := by
      have h1δ_pos : ENNReal.ofReal (1 + δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [← ENNReal.mul_inv (Or.inl h1δ_pos) (Or.inl ENNReal.ofReal_ne_top)]
      exact ENNReal.inv_le_inv.mpr hv_le
    calc (ENNReal.ofReal (1 + δ))⁻¹ *
          ((volume (closedSquare x r.1))⁻¹ * ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|)
        = ((ENNReal.ofReal (1 + δ))⁻¹ * (volume (closedSquare x r.1))⁻¹) *
            ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y| := by rw [← mul_assoc]
      _ ≤ (volume (closedSquare x (q : ℝ)))⁻¹ *
            ∫⁻ y in closedSquare x (q : ℝ), ENNReal.ofReal |g y| :=
          mul_le_mul hinv_le (lintegral_mono_set hsub) zero_le zero_le
      _ ≤ _ := le_iSup
            (fun q' : {q' : ℚ // 0 < q'} => (volume (closedSquare x (q'.1 : ℝ)))⁻¹ *
              ∫⁻ y in closedSquare x (q'.1 : ℝ), ENNReal.ofReal |g y|) ⟨q, hq_pos⟩
  let sup_inv : ENNReal := ⨆ n : ℕ, (ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))⁻¹
  have hone_le : (1 : ENNReal) ≤ sup_inv := by
    by_contra hlt
    push Not at hlt
    have hne : sup_inv ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
    have h1 : sup_inv.toReal < 1 := by
      simpa using ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt : sup_inv < ENNReal.ofReal 1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1)
    have hle : (ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))⁻¹ ≤ sup_inv :=
      le_iSup (fun m : ℕ => (ENNReal.ofReal (1 + 1 / ((m : ℝ) + 1)))⁻¹) n
    have hinv_eq : (ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))⁻¹ =
        ENNReal.ofReal (1 / (1 + 1 / ((n : ℝ) + 1))) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← one_div]
    rw [hinv_eq, ENNReal.ofReal_le_iff_le_toReal hne] at hle
    have hgap : (1 : ℝ) / ((n : ℝ) + 1) < (1 - sup_inv.toReal) := hn
    have hbad : sup_inv.toReal < 1 / (1 + 1 / ((n : ℝ) + 1)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [ENNReal.toReal_nonneg (a := sup_inv)]
    linarith
  calc (volume (closedSquare x r.1))⁻¹ * ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|
      ≤ sup_inv * ((volume (closedSquare x r.1))⁻¹ *
          ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|) := by
        simpa using mul_le_mul_of_nonneg_right hone_le zero_le
    _ = ⨆ n : ℕ, (ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))⁻¹ *
          ((volume (closedSquare x r.1))⁻¹ *
            ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|) := ENNReal.iSup_mul _ _
    _ ≤ _ := iSup_le hest

lemma measurable_M2_of_continuous_hasCompactSupport (g : ℝ × ℝ → ℝ)
    (hg : Continuous g) (hsupp : HasCompactSupport g) :
    Measurable (M2 g) := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ × ℝ, |g y| ≤ M := by
    rcases (hsupp.isCompact).bddAbove_image (hg.abs.continuousOn) with ⟨M₀, hM₀⟩
    refine ⟨max M₀ 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ tsupport g
    · exact le_trans (hM₀ ⟨y, hy, rfl⟩) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
      exact le_max_right _ _
  rcases hbdd with ⟨M, _, hM⟩
  have heach : ∀ r : ℝ, 0 < r →
      Continuous fun x : ℝ × ℝ =>
        (volume (closedSquare x r))⁻¹ * ∫⁻ y in closedSquare x r, ENNReal.ofReal |g y| := by
    intro r hr
    have hfun : (fun x : ℝ × ℝ => (volume (closedSquare x r))⁻¹ *
          ∫⁻ y in closedSquare x r, ENNReal.ofReal |g y|) =
        fun x : ℝ × ℝ => (ENNReal.ofReal (4 * r ^ 2))⁻¹ *
          ∫⁻ z in closedSquare (0 : ℝ × ℝ) r, ENNReal.ofReal |g (x + z)| := by
      ext x
      rw [volume_closedSquare x hr.le,
          lintegral_closedSquare_eq_shift x r (fun y => ENNReal.ofReal |g y|)
            (ENNReal.continuous_ofReal.measurable.comp hg.abs.measurable)]
    rw [hfun]
    let μr : Measure (ℝ × ℝ) := volume.restrict (closedSquare (0 : ℝ × ℝ) r)
    have : IsFiniteMeasure μr :=
      ⟨by dsimp [μr]; rw [Measure.restrict_apply_univ, volume_closedSquare _ hr.le]; exact ENNReal.ofReal_lt_top⟩
    have hcont_boch : Continuous fun x : ℝ × ℝ => ∫ z, |g (x + z)| ∂μr := by
      refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
      · exact fun x => (hg.comp (continuous_const.add continuous_id)).abs.aestronglyMeasurable
      · exact fun x => Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hM (x + z)
      · exact Filter.Eventually.of_forall fun z =>
          (hg.comp (continuous_id.add continuous_const)).abs
    have hcont_enn : Continuous fun x : ℝ × ℝ =>
        ∫⁻ z, ENNReal.ofReal |g (x + z)| ∂μr := by
      have heq : (fun x : ℝ × ℝ => ∫⁻ z, ENNReal.ofReal |g (x + z)| ∂μr) =
          fun x : ℝ × ℝ => ENNReal.ofReal (∫ z, |g (x + z)| ∂μr) := by
        ext x
        have hint : Integrable (fun z => |g (x + z)|) μr :=
          (integrable_const M).mono_nonneg
            ((hg.comp (continuous_const.add continuous_id)).abs.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall fun z => hM (x + z))
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z => abs_nonneg _)).symm
      rw [heq]
      exact ENNReal.continuous_ofReal.comp hcont_boch
    have hinv_ne_top : (ENNReal.ofReal (4 * r ^ 2))⁻¹ ≠ ⊤ := by
      simp only [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
      positivity
    exact (ENNReal.continuous_const_mul hinv_ne_top).comp hcont_enn
  simp_rw [funext (M2_eq_iSup_rat g)]
  exact Measurable.iSup fun q => (heach (q.1 : ℝ) (Rat.cast_pos.mpr q.2)).measurable

lemma isWeakType11Const_of_contDiff_nonneg_M2 {c : ℝ}
    (hsmooth : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∀ α : ℝ, 0 < α →
        ENNReal.ofReal α * volume {w : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond g w} ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (g y)) :
    ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∀ α : ℝ, 0 < α →
        ENNReal.ofReal α * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 g x} ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal |g y| := by
  intro g hg hsupp hg0 α hα
  let h : ℝ × ℝ → ℝ := fun w => g (rot45Equiv w)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := hg.comp rot45Equiv.contDiff
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hsupp.isCompact.image rot45Equiv.symm.continuous) ?_
    intro w hw
    exact ⟨rot45Equiv w, subset_tsupport g (by simpa [h] using hw), rot45Equiv.symm_apply_apply w⟩
  have hh0 : ∀ w, 0 ≤ h w := fun w => hg0 _
  have hrot := hsmooth h hh_cd hh_supp hh0 α hα
  let E : Set (ℝ × ℝ) := {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 g x}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_M2_of_continuous_hasCompactSupport g hg.continuous hsupp)
  have hpre : rot45Equiv ⁻¹' E = {w : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond h w} := by
    ext w
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [M_diamond_eq_M2 g w hg.continuous.measurable]
  have hvol_E : ENNReal.ofReal α * volume E =
      ENNReal.ofReal 2 * (ENNReal.ofReal α * volume {w : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond h w}) := by
    have hv := volume_rot45_preimage E hE_meas
    rw [hpre] at hv
    have h2ne : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    calc ENNReal.ofReal α * volume E
        = ENNReal.ofReal α * (ENNReal.ofReal 2 * ((ENNReal.ofReal 2)⁻¹ * volume E)) := by
            rw [← mul_assoc (ENNReal.ofReal 2), ENNReal.mul_inv_cancel h2ne ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal α * volume {w : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond h w}) := by
            rw [← hv]; ring
  have hint_g : ∫⁻ y, ENNReal.ofReal |g y| = ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (h w) := by
    have heq : (fun y => ENNReal.ofReal |g y|) = (fun y => ENNReal.ofReal (g y)) := by
      ext y; rw [abs_of_nonneg (hg0 y)]
    rw [heq]
    exact lintegral_rot45 (fun y => ENNReal.ofReal (g y))
      (ENNReal.continuous_ofReal.measurable.comp hg.continuous.measurable)
  rw [hvol_E, hint_g]
  calc ENNReal.ofReal 2 * (ENNReal.ofReal α * volume {w | ENNReal.ofReal α ≤ M_diamond h w})
      ≤ ENNReal.ofReal 2 * (ENNReal.ofReal c * ∫⁻ w, ENNReal.ofReal (h w)) :=
        mul_le_mul_of_nonneg_left hrot zero_le
    _ = ENNReal.ofReal c * (ENNReal.ofReal 2 * ∫⁻ w, ENNReal.ofReal (h w)) := by ring

lemma M2_subadditive (f g : ℝ × ℝ → ℝ) (hg_cont : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (x : ℝ × ℝ) :
    M2 f x ≤ M2 g x + M2 (fun y => |f y| - g y) x := by
  refine iSup_le fun r => ?_
  have hpt : ∀ y, ENNReal.ofReal |f y| ≤ ENNReal.ofReal |g y| + ENNReal.ofReal (abs (|f y| - g y)) := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg (hg0 y)]
    linarith [le_abs_self (|f y| - g y)]
  have hm : Measurable fun y => ENNReal.ofReal |g y| :=
    ENNReal.continuous_ofReal.measurable.comp hg_cont.abs.measurable
  calc (volume (closedSquare x r.1))⁻¹ * ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |f y|
      ≤ (volume (closedSquare x r.1))⁻¹ *
          ∫⁻ y in closedSquare x r.1, (ENNReal.ofReal |g y| + ENNReal.ofReal (abs (|f y| - g y))) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = (volume (closedSquare x r.1))⁻¹ *
          ((∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|) +
           (∫⁻ y in closedSquare x r.1, ENNReal.ofReal (abs (|f y| - g y)))) := by
        rw [lintegral_add_left hm]
    _ = ((volume (closedSquare x r.1))⁻¹ * ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |g y|) +
          ((volume (closedSquare x r.1))⁻¹ * ∫⁻ y in closedSquare x r.1, ENNReal.ofReal (abs (|f y| - g y))) :=
        mul_add _ _ _
    _ ≤ M2 g x + M2 (fun y => |f y| - g y) x := by
        dsimp only [M2]
        exact add_le_add
          (le_iSup (fun r' : {r' : ℝ // 0 < r'} =>
            (volume (closedSquare x r'.1))⁻¹ * ∫⁻ y in closedSquare x r'.1, ENNReal.ofReal |g y|) r)
          (le_iSup (fun r' : {r' : ℝ // 0 < r'} =>
            (volume (closedSquare x r'.1))⁻¹ *
              ∫⁻ y in closedSquare x r'.1, ENNReal.ofReal (abs (|f y| - g y))) r)

end C47aHardyLittlewoodUB
