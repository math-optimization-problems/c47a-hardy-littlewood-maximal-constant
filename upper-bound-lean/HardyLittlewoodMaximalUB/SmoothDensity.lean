module

public import HardyLittlewoodMaximalUB.SmoothTransfer


@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise Convolution

namespace C47aHardyLittlewoodUB

private lemma volume_prod_isAddHaarMeasure :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private lemma volume_prod_isNegInvariant :
    Measure.IsNegInvariant (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private lemma mollify_nonneg_approx {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧
      Integrable g volume ∧ (∫⁻ x, ENNReal.ofReal (abs (|f x| - g x))) ≤ ENNReal.ofReal η := by
  obtain ⟨g₀, hsupp0, hint0, hcont0, _⟩ := hf.abs.exists_hasCompactSupport_integral_sub_le (half_pos hη)
  let h₀ : ℝ × ℝ → ℝ := fun x => max (g₀ x) 0
  have hcont_h0 : Continuous h₀ := hcont0.max continuous_const
  have hsupp_h0 : HasCompactSupport h₀ := by
    refine hsupp0.mono ?_
    intro x hx
    change max (g₀ x) 0 ≠ 0 at hx
    change g₀ x ≠ 0
    intro hg
    simp [hg] at hx
  have hh0_nn : ∀ x, 0 ≤ h₀ x := fun x => le_max_right _ _
  have hh0_int : Integrable h₀ volume := hcont_h0.integrable_of_hasCompactSupport hsupp_h0
  have hh0_l1 : ∫ x, ‖|f x| - h₀ x‖ ≤ η / 2 := by
    have hpt : ∀ x, ‖|f x| - h₀ x‖ ≤ ‖|f x| - g₀ x‖ := by
      intro x
      simp only [Real.norm_eq_abs, h₀]
      rcases le_total (g₀ x) 0 with hg | hg
      · rw [max_eq_right hg, sub_zero, abs_abs]
        calc |f x| ≤ |f x| - g₀ x := by linarith
          _ ≤ |(|f x| - g₀ x)| := le_abs_self _
      · rw [max_eq_left hg]
    have hintL : Integrable (fun x => ‖|f x| - h₀ x‖) volume := (hf.abs.sub hh0_int).norm
    have hintR : Integrable (fun x => ‖|f x| - g₀ x‖) volume :=
      (hf.abs.sub (hcont0.integrable_of_hasCompactSupport hsupp0)).norm
    exact le_trans (integral_mono hintL hintR hpt) hint0
  obtain ⟨R₀, hR₀⟩ := hsupp_h0.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0
  have htsupp_ball : tsupport h₀ ⊆ Metric.closedBall (0 : ℝ × ℝ) R :=
    Subset.trans hR₀ (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  let V : ℝ := volume.real (Metric.closedBall (0 : ℝ × ℝ) (R + 1))
  let ε₁ : ℝ := (η / 2) / (V + 1)
  have hε₁ : 0 < ε₁ := by positivity [hη]
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (hsupp_h0.uniformContinuous_of_continuous hcont_h0) ε₁ hε₁
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g : ℝ × ℝ → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h₀
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := volume_prod_isAddHaarMeasure
  have : Measure.IsNegInvariant (volume : Measure (ℝ × ℝ)) := volume_prod_isNegInvariant
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.hasCompactSupport_normed (μ := volume)) (φ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞)))
      hh0_int.locallyIntegrable
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (φ.hasCompactSupport_normed) hsupp_h0
  have hg_nn : ∀ x, 0 ≤ g x := by
    intro x
    change 0 ≤ ∫ t, (φ.normed volume t) * h₀ (x - t)
    exact integral_nonneg fun t => mul_nonneg (φ.nonneg_normed t) (hh0_nn (x - t))
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_supp
  have hg_pt : ∀ x, ‖h₀ x - g x‖ ≤
      (Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator (fun _ => ε₁) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1)
    · rw [Set.indicator_of_mem hx, norm_sub_rev]
      refine ContDiffBump.dist_normed_convolution_le (φ := φ)
        hh0_int.aestronglyMeasurable fun y hy => ?_
      have hdist : dist y x < δ₀ := lt_of_lt_of_le (show dist y x < δ from hy) (min_le_left δ₀ 1)
      exact (huc hdist).le
    · rw [Set.indicator_of_notMem hx]
      have hxR : R + 1 < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hh0_x : h₀ x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have := htsupp_ball hmem
        simp only [Metric.mem_closedBall, dist_zero_right] at this
        linarith
      have hg_x : g x = 0 := by
        change ∫ t, (φ.normed volume t) * h₀ (x - t) = 0
        have hzero : ∀ t, (φ.normed volume t) * h₀ (x - t) = 0 := by
          intro t
          by_cases ht : t ∈ Function.support (φ.normed volume)
          · rw [ContDiffBump.support_normed_eq] at ht
            have ht1 : ‖t‖ < 1 := by
              have : dist t 0 < φ.rOut := ht
              rw [dist_zero_right] at this
              exact lt_of_lt_of_le this (min_le_right δ₀ 1)
            have hxt : R < ‖x - t‖ := by
              have htri := norm_sub_le (x - t) (-t)
              have : (x - t) - (-t) = x := by abel
              rw [this, norm_neg] at htri
              linarith
            have hnot : x - t ∉ tsupport h₀ := fun hm => by
              have hb := htsupp_ball hm
              simp only [Metric.mem_closedBall, dist_zero_right] at hb
              linarith
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
          · rw [Function.notMem_support.mp ht, zero_mul]
        simp_rw [hzero, integral_zero]
      simp [hh0_x, hg_x]
  have hg_l1 : ∫ x, ‖h₀ x - g x‖ ≤ η / 2 := by
    have hintL : Integrable (fun x => ‖h₀ x - g x‖) volume := (hh0_int.sub hg_int).norm
    have hintR : Integrable ((Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator fun _ => ε₁) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    calc ∫ x, ‖h₀ x - g x‖
        ≤ ∫ x, (Metric.closedBall (0 : ℝ × ℝ) (R + 1)).indicator (fun _ => ε₁) x :=
          integral_mono hintL hintR hg_pt
      _ = V * ε₁ := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      _ ≤ η / 2 := by
          dsimp only [V, ε₁]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have htot : ∫ x, abs (|f x| - g x) ≤ η := by
    have hint_diff : Integrable (fun x => abs (|f x| - g x)) volume :=
      (hf.abs.sub hg_int).abs
    calc ∫ x, abs (|f x| - g x)
        ≤ ∫ x, (‖|f x| - h₀ x‖ + ‖h₀ x - g x‖) := by
          refine integral_mono hint_diff ((hf.abs.sub hh0_int).norm.add (hh0_int.sub hg_int).norm) fun x => ?_
          simpa [Real.norm_eq_abs] using abs_sub_le (|f x|) (h₀ x) (g x)
      _ = (∫ x, ‖|f x| - h₀ x‖) + (∫ x, ‖h₀ x - g x‖) :=
          integral_add (hf.abs.sub hh0_int).norm (hh0_int.sub hg_int).norm
      _ ≤ η / 2 + η / 2 := add_le_add hh0_l1 hg_l1
      _ = η := add_halves η
  refine ⟨g, hg_cd, hg_supp, hg_nn, hg_int, ?_⟩
  have hint_diff2 : Integrable (fun x => abs (|f x| - g x)) volume :=
    (hf.abs.sub hg_int).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint_diff2
      (Filter.Eventually.of_forall fun x => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal htot

theorem isWeakType11Const_of_contDiff_nonneg_rot {c : ℝ} (hc : 0 ≤ c)
    (hsmooth : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∀ α : ℝ, 0 < α →
        ENNReal.ofReal α * volume {w : ℝ × ℝ | ENNReal.ofReal α ≤ M_diamond g w} ≤
          ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (g y)) :
    IsWeakType11Const c := by
  have hsm2 := isWeakType11Const_of_contDiff_nonneg_M2 hsmooth
  refine ⟨hc, fun f hf α hα => ?_⟩
  let I : ENNReal := ∫⁻ y, ENNReal.ofReal |f y|
  have hstep_delta : ∀ n : ℕ,
      let δ : ℝ := 1 / ((n : ℝ) + 2)
      ENNReal.ofReal ((1 - δ) * α) * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} ≤
        ENNReal.ofReal c * I := by
    intro n δ
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    have hδ1 : δ < 1 := by
      dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    let E : Set (ℝ × ℝ) := {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x}
    have hη_bound : ∀ η : ℝ, 0 < η →
        ENNReal.ofReal ((1 - δ) * α) * volume E ≤
          ENNReal.ofReal c * I +
            (ENNReal.ofReal c + ENNReal.ofReal ((1 - δ) / δ * 16)) * ENNReal.ofReal η := by
      intro η hη
      obtain ⟨g, hg_cd, hg_supp, hg0, hg_int, hdiff_l1⟩ := mollify_nonneg_approx hf hη
      have hcov : E ⊆ {x | ENNReal.ofReal ((1 - δ) * α) ≤ M2 g x} ∪
          {x | ENNReal.ofReal (δ * α) ≤ M2 (fun y => |f y| - g y) x} := by
        intro x hx
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        have hsum : M2 g x + M2 (fun y => |f y| - g y) x <
            ENNReal.ofReal ((1 - δ) * α) + ENNReal.ofReal (δ * α) :=
          ENNReal.add_lt_add hnot.1 hnot.2
        have hadd : ENNReal.ofReal ((1 - δ) * α) + ENNReal.ofReal (δ * α) = ENNReal.ofReal α := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        have hlt := lt_of_le_of_lt (M2_subadditive f g hg_cd.continuous hg0 x) (hadd ▸ hsum)
        exact absurd hx (not_le_of_gt hlt)
      have hvol_le : volume E ≤ volume {x | ENNReal.ofReal ((1 - δ) * α) ≤ M2 g x} +
          volume {x | ENNReal.ofReal (δ * α) ≤ M2 (fun y => |f y| - g y) x} :=
        le_trans (measure_mono hcov) (measure_union_le _ _)
      have h1 := hsm2 g hg_cd hg_supp hg0 ((1 - δ) * α) (mul_pos h1δ hα)
      have h2 := isWeakType11Const_16.2 (fun y => |f y| - g y) (hf.abs.sub hg_int)
        (δ * α) (mul_pos hδ0 hα)
      have htot_boch : (∫ y, |g y|) ≤ (∫ y, |f y|) + η := by
        have hle : ∀ y, |g y| ≤ |f y| + abs (|f y| - g y) := fun y => by
          rw [abs_of_nonneg (hg0 y)]
          linarith [neg_le_abs (|f y| - g y)]
        have hint_diff : Integrable (fun y => abs (|f y| - g y)) volume :=
          (hf.abs.sub hg_int).abs
        have hint_g_abs : Integrable (fun y => |g y|) volume := hg_int.abs
        have hint_f_abs : Integrable (fun y => |f y|) volume := hf.abs
        have hdiff_real : ∫ y, abs (|f y| - g y) ≤ η := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_diff
            (Filter.Eventually.of_forall fun y => abs_nonneg (|f y| - g y))] at hdiff_l1
          exact (ENNReal.ofReal_le_ofReal_iff hη.le).mp hdiff_l1
        calc ∫ y, |g y|
            ≤ ∫ y, (|f y| + abs (|f y| - g y)) := integral_mono hint_g_abs (hint_f_abs.add hint_diff) hle
          _ = (∫ y, |f y|) + ∫ y, abs (|f y| - g y) := integral_add hint_f_abs hint_diff
          _ ≤ (∫ y, |f y|) + η := add_le_add le_rfl hdiff_real
      have hg_l1_le : (∫⁻ y, ENNReal.ofReal |g y|) ≤ I + ENNReal.ofReal η := by
        have hint_g_abs : Integrable (fun y => |g y|) volume := hg_int.abs
        have hint_f_abs : Integrable (fun y => |f y|) volume := hf.abs
        have hI_eq : I = ENNReal.ofReal (∫ y, |f y|) :=
          (ofReal_integral_eq_lintegral_ofReal hint_f_abs
            (Filter.Eventually.of_forall fun y => abs_nonneg (f y))).symm
        rw [← ofReal_integral_eq_lintegral_ofReal hint_g_abs
            (Filter.Eventually.of_forall fun y => abs_nonneg (g y)),
            hI_eq, ← ENNReal.ofReal_add (integral_nonneg fun y => abs_nonneg (f y)) hη.le]
        exact ENNReal.ofReal_le_ofReal htot_boch
      have hterm1 : ENNReal.ofReal ((1 - δ) * α) * volume {x | ENNReal.ofReal ((1 - δ) * α) ≤ M2 g x} ≤
          ENNReal.ofReal c * (I + ENNReal.ofReal η) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hg_l1_le zero_le)
      have hterm2 : ENNReal.ofReal ((1 - δ) * α) *
            volume {x | ENNReal.ofReal (δ * α) ≤ M2 (fun y => |f y| - g y) x} ≤
          ENNReal.ofReal ((1 - δ) / δ * 16) * ENNReal.ofReal η := by
        have hscale : ENNReal.ofReal ((1 - δ) * α) =
            ENNReal.ofReal ((1 - δ) / δ) * ENNReal.ofReal (δ * α) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
        rw [hscale, mul_assoc]
        calc ENNReal.ofReal ((1 - δ) / δ) *
              (ENNReal.ofReal (δ * α) * volume {x | ENNReal.ofReal (δ * α) ≤ M2 (fun y => |f y| - g y) x})
            ≤ ENNReal.ofReal ((1 - δ) / δ) * (ENNReal.ofReal 16 * ENNReal.ofReal η) :=
              mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left hdiff_l1 zero_le))
                (zero_le (a := ENNReal.ofReal ((1 - δ) / δ)))
          _ = ENNReal.ofReal ((1 - δ) / δ * 16) * ENNReal.ofReal η := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal ((1 - δ) * α) * volume E
          ≤ ENNReal.ofReal ((1 - δ) * α) *
              (volume {x | ENNReal.ofReal ((1 - δ) * α) ≤ M2 g x} +
               volume {x | ENNReal.ofReal (δ * α) ≤ M2 (fun y => |f y| - g y) x}) :=
            mul_le_mul_of_nonneg_left hvol_le zero_le
        _ = ENNReal.ofReal ((1 - δ) * α) * volume {x | ENNReal.ofReal ((1 - δ) * α) ≤ M2 g x} +
              ENNReal.ofReal ((1 - δ) * α) * volume {x | ENNReal.ofReal (δ * α) ≤ M2 (fun y => |f y| - g y) x} :=
            mul_add _ _ _
        _ ≤ ENNReal.ofReal c * (I + ENNReal.ofReal η) + ENNReal.ofReal ((1 - δ) / δ * 16) * ENNReal.ofReal η :=
            add_le_add hterm1 hterm2
        _ = ENNReal.ofReal c * I +
              (ENNReal.ofReal c + ENNReal.ofReal ((1 - δ) / δ * 16)) * ENNReal.ofReal η := by
            rw [mul_add, add_assoc, ← add_mul]
    by_contra hlt
    push Not at hlt
    have hI_lt : ENNReal.ofReal c * I < ⊤ := lt_of_lt_of_le hlt le_top
    let B : ENNReal := min (ENNReal.ofReal ((1 - δ) * α) * volume E) (ENNReal.ofReal c * I + 1)
    have hltB : ENNReal.ofReal c * I < B := lt_min hlt (ENNReal.lt_add_right hI_lt.ne one_ne_zero)
    have hB_lt : B < ⊤ := lt_of_le_of_lt (min_le_right _ _) (ENNReal.add_lt_top.mpr ⟨hI_lt, by simp⟩)
    let gap : ℝ := (B - ENNReal.ofReal c * I).toReal
    have hgap_pos : 0 < gap := by
      dsimp [gap]
      exact ENNReal.toReal_pos (tsub_pos_iff_lt.mpr hltB).ne' (ne_top_of_le_ne_top hB_lt.ne tsub_le_self)
    let K : ℝ := c + (1 - δ) / δ * 16 + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let η : ℝ := gap / (2 * K)
    have hη_pos : 0 < η := by positivity
    have hbound := hη_bound η hη_pos
    have herr_lt : (ENNReal.ofReal c + ENNReal.ofReal ((1 - δ) / δ * 16)) * ENNReal.ofReal η ≤
        ENNReal.ofReal (gap / 2) := by
      rw [← ENNReal.ofReal_add hc (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [η]
      have : c + (1 - δ) / δ * 16 ≤ K := by dsimp [K]; linarith
      calc (c + (1 - δ) / δ * 16) * (gap / (2 * K))
          ≤ K * (gap / (2 * K)) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = gap / 2 := by field_simp
    have hB_le : B ≤ ENNReal.ofReal c * I + ENNReal.ofReal (gap / 2) :=
      le_trans (min_le_left _ _) (le_trans hbound (add_le_add le_rfl herr_lt))
    have hlt_add : ENNReal.ofReal c * I + ENNReal.ofReal (gap / 2) < B := by
      have hhalf : ENNReal.ofReal (gap / 2) < B - ENNReal.ofReal c * I := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (ne_top_of_le_ne_top hB_lt.ne tsub_le_self)]
        dsimp [gap]
        linarith
      calc ENNReal.ofReal c * I + ENNReal.ofReal (gap / 2)
          < ENNReal.ofReal c * I + (B - ENNReal.ofReal c * I) :=
            ENNReal.add_lt_add_left hI_lt.ne hhalf
        _ = B := add_tsub_cancel_of_le hltB.le
    exact (not_le_of_gt hlt_add) hB_le
  let seq : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * α
  have hseq_lt : ∀ n : ℕ, seq n < α := fun n => by
    dsimp [seq]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  let q : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (seq n)
  have hq_le : q ≤ ENNReal.ofReal α := iSup_le fun n => ENNReal.ofReal_le_ofReal (hseq_lt n).le
  have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq_le
  have hα_le_q : ENNReal.ofReal α ≤ q := by
    rw [ENNReal.ofReal_le_iff_le_toReal hq_ne_top]
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hα)
    have hmem := le_iSup (fun m => ENNReal.ofReal (seq m)) n
    rw [ENNReal.ofReal_le_iff_le_toReal hq_ne_top] at hmem
    have h12 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    have hdiff : α - seq n = α * (1 / ((n : ℝ) + 2)) := by dsimp [seq]; ring
    have hgap : α * (1 / ((n : ℝ) + 2)) < α - q.toReal := by
      calc α * (1 / ((n : ℝ) + 2))
          < α * (1 / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left h12 hα
        _ < α - q.toReal := by rw [← lt_div_iff₀' hα]; exact hn
    linarith
  calc ENNReal.ofReal α * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x}
      ≤ q * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} :=
        mul_le_mul_of_nonneg_right hα_le_q zero_le
    _ = ⨆ n : ℕ, ENNReal.ofReal (seq n) * volume {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} :=
        ENNReal.iSup_mul _ _
    _ ≤ ENNReal.ofReal c * I := iSup_le hstep_delta

end C47aHardyLittlewoodUB
