module

public import HardyLittlewoodMaximalUB.SplinePeano


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma bspline1D_frac_integral (u : ℝ) :
    IntegrableOn (fun t : ℝ => (bspline1D (u + t) + bspline1D (u - t) - 2 * bspline1D u) /
        t ^ (1 + alphaVal)) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), (bspline1D (u + t) + bspline1D (u - t) - 2 * bspline1D u) /
        t ^ (1 + alphaVal)) =
        (|u - (-2)| ^ (3 - alphaVal) - 4 * |u - (-1)| ^ (3 - alphaVal) + 6 * |u| ^ (3 - alphaVal) -
          4 * |u - 1| ^ (3 - alphaVal) + |u - 2| ^ (3 - alphaVal)) /
          (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) := by
  let G : ℝ → ℝ := fun t => bspline1D (u + t) + bspline1D (u - t) - 2 * bspline1D u
  let G1 : ℝ → ℝ := fun t => bspline1D_d1 (u + t) - bspline1D_d1 (u - t)
  let G2 : ℝ → ℝ := fun t => bspline1D_d2 (u + t) + bspline1D_d2 (u - t)
  let M : ℝ := |u| + 2
  have hM2 : 2 ≤ M := by dsimp [M]; linarith [abs_nonneg u]
  have hMpos : 0 < M := by linarith
  have hG0 : G 0 = 0 := by dsimp only [G]; ring
  have hG10 : G1 0 = 0 := by simp [G1]
  have hdG : ∀ t, HasDerivAt G (G1 t) t := fun t => by
    have d1 := (hasDerivAt_bspline1D (u + t)).comp t ((hasDerivAt_id' t).const_add u)
    have d2 := (hasDerivAt_bspline1D (u - t)).comp t ((hasDerivAt_const t u).sub (hasDerivAt_id' t))
    exact ((d1.add d2).sub_const (2 * bspline1D u)).congr_deriv (by dsimp only [G1]; ring)
  have hdG1 : ∀ t, HasDerivAt G1 (G2 t) t := fun t => by
    have d1 := (hasDerivAt_bspline1D_d1 (u + t)).comp t ((hasDerivAt_id' t).const_add u)
    have d2 := (hasDerivAt_bspline1D_d1 (u - t)).comp t ((hasDerivAt_const t u).sub (hasDerivAt_id' t))
    exact (d1.sub d2).congr_deriv (by dsimp only [G2]; ring)
  have hG2_cont : Continuous G2 :=
    (bspline1D_d2_continuous.comp (continuous_const.add continuous_id)).add
      (bspline1D_d2_continuous.comp (continuous_const.sub continuous_id))
  have htail_val : ∀ t, M ≤ t → G t = -2 * bspline1D u ∧ G1 t = 0 ∧ G2 t = 0 := fun t ht => by
    have hp : 2 ≤ |u + t| := by
      have htri := abs_add_le (u + t) (-u)
      have : u + t + -u = t := by ring
      rw [this, abs_neg] at htri
      have hlt : M ≤ |t| := le_trans ht (le_abs_self t)
      dsimp [M] at hlt; linarith
    have hm : 2 ≤ |u - t| := by
      have htri := abs_add_le (u - t) (-u)
      have : u - t + -u = -t := by ring
      rw [this, abs_neg, abs_neg] at htri
      have hlt : M ≤ |t| := le_trans ht (le_abs_self t)
      dsimp [M] at hlt; linarith
    refine ⟨?_, ?_, ?_⟩
    · simp [G, bspline1D_zero_of_abs_ge_two hp, bspline1D_zero_of_abs_ge_two hm]
    · simp [G1, bspline1D_d1_zero_of_abs_ge_two hp, bspline1D_d1_zero_of_abs_ge_two hm]
    · simp [G2, bspline1D_d2_zero_of_abs_ge_two hp, bspline1D_d2_zero_of_abs_ge_two hm]
  have hB2_ex : ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Icc (0 : ℝ) M, |G2 t| ≤ B := by
    obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).bddAbove_image
      hG2_cont.abs.continuousOn
    refine ⟨max B0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht => ?_⟩
    exact le_trans (hB0 ⟨t, ht, rfl⟩) (le_max_left _ _)
  obtain ⟨B, hBpos, hB2⟩ := hB2_ex
  have hG1_bd : ∀ t ∈ Set.Icc (0 : ℝ) M, |G1 t| ≤ B * t := fun t ht => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := B)
      (fun x _ => (hdG1 x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hB2 x hx)
      (convex_Icc 0 M) ⟨le_rfl, hMpos.le⟩ ht
    rw [hG10, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg ht.1] at hmvt
    exact hmvt
  have hG_bd : ∀ t ∈ Set.Icc (0 : ℝ) M, |G t| ≤ B * t ^ 2 := fun t ht => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := B * t)
      (fun x _ => (hdG x).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact le_trans (hG1_bd x ⟨hx.1, le_trans hx.2 ht.2⟩) (mul_le_mul_of_nonneg_left hx.2 hBpos.le))
      (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [hG0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg ht.1] at hmvt
    nlinarith
  have hint_loc : IntegrableOn (fun t => G t / t ^ (1 + alphaVal)) (Set.Ioc 0 M) := by
    have hpow : IntervalIntegrable (fun t : ℝ => B * t ^ (1 - alphaVal)) volume 0 M :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).const_mul _
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hMpos.le).mp hpow).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioc
      have ht0 : 0 < t := ht.1
      have hGcont : Continuous G := by
        exact (Continuous.add
          ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bspline1D (u + x)).continuousAt.comp
            (continuousAt_const.add continuousAt_id)))
          ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bspline1D (u - x)).continuousAt.comp
            (continuousAt_const.sub continuousAt_id)))).sub continuous_const
      exact (hGcont.continuousAt.div (continuousAt_id.rpow_const (Or.inl ht0.ne'))
        (Real.rpow_pos_of_pos ht0 _).ne').continuousWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      have htp : 0 < t ^ (1 + alphaVal) := Real.rpow_pos_of_pos ht.1 _
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg htp.le]
      calc |G t| / t ^ (1 + alphaVal)
          ≤ (B * t ^ 2) / t ^ (1 + alphaVal) :=
            div_le_div_of_nonneg_right (hG_bd t ⟨ht.1.le, ht.2⟩) htp.le
        _ = B * (t ^ (2 : ℝ) * t ^ (-(1 + alphaVal))) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg ht.1.le, ← Real.rpow_natCast t 2,
              Nat.cast_ofNat]
        _ = B * t ^ (1 - alphaVal) := by rw [← Real.rpow_add ht.1]; congr 2; ring
  have hint_tail : IntegrableOn (fun t => G t / t ^ (1 + alphaVal)) (Set.Ioi M) := by
    have hpow : IntegrableOn (fun t : ℝ => (-2 * bspline1D u) * t ^ (-1 - alphaVal)) (Set.Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) hMpos).const_mul _
    refine hpow.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have htM : M < t := ht
    have htp : 0 < t := lt_trans hMpos htM
    rw [(htail_val t htM.le).1, div_eq_mul_inv, ← Real.rpow_neg htp.le]
    rw [show -(1 + alphaVal) = -1 - alphaVal by ring]
  have hint_all : IntegrableOn (fun t => G t / t ^ (1 + alphaVal)) (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hMpos.le]
    exact hint_loc.union hint_tail
  refine ⟨hint_all, ?_⟩
  have ha0 : alphaVal ≠ 0 := alphaVal_pos.ne'
  have ha1 : alphaVal - 1 ≠ 0 := (sub_pos.mpr alphaVal_gt_one).ne'
  have hstep : ∀ ε : ℝ, 0 < ε → ε < M →
      (∫ t in ε..M, G t / t ^ (1 + alphaVal)) =
        G M * (-alphaVal⁻¹ * M ^ (-alphaVal)) - G ε * (-alphaVal⁻¹ * ε ^ (-alphaVal)) +
          alphaVal⁻¹ * (G1 ε * ((alphaVal - 1)⁻¹ * ε ^ (1 - alphaVal))) +
          1 / (alphaVal * (alphaVal - 1)) * ∫ t in ε..M, G2 t * t ^ (1 - alphaVal) := by
    intro ε hε hεM
    let v1 : ℝ → ℝ := fun t => -alphaVal⁻¹ * t ^ (-alphaVal)
    let v1' : ℝ → ℝ := fun t => t ^ (-1 - alphaVal)
    have hv1 : ∀ t ∈ Set.uIcc ε M, HasDerivAt v1 (v1' t) t := fun t ht => by
      rw [Set.uIcc_of_le hεM.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      refine ((hasDerivAt_id' t).rpow_const (p := -alphaVal) (Or.inl ht0.ne')).const_mul
        (-alphaVal⁻¹) |>.congr_deriv ?_
      dsimp only [v1']
      rw [show (-alphaVal - 1 : ℝ) = -1 - alphaVal by ring]
      field_simp [ha0]
    have hv1'_int : IntervalIntegrable v1' volume ε M := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεM.le]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      exact (continuousAt_id.rpow_const (Or.inl ht0.ne')).continuousWithinAt
    have hG1_int : IntervalIntegrable G1 volume ε M :=
      (continuous_iff_continuousAt.mpr fun t => (hdG1 t).continuousAt).intervalIntegrable _ _
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hdG t) hv1
      hG1_int hv1'_int
    have hL1 : (∫ t in ε..M, G t * v1' t) = ∫ t in ε..M, G t / t ^ (1 + alphaVal) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hεM.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      dsimp only [v1']
      rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le]
      congr 2; ring
    have hR1 : (∫ t in ε..M, G1 t * v1 t) = -alphaVal⁻¹ * ∫ t in ε..M, G1 t * t ^ (-alphaVal) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by dsimp only [v1]; ring
    let v2 : ℝ → ℝ := fun t => -(alphaVal - 1)⁻¹ * t ^ (1 - alphaVal)
    let v2' : ℝ → ℝ := fun t => t ^ (-alphaVal)
    have hv2 : ∀ t ∈ Set.uIcc ε M, HasDerivAt v2 (v2' t) t := fun t ht => by
      rw [Set.uIcc_of_le hεM.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      refine ((hasDerivAt_id' t).rpow_const (p := 1 - alphaVal) (Or.inl ht0.ne')).const_mul
        (-(alphaVal - 1)⁻¹) |>.congr_deriv ?_
      dsimp only [v2']
      rw [show (1 - alphaVal - 1 : ℝ) = -alphaVal by ring]
      field_simp [ha1]; ring
    have hv2'_int : IntervalIntegrable v2' volume ε M := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hεM.le]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      exact (continuousAt_id.rpow_const (Or.inl ht0.ne')).continuousWithinAt
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => hdG1 t) hv2
      (hG2_cont.intervalIntegrable _ _) hv2'_int
    have hR2 : (∫ t in ε..M, G2 t * v2 t) = -(alphaVal - 1)⁻¹ * ∫ t in ε..M, G2 t * t ^ (1 - alphaVal) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by dsimp only [v2]; ring
    rw [hL1, hR1] at hibp1
    rw [hR2] at hibp2
    have hG1M : G1 M = 0 := (htail_val M le_rfl).2.1
    rw [hG1M, zero_mul, zero_sub] at hibp2
    dsimp only [v1, v2] at hibp1 hibp2
    rw [hibp2] at hibp1
    rw [hibp1]
    field_simp [ha0, ha1]; ring
  have hloc_bound : ∀ t ∈ Set.Ioc 0 M, |G t / t ^ (1 + alphaVal)| ≤ B * t ^ (1 - alphaVal) := by
    intro t ht
    have htp : 0 < t ^ (1 + alphaVal) := Real.rpow_pos_of_pos ht.1 _
    rw [abs_div, abs_of_nonneg htp.le]
    calc |G t| / t ^ (1 + alphaVal)
        ≤ (B * t ^ 2) / t ^ (1 + alphaVal) :=
          div_le_div_of_nonneg_right (hG_bd t ⟨ht.1.le, ht.2⟩) htp.le
      _ = B * (t ^ (2 : ℝ) * t ^ (-(1 + alphaVal))) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg ht.1.le, ← Real.rpow_natCast t 2,
            Nat.cast_ofNat]
      _ = B * t ^ (1 - alphaVal) := by rw [← Real.rpow_add ht.1]; congr 2; ring
  have hε_zero : ∀ C : ℝ,
      Tendsto (fun ε : ℝ => C * ε ^ (2 - alphaVal)) (𝓝[>] 0) (𝓝 0) := fun C => by
    have h0 : ContinuousAt (fun ε : ℝ => C * ε ^ (2 - alphaVal)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num [alphaVal] : 0 ≤ 2 - alphaVal)))
    simpa [Real.zero_rpow (by norm_num [alphaVal] : 2 - alphaVal ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  have hpow_int_eq : ∀ {C ε : ℝ}, 0 < ε →
      (∫ t in (0 : ℝ)..ε, C * t ^ (1 - alphaVal)) = (C / (2 - alphaVal)) * ε ^ (2 - alphaVal) := by
    intro C ε hε
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num [alphaVal] : -1 < 1 - alphaVal)),
      Real.zero_rpow (by norm_num [alphaVal] : 1 - alphaVal + 1 ≠ 0)]
    have he : 1 - alphaVal + 1 = 2 - alphaVal := by ring
    rw [he, sub_zero]; ring
  have hεL : Tendsto (fun ε => ∫ t in ε..M, G t / t ^ (1 + alphaVal)) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioc 0 M, G t / t ^ (1 + alphaVal))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (hε_zero (B / (2 - alphaVal)))
    filter_upwards [Ioo_mem_nhdsGT hMpos] with ε hε
    have hu : Set.Ioc 0 ε ∪ Set.Ioc ε M = Set.Ioc 0 M := Set.Ioc_union_Ioc_eq_Ioc hε.1.le hε.2.le
    have hi1 : IntegrableOn (fun t => G t / t ^ (1 + alphaVal)) (Set.Ioc 0 ε) :=
      hint_loc.mono_set (Set.Ioc_subset_Ioc_right hε.2.le)
    have hi2 : IntegrableOn (fun t => G t / t ^ (1 + alphaVal)) (Set.Ioc ε M) :=
      hint_loc.mono_set (Set.Ioc_subset_Ioc_left hε.1.le)
    have hdiff : (∫ t in ε..M, G t / t ^ (1 + alphaVal)) - ∫ t in Set.Ioc 0 M, G t / t ^ (1 + alphaVal) =
        - ∫ t in Set.Ioc 0 ε, G t / t ^ (1 + alphaVal) := by
      rw [intervalIntegral.integral_of_le hε.2.le, ← hu,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2]
      ring
    have hpow_int : IntegrableOn (fun t : ℝ => B * t ^ (1 - alphaVal)) (Set.Ioc 0 ε) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.1.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).const_mul B)
    have hnorm_le : ‖∫ t in Set.Ioc 0 ε, G t / t ^ (1 + alphaVal)‖ ≤
        ∫ t in Set.Ioc 0 ε, B * t ^ (1 - alphaVal) := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hi1.norm hpow_int measurableSet_Ioc fun t ht => ?_)
      rw [Real.norm_eq_abs]; exact hloc_bound t ⟨ht.1, le_trans ht.2 hε.2.le⟩
    rw [hdiff, norm_neg]
    exact hnorm_le.trans_eq (by rw [← intervalIntegral.integral_of_le hε.1.le, hpow_int_eq hε.1])
  have htail_Ioi : (∫ t in Set.Ioi M, G t / t ^ (1 + alphaVal)) =
      -G M * (-alphaVal⁻¹ * M ^ (-alphaVal)) := by
    have hconst : (∫ t in Set.Ioi M, G t / t ^ (1 + alphaVal)) =
        (-2 * bspline1D u) * ∫ t in Set.Ioi M, t ^ (-1 - alphaVal) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htM : M < t := ht
      rw [(htail_val t htM.le).1, div_eq_mul_inv, ← Real.rpow_neg (lt_trans hMpos htM).le]
      congr 2; ring
    have hrpow_M : (∫ t in Set.Ioi M, t ^ (-1 - alphaVal)) = M ^ (-alphaVal) / alphaVal := by
      have hi := integral_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) hMpos
      rw [show (-1 - alphaVal + 1 : ℝ) = -alphaVal by ring] at hi
      rw [hi]; ring
    rw [hconst, hrpow_M, (htail_val M le_rfl).1]
    ring
  have hb1 : Tendsto (fun ε : ℝ => G ε * (-alphaVal⁻¹ * ε ^ (-alphaVal))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hε_zero (B * alphaVal⁻¹))
    filter_upwards [Ioo_mem_nhdsGT hMpos] with ε hε
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr alphaVal_pos),
      abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
    calc |G ε| * (alphaVal⁻¹ * ε ^ (-alphaVal))
        ≤ (B * ε ^ 2) * (alphaVal⁻¹ * ε ^ (-alphaVal)) :=
          mul_le_mul_of_nonneg_right (hG_bd ε ⟨hε.1.le, hε.2.le⟩) (by positivity [alphaVal_pos, hε.1])
      _ = (B * alphaVal⁻¹) * (ε ^ (2 : ℝ) * ε ^ (-alphaVal)) := by
          rw [← Real.rpow_natCast ε 2, Nat.cast_ofNat]; ring
      _ = (B * alphaVal⁻¹) * ε ^ (2 - alphaVal) := by
          rw [← Real.rpow_add hε.1, ← sub_eq_add_neg]
  have hb2 : Tendsto (fun ε : ℝ => alphaVal⁻¹ * (G1 ε * ((alphaVal - 1)⁻¹ * ε ^ (1 - alphaVal))))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hε_zero (alphaVal⁻¹ * B * (alphaVal - 1)⁻¹))
    filter_upwards [Ioo_mem_nhdsGT hMpos] with ε hε
    have ha1p : 0 < alphaVal - 1 := sub_pos.mpr alphaVal_gt_one
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr alphaVal_pos),
      abs_of_pos (inv_pos.mpr ha1p), abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
    calc alphaVal⁻¹ * (|G1 ε| * ((alphaVal - 1)⁻¹ * ε ^ (1 - alphaVal)))
        ≤ alphaVal⁻¹ * ((B * ε) * ((alphaVal - 1)⁻¹ * ε ^ (1 - alphaVal))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hG1_bd ε ⟨hε.1.le, hε.2.le⟩)
            (mul_nonneg (inv_nonneg.mpr ha1p.le) (Real.rpow_nonneg hε.1.le _)))
            (inv_nonneg.mpr alphaVal_pos.le)
      _ = (alphaVal⁻¹ * B * (alphaVal - 1)⁻¹) * (ε ^ (1 : ℝ) * ε ^ (1 - alphaVal)) := by
          rw [Real.rpow_one]; ring
      _ = (alphaVal⁻¹ * B * (alphaVal - 1)⁻¹) * ε ^ (2 - alphaVal) := by
          rw [← Real.rpow_add hε.1]; congr 2; ring
  have hG2_int_all : IntervalIntegrable (fun t => G2 t * t ^ (1 - alphaVal)) volume 0 M :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).continuousOn_mul
      hG2_cont.continuousOn
  have hεR_int : Tendsto (fun ε => ∫ t in ε..M, G2 t * t ^ (1 - alphaVal)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (hε_zero (B / (2 - alphaVal)))
    filter_upwards [Ioo_mem_nhdsGT hMpos] with ε hε
    have he1 : IntervalIntegrable (fun t => G2 t * t ^ (1 - alphaVal)) volume 0 ε :=
      hG2_int_all.mono_set (by rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le hMpos.le]; exact Set.Icc_subset_Icc_right hε.2.le)
    have he2 : IntervalIntegrable (fun t => G2 t * t ^ (1 - alphaVal)) volume ε M :=
      hG2_int_all.mono_set (by rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hMpos.le]; exact Set.Icc_subset_Icc_left hε.1.le)
    have hdiff : (∫ t in ε..M, G2 t * t ^ (1 - alphaVal)) - ∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal) =
        - ∫ t in (0 : ℝ)..ε, G2 t * t ^ (1 - alphaVal) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals he1 he2]; ring
    have hnorm_le : ‖∫ t in (0 : ℝ)..ε, G2 t * t ^ (1 - alphaVal)‖ ≤
        ∫ t in (0 : ℝ)..ε, B * t ^ (1 - alphaVal) := by
      have hbd : ∀ t ∈ Set.Ioc 0 ε, ‖G2 t * t ^ (1 - alphaVal)‖ ≤ B * t ^ (1 - alphaVal) := by
        intro t ht
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
        exact mul_le_mul_of_nonneg_right (hB2 t ⟨ht.1.le, le_trans ht.2 hε.2.le⟩) (Real.rpow_nonneg ht.1.le _)
      have hint_dom : IntervalIntegrable (fun t => B * t ^ (1 - alphaVal)) volume 0 ε :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).const_mul B
      simpa [Real.norm_of_nonneg] using
        intervalIntegral.norm_integral_le_of_norm_le hε.1.le (Filter.Eventually.of_forall hbd) hint_dom
    rw [hdiff, norm_neg]
    exact hnorm_le.trans_eq (hpow_int_eq hε.1)
  have hRHS_lim : Tendsto (fun ε : ℝ =>
        G M * (-alphaVal⁻¹ * M ^ (-alphaVal)) - G ε * (-alphaVal⁻¹ * ε ^ (-alphaVal)) +
          alphaVal⁻¹ * (G1 ε * ((alphaVal - 1)⁻¹ * ε ^ (1 - alphaVal))) +
          1 / (alphaVal * (alphaVal - 1)) * ∫ t in ε..M, G2 t * t ^ (1 - alphaVal))
      (𝓝[>] 0)
      (𝓝 (G M * (-alphaVal⁻¹ * M ^ (-alphaVal)) +
        1 / (alphaVal * (alphaVal - 1)) * ∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal))) := by
    have h1 := ((tendsto_const_nhds (x := G M * (-alphaVal⁻¹ * M ^ (-alphaVal)))).sub hb1).add hb2
    have h2 := hεR_int.const_mul (1 / (alphaVal * (alphaVal - 1)))
    simpa [sub_zero] using h1.add h2
  have hIoc_eq : (∫ t in Set.Ioc 0 M, G t / t ^ (1 + alphaVal)) =
      G M * (-alphaVal⁻¹ * M ^ (-alphaVal)) +
        1 / (alphaVal * (alphaVal - 1)) * ∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal) :=
    tendsto_nhds_unique hεL (hRHS_lim.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hMpos] with ε hε; exact (hstep ε hε.1 hε.2).symm))
  have hIoi_eq : (∫ t in Set.Ioi (0 : ℝ), G t / t ^ (1 + alphaVal)) =
      1 / (alphaVal * (alphaVal - 1)) * ∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hMpos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_loc hint_tail,
      hIoc_eq, htail_Ioi]
    ring
  have hG2_eq : (∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal)) =
      ∫ y in (-2 : ℝ)..2, bspline1D_d2 y * |y - u| ^ (1 - alphaVal) := by
    have hi1 : IntervalIntegrable (fun t => bspline1D_d2 (u + t) * t ^ (1 - alphaVal)) volume 0 M :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).continuousOn_mul
        (bspline1D_d2_continuous.comp (continuous_const.add continuous_id)).continuousOn
    have hi2 : IntervalIntegrable (fun t => bspline1D_d2 (u - t) * t ^ (1 - alphaVal)) volume 0 M :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).continuousOn_mul
        (bspline1D_d2_continuous.comp (continuous_const.sub continuous_id)).continuousOn
    have hsplit_g2 : (∫ t in (0 : ℝ)..M, G2 t * t ^ (1 - alphaVal)) =
        (∫ t in (0 : ℝ)..M, bspline1D_d2 (u + t) * t ^ (1 - alphaVal)) +
        ∫ t in (0 : ℝ)..M, bspline1D_d2 (u - t) * t ^ (1 - alphaVal) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => ?_; dsimp only [G2]; ring
    have hs1 : (∫ t in (0 : ℝ)..M, bspline1D_d2 (u + t) * t ^ (1 - alphaVal)) =
        ∫ y in u..(u + M), bspline1D_d2 y * |y - u| ^ (1 - alphaVal) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun y => bspline1D_d2 y * |y - u| ^ (1 - alphaVal)) (-u) (a := 0) (b := M)
      rw [show (0 : ℝ) - -u = u by ring, show M - -u = u + M by ring] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hMpos.le] at ht
      rw [show t - -u = u + t by ring, show u + t - u = t by ring, abs_of_nonneg ht.1]
    have hs2 : (∫ t in (0 : ℝ)..M, bspline1D_d2 (u - t) * t ^ (1 - alphaVal)) =
        ∫ y in (u - M)..u, bspline1D_d2 y * |y - u| ^ (1 - alphaVal) := by
      have hcon : (∫ t in (0 : ℝ)..M, bspline1D_d2 (u - t) * t ^ (1 - alphaVal)) =
          ∫ t in (0 : ℝ)..M, bspline1D_d2 (u - t) * |(u - t) - u| ^ (1 - alphaVal) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hMpos.le] at ht
        rw [show u - t - u = -t by ring, abs_neg, abs_of_nonneg ht.1]
      have h2 := intervalIntegral.integral_comp_sub_left
        (fun y => bspline1D_d2 y * |y - u| ^ (1 - alphaVal)) u (a := 0) (b := M)
      rw [sub_zero] at h2
      exact hcon.trans h2
    have hum2 : u - M ≤ -2 := by
      have := neg_abs_le u; dsimp [M]; linarith [le_abs_self u]
    have h2uM : 2 ≤ u + M := by
      have := neg_abs_le u; dsimp [M]; linarith
    have hint_all : ∀ a b : ℝ, a ≤ b →
        IntervalIntegrable (fun y => bspline1D_d2 y * |y - u| ^ (1 - alphaVal)) volume a b :=
      fun a b hab => (intervalIntegrable_abs_sub_rpow hab).continuousOn_mul
        bspline1D_d2_continuous.continuousOn
    have hcomb := intervalIntegral.integral_add_adjacent_intervals
      (hint_all (u - M) u (by linarith)) (hint_all u (u + M) (by linarith))
    have hzeroL : ∫ y in (u - M)..(-2 : ℝ), bspline1D_d2 y * |y - u| ^ (1 - alphaVal) = 0 := by
      trans (∫ _ in (u - M)..(-2 : ℝ), (0 : ℝ))
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hum2] at hy
        rw [bspline1D_d2_zero_of_abs_ge_two (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]), zero_mul]
      · simp
    have hzeroR : ∫ y in (2 : ℝ)..(u + M), bspline1D_d2 y * |y - u| ^ (1 - alphaVal) = 0 := by
      trans (∫ _ in (2 : ℝ)..(u + M), (0 : ℝ))
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le h2uM] at hy
        rw [bspline1D_d2_zero_of_abs_ge_two (by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]), zero_mul]
      · simp
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint_all (u - M) (-2) hum2)
      (hint_all (-2) (u + M) (by linarith))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint_all (-2) 2 (by norm_num))
      (hint_all 2 (u + M) h2uM)
    linarith [hsplit_g2, hs1, hs2, hcomb, hsp1, hsp2, hzeroL, hzeroR]
  rw [hIoi_eq, hG2_eq, bspline1D_d2_piece_formula]
  field_simp [ha0, ha1]

theorem hxOp_bspline1D (m : ℤ) (x y : ℝ) :
    hxOp (fun a => bspline1D (a.1 / hVal - m)) x y =
      hVal ^ (-alphaVal) / (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
        (|x / hVal - (m - 2 : ℤ)| ^ (3 - alphaVal) -
          4 * |x / hVal - (m - 1 : ℤ)| ^ (3 - alphaVal) +
          6 * |x / hVal - (m : ℤ)| ^ (3 - alphaVal) -
          4 * |x / hVal - (m + 1 : ℤ)| ^ (3 - alphaVal) +
          |x / hVal - (m + 2 : ℤ)| ^ (3 - alphaVal)) := by
  let u : ℝ := x / hVal - m
  have hh : 0 < hVal := hVal_pos
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s => (bspline1D ((x + s) / hVal - m) + bspline1D ((x - s) / hVal - m) -
      2 * bspline1D (x / hVal - m)) / s ^ (1 + alphaVal)) 0 hh
  rw [mul_zero] at hcomp
  have hscale : (∫ s in Set.Ioi (0 : ℝ),
        (bspline1D ((x + s) / hVal - m) + bspline1D ((x - s) / hVal - m) -
          2 * bspline1D (x / hVal - m)) / s ^ (1 + alphaVal)) =
      hVal * ∫ t in Set.Ioi (0 : ℝ),
        (bspline1D ((x + hVal * t) / hVal - m) + bspline1D ((x - hVal * t) / hVal - m) -
          2 * bspline1D (x / hVal - m)) / (hVal * t) ^ (1 + alphaVal) := by
    have hc := congr_arg (fun z : ℝ => hVal * z) hcomp
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hc
    exact hc.symm
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        (bspline1D ((x + hVal * t) / hVal - m) + bspline1D ((x - hVal * t) / hVal - m) -
          2 * bspline1D (x / hVal - m)) / (hVal * t) ^ (1 + alphaVal)) =
      hVal ^ (-1 - alphaVal) * ∫ t in Set.Ioi (0 : ℝ),
        (bspline1D (u + t) + bspline1D (u - t) - 2 * bspline1D u) / t ^ (1 + alphaVal) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have he1 : (x + hVal * t) / hVal - m = u + t := by dsimp only [u]; field_simp [hh.ne']; ring
    have he2 : (x - hVal * t) / hVal - m = u - t := by dsimp only [u]; field_simp [hh.ne']; ring
    dsimp only [u] at *
    rw [he1, he2, Real.mul_rpow hh.le ht0.le, show (-1 - alphaVal : ℝ) = -(1 + alphaVal) by ring,
      Real.rpow_neg hh.le]
    field_simp [(Real.rpow_pos_of_pos hh _).ne', (Real.rpow_pos_of_pos ht0 _).ne']
  dsimp only [hxOp, hxIntegrand]
  rw [hscale, hcongr, (bspline1D_frac_integral u).2]
  have hpow_mul : hVal * hVal ^ (-1 - alphaVal) = hVal ^ (-alphaVal) := by
    calc hVal * hVal ^ (-1 - alphaVal)
        = hVal ^ (1 : ℝ) * hVal ^ (-1 - alphaVal) := by rw [Real.rpow_one]
      _ = hVal ^ (1 + (-1 - alphaVal)) := (Real.rpow_add hh _ _).symm
      _ = hVal ^ (-alphaVal) := by ring_nf
  rw [← mul_assoc, hpow_mul,
    show u - (-2 : ℝ) = x / hVal - (m - 2 : ℤ) by dsimp only [u]; push_cast; ring,
    show u - (-1 : ℝ) = x / hVal - (m - 1 : ℤ) by dsimp only [u]; push_cast; ring,
    show u - (1 : ℝ) = x / hVal - (m + 1 : ℤ) by dsimp only [u]; push_cast; ring,
    show u - (2 : ℝ) = x / hVal - (m + 2 : ℤ) by dsimp only [u]; push_cast; ring,
    show u = x / hVal - (m : ℤ) from rfl]
  ring

end C47aHardyLittlewoodUB
