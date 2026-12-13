module

public import HardyLittlewoodMaximalUB.RadialCutoffExt
public import HardyLittlewoodMaximalUB.BernsteinArithmetic


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def hVal : ℝ := (1 : ℝ) / hInv

lemma hVal_pos : 0 < hVal := by norm_num [hVal, hInv]

noncomputable def pos3 (t : ℝ) : ℝ := (max t 0) ^ 3

noncomputable def pos2 (t : ℝ) : ℝ := (max t 0) ^ 2

noncomputable def pos1 (t : ℝ) : ℝ := max t 0

lemma pos3_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : pos3 t = 0 := by
  simp [pos3, max_eq_right ht]

lemma pos2_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : pos2 t = 0 := by
  simp [pos2, max_eq_right ht]

lemma pos1_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : pos1 t = 0 := max_eq_right ht

lemma pos1_continuous : Continuous pos1 := continuous_id.max continuous_const

lemma hasDerivAt_pos3 (t : ℝ) : HasDerivAt pos3 (3 * pos2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun _ hx => pos3_zero_of_nonpos hx.le)).congr_deriv
      (by simp [pos2_zero_of_nonpos ht.le])
  · simp only [pos2, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [pos3, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    simp only [Real.norm_eq_abs, sub_zero, smul_zero, abs_pow] at *
    have hmp : |max x 0| ≤ |x| := by rcases le_total x 0 with h | h <;> simp [h]
    calc |max x 0| ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hmp 3
      _ = |x| ^ 2 * |x| := by ring
      _ ≤ c * |x| := mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg x, hx, min_le_left (1 : ℝ) c, min_le_right (1 : ℝ) c]) (abs_nonneg x)
  · exact (((hasDerivAt_id' t).pow 3).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds ht) fun x hx => by simp [pos3, max_eq_left hx.le])).congr_deriv
      (by simp [pos2, max_eq_left ht.le])

lemma hasDerivAt_pos2 (t : ℝ) : HasDerivAt pos2 (2 * pos1 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun _ hx => pos2_zero_of_nonpos hx.le)).congr_deriv
      (by simp [pos1_zero_of_nonpos ht.le])
  · simp only [pos1, max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [pos2, zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    simp only [Real.norm_eq_abs, sub_zero, smul_zero, abs_pow] at *
    have hmp : |max x 0| ≤ |x| := by rcases le_total x 0 with h | h <;> simp [h]
    calc |max x 0| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmp 2
      _ = |x| * |x| := by ring
      _ ≤ c * |x| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg x)
  · refine ((hasDerivAt_id' t).pow 2).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht] with x hx
      simp [pos2, max_eq_left hx.le]
    · simp [pos1, max_eq_left ht.le]

noncomputable def bspline1D (t : ℝ) : ℝ :=
  (pos3 (t + 2) - 4 * pos3 (t + 1) + 6 * pos3 t - 4 * pos3 (t - 1) + pos3 (t - 2)) / 6

noncomputable def bspline1D_d1 (t : ℝ) : ℝ :=
  (pos2 (t + 2) - 4 * pos2 (t + 1) + 6 * pos2 t - 4 * pos2 (t - 1) + pos2 (t - 2)) / 2

noncomputable def bspline1D_d2 (t : ℝ) : ℝ :=
  pos1 (t + 2) - 4 * pos1 (t + 1) + 6 * pos1 t - 4 * pos1 (t - 1) + pos1 (t - 2)

lemma hasDerivAt_bspline1D (t : ℝ) : HasDerivAt bspline1D (bspline1D_d1 t) t := by
  have h0 := ((hasDerivAt_pos3 (t + 2)).comp t ((hasDerivAt_id' t).add_const 2))
  have h1 := ((hasDerivAt_pos3 (t + 1)).comp t ((hasDerivAt_id' t).add_const 1)).const_mul 4
  have h2 := (hasDerivAt_pos3 t).const_mul 6
  have h3 := ((hasDerivAt_pos3 (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)).const_mul 4
  have h4 := ((hasDerivAt_pos3 (t - 2)).comp t ((hasDerivAt_id' t).sub_const 2))
  exact ((((h0.sub h1).add h2).sub h3).add h4).div_const 6 |>.congr_deriv (by
    dsimp only [bspline1D_d1]; ring)

lemma hasDerivAt_bspline1D_d1 (t : ℝ) : HasDerivAt bspline1D_d1 (bspline1D_d2 t) t := by
  have h0 := ((hasDerivAt_pos2 (t + 2)).comp t ((hasDerivAt_id' t).add_const 2))
  have h1 := ((hasDerivAt_pos2 (t + 1)).comp t ((hasDerivAt_id' t).add_const 1)).const_mul 4
  have h2 := (hasDerivAt_pos2 t).const_mul 6
  have h3 := ((hasDerivAt_pos2 (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)).const_mul 4
  have h4 := ((hasDerivAt_pos2 (t - 2)).comp t ((hasDerivAt_id' t).sub_const 2))
  exact ((((h0.sub h1).add h2).sub h3).add h4).div_const 2 |>.congr_deriv (by
    dsimp only [bspline1D_d2]; ring)

lemma bspline1D_d2_continuous : Continuous bspline1D_d2 := by
  unfold bspline1D_d2
  exact ((((pos1_continuous.comp (continuous_id.add continuous_const)).sub
    ((pos1_continuous.comp (continuous_id.add continuous_const)).const_mul 4)).add
    (pos1_continuous.const_mul 6)).sub
    ((pos1_continuous.comp (continuous_id.sub continuous_const)).const_mul 4)).add
    (pos1_continuous.comp (continuous_id.sub continuous_const))

lemma bspline1D_zero_of_abs_ge_two {t : ℝ} (ht : 2 ≤ |t|) : bspline1D t = 0 := by
  dsimp only [bspline1D, pos3]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0] at ht
    simp [max_eq_right (by linarith : t + 2 ≤ 0), max_eq_right (by linarith : t + 1 ≤ 0),
      max_eq_right ht0, max_eq_right (by linarith : t - 1 ≤ 0),
      max_eq_right (by linarith : t - 2 ≤ 0)]
  · rw [abs_of_pos ht0] at ht
    simp only [max_eq_left (by linarith : 0 ≤ t + 2), max_eq_left (by linarith : 0 ≤ t + 1),
      max_eq_left ht0.le, max_eq_left (by linarith : 0 ≤ t - 1),
      max_eq_left (by linarith : 0 ≤ t - 2)]
    ring

lemma bspline1D_d1_zero_of_abs_ge_two {t : ℝ} (ht : 2 ≤ |t|) : bspline1D_d1 t = 0 := by
  dsimp only [bspline1D_d1, pos2]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0] at ht
    simp [max_eq_right (by linarith : t + 2 ≤ 0), max_eq_right (by linarith : t + 1 ≤ 0),
      max_eq_right ht0, max_eq_right (by linarith : t - 1 ≤ 0),
      max_eq_right (by linarith : t - 2 ≤ 0)]
  · rw [abs_of_pos ht0] at ht
    simp only [max_eq_left (by linarith : 0 ≤ t + 2), max_eq_left (by linarith : 0 ≤ t + 1),
      max_eq_left ht0.le, max_eq_left (by linarith : 0 ≤ t - 1),
      max_eq_left (by linarith : 0 ≤ t - 2)]
    ring

lemma bspline1D_d2_zero_of_abs_ge_two {t : ℝ} (ht : 2 ≤ |t|) : bspline1D_d2 t = 0 := by
  dsimp only [bspline1D_d2, pos1]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0] at ht
    simp [max_eq_right (by linarith : t + 2 ≤ 0), max_eq_right (by linarith : t + 1 ≤ 0),
      max_eq_right ht0, max_eq_right (by linarith : t - 1 ≤ 0),
      max_eq_right (by linarith : t - 2 ≤ 0)]
  · rw [abs_of_pos ht0] at ht
    simp only [max_eq_left (by linarith : 0 ≤ t + 2), max_eq_left (by linarith : 0 ≤ t + 1),
      max_eq_left ht0.le, max_eq_left (by linarith : 0 ≤ t - 1),
      max_eq_left (by linarith : 0 ≤ t - 2)]
    ring

lemma bspline1D_piece_eq {m : Fin 4} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (match m with
    | ⟨0, _⟩ => bspline1D (t + 1)
    | ⟨1, _⟩ => bspline1D t
    | ⟨2, _⟩ => bspline1D (t - 1)
    | ⟨3, _⟩ => bspline1D (t - 2)) = cubicBSplinePiece m t := by
  fin_cases m <;> dsimp only [bspline1D, pos3, cubicBSplinePiece]
  · simp [max_eq_left (by linarith : 0 ≤ t + 1 + 2), max_eq_left (by linarith : 0 ≤ t + 1 + 1),
      max_eq_left (by linarith : 0 ≤ t + 1), max_eq_left ht0,
      max_eq_right (by linarith : t + 1 - 2 ≤ 0)]
    ring
  · simp [max_eq_left (by linarith : 0 ≤ t + 2), max_eq_left (by linarith : 0 ≤ t + 1),
      max_eq_left ht0, max_eq_right (by linarith : t - 1 ≤ 0),
      max_eq_right (by linarith : t - 2 ≤ 0)]
    ring
  · simp [max_eq_left (by linarith : 0 ≤ t - 1 + 2), max_eq_left ht0,
      max_eq_right (by linarith : t - 1 ≤ 0), max_eq_right (by linarith : t - 1 - 1 ≤ 0),
      max_eq_right (by linarith : t - 1 - 2 ≤ 0)]
    ring
  · simp [max_eq_left ht0, max_eq_right (by linarith : t - 2 + 1 ≤ 0),
      max_eq_right (by linarith : t - 2 ≤ 0), max_eq_right (by linarith : t - 2 - 1 ≤ 0),
      max_eq_right (by linarith : t - 2 - 2 ≤ 0)]

lemma bspline1D_nonneg (t : ℝ) : 0 ≤ bspline1D t := by
  by_cases h1 : t ∈ Set.Icc (-2 : ℝ) (-1)
  · have h := bspline1D_piece_eq (m := 3) (t := t + 2) (by linarith [h1.1]) (by linarith [h1.2])
    dsimp only at h; rw [show t + 2 - 2 = t by ring] at h
    exact h ▸ cubicBSplinePiece_nonneg 3 (by linarith [h1.1]) (by linarith [h1.2])
  · by_cases h2 : t ∈ Set.Icc (-1 : ℝ) 0
    · have h := bspline1D_piece_eq (m := 2) (t := t + 1) (by linarith [h2.1]) (by linarith [h2.2])
      dsimp only at h; rw [show t + 1 - 1 = t by ring] at h
      exact h ▸ cubicBSplinePiece_nonneg 2 (by linarith [h2.1]) (by linarith [h2.2])
    · by_cases h3 : t ∈ Set.Icc (0 : ℝ) 1
      · have h := bspline1D_piece_eq (m := 1) h3.1 h3.2
        dsimp only at h
        exact h ▸ cubicBSplinePiece_nonneg 1 h3.1 h3.2
      · by_cases h4 : t ∈ Set.Icc (1 : ℝ) 2
        · have h := bspline1D_piece_eq (m := 0) (t := t - 1) (by linarith [h4.1]) (by linarith [h4.2])
          dsimp only at h; rw [show t - 1 + 1 = t by ring] at h
          exact h ▸ cubicBSplinePiece_nonneg 0 (by linarith [h4.1]) (by linarith [h4.2])
        · have hgt : 2 ≤ |t| := by
            rcases le_or_gt t 0 with ht0 | ht0
            · rw [abs_of_nonpos ht0]; by_contra hlt; push Not at hlt
              rcases le_or_gt t (-1) with hm1 | hm1
              · exact h1 ⟨by linarith, hm1⟩
              · exact h2 ⟨hm1.le, ht0⟩
            · rw [abs_of_pos ht0]; by_contra hlt; push Not at hlt
              rcases le_or_gt t 1 with hp1 | hp1
              · exact h3 ⟨ht0.le, hp1⟩
              · exact h4 ⟨hp1.le, by linarith⟩
          rw [bspline1D_zero_of_abs_ge_two hgt]

noncomputable def peanoP1 (z : ℝ) : ℝ := z * |z| ^ (1 - alphaVal) / (2 - alphaVal)

noncomputable def peanoP2 (z : ℝ) : ℝ := |z| ^ (3 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal))

lemma continuous_peanoP1 : Continuous peanoP1 := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, show peanoP1 0 = 0 by simp [peanoP1], tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ => ‖peanoP1 x‖) = fun x : ℝ => |x| ^ (2 - alphaVal) / (2 - alphaVal) := by
      ext x
      dsimp only [peanoP1]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by linarith [alphaVal_lt_two] : 0 < 2 - alphaVal),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
      congr 1
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Real.zero_rpow (by norm_num [alphaVal] : 2 - alphaVal ≠ 0)]
      · rw [show (2 - alphaVal : ℝ) = 1 + (1 - alphaVal) by ring, Real.rpow_add (abs_pos.mpr hx),
          Real.rpow_one]
    rw [hnorm]
    have h0 : ContinuousAt (fun x : ℝ => |x| ^ (2 - alphaVal) / (2 - alphaVal)) 0 :=
      ((continuousAt_id.abs.rpow_const (Or.inr (by norm_num [alphaVal] : 0 ≤ 2 - alphaVal))).div_const _)
    simpa [Real.zero_rpow (by norm_num [alphaVal] : 2 - alphaVal ≠ 0)] using h0.tendsto
  · exact ((continuousAt_id.mul (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr hz)))).div_const _)

lemma hasDerivAt_peanoP1_ne {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt peanoP1 (|z| ^ (1 - alphaVal)) z := by
  have he : 0 < 2 - alphaVal := by linarith [alphaVal_lt_two]
  rcases lt_or_gt_of_ne hz with hz | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have hpow : HasDerivAt (fun x : ℝ => (-x) ^ (2 - alphaVal))
        (-(2 - alphaVal) * (-z) ^ (1 - alphaVal)) z := by
      have hd := (hasDerivAt_neg z).rpow_const (p := 2 - alphaVal) (Or.inl hpos.ne')
      convert hd using 1
      have hexp : 2 - alphaVal - 1 = 1 - alphaVal := by ring
      rw [hexp]; ring
    have heq : peanoP1 =ᶠ[𝓝 z] fun x => -(-x) ^ (2 - alphaVal) / (2 - alphaVal) := by
      filter_upwards [Iio_mem_nhds hz] with x hx
      dsimp only [peanoP1]
      rw [abs_of_neg hx, show (2 - alphaVal : ℝ) = 1 + (1 - alphaVal) by ring,
        Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]
      ring
    refine (hpow.neg.div_const (2 - alphaVal)).congr_of_eventuallyEq heq |>.congr_deriv ?_
    rw [abs_of_neg hz, show -(-(2 - alphaVal) * (-z) ^ (1 - alphaVal)) / (2 - alphaVal) =
      ((2 - alphaVal) / (2 - alphaVal)) * (-z) ^ (1 - alphaVal) by ring,
      div_self he.ne', one_mul]
  · have hpow : HasDerivAt (fun x : ℝ => x ^ (2 - alphaVal))
        ((2 - alphaVal) * z ^ (1 - alphaVal)) z := by
      have hd := (hasDerivAt_id' z).rpow_const (p := 2 - alphaVal) (Or.inl hz.ne')
      convert hd using 1
      have hexp : 2 - alphaVal - 1 = 1 - alphaVal := by ring
      rw [hexp]; ring
    have heq : peanoP1 =ᶠ[𝓝 z] fun x => x ^ (2 - alphaVal) / (2 - alphaVal) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      dsimp only [peanoP1]
      rw [abs_of_pos hx, show (2 - alphaVal : ℝ) = 1 + (1 - alphaVal) by ring,
        Real.rpow_add hx, Real.rpow_one]
    refine (hpow.div_const (2 - alphaVal)).congr_of_eventuallyEq heq |>.congr_deriv ?_
    rw [abs_of_pos hz]
    field_simp [he.ne']

lemma hasDerivAt_peanoP2 (z : ℝ) : HasDerivAt peanoP2 (peanoP1 z) z := by
  have he1 : 0 < 2 - alphaVal := by linarith [alphaVal_lt_two]
  have he2 : 0 < 3 - alphaVal := by linarith [alphaVal_lt_two]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have hpow : HasDerivAt (fun x : ℝ => (-x) ^ (3 - alphaVal))
        (-(3 - alphaVal) * (-z) ^ (2 - alphaVal)) z := by
      have hd := (hasDerivAt_neg z).rpow_const (p := 3 - alphaVal) (Or.inl hpos.ne')
      convert hd using 1
      have hexp : 3 - alphaVal - 1 = 2 - alphaVal := by ring
      rw [hexp]; ring
    have heq : peanoP2 =ᶠ[𝓝 z] fun x => (-x) ^ (3 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal)) := by
      filter_upwards [Iio_mem_nhds hz] with x hx
      simp [peanoP2, abs_of_neg hx]
    refine (hpow.div_const _).congr_of_eventuallyEq heq |>.congr_deriv ?_
    dsimp only [peanoP1]
    rw [abs_of_neg hz, show (2 - alphaVal : ℝ) = 1 + (1 - alphaVal) by ring,
      Real.rpow_add hpos, Real.rpow_one]
    field_simp [he1.ne', he2.ne']
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [peanoP2, peanoP1, zero_add, abs_zero, Real.zero_rpow (by linarith : 3 - alphaVal ≠ 0),
      zero_div, sub_zero, zero_mul]
    refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
    have hlim : Tendsto (fun x : ℝ => |x| ^ (2 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal)))
        (𝓝 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun x : ℝ => |x| ^ (2 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal))) 0 :=
        ((continuousAt_id.abs.rpow_const (Or.inr he1.le)).div_const _)
      simpa [Real.zero_rpow he1.ne'] using h0.tendsto
    filter_upwards [hlim.eventually (Iio_mem_nhds hc)] with x hx
    simp only [Real.norm_eq_abs, smul_zero, sub_zero, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg x) _)
      (mul_nonneg he1.le he2.le))] at *
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [Real.zero_rpow (by linarith : 3 - alphaVal ≠ 0)]
    · have hexp : |x| ^ (3 - alphaVal) = |x| ^ (2 - alphaVal) * |x| := by
        rw [show (3 - alphaVal : ℝ) = (2 - alphaVal) + 1 by ring, Real.rpow_add (abs_pos.mpr hx0),
          Real.rpow_one]
      rw [hexp, mul_comm (|x| ^ (2 - alphaVal)) |x|, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)).trans_eq (mul_comm _ _)
  · have hpow : HasDerivAt (fun x : ℝ => x ^ (3 - alphaVal))
        ((3 - alphaVal) * z ^ (2 - alphaVal)) z := by
      have hd := (hasDerivAt_id' z).rpow_const (p := 3 - alphaVal) (Or.inl hz.ne')
      convert hd using 1
      have hexp : 3 - alphaVal - 1 = 2 - alphaVal := by ring
      rw [hexp]; ring
    have heq : peanoP2 =ᶠ[𝓝 z] fun x => x ^ (3 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal)) := by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      simp [peanoP2, abs_of_pos hx]
    refine (hpow.div_const _).congr_of_eventuallyEq heq |>.congr_deriv ?_
    dsimp only [peanoP1]
    rw [abs_of_pos hz, show (2 - alphaVal : ℝ) = 1 + (1 - alphaVal) by ring,
      Real.rpow_add hz, Real.rpow_one]
    field_simp [he1.ne', he2.ne']

lemma continuous_peanoP2 : Continuous peanoP2 :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_peanoP2 z).continuousAt

lemma intervalIntegrable_abs_sub_rpow {a b u : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun y : ℝ => |y - u| ^ (1 - alphaVal)) volume a b := by
  have hr : (-1 : ℝ) < 1 - alphaVal := by norm_num [alphaVal]
  have hpos : ∀ c d : ℝ, 0 ≤ c → c ≤ d →
      IntervalIntegrable (fun z : ℝ => |z| ^ (1 - alphaVal)) volume c d := fun c d hc hcd => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp
      (intervalIntegral.intervalIntegrable_rpow' hr (a := c) (b := d))
    exact h0.congr_fun (fun z hz => by rw [abs_of_pos (lt_of_le_of_lt hc hz.1)]) measurableSet_Ioc
  have hneg : ∀ c d : ℝ, c ≤ d → d ≤ 0 →
      IntervalIntegrable (fun z : ℝ => |z| ^ (1 - alphaVal)) volume c d := fun c d hcd hd0 => by
    have hp := (hpos (-d) (-c) (neg_nonneg.mpr hd0) (neg_le_neg hcd)).comp_sub_left 0
    simpa only [zero_sub, abs_neg, neg_neg] using hp.symm
  have hall : ∀ c d : ℝ, c ≤ d → IntervalIntegrable (fun z : ℝ => |z| ^ (1 - alphaVal)) volume c d := by
    intro c d hcd
    rcases le_or_gt 0 c with hc | hc
    · exact hpos c d hc hcd
    · rcases le_or_gt d 0 with hd | hd
      · exact hneg c d hcd hd
      · exact (hneg c 0 hc.le le_rfl).trans (hpos 0 d le_rfl hd.le)
  simpa using (hall (a - u) (b - u) (sub_le_sub_right hab u)).comp_sub_right u

lemma peano_linear_integral {a b c d u : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, (c * y + d) * |y - u| ^ (1 - alphaVal)) =
      ((c * b + d) * peanoP1 (b - u) - c * peanoP2 (b - u)) -
        ((c * a + d) * peanoP1 (a - u) - c * peanoP2 (a - u)) := by
  let F : ℝ → ℝ := fun y => (c * y + d) * peanoP1 (y - u) - c * peanoP2 (y - u)
  have hF_cont : Continuous F :=
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (continuous_peanoP1.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (continuous_peanoP2.comp (continuous_id.sub continuous_const)))
  have hF_deriv : ∀ y : ℝ, y ≠ u → HasDerivAt F ((c * y + d) * |y - u| ^ (1 - alphaVal)) y := by
    intro y hyu
    have hlin : HasDerivAt (fun x => c * x + d) c y := by
      simpa using ((hasDerivAt_id' y).const_mul c).add_const d
    have hp1 := (hasDerivAt_peanoP1_ne (sub_ne_zero.mpr hyu)).comp y ((hasDerivAt_id' y).sub_const u)
    have hp2 := (hasDerivAt_peanoP2 (y - u)).comp y ((hasDerivAt_id' y).sub_const u)
    refine ((hlin.mul hp1).sub (hp2.const_mul c)).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hint : ∀ a' b' : ℝ, a' ≤ b' →
      IntervalIntegrable (fun y => (c * y + d) * |y - u| ^ (1 - alphaVal)) volume a' b' := by
    intro a' b' hab'
    have hcont : ContinuousOn (fun y => c * y + d) (Set.uIcc a' b') :=
      (continuous_const.mul continuous_id).add continuous_const |>.continuousOn
    exact (intervalIntegrable_abs_sub_rpow hab').continuousOn_mul hcont
  by_cases hu : u ∈ Set.Ioo a b
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le hF_cont.continuousOn
      (fun y hy => hF_deriv y hy.2.ne) (hint a u hu.1.le)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2.le hF_cont.continuousOn
      (fun y hy => hF_deriv y hy.1.ne') (hint u b hu.2.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a u hu.1.le) (hint u b hu.2.le),
      h1, h2]
    ring
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont.continuousOn
      (fun y hy => hF_deriv y (fun heq => hu (heq ▸ hy))) (hint a b hab)

lemma bspline1D_d2_piece_formula (u : ℝ) :
    (∫ y in (-2 : ℝ)..2, bspline1D_d2 y * |y - u| ^ (1 - alphaVal)) =
      (alphaVal - 1) * alphaVal * (1 / (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
        (|u - (-2)| ^ (3 - alphaVal) - 4 * |u - (-1)| ^ (3 - alphaVal) + 6 * |u| ^ (3 - alphaVal) -
          4 * |u - 1| ^ (3 - alphaVal) + |u - 2| ^ (3 - alphaVal))) := by
  have hint : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun y => bspline1D_d2 y * |y - u| ^ (1 - alphaVal)) volume a b := fun a b hab =>
    (intervalIntegrable_abs_sub_rpow hab).continuousOn_mul bspline1D_d2_continuous.continuousOn
  have hpiece : ∀ a b c d : ℝ, a ≤ b →
      (∀ y ∈ Set.Icc a b, bspline1D_d2 y = c * y + d) →
      ∫ y in a..b, bspline1D_d2 y * |y - u| ^ (1 - alphaVal) =
        ∫ y in a..b, (c * y + d) * |y - u| ^ (1 - alphaVal) := fun a b c d hab hfg =>
    intervalIntegral.integral_congr fun y hy => by rw [hfg y (by rwa [Set.uIcc_of_le hab] at hy)]
  have hc1 := hpiece (-2) (-1) 1 2 (by norm_num) fun y hy => by
    dsimp only [bspline1D_d2, pos1]
    rw [max_eq_left (by linarith [hy.1] : 0 ≤ y + 2), max_eq_right (by linarith [hy.2] : y + 1 ≤ 0),
      max_eq_right (by linarith [hy.2] : y ≤ 0), max_eq_right (by linarith [hy.2] : y - 1 ≤ 0),
      max_eq_right (by linarith [hy.2] : y - 2 ≤ 0)]; ring
  have hc2 := hpiece (-1) 0 (-3) (-2) (by norm_num) fun y hy => by
    dsimp only [bspline1D_d2, pos1]
    rw [max_eq_left (by linarith [hy.1] : 0 ≤ y + 2), max_eq_left (by linarith [hy.1] : 0 ≤ y + 1),
      max_eq_right (by linarith [hy.2] : y ≤ 0), max_eq_right (by linarith [hy.2] : y - 1 ≤ 0),
      max_eq_right (by linarith [hy.2] : y - 2 ≤ 0)]; ring
  have hc3 := hpiece 0 1 3 (-2) (by norm_num) fun y hy => by
    dsimp only [bspline1D_d2, pos1]
    rw [max_eq_left (by linarith [hy.1] : 0 ≤ y + 2), max_eq_left (by linarith [hy.1] : 0 ≤ y + 1),
      max_eq_left hy.1, max_eq_right (by linarith [hy.2] : y - 1 ≤ 0),
      max_eq_right (by linarith [hy.2] : y - 2 ≤ 0)]; ring
  have hc4 := hpiece 1 2 (-1) 2 (by norm_num) fun y hy => by
    dsimp only [bspline1D_d2, pos1]
    rw [max_eq_left (by linarith [hy.1] : 0 ≤ y + 2), max_eq_left (by linarith [hy.1] : 0 ≤ y + 1),
      max_eq_left (by linarith [hy.1] : 0 ≤ y), max_eq_left (by linarith [hy.1] : 0 ≤ y - 1),
      max_eq_right (by linarith [hy.2] : y - 2 ≤ 0)]; ring
  have h01 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) (-1) (by norm_num)) (hint (-1) 0 (by norm_num))
  have h02 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) 0 (by norm_num)) (hint 0 1 (by norm_num))
  have h03 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) 1 (by norm_num)) (hint 1 2 (by norm_num))
  have hsplit : (∫ y in (-2 : ℝ)..2, bspline1D_d2 y * |y - u| ^ (1 - alphaVal)) =
      (∫ y in (-2 : ℝ)..(-1), (1 * y + 2) * |y - u| ^ (1 - alphaVal)) +
      (∫ y in (-1 : ℝ)..0, (-3 * y + (-2)) * |y - u| ^ (1 - alphaVal)) +
      (∫ y in (0 : ℝ)..1, (3 * y + (-2)) * |y - u| ^ (1 - alphaVal)) +
      (∫ y in (1 : ℝ)..2, (-1 * y + 2) * |y - u| ^ (1 - alphaVal)) := by linarith [hc1, hc2, hc3, hc4, h01, h02, h03]
  rw [hsplit, peano_linear_integral (by norm_num), peano_linear_integral (by norm_num),
    peano_linear_integral (by norm_num), peano_linear_integral (by norm_num)]
  have heven : ∀ k : ℝ, peanoP2 (k - u) = |u - k| ^ (3 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal)) :=
    fun k => by dsimp only [peanoP2]; rw [abs_sub_comm]
  have h0_eq : peanoP2 (0 - u) = |u| ^ (3 - alphaVal) / ((2 - alphaVal) * (3 - alphaVal)) := by
    dsimp only [peanoP2]; rw [zero_sub, abs_neg]
  simp only [show (1 : ℝ) * (-2) + 2 = 0 by norm_num, zero_mul, show (-1 : ℝ) * 2 + 2 = 0 by norm_num,
    show (1 : ℝ) * (-1) + 2 = -3 * (-1) + (-2) by norm_num,
    show (-3 : ℝ) * 0 + (-2) = 3 * 0 + (-2) by norm_num, show (3 : ℝ) * 1 + (-2) = -1 * 1 + 2 by norm_num]
  have ha0 : alphaVal ≠ 0 := alphaVal_pos.ne'
  have ha1 : alphaVal - 1 ≠ 0 := (sub_pos.mpr alphaVal_gt_one).ne'
  have ha2 : 2 - alphaVal ≠ 0 := (sub_pos.mpr alphaVal_lt_two).ne'
  have ha3 : 3 - alphaVal ≠ 0 := by linarith [alphaVal_lt_two]
  rw [heven (-2), heven (-1), h0_eq, heven 1, heven 2]; field_simp [ha0, ha1, ha2, ha3]; ring

end C47aHardyLittlewoodUB
