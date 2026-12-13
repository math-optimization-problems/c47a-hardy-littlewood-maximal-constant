module

public import HardyLittlewoodMaximalUB.RadialSplit


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma hxOp_kHom_deriv_on_line {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    HasDerivAt (fun p => hxOp (fun a => kHom a.1 a.2) p (1 - p))
      (2 * alphaVal * ∫ w in Set.Ioi (0 : ℝ),
        (1 - p₀ + w) ^ (-alphaVal - 1) * (p₀ + w) ^ (-1 - alphaVal)) p₀ := by
  let c : ℝ := p₀ / 2
  have hc0 : 0 < c := half_pos hp0
  let r : ℝ := min (p₀ / 4) ((1 - p₀) / 4)
  have hr : 0 < r := lt_min (by positivity) (by linarith)
  have hc_lt : ∀ p ∈ Metric.ball p₀ r, c < p := fun p hp => by
    have := abs_lt.mp (Metric.mem_ball.mp hp)
    have : r ≤ p₀ / 4 := min_le_left _ _
    dsimp [c]; linarith
  have hp_lt1 : ∀ p ∈ Metric.ball p₀ r, p < 1 := fun p hp => by
    have := abs_lt.mp (Metric.mem_ball.mp hp)
    have : r ≤ (1 - p₀) / 4 := min_le_right _ _
    linarith
  let d₀ : ℝ := (1 + p₀) / 2
  have hd₀_lt : d₀ < 1 := by dsimp [d₀]; linarith
  have hphi_int_all : IntervalIntegrable phi1 volume c d₀ :=
    (phi1_continuousOn hc0 hd₀_lt).intervalIntegrable_of_Icc (by dsimp [c, d₀]; linarith)
  have hf2_cont : ContinuousOn f2 (Set.Icc c d₀) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hc0 hs.1
    have hs1 : 0 < 1 + s := by linarith
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hs1.ne')).sub
      continuousAt_const).div (continuousAt_id.rpow_const (Or.inl hs0.ne'))
      (Real.rpow_pos_of_pos hs0 _).ne' |>.continuousWithinAt
  have hf2_int_all : IntervalIntegrable f2 volume c d₀ :=
    hf2_cont.intervalIntegrable_of_Icc (by dsimp [c, d₀]; linarith)
  have hp_mem_Icc : p₀ ∈ Set.Icc c d₀ := by
    dsimp [c, d₀]; exact ⟨by linarith, by linarith⟩
  have hd_phi : HasDerivAt (fun p => ∫ s in c..p, phi1 s) (phi1 p₀) p₀ := by
    have hcont : ContinuousAt phi1 p₀ := (phi1_continuousOn hc0 hd₀_lt).continuousAt
      (Icc_mem_nhds (by dsimp [c]; linarith) (by dsimp [d₀]; linarith))
    have hmeas : StronglyMeasurableAtFilter phi1 (𝓝 p₀) volume :=
      ((phi1_continuousOn hc0 hd₀_lt).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo p₀ ⟨by dsimp [c]; linarith, by dsimp [d₀]; linarith⟩
    refine intervalIntegral.integral_hasDerivAt_right ?_ hmeas hcont
    exact hphi_int_all.mono_set (by
      rw [Set.uIcc_of_le (by dsimp [c, d₀]; linarith : c ≤ d₀)]
      exact Set.uIcc_subset_Icc (by dsimp [c, d₀]; exact ⟨le_rfl, by linarith⟩) hp_mem_Icc)
  have hd_f2 : HasDerivAt (fun p => ∫ s in c..p, f2 s) (f2 p₀) p₀ := by
    have hcont : ContinuousAt f2 p₀ := hf2_cont.continuousAt
      (Icc_mem_nhds (by dsimp [c]; linarith) (by dsimp [d₀]; linarith))
    have hmeas : StronglyMeasurableAtFilter f2 (𝓝 p₀) volume :=
      (hf2_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo p₀ ⟨by dsimp [c]; linarith, by dsimp [d₀]; linarith⟩
    refine intervalIntegral.integral_hasDerivAt_right ?_ hmeas hcont
    exact hf2_int_all.mono_set (by
      rw [Set.uIcc_of_le (by dsimp [c, d₀]; linarith : c ≤ d₀)]
      exact Set.uIcc_subset_Icc (by dsimp [c, d₀]; exact ⟨le_rfl, by linarith⟩) hp_mem_Icc)
  let F' : ℝ → ℝ → ℝ := fun p w =>
    alphaVal * (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal) -
      (1 + alphaVal) * (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal)
  let m₀ : ℝ := min (p₀ / 2) ((1 - p₀) / 2)
  have hm₀ : 0 < m₀ := lt_min (half_pos hp0) (half_pos (sub_pos.mpr hp1))
  let bound : ℝ → ℝ := fun w => (1 + 2 * alphaVal) * (m₀ + w) ^ (-2 - 2 * alphaVal)
  have hd_tail : HasDerivAt (fun p => ∫ w in Set.Ioi (0 : ℝ), tailHom p w)
      (∫ w in Set.Ioi (0 : ℝ), F' p₀ w) p₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := tailHom) (F' := F') (bound := bound)
      (Metric.ball_mem_nhds p₀ hr) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.ball_mem_nhds p₀ hr] with p hp
      exact (tailHom_integrable (lt_trans hc0 (hc_lt p hp)) (hp_lt1 p hp)).aestronglyMeasurable
    · exact tailHom_integrable hp0 hp1
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro w hw
      have hw0 : 0 < w := hw
      have h1 : 0 < 1 - p₀ + w := by linarith [hp1, hw0]
      have h2 : 0 < p₀ + w := by linarith [hp0, hw0]
      exact (((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl h1.ne'))).mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl h2.ne'))).sub ((continuousAt_const.mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1.ne'))).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne')))).continuousWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
      intro p hp
      have hw0 : 0 < w := hw
      have hm1 : m₀ ≤ 1 - p := by
        have := abs_lt.mp (Metric.mem_ball.mp hp)
        have : r ≤ (1 - p₀) / 4 := min_le_right _ _
        exact le_trans (min_le_right _ _) (by linarith)
      have hm2 : m₀ ≤ p := by
        have := abs_lt.mp (Metric.mem_ball.mp hp)
        have : r ≤ p₀ / 4 := min_le_left _ _
        exact le_trans (min_le_left _ _) (by linarith)
      have hmw : 0 < m₀ + w := by linarith [hm₀, hw0]
      have h1 : m₀ + w ≤ 1 - p + w := by linarith
      have h2 : m₀ + w ≤ p + w := by linarith
      have h1p : 0 < 1 - p + w := lt_of_lt_of_le hmw h1
      have h2p : 0 < p + w := lt_of_lt_of_le hmw h2
      have ha1 : 0 ≤ 1 + alphaVal := by linarith [alphaVal_pos]
      have ht1 : |alphaVal * (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal)| ≤
          alphaVal * (m₀ + w) ^ (-2 - 2 * alphaVal) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg alphaVal_pos.le (Real.rpow_nonneg h1p.le _))
          (Real.rpow_nonneg h2p.le _))]
        calc alphaVal * (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal)
            ≤ alphaVal * (m₀ + w) ^ (-alphaVal - 1) * (m₀ + w) ^ (-1 - alphaVal) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hmw h1 (by norm_num [alphaVal])) alphaVal_pos.le)
                (Real.rpow_le_rpow_of_nonpos hmw h2 (by norm_num [alphaVal]))
                (Real.rpow_nonneg h2p.le _) (mul_nonneg alphaVal_pos.le (Real.rpow_nonneg hmw.le _))
          _ = alphaVal * (m₀ + w) ^ (-2 - 2 * alphaVal) := by
              rw [mul_assoc, ← Real.rpow_add hmw]; congr 2; ring
      have ht2 : |(1 + alphaVal) * (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal)| ≤
          (1 + alphaVal) * (m₀ + w) ^ (-2 - 2 * alphaVal) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha1 (Real.rpow_nonneg h1p.le _))
          (Real.rpow_nonneg h2p.le _))]
        calc (1 + alphaVal) * (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal)
            ≤ (1 + alphaVal) * (m₀ + w) ^ (-alphaVal) * (m₀ + w) ^ (-2 - alphaVal) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hmw h1 (by linarith [alphaVal_pos])) ha1)
                (Real.rpow_le_rpow_of_nonpos hmw h2 (by norm_num [alphaVal]))
                (Real.rpow_nonneg h2p.le _) (mul_nonneg ha1 (Real.rpow_nonneg hmw.le _))
          _ = (1 + alphaVal) * (m₀ + w) ^ (-2 - 2 * alphaVal) := by
              rw [mul_assoc, ← Real.rpow_add hmw]; congr 2; ring
      rw [Real.norm_eq_abs]
      calc |F' p w|
          ≤ |alphaVal * (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal)| +
            |(1 + alphaVal) * (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal)| :=
              abs_sub _ _
        _ ≤ alphaVal * (m₀ + w) ^ (-2 - 2 * alphaVal) + (1 + alphaVal) * (m₀ + w) ^ (-2 - 2 * alphaVal) :=
              add_le_add ht1 ht2
        _ = bound w := by dsimp [bound]; ring
    · exact (integrability_Ioi_rpow_shift hm₀ (by norm_num [alphaVal] : -2 - 2 * alphaVal < -1)).const_mul _
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw p hp => ?_
      have hw0 : 0 < w := hw
      have h1 : 0 < 1 - p + w := by linarith [hp_lt1 p hp, hw0]
      have h2 : 0 < p + w := by linarith [hc_lt p hp, hc0, hw0]
      have d1 : HasDerivAt (fun x => (1 - x + w) ^ (-alphaVal))
          (alphaVal * (1 - p + w) ^ (-alphaVal - 1)) p := by
        have hlin : HasDerivAt (fun x => 1 - x + w) (-1) p := by
          simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' p)).add_const w
        convert (HasDerivAt.rpow_const hlin (Or.inl h1.ne') : HasDerivAt _ _ p) using 1
        ring
      have d2 : HasDerivAt (fun x => (x + w) ^ (-1 - alphaVal))
          (-(1 + alphaVal) * (p + w) ^ (-2 - alphaVal)) p := by
        have hlin : HasDerivAt (fun x => x + w) 1 p := (hasDerivAt_id' p).add_const w
        convert (HasDerivAt.rpow_const hlin (Or.inl h2.ne') : HasDerivAt _ _ p) using 1
        ring
      exact (d1.mul d2).congr_deriv (by dsimp [F']; ring)
  have hloc_eq : (fun p => hxOp (fun a => kHom a.1 a.2) p (1 - p)) =ᶠ[𝓝 p₀]
      (fun p => ((∫ s in Set.Ioc 0 c, phi1 s) + (∫ s in c..p, phi1 s) +
        (∫ s in Set.Ioi c, f2 s) - (∫ s in c..p, f2 s) + ∫ w in Set.Ioi (0 : ℝ), tailHom p w)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hr) fun p hp =>
      hxOp_kHom_split hc0 (hc_lt p hp) (hp_lt1 p hp)
  have hd_sum : HasDerivAt
      (fun p => ((∫ s in Set.Ioc 0 c, phi1 s) + (∫ s in c..p, phi1 s) +
        (∫ s in Set.Ioi c, f2 s) - (∫ s in c..p, f2 s) + ∫ w in Set.Ioi (0 : ℝ), tailHom p w))
      (phi1 p₀ - f2 p₀ + ∫ w in Set.Ioi (0 : ℝ), F' p₀ w) p₀ := by
    convert (((((hasDerivAt_const p₀ _).add hd_phi).add_const _).sub hd_f2).add hd_tail) using 1
    ring
  have hd_comb := hd_sum.congr_of_eventuallyEq hloc_eq
  have hcancel : phi1 p₀ - f2 p₀ = (1 - p₀) ^ (-alphaVal) * p₀ ^ (-1 - alphaVal) := by
    dsimp [phi1, f2]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hp0.le]
    ring
  have hibp := ibp_tailHom hp0 hp1
  have hF'_eq : (∫ w in Set.Ioi (0 : ℝ), F' p₀ w) =
      alphaVal * (∫ w in Set.Ioi (0 : ℝ), (1 - p₀ + w) ^ (-alphaVal - 1) * (p₀ + w) ^ (-1 - alphaVal)) -
      (1 + alphaVal) * ∫ w in Set.Ioi (0 : ℝ), (1 - p₀ + w) ^ (-alphaVal) * (p₀ + w) ^ (-2 - alphaVal) := by
    let g1 : ℝ → ℝ := fun w => alphaVal * (1 - p₀ + w) ^ (-alphaVal - 1) * (p₀ + w) ^ (-1 - alphaVal)
    let g2 : ℝ → ℝ := fun w => (1 + alphaVal) * (1 - p₀ + w) ^ (-alphaVal) * (p₀ + w) ^ (-2 - alphaVal)
    have m_lt : 0 < min p₀ (1 - p₀) := lt_min hp0 (sub_pos.mpr hp1)
    have hg1 : IntegrableOn g1 (Set.Ioi (0 : ℝ)) := by
      refine (integrability_Ioi_rpow_shift m_lt (by norm_num [alphaVal] : -2 - 2 * alphaVal < -1)).const_mul alphaVal |>.mono' ?_ ?_
      · exact (ContinuousOn.aestronglyMeasurable (fun w hw => by
          have hw0 : 0 < w := hw
          have h1 : 0 < 1 - p₀ + w := by linarith [hp1, hw0]
          have h2 : 0 < p₀ + w := by linarith [hp0, hw0]
          exact ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl h1.ne'))).mul ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl h2.ne'))).continuousWithinAt) measurableSet_Ioi)
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
        have hw0 : 0 < w := hw
        have hmw : 0 < min p₀ (1 - p₀) + w := by linarith [m_lt, hw0]
        have h1p : 0 < 1 - p₀ + w := by linarith [hp1, hw0]
        have h2p : 0 < p₀ + w := by linarith [hp0, hw0]
        dsimp only [g1]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg alphaVal_pos.le (Real.rpow_nonneg h1p.le _))
          (Real.rpow_nonneg h2p.le _))]
        calc alphaVal * (1 - p₀ + w) ^ (-alphaVal - 1) * (p₀ + w) ^ (-1 - alphaVal)
            ≤ alphaVal * (min p₀ (1 - p₀) + w) ^ (-alphaVal - 1) * (min p₀ (1 - p₀) + w) ^ (-1 - alphaVal) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hmw
                (by linarith [min_le_right p₀ (1 - p₀)]) (by norm_num [alphaVal])) alphaVal_pos.le)
                (Real.rpow_le_rpow_of_nonpos hmw (by linarith [min_le_left p₀ (1 - p₀)]) (by norm_num [alphaVal]))
                (Real.rpow_nonneg h2p.le _) (mul_nonneg alphaVal_pos.le (Real.rpow_nonneg hmw.le _))
          _ = alphaVal * (min p₀ (1 - p₀) + w) ^ (-2 - 2 * alphaVal) := by
              rw [mul_assoc, ← Real.rpow_add hmw]; congr 2; ring
    have hg2 : IntegrableOn g2 (Set.Ioi (0 : ℝ)) := by
      refine (integrability_Ioi_rpow_shift m_lt (by norm_num [alphaVal] : -2 - 2 * alphaVal < -1)).const_mul (1 + alphaVal) |>.mono' ?_ ?_
      · exact (ContinuousOn.aestronglyMeasurable (fun w hw => by
          have hw0 : 0 < w := hw
          have h1 : 0 < 1 - p₀ + w := by linarith [hp1, hw0]
          have h2 : 0 < p₀ + w := by linarith [hp0, hw0]
          exact ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl h1.ne'))).mul ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl h2.ne'))).continuousWithinAt) measurableSet_Ioi)
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
        have hw0 : 0 < w := hw
        have hmw : 0 < min p₀ (1 - p₀) + w := by linarith [m_lt, hw0]
        have h1p : 0 < 1 - p₀ + w := by linarith [hp1, hw0]
        have h2p : 0 < p₀ + w := by linarith [hp0, hw0]
        have ha1 : 0 ≤ 1 + alphaVal := by linarith [alphaVal_pos]
        dsimp only [g2]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg ha1 (Real.rpow_nonneg h1p.le _))
          (Real.rpow_nonneg h2p.le _))]
        calc (1 + alphaVal) * (1 - p₀ + w) ^ (-alphaVal) * (p₀ + w) ^ (-2 - alphaVal)
            ≤ (1 + alphaVal) * (min p₀ (1 - p₀) + w) ^ (-alphaVal) * (min p₀ (1 - p₀) + w) ^ (-2 - alphaVal) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hmw
                (by linarith [min_le_right p₀ (1 - p₀)]) (by linarith [alphaVal_pos])) ha1)
                (Real.rpow_le_rpow_of_nonpos hmw (by linarith [min_le_left p₀ (1 - p₀)]) (by norm_num [alphaVal]))
                (Real.rpow_nonneg h2p.le _) (mul_nonneg ha1 (Real.rpow_nonneg hmw.le _))
          _ = (1 + alphaVal) * (min p₀ (1 - p₀) + w) ^ (-2 - 2 * alphaVal) := by
              rw [mul_assoc, ← Real.rpow_add hmw]; congr 2; ring
    change ∫ w in Set.Ioi (0 : ℝ), (g1 w - g2 w) = _
    rw [integral_sub hg1 hg2]
    dsimp [g1, g2]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul]
  convert hd_comb using 1
  rw [hcancel, hF'_eq, hibp]
  ring

theorem aOp_kHom_eq_cHom {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    aOp (fun a => kHom a.1 a.2) p q = cHom * (p + q) ^ (-2 * alphaVal) := by
  let g : ℝ → ℝ := fun t => hxOp (fun a => kHom a.1 a.2) t (1 - t) +
    hxOp (fun a => kHom a.1 a.2) (1 - t) t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have d1 := hxOp_kHom_deriv_on_line ht.1 ht.2
    have d2_raw := (hxOp_kHom_deriv_on_line (sub_pos.mpr ht.2) (by linarith [ht.1])).comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
    have d2 : HasDerivAt (fun x => hxOp (fun a => kHom a.1 a.2) (1 - x) x)
        (2 * alphaVal * (∫ w in Set.Ioi (0 : ℝ),
          (1 - (1 - t) + w) ^ (-alphaVal - 1) * (1 - t + w) ^ (-1 - alphaVal)) * (0 - 1)) t :=
      d2_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        dsimp only [Function.comp_def]; rw [sub_sub_cancel])
    convert d1.add d2 using 1
    have him : (∫ w in Set.Ioi (0 : ℝ), (1 - t + w) ^ (-alphaVal - 1) * (t + w) ^ (-1 - alphaVal)) =
        ∫ w in Set.Ioi (0 : ℝ), (1 - (1 - t) + w) ^ (-alphaVal - 1) * (1 - t + w) ^ (-1 - alphaVal) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
      ring_nf
    rw [him]; ring
  have hg_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = g (1 / 2) := by
    intro t ht
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · have hc : ContinuousOn g (Set.Icc t (1 / 2)) := fun x hx =>
        (hg_deriv x ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Set.Ioo t (1 / 2), HasDerivAt g 0 x := fun x hx =>
        hg_deriv x ⟨lt_trans ht.1 hx.1, lt_trans hx.2 (by norm_num)⟩
      obtain ⟨c, _, hc0⟩ := exists_hasDerivAt_eq_slope g 0 hlt hc hd
      have hslope : (g (1 / 2) - g t) / (1 / 2 - t) = 0 := hc0.symm
      rw [div_eq_zero_iff] at hslope
      exact (sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
    · rfl
    · have hc : ContinuousOn g (Set.Icc (1 / 2) t) := fun x hx =>
        (hg_deriv x ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 ht.2⟩).continuousAt.continuousWithinAt
      have hd : ∀ x ∈ Set.Ioo (1 / 2) t, HasDerivAt g 0 x := fun x hx =>
        hg_deriv x ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 ht.2⟩
      obtain ⟨c, _, hc0⟩ := exists_hasDerivAt_eq_slope g 0 hgt hc hd
      have hslope : (g t - g (1 / 2)) / (t - 1 / 2) = 0 := hc0.symm
      rw [div_eq_zero_iff] at hslope
      exact sub_eq_zero.mp (hslope.resolve_right (sub_ne_zero.mpr hgt.ne'))
  let r : ℝ := p + q
  have hr : 0 < r := add_pos hp hq
  let u : ℝ := p / r
  have hu0 : 0 < u := div_pos hp hr
  have hu1 : u < 1 := by dsimp [u, r]; rw [div_lt_one hr]; linarith
  have hu_eq : 1 - u = q / r := by dsimp [u, r]; field_simp; ring
  have h1 : hxOp (fun a => kHom a.1 a.2) p q = r ^ (-2 * alphaVal) * hxOp (fun a => kHom a.1 a.2) u (1 - u) := by
    have hp' : p = r * u := by dsimp [u]; field_simp [hr.ne']
    have hq' : q = r * (1 - u) := by rw [hu_eq]; field_simp [hr.ne']
    conv_lhs => rw [hp', hq']
    exact hxOp_kHom_scale hr
  have h2 : hyOp (fun a => kHom a.1 a.2) p q = r ^ (-2 * alphaVal) * hxOp (fun a => kHom a.1 a.2) (1 - u) u := by
    rw [hxOp_swap_kHom]
    have hp' : p = r * u := by dsimp [u]; field_simp [hr.ne']
    have hq' : q = r * (1 - u) := by rw [hu_eq]; field_simp [hr.ne']
    conv_lhs => rw [hp', hq']
    exact hxOp_kHom_scale hr
  have hconst := hg_const u ⟨hu0, hu1⟩
  have hhalf : g (1 / 2) = 2 * hxOp (fun a => kHom a.1 a.2) (1 / 2) (1 / 2) := by
    dsimp [g]; norm_num; ring
  rw [aOp, h1, h2, ← mul_add]
  change 2 * (r ^ (-2 * alphaVal) * g u) = cHom * r ^ (-2 * alphaVal)
  rw [hconst, hhalf, cHom]
  ring

end C47aHardyLittlewoodUB
