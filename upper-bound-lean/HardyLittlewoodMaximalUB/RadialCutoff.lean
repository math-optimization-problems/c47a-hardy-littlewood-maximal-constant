module

public import HardyLittlewoodMaximalUB.RadialHomogeneity


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma tailIntegral_integrable {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun w : ℝ => (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal))
      (Set.Ioi (0 : ℝ)) := by
  let m : ℝ := min rVal d
  have hm : 0 < m := lt_min rVal_pos hd
  refine (integrability_Ioi_rpow_shift hm (by norm_num [alphaVal] : -1 - 2 * alphaVal < -1)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun w hw => ?_) measurableSet_Ioi
    have hw0 : 0 < w := hw
    have h1 : 0 < rVal + w := by linarith [rVal_pos, hw0]
    have h2 : 0 < d + w := by linarith [hd, hw0]
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1.ne')).mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have hmw : 0 < m + w := by linarith [hm, hw0]
    have h1 : 0 < rVal + w := by linarith [rVal_pos, hw0]
    have h2 : 0 < d + w := by linarith [hd, hw0]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _))]
    calc (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal)
        ≤ (m + w) ^ (-alphaVal - 1) * (m + w) ^ (-alphaVal) :=
          mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_left rVal d])
              (by norm_num [alphaVal]))
            (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_right rVal d])
              (by linarith [alphaVal_pos]))
            (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg hmw.le _)
      _ = (m + w) ^ (-1 - 2 * alphaVal) := by rw [← Real.rpow_add hmw]; congr 1; ring

lemma kDiff_tail_integrable {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun w : ℝ => ((rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)) / (d + w) ^ (1 + alphaVal))
      (Set.Ioi (0 : ℝ)) := by
  refine ((integrability_Ioi_rpow_shift hd (by norm_num [alphaVal] : -1 - alphaVal < -1)).const_mul
      (2 * rVal ^ (-alphaVal))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun w hw => ?_) measurableSet_Ioi
    have hw0 : 0 < w := hw
    have h1 : 0 < rVal + w := by linarith [rVal_pos, hw0]
    have h2 : 0 < d + w := by linarith [hd, hw0]
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1.ne')).sub
      continuousAt_const).div ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))
      (Real.rpow_pos_of_pos h2 _).ne' |>.continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have h1 : rVal ≤ rVal + w := by linarith
    have h2 : 0 < d + w := by linarith [hd, hw0]
    have hle : (rVal + w) ^ (-alphaVal) ≤ rVal ^ (-alphaVal) :=
      Real.rpow_le_rpow_of_nonpos rVal_pos h1 (by linarith [alphaVal_pos])
    have hnn : 0 ≤ (rVal + w) ^ (-alphaVal) := Real.rpow_nonneg (by linarith [rVal_pos, hw0]) _
    have hnum : |(rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)| ≤ 2 * rVal ^ (-alphaVal) := by
      rw [abs_le]; constructor <;> linarith
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg h2.le _), Real.norm_eq_abs]
    calc |(rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)| / (d + w) ^ (1 + alphaVal)
        ≤ (2 * rVal ^ (-alphaVal)) / (d + w) ^ (1 + alphaVal) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg h2.le _)
      _ = (2 * rVal ^ (-alphaVal)) * (d + w) ^ (-1 - alphaVal) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg h2.le]; congr 2; ring

lemma ibp_kDiff_tail {d : ℝ} (hd : 0 < d) :
    (∫ w in Set.Ioi (0 : ℝ), ((rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)) / (d + w) ^ (1 + alphaVal)) =
      - tailIntegral d := by
  have hint_L := kDiff_tail_integrable hd
  have hint_R := tailIntegral_integrable hd
  have hM_eq : ∀ M : ℝ, 0 ≤ M →
      (∫ w in 0..M, ((rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)) / (d + w) ^ (1 + alphaVal)) =
        ((rVal + M) ^ (-alphaVal) - rVal ^ (-alphaVal)) * (-alphaVal⁻¹ * (d + M) ^ (-alphaVal)) -
          ∫ w in 0..M, (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal) := by
    intro M hM
    let u : ℝ → ℝ := fun w => (rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)
    let u' : ℝ → ℝ := fun w => -alphaVal * (rVal + w) ^ (-alphaVal - 1)
    let v : ℝ → ℝ := fun w => -alphaVal⁻¹ * (d + w) ^ (-alphaVal)
    let v' : ℝ → ℝ := fun w => (d + w) ^ (-1 - alphaVal)
    have ha_ne : alphaVal ≠ 0 := alphaVal_pos.ne'
    have hu : ∀ w ∈ Set.uIcc 0 M, HasDerivAt u (u' w) w := fun w hw => by
      rw [Set.uIcc_of_le hM] at hw
      have hpos : 0 < rVal + w := by linarith [rVal_pos, hw.1]
      have hd1 := ((hasDerivAt_id' w).const_add rVal).rpow_const (p := -alphaVal) (Or.inl hpos.ne')
      convert hd1.sub_const (rVal ^ (-alphaVal)) using 1; dsimp [u']; ring
    have hv : ∀ w ∈ Set.uIcc 0 M, HasDerivAt v (v' w) w := fun w hw => by
      rw [Set.uIcc_of_le hM] at hw
      have hpos : 0 < d + w := by linarith [hd, hw.1]
      have hd1 := ((hasDerivAt_id' w).const_add d).rpow_const (p := -alphaVal) (Or.inl hpos.ne')
      refine (hd1.const_mul (-alphaVal⁻¹)).congr_deriv ?_
      dsimp only [v']
      rw [show -alphaVal⁻¹ * (1 * -alphaVal * (d + w) ^ (-alphaVal - 1)) =
        (alphaVal⁻¹ * alphaVal) * (d + w) ^ (-alphaVal - 1) by ring,
        inv_mul_cancel₀ ha_ne, one_mul]
      congr 1; ring
    have hu'_int : IntervalIntegrable u' volume 0 M := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM]
      intro w hw
      have hpos : 0 < rVal + w := by linarith [rVal_pos, hw.1]
      exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hpos.ne'))).continuousWithinAt
    have hv'_int : IntervalIntegrable v' volume 0 M := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM]
      intro w hw
      have hpos : 0 < d + w := by linarith [hd, hw.1]
      exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos.ne')).continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hL : (∫ w in 0..M, u w * v' w) =
        ∫ w in 0..M, ((rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)) / (d + w) ^ (1 + alphaVal) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hM] at hw
      have hpos : 0 < d + w := by linarith [hd, hw.1]
      dsimp [u, v']
      rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      congr 2; ring
    have hR : (∫ w in 0..M, u' w * v w) =
        ∫ w in 0..M, (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp [u', v]
      rw [show -alphaVal * (rVal + w) ^ (-alphaVal - 1) * (-alphaVal⁻¹ * (d + w) ^ (-alphaVal)) =
        (alphaVal * alphaVal⁻¹) * ((rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal)) by ring,
        mul_inv_cancel₀ ha_ne, one_mul]
    rw [hL, hR] at hibp
    dsimp [u, v] at hibp
    simp only [add_zero, sub_self, zero_mul, sub_zero] at hibp
    exact hibp
  have htendL := intervalIntegral_tendsto_integral_Ioi 0 hint_L tendsto_id
  have htend_bd : Tendsto (fun M => ((rVal + M) ^ (-alphaVal) - rVal ^ (-alphaVal)) *
        (-alphaVal⁻¹ * (d + M) ^ (-alphaVal))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun M : ℝ => (2 * rVal ^ (-alphaVal) * alphaVal⁻¹) * M ^ (-alphaVal)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop alphaVal_pos).const_mul (2 * rVal ^ (-alphaVal) * alphaVal⁻¹)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have h1 : 0 < rVal + M := by linarith [rVal_pos]
    have h2 : 0 < d + M := by linarith [hd]
    have hle1 : |(rVal + M) ^ (-alphaVal) - rVal ^ (-alphaVal)| ≤ 2 * rVal ^ (-alphaVal) := by
      have hh : (rVal + M) ^ (-alphaVal) ≤ rVal ^ (-alphaVal) :=
        Real.rpow_le_rpow_of_nonpos rVal_pos (by linarith) (by linarith [alphaVal_pos])
      have hnn : 0 ≤ (rVal + M) ^ (-alphaVal) := Real.rpow_nonneg h1.le _
      rw [abs_le]; constructor <;> linarith
    have hle2 : |-alphaVal⁻¹ * (d + M) ^ (-alphaVal)| ≤ alphaVal⁻¹ * M ^ (-alphaVal) := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr alphaVal_pos),
        abs_of_nonneg (Real.rpow_nonneg h2.le _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM (by linarith [hd]) (by linarith [alphaVal_pos]))
        (inv_nonneg.mpr alphaVal_pos.le)
    rw [Real.norm_eq_abs, abs_mul]
    calc |(rVal + M) ^ (-alphaVal) - rVal ^ (-alphaVal)| * |-alphaVal⁻¹ * (d + M) ^ (-alphaVal)|
        ≤ (2 * rVal ^ (-alphaVal)) * (alphaVal⁻¹ * M ^ (-alphaVal)) :=
          mul_le_mul hle1 hle2 (abs_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg rVal_pos.le _))
      _ = (2 * rVal ^ (-alphaVal) * alphaVal⁻¹) * M ^ (-alphaVal) := by ring
  have htendR : Tendsto (fun M => ((rVal + M) ^ (-alphaVal) - rVal ^ (-alphaVal)) *
        (-alphaVal⁻¹ * (d + M) ^ (-alphaVal)) -
        ∫ w in 0..M, (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal))
      atTop (𝓝 (- tailIntegral d)) := by
    have htr := intervalIntegral_tendsto_integral_Ioi 0 hint_R tendsto_id
    simpa [tailIntegral, zero_sub] using htend_bd.sub htr
  refine tendsto_nhds_unique htendL (htendR.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  exact (hM_eq M hM).symm

private lemma tail_shift_integrable {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun s => if d < s then ((rVal + (s - d)) ^ (-alphaVal) - rVal ^ (-alphaVal)) /
      s ^ (1 + alphaVal) else 0) (Set.Ioi (0 : ℝ)) := by
  have h0 := kDiff_tail_integrable hd
  rw [← integrable_indicator_iff measurableSet_Ioi] at h0 ⊢
  refine (h0.comp_sub_right d).congr (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  by_cases hs0 : 0 < s
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs0)]
    by_cases hds : d < s
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (sub_pos.mpr hds)), ite_eq_left hds]
      have heq : d + (s - d) = s := by ring
      rw [heq]
    · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (sub_nonpos.mpr (le_of_not_gt hds))),
        ite_eq_right hds]
  · have hs0' : s ∉ Set.Ioi (0 : ℝ) := Set.notMem_Ioi.mpr (le_of_not_gt hs0)
    have hsd' : s - d ∉ Set.Ioi (0 : ℝ) := Set.notMem_Ioi.mpr (by linarith [le_of_not_gt hs0, hd])
    rw [Set.indicator_of_notMem hs0', Set.indicator_of_notMem hsd']

private lemma tail_shift_eq {d : ℝ} (hd : 0 < d) :
    (∫ s in Set.Ioi (0 : ℝ), if d < s then ((rVal + (s - d)) ^ (-alphaVal) - rVal ^ (-alphaVal)) /
      s ^ (1 + alphaVal) else 0) = -tailIntegral d := by
  rw [← integral_indicator measurableSet_Ioi]
  have hshift : (∫ s, (Set.Ioi (0 : ℝ)).indicator
        (fun s => if d < s then ((rVal + (s - d)) ^ (-alphaVal) - rVal ^ (-alphaVal)) /
          s ^ (1 + alphaVal) else 0) s) =
      ∫ w, (Set.Ioi (0 : ℝ)).indicator
        (fun w => ((rVal + w) ^ (-alphaVal) - rVal ^ (-alphaVal)) / (d + w) ^ (1 + alphaVal)) w := by
    rw [← integral_add_left_eq_self (μ := volume) _ d]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    by_cases hw : 0 < w
    · have hdw : 0 < d + w := by linarith
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hdw), Set.indicator_of_mem (Set.mem_Ioi.mpr hw),
        ite_eq_left (by linarith), show d + w - d = w by ring]
    · have hw' : w ∉ Set.Ioi (0 : ℝ) := Set.notMem_Ioi.mpr (le_of_not_gt hw)
      rw [Set.indicator_of_notMem hw']
      by_cases hdw : 0 < d + w
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hdw), ite_eq_right (by linarith [le_of_not_gt hw])]
      · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt hdw))]
  rw [hshift, integral_indicator measurableSet_Ioi]
  exact ibp_kDiff_tail hd

private lemma hxOp_kDiff_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < rVal) :
    IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi (0 : ℝ)) ∧
      hxOp (fun a => kHom a.1 a.2) x y - hxOp (fun a => kRad a.1 a.2) x y =
        -tailIntegral (rVal - x - y) - tailIntegral (rVal + x - y) := by
  let d1 : ℝ := rVal - x - y
  let d2 : ℝ := rVal + x - y
  have hd1 : 0 < d1 := by dsimp [d1]; linarith
  have hd2 : 0 < d2 := by dsimp [d2]; linarith
  let g1 : ℝ → ℝ := fun s =>
    if d1 < s then ((rVal + (s - d1)) ^ (-alphaVal) - rVal ^ (-alphaVal)) / s ^ (1 + alphaVal) else 0
  let g2 : ℝ → ℝ := fun s =>
    if d2 < s then ((rVal + (s - d2)) ^ (-alphaVal) - rVal ^ (-alphaVal)) / s ^ (1 + alphaVal) else 0
  have heq_diff : ∀ s : ℝ, 0 < s →
      hxIntegrand (fun a => kHom a.1 a.2) x y s - hxIntegrand (fun a => kRad a.1 a.2) x y s =
        g1 s + g2 s := by
    intro s hs
    have hk_eq : kHom x y - kRad x y = rVal ^ (-alphaVal) := by
      dsimp [kHom, kRad]
      have hxy0 : ¬(x = 0 ∧ y = 0) := fun h => by linarith [h.1]
      have hle : |x| + |y| ≤ rVal := by rw [abs_of_pos hx, abs_of_pos hy]; linarith
      simp [hxy0, hle]
    have hplus : kHom (x + s) y - kRad (x + s) y - rVal ^ (-alphaVal) =
        if d1 < s then (rVal + (s - d1)) ^ (-alphaVal) - rVal ^ (-alphaVal) else 0 := by
      dsimp [kHom, kRad]
      have hn0 : ¬(x + s = 0 ∧ y = 0) := fun h => by linarith [h.2]
      have habs : |x + s| + |y| = x + s + y := by rw [abs_of_pos (by linarith), abs_of_pos hy]
      by_cases hds : d1 < s
      · have hgt : ¬(|x + s| + |y| ≤ rVal) := by rw [habs]; dsimp [d1] at hds; linarith
        simp only [hn0, ↓reduceIte, hgt, hds, sub_zero]
        rw [show |x + s| + |y| = rVal + (s - d1) by rw [habs]; dsimp [d1]; ring]
      · have hle : |x + s| + |y| ≤ rVal := by rw [habs]; dsimp [d1] at hds; linarith
        simp [hn0, hds, hle]
    have hminus : kHom (x - s) y - kRad (x - s) y - rVal ^ (-alphaVal) =
        if d2 < s then (rVal + (s - d2)) ^ (-alphaVal) - rVal ^ (-alphaVal) else 0 := by
      dsimp [kHom, kRad]
      have hn0 : ¬(x - s = 0 ∧ y = 0) := fun h => by linarith [h.2]
      by_cases hds : d2 < s
      · have hxs : x < s := by dsimp [d2] at hds; linarith
        have habs : |x - s| + |y| = s - x + y := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxs), abs_of_pos hy]
        have hgt : ¬(|x - s| + |y| ≤ rVal) := by rw [habs]; dsimp [d2] at hds; linarith
        simp only [hn0, ↓reduceIte, hgt, hds, sub_zero]
        rw [show |x - s| + |y| = rVal + (s - d2) by rw [habs]; dsimp [d2]; ring]
      · have hle : |x - s| + |y| ≤ rVal := by
          rw [abs_of_pos hy]
          rcases le_total s x with hsx | hxs
          · rw [abs_of_nonneg (sub_nonneg.mpr hsx)]; linarith
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxs)]; dsimp [d2] at hds; linarith
        simp [hn0, hds, hle]
    dsimp only [hxIntegrand, g1, g2]
    have hcomb :
        (kHom (x + s) y + kHom (x - s) y - 2 * kHom x y) -
          (kRad (x + s) y + kRad (x - s) y - 2 * kRad x y) =
          (kHom (x + s) y - kRad (x + s) y - (kHom x y - kRad x y)) +
            (kHom (x - s) y - kRad (x - s) y - (kHom x y - kRad x y)) := by ring
    rw [← sub_div, hcomb, hk_eq, hplus, hminus, add_div]
    split_ifs <;> ring
  have hhom := hxOp_kHom_integrable hx hy
  have hdiff_int : IntegrableOn (fun s => hxIntegrand (fun a => kHom a.1 a.2) x y s -
      hxIntegrand (fun a => kRad a.1 a.2) x y s) (Set.Ioi (0 : ℝ)) :=
    ((tail_shift_integrable hd1).add (tail_shift_integrable hd2)).congr_fun
      (fun s hs => (heq_diff s hs).symm) measurableSet_Ioi
  have hrad : IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi (0 : ℝ)) :=
    (hhom.sub hdiff_int).congr_fun (fun s _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  refine ⟨hrad, ?_⟩
  dsimp only [hxOp]
  rw [← integral_sub hhom hrad, setIntegral_congr_fun measurableSet_Ioi heq_diff,
      integral_add (tail_shift_integrable hd1) (tail_shift_integrable hd2),
      tail_shift_eq hd1, tail_shift_eq hd2]
  ring

lemma hxOp_kRad_interior_integrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < rVal) :
    IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi (0 : ℝ)) :=
  (hxOp_kDiff_eq hx hy hxy).1

lemma hxOp_swap_kRad (p q : ℝ) :
    hyOp (fun a => kRad a.1 a.2) p q = hxOp (fun a => kRad a.1 a.2) q p := by
  simp only [hyOp, hxOp, hxIntegrand, kRad, add_comm, and_comm]

theorem aOp_kRad_interior {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < rVal) :
    aOp (fun a => kRad a.1 a.2) x y =
      cHom * (x + y) ^ (-2 * alphaVal) + 4 * tailIntegral (rVal - x - y) +
        2 * tailIntegral (rVal + x - y) + 2 * tailIntegral (rVal + y - x) := by
  have hx1 := (hxOp_kDiff_eq hx hy hxy).2
  have hy1 := (hxOp_kDiff_eq hy hx (by linarith)).2
  rw [show rVal - y - x = rVal - x - y by ring] at hy1
  have hkh := aOp_kHom_eq_cHom hx hy
  rw [aOp, hxOp_swap_kHom] at hkh
  rw [aOp, hxOp_swap_kRad]
  linarith

end C47aHardyLittlewoodUB
