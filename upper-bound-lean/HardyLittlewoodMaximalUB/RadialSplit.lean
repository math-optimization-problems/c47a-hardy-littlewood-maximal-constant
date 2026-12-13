module

public import HardyLittlewoodMaximalUB.RadialIntegrals


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def phi1 (s : ℝ) : ℝ :=
  ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) / s ^ (1 + alphaVal)

noncomputable def f2 (s : ℝ) : ℝ :=
  ((1 + s) ^ (-alphaVal) - 2) / s ^ (1 + alphaVal)

noncomputable def tailHom (p w : ℝ) : ℝ :=
  (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-1 - alphaVal)

lemma tailHom_integrable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (tailHom p) (Set.Ioi (0 : ℝ)) := by
  let m : ℝ := min p (1 - p)
  have hm : 0 < m := lt_min hp0 (sub_pos.mpr hp1)
  have hdom : IntegrableOn (fun w : ℝ => (m + w) ^ (-1 - 2 * alphaVal)) (Set.Ioi (0 : ℝ)) :=
    integrability_Ioi_rpow_shift hm (by norm_num [alphaVal])
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro w hw
    have hw0 : 0 < w := hw
    have h1 : 0 < 1 - p + w := by linarith [hp1, hw0]
    have h2 : 0 < p + w := by linarith [hp0, hw0]
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1.ne')).mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have hmw : 0 < m + w := by linarith [hm, hw0]
    have h1p : 0 < 1 - p + w := by linarith [hp1, hw0]
    have h2p : 0 < p + w := by linarith [hp0, hw0]
    have h1 : m + w ≤ 1 - p + w := by dsimp [m]; linarith [min_le_right p (1 - p)]
    have h2 : m + w ≤ p + w := by dsimp [m]; linarith [min_le_left p (1 - p)]
    dsimp only [tailHom]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1p.le _) (Real.rpow_nonneg h2p.le _))]
    calc (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-1 - alphaVal)
        ≤ (m + w) ^ (-alphaVal) * (m + w) ^ (-1 - alphaVal) :=
          mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hmw h1 (by linarith [alphaVal_pos]))
            (Real.rpow_le_rpow_of_nonpos hmw h2 (by norm_num [alphaVal]))
            (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hmw.le _)
      _ = (m + w) ^ (-1 - 2 * alphaVal) := by
          rw [← Real.rpow_add hmw]; congr 1; ring

lemma f2_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn f2 (Set.Ioi c) := by
  have hdom : IntegrableOn (fun s : ℝ => 3 * s ^ (-1 - alphaVal)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) hc).const_mul 3
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro s hs
    have hs_mem : c < s := hs
    have hs0 : 0 < s := lt_trans hc hs_mem
    have hs1 : 0 < 1 + s := by linarith
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hs1.ne')).sub
      continuousAt_const).div (continuousAt_id.rpow_const (Or.inl hs0.ne'))
      (Real.rpow_pos_of_pos hs0 _).ne' |>.continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := lt_trans hc hs
    have hspow : 0 < s ^ (1 + alphaVal) := Real.rpow_pos_of_pos hs0 _
    have h1 : (1 + s) ^ (-alphaVal) ≤ 1 := by
      have h10 : (1 : ℝ) ≤ 1 + s := by linarith
      calc (1 + s) ^ (-alphaVal) ≤ (1 : ℝ) ^ (-alphaVal) :=
            Real.rpow_le_rpow_of_nonpos one_pos h10 (by linarith [alphaVal_pos])
        _ = 1 := Real.one_rpow _
    have hnum : |(1 + s) ^ (-alphaVal) - 2| ≤ 3 := by
      rw [abs_le]
      have hnn : 0 ≤ (1 + s) ^ (-alphaVal) := Real.rpow_nonneg (by positivity) _
      constructor <;> linarith
    rw [f2, norm_div, Real.norm_of_nonneg hspow.le, Real.norm_eq_abs]
    calc |(1 + s) ^ (-alphaVal) - 2| / s ^ (1 + alphaVal)
        ≤ 3 / s ^ (1 + alphaVal) := div_le_div_of_nonneg_right hnum hspow.le
      _ = 3 * s ^ (-1 - alphaVal) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]; congr 2; ring

lemma phi1_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn phi1 (Set.Icc a b) := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  have hs1 : 0 < 1 - s := by linarith [hs.2, hb]
  have hs2 : 0 < 1 + s := by linarith
  exact ((((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hs2.ne')).add
    ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hs1.ne'))).sub
    continuousAt_const).div (continuousAt_id.rpow_const (Or.inl hs0.ne'))
    (Real.rpow_pos_of_pos hs0 _).ne' |>.continuousWithinAt

lemma hxOp_kHom_split {p c : ℝ} (hc0 : 0 < c) (hcp : c < p) (hp1 : p < 1) :
    hxOp (fun a => kHom a.1 a.2) p (1 - p) =
      (∫ s in Set.Ioc 0 c, phi1 s) + (∫ s in c..p, phi1 s) +
      (∫ s in Set.Ioi c, f2 s) - (∫ s in c..p, f2 s) +
      ∫ w in Set.Ioi (0 : ℝ), tailHom p w := by
  have hp0 : 0 < p := lt_trans hc0 hcp
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hint_all := hxOp_kHom_integrable hp0 hq0
  have hsp : IntegrableOn (hxIntegrand (fun a => kHom a.1 a.2) p (1 - p)) (Set.Ioc 0 p) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hsp2 : IntegrableOn (hxIntegrand (fun a => kHom a.1 a.2) p (1 - p)) (Set.Ioi p) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi hp0.le)
  have hunion : Set.Ioc (0 : ℝ) p ∪ Set.Ioi p = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hp0.le
  have hsplit1 : hxOp (fun a => kHom a.1 a.2) p (1 - p) =
      (∫ s in Set.Ioc 0 p, hxIntegrand (fun a => kHom a.1 a.2) p (1 - p) s) +
      (∫ s in Set.Ioi p, hxIntegrand (fun a => kHom a.1 a.2) p (1 - p) s) := by
    rw [hxOp, ← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hsp hsp2]
  have heq1 : Set.EqOn (hxIntegrand (fun a => kHom a.1 a.2) p (1 - p)) phi1 (Set.Ioc 0 p) := by
    intro s hs
    dsimp [hxIntegrand, kHom, phi1]
    have h1 : ¬(p + s = 0 ∧ 1 - p = 0) := fun h => by linarith [h.2, hq0]
    have h2 : ¬(p - s = 0 ∧ 1 - p = 0) := fun h => by linarith [h.2, hq0]
    have h3 : ¬(p = 0 ∧ 1 - p = 0) := fun h => by linarith [h.1, hp0]
    have h4 : |p - s| = p - s := abs_of_nonneg (by linarith [hs.2])
    have h5 : |p + s| = p + s := abs_of_pos (by linarith [hp0, hs.1])
    simp only [h1, h2, h3, ↓reduceIte, abs_of_pos hp0, abs_of_pos hq0, h4, h5]
    rw [show p + s + (1 - p) = 1 + s by ring, show p - s + (1 - p) = 1 - s by ring,
      show p + (1 - p) = 1 by ring, Real.one_rpow, mul_one]
  have heq2 : Set.EqOn (hxIntegrand (fun a => kHom a.1 a.2) p (1 - p))
      (fun s => f2 s + (s + 1 - 2 * p) ^ (-alphaVal) / s ^ (1 + alphaVal)) (Set.Ioi p) := by
    intro s hs
    have hs_p : p < s := hs
    dsimp [hxIntegrand, kHom, f2]
    have h1 : ¬(p + s = 0 ∧ 1 - p = 0) := fun h => by linarith [h.2, hq0]
    have h2 : ¬(p - s = 0 ∧ 1 - p = 0) := fun h => by linarith [h.2, hq0]
    have h3 : ¬(p = 0 ∧ 1 - p = 0) := fun h => by linarith [h.1, hp0]
    have h4 : |p - s| = s - p := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs_p)]
    have h5 : |p + s| = p + s := abs_of_pos (by linarith [hp0, hs_p])
    simp only [h1, h2, h3, ↓reduceIte, abs_of_pos hp0, abs_of_pos hq0, h4, h5]
    rw [show p + s + (1 - p) = 1 + s by ring, show s - p + (1 - p) = s + 1 - 2 * p by ring,
      show p + (1 - p) = 1 by ring, Real.one_rpow, mul_one]
    ring
  have hphi_int_p : IntegrableOn phi1 (Set.Ioc 0 p) := hsp.congr_fun heq1 measurableSet_Ioc
  have hleft : (∫ s in Set.Ioc 0 p, hxIntegrand (fun a => kHom a.1 a.2) p (1 - p) s) =
      (∫ s in Set.Ioc 0 c, phi1 s) + ∫ s in c..p, phi1 s := by
    rw [setIntegral_congr_fun measurableSet_Ioc heq1]
    have hc_p : Set.Ioc 0 c ∪ Set.Ioc c p = Set.Ioc 0 p := Set.Ioc_union_Ioc_eq_Ioc hc0.le hcp.le
    rw [← hc_p, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hphi_int_p.mono_set (Set.Ioc_subset_Ioc_right hcp.le))
        (hphi_int_p.mono_set (Set.Ioc_subset_Ioc_left hc0.le)),
        ← intervalIntegral.integral_of_le hcp.le]
  have hf2_p : IntegrableOn f2 (Set.Ioi p) := (f2_integrable hc0).mono_set (Set.Ioi_subset_Ioi hcp.le)
  have hshift_eq : (∫ s in Set.Ioi p, (s + 1 - 2 * p) ^ (-alphaVal) / s ^ (1 + alphaVal)) =
      ∫ w in Set.Ioi (0 : ℝ), tailHom p w := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (μ := volume) _ p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    have hmem : p + w ∈ Set.Ioi p ↔ w ∈ Set.Ioi (0 : ℝ) := by simp
    by_cases hw : w ∈ Set.Ioi (0 : ℝ)
    · have hw0 : 0 < w := hw
      rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
      dsimp only [tailHom]
      have hpw : 0 < p + w := by linarith [hp0, hw0]
      rw [div_eq_mul_inv, ← Real.rpow_neg hpw.le]
      congr 2 <;> ring
    · rw [Set.indicator_of_notMem (fun h => hw (hmem.mp h)), Set.indicator_of_notMem hw]
  have htail_p : IntegrableOn (fun s : ℝ => (s + 1 - 2 * p) ^ (-alphaVal) / s ^ (1 + alphaVal))
      (Set.Ioi p) := by
    have h0 : IntegrableOn (tailHom p) (Set.Ioi (0 : ℝ)) := tailHom_integrable hp0 hp1
    rw [← integrable_indicator_iff measurableSet_Ioi] at h0 ⊢
    refine (h0.comp_sub_right p).congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    by_cases hs : p < s
    · have hsp : 0 < s - p := sub_pos.mpr hs
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hsp), Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
      dsimp only [tailHom]
      have hs0 : 0 < s := lt_trans hp0 hs
      rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]
      congr 2 <;> ring
    · have hsp : s - p ∉ Set.Ioi (0 : ℝ) :=
        Set.notMem_Ioi.mpr (sub_nonpos.mpr (le_of_not_gt hs))
      rw [Set.indicator_of_notMem hsp, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt hs))]
  have hright : (∫ s in Set.Ioi p, hxIntegrand (fun a => kHom a.1 a.2) p (1 - p) s) =
      ((∫ s in Set.Ioi c, f2 s) - ∫ s in c..p, f2 s) + ∫ w in Set.Ioi (0 : ℝ), tailHom p w := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq2, integral_add hf2_p htail_p, hshift_eq]
    have hsplit_c : Set.Ioc c p ∪ Set.Ioi p = Set.Ioi c := Set.Ioc_union_Ioi_eq_Ioi hcp.le
    have hf2_c := f2_integrable hc0
    have huc : ∫ s in Set.Ioi c, f2 s = (∫ s in c..p, f2 s) + ∫ s in Set.Ioi p, f2 s := by
      rw [← hsplit_c, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf2_c.mono_set Set.Ioc_subset_Ioi_self) hf2_p,
          ← intervalIntegral.integral_of_le hcp.le]
    linarith
  rw [hsplit1, hleft, hright]
  ring

lemma ibp_tailHom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 + alphaVal) * ∫ w in Set.Ioi (0 : ℝ),
        (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal) =
      (1 - p) ^ (-alphaVal) * p ^ (-1 - alphaVal) -
        alphaVal * ∫ w in Set.Ioi (0 : ℝ),
          (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal) := by
  let m : ℝ := min p (1 - p)
  have hm : 0 < m := lt_min hp0 (sub_pos.mpr hp1)
  have hint_L : IntegrableOn
      (fun w => (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal)) (Set.Ioi (0 : ℝ)) := by
    refine (integrability_Ioi_rpow_shift hm (by norm_num [alphaVal] : -2 - 2 * alphaVal < -1)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro w hw
      have hw0 : 0 < w := hw
      have h1 : 0 < 1 - p + w := by linarith [hp1, hw0]
      have h2 : 0 < p + w := by linarith [hp0, hw0]
      exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1.ne')).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))).continuousWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
      have hw0 : 0 < w := hw
      have hmw : 0 < m + w := by linarith [hm, hw0]
      have h1 : 0 < 1 - p + w := by linarith [hp1, hw0]
      have h2 : 0 < p + w := by linarith [hp0, hw0]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1.le _)
        (Real.rpow_nonneg h2.le _))]
      calc (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal)
          ≤ (m + w) ^ (-alphaVal) * (m + w) ^ (-2 - alphaVal) :=
            mul_le_mul
              (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_right p (1 - p)])
                (by linarith [alphaVal_pos]))
              (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_left p (1 - p)])
                (by norm_num [alphaVal]))
              (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg hmw.le _)
        _ = (m + w) ^ (-2 - 2 * alphaVal) := by rw [← Real.rpow_add hmw]; congr 1; ring
  have hint_R : IntegrableOn
      (fun w => (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal)) (Set.Ioi (0 : ℝ)) := by
    refine (integrability_Ioi_rpow_shift hm (by norm_num [alphaVal] : -2 - 2 * alphaVal < -1)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro w hw
      have hw0 : 0 < w := hw
      have h1 : 0 < 1 - p + w := by linarith [hp1, hw0]
      have h2 : 0 < p + w := by linarith [hp0, hw0]
      exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1.ne')).mul
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))).continuousWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
      have hw0 : 0 < w := hw
      have hmw : 0 < m + w := by linarith [hm, hw0]
      have h1 : 0 < 1 - p + w := by linarith [hp1, hw0]
      have h2 : 0 < p + w := by linarith [hp0, hw0]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1.le _)
        (Real.rpow_nonneg h2.le _))]
      calc (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal)
          ≤ (m + w) ^ (-alphaVal - 1) * (m + w) ^ (-1 - alphaVal) :=
            mul_le_mul
              (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_right p (1 - p)])
                (by norm_num [alphaVal]))
              (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_left p (1 - p)])
                (by norm_num [alphaVal]))
              (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg hmw.le _)
        _ = (m + w) ^ (-2 - 2 * alphaVal) := by rw [← Real.rpow_add hmw]; congr 1; ring
  have hM_eq : ∀ M : ℝ, 0 ≤ M →
      (1 + alphaVal) * ∫ w in 0..M, (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal) =
        -(1 - p + M) ^ (-alphaVal) * (p + M) ^ (-1 - alphaVal) +
          (1 - p) ^ (-alphaVal) * p ^ (-1 - alphaVal) -
          alphaVal * ∫ w in 0..M, (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal) := by
    intro M hM
    let u : ℝ → ℝ := fun w => (1 - p + w) ^ (-alphaVal)
    let u' : ℝ → ℝ := fun w => -alphaVal * (1 - p + w) ^ (-alphaVal - 1)
    let v : ℝ → ℝ := fun w => -(p + w) ^ (-1 - alphaVal)
    let v' : ℝ → ℝ := fun w => (1 + alphaVal) * (p + w) ^ (-2 - alphaVal)
    have hu : ∀ w ∈ Set.uIcc 0 M, HasDerivAt u (u' w) w := fun w hw => by
      rw [Set.uIcc_of_le hM] at hw
      have hw0 : 0 ≤ w := hw.1
      have hpos : 0 < 1 - p + w := by linarith [hp1]
      have hd := ((hasDerivAt_id' w).const_add (1 - p)).rpow_const (p := -alphaVal) (Or.inl hpos.ne')
      convert hd using 1; dsimp [u']; ring
    have hv : ∀ w ∈ Set.uIcc 0 M, HasDerivAt v (v' w) w := fun w hw => by
      rw [Set.uIcc_of_le hM] at hw
      have hw0 : 0 ≤ w := hw.1
      have hpos : 0 < p + w := by linarith [hp0]
      have hd := ((hasDerivAt_id' w).const_add p).rpow_const (p := -1 - alphaVal) (Or.inl hpos.ne')
      convert hd.neg using 1; dsimp [v']; ring_nf
    have hu'_int : IntervalIntegrable u' volume 0 M := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM]
      intro w hw
      have hpos : 0 < 1 - p + w := by linarith [hp1, hw.1]
      exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hpos.ne'))).continuousWithinAt
    have hv'_int : IntervalIntegrable v' volume 0 M := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM]
      intro w hw
      have hpos : 0 < p + w := by linarith [hp0, hw.1]
      exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hpos.ne'))).continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hL : (∫ w in 0..M, u w * v' w) =
        (1 + alphaVal) * ∫ w in 0..M, (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => by dsimp [u, v']; ring
    have hR : (∫ w in 0..M, u' w * v w) =
        alphaVal * ∫ w in 0..M, (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => by dsimp [u', v]; ring
    rw [hL, hR] at hibp
    dsimp [u, v] at hibp
    simp only [add_zero] at hibp
    linarith
  have htendL : Tendsto (fun M => (1 + alphaVal) * ∫ w in 0..M,
        (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal))
      atTop (𝓝 ((1 + alphaVal) * ∫ w in Set.Ioi (0 : ℝ),
        (1 - p + w) ^ (-alphaVal) * (p + w) ^ (-2 - alphaVal))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hint_L tendsto_id).const_mul _
  have htend_bd : Tendsto (fun M => -(1 - p + M) ^ (-alphaVal) * (p + M) ^ (-1 - alphaVal))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun M : ℝ => M ^ (-1 - 2 * alphaVal)) atTop (𝓝 0) := by
      simpa [show -(1 + 2 * alphaVal) = -1 - 2 * alphaVal by ring] using
        tendsto_rpow_neg_atTop (by norm_num [alphaVal] : 0 < 1 + 2 * alphaVal)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    have h1 : 0 < 1 - p + M := by linarith [hp1]
    have h2 : 0 < p + M := by linarith [hp0]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg h1.le _),
        abs_of_nonneg (Real.rpow_nonneg h2.le _)]
    calc (1 - p + M) ^ (-alphaVal) * (p + M) ^ (-1 - alphaVal)
        ≤ M ^ (-alphaVal) * M ^ (-1 - alphaVal) :=
          mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hM (by linarith [hp1]) (by linarith [alphaVal_pos]))
            (Real.rpow_le_rpow_of_nonpos hM (by linarith [hp0]) (by norm_num [alphaVal]))
            (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg hM.le _)
      _ = M ^ (-1 - 2 * alphaVal) := by rw [← Real.rpow_add hM]; congr 1; ring
  have htendR : Tendsto (fun M => -(1 - p + M) ^ (-alphaVal) * (p + M) ^ (-1 - alphaVal) +
        (1 - p) ^ (-alphaVal) * p ^ (-1 - alphaVal) -
        alphaVal * ∫ w in 0..M, (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal))
      atTop (𝓝 ((1 - p) ^ (-alphaVal) * p ^ (-1 - alphaVal) -
        alphaVal * ∫ w in Set.Ioi (0 : ℝ),
          (1 - p + w) ^ (-alphaVal - 1) * (p + w) ^ (-1 - alphaVal))) := by
    have ht1 := htend_bd.add_const ((1 - p) ^ (-alphaVal) * p ^ (-1 - alphaVal))
    have ht2 := (intervalIntegral_tendsto_integral_Ioi 0 hint_R tendsto_id).const_mul alphaVal
    simpa [zero_add] using ht1.sub ht2
  refine tendsto_nhds_unique htendL (htendR.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  exact (hM_eq M hM).symm

end C47aHardyLittlewoodUB
