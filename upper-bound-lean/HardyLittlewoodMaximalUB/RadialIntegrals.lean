module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def alphaVal : ℝ := (47 : ℝ) / 40

noncomputable def rVal : ℝ := (33 : ℝ) / 20

lemma alphaVal_gt_one : 1 < alphaVal := by norm_num [alphaVal]
lemma alphaVal_lt_two : alphaVal < 2 := by norm_num [alphaVal]
lemma alphaVal_pos : 0 < alphaVal := by norm_num [alphaVal]
lemma rVal_pos : 0 < rVal := by norm_num [rVal]

noncomputable def kHom (u v : ℝ) : ℝ :=
  if u = 0 ∧ v = 0 then 0 else (|u| + |v|) ^ (-alphaVal)

noncomputable def kRad (u v : ℝ) : ℝ :=
  if |u| + |v| ≤ rVal then
    if u = 0 ∧ v = 0 then 0 else (|u| + |v|) ^ (-alphaVal) - rVal ^ (-alphaVal)
  else 0

noncomputable def hxIntegrand (k : ℝ × ℝ → ℝ) (x y s : ℝ) : ℝ :=
  (k (x + s, y) + k (x - s, y) - 2 * k (x, y)) / s ^ (1 + alphaVal)

noncomputable def hxOp (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), hxIntegrand k x y s

noncomputable def hyOp (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  hxOp (fun p => k (p.2, p.1)) y x

noncomputable def aOp (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  2 * (hxOp k x y + hyOp k x y)

noncomputable def tailIntegral (d : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal)

noncomputable def extLineIntegral (x y : ℝ) : ℝ :=
  if y < rVal then
    ∫ z in y..rVal, z ^ (-alphaVal - 1) * ((x + y - z) ^ (-alphaVal) - (x - y + z) ^ (-alphaVal))
  else 0

noncomputable def cHom : ℝ :=
  4 * hxOp (fun p => kHom p.1 p.2) (1 / 2) (1 / 2)

lemma aOp_nonneg_of_nonneg_of_eq_zero (k : ℝ × ℝ → ℝ) (hk : ∀ u v, 0 ≤ k (u, v))
    {x y : ℝ} (h0 : k (x, y) = 0) :
    0 ≤ aOp k x y := by
  have hx0 : 0 ≤ hxOp k x y := by
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    dsimp [hxIntegrand]
    rw [h0, mul_zero, sub_zero]
    exact div_nonneg (add_nonneg (hk _ _) (hk _ _)) (Real.rpow_nonneg hs.le _)
  have hy0 : 0 ≤ hyOp k x y := by
    refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
    dsimp [hxIntegrand]
    rw [h0, mul_zero, sub_zero]
    exact div_nonneg (add_nonneg (hk _ _) (hk _ _)) (Real.rpow_nonneg hs.le _)
  dsimp [aOp]
  linarith

lemma hxOp_swap_kHom (p q : ℝ) :
    hyOp (fun r => kHom r.1 r.2) p q = hxOp (fun r => kHom r.1 r.2) q p := by
  simp only [hyOp, hxOp, hxIntegrand, kHom, add_comm, and_comm]

lemma integrability_Ioi_rpow_shift {m e : ℝ} (hm : 0 < m) (he : e < -1) :
    IntegrableOn (fun w : ℝ => (m + w) ^ e) (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun w : ℝ => (m + w) ^ e) (Set.Ioc 0 1) := by
    have hc : ContinuousOn (fun w : ℝ => (m + w) ^ e) (Set.Icc 0 1) := by
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro w hw
      exact Or.inl (by linarith [hw.1])
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun w : ℝ => (m + w) ^ e) (Set.Ioi 1) := by
    have hpow : IntegrableOn (fun w : ℝ => w ^ e) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt he one_pos
    refine hpow.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun w hw => ?_) measurableSet_Ioi
      have hw1 : (1 : ℝ) < w := hw
      have hpos : 0 < m + w := by linarith [hm, hw1]
      exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos.ne')).continuousWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
      have hwpos : 0 < w := lt_trans zero_lt_one hw
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow_of_nonpos hwpos (by linarith) (by linarith [he] : e ≤ 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

lemma hxOp_kHom_integrable {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (hxIntegrand (fun a => kHom a.1 a.2) p q) (Set.Ioi (0 : ℝ)) := by
  let δ : ℝ := p / 2
  have hδ : 0 < δ := half_pos hp
  have h0_eq : ∀ s ∈ Set.Ioc 0 δ,
      hxIntegrand (fun a => kHom a.1 a.2) p q s =
        ((p + q + s) ^ (-alphaVal) + (p + q - s) ^ (-alphaVal) - 2 * (p + q) ^ (-alphaVal)) /
          s ^ (1 + alphaVal) := by
    intro s hs
    have hspos : 0 < s := hs.1
    have hsp : s < p := lt_of_le_of_lt hs.2 (half_lt_self hp)
    dsimp [hxIntegrand, kHom]
    have h1 : ¬(p + s = 0 ∧ q = 0) := fun h => by linarith [h.1]
    have h2 : ¬(p - s = 0 ∧ q = 0) := fun h => by linarith [h.2]
    have h3 : ¬(p = 0 ∧ q = 0) := fun h => by linarith [h.1]
    simp only [h1, h2, h3, ↓reduceIte, abs_of_pos hp, abs_of_pos hq,
      abs_of_pos (by linarith : 0 < p + s), abs_of_pos (by linarith : 0 < p - s)]
    ring_nf
  let c₀ : ℝ := p + q
  let m₀ : ℝ := p + q - δ
  have hm₀ : 0 < m₀ := by dsimp [m₀, δ]; linarith
  let M2 : ℝ := alphaVal * (alphaVal + 1) * m₀ ^ (-alphaVal - 2)
  have h_loc_bound : ∀ s ∈ Set.Ioc 0 δ,
      ‖hxIntegrand (fun a => kHom a.1 a.2) p q s‖ ≤ (2 * M2) * s ^ (1 - alphaVal) := by
    intro s hs
    rw [h0_eq s hs]
    let f : ℝ → ℝ := fun t => (c₀ + t) ^ (-alphaVal)
    have hf2 : ∀ t ∈ Set.Icc (-δ) δ,
        HasDerivAt (fun u => -alphaVal * (c₀ + u) ^ (-alphaVal - 1))
          (alphaVal * (alphaVal + 1) * (c₀ + t) ^ (-alphaVal - 2)) t := by
      intro t ht
      have hpos : 0 < c₀ + t := by dsimp [c₀, δ] at *; linarith [ht.1, hq]
      have hd := ((hasDerivAt_id' t).const_add c₀).rpow_const (p := -alphaVal - 1) (Or.inl hpos.ne')
      convert hd.const_mul (-alphaVal) using 1
      ring
    have hpos_t : ∀ t ∈ Set.Icc (-δ) δ, 0 < c₀ + t := fun t ht => by
      dsimp [c₀, δ] at *; linarith [ht.1, hq]
    have hf1 : ∀ t ∈ Set.Icc (-δ) δ,
        HasDerivAt f (-alphaVal * (c₀ + t) ^ (-alphaVal - 1)) t := by
      intro t ht
      have hd := ((hasDerivAt_id' t).const_add c₀).rpow_const (p := -alphaVal) (Or.inl (hpos_t t ht).ne')
      convert hd using 1
      ring
    let g : ℝ → ℝ := fun t => f t + f (-t) - 2 * f 0
    have hg0 : g 0 = 0 := by dsimp [g]; ring
    have hg_deriv : ∀ t ∈ Set.Icc 0 s,
        HasDerivAt g (-alphaVal * (c₀ + t) ^ (-alphaVal - 1) + alphaVal * (c₀ - t) ^ (-alphaVal - 1)) t := by
      intro t ht
      have ht1 : t ∈ Set.Icc (-δ) δ := ⟨by linarith [ht.1], le_trans ht.2 hs.2⟩
      have ht2 : -t ∈ Set.Icc (-δ) δ := ⟨by linarith [ht.2, hs.2], by linarith [ht.1]⟩
      have d1 := hf1 t ht1
      have d2 := (hf1 (-t) ht2).comp t (hasDerivAt_neg t)
      exact ((d1.add d2).sub_const (2 * f 0)).congr_deriv (by
        rw [show c₀ - t = c₀ + -t by ring]; ring)
    have hM2_g' : ∀ t ∈ Set.Icc 0 s,
        ‖-alphaVal * (c₀ + t) ^ (-alphaVal - 1) + alphaVal * (c₀ - t) ^ (-alphaVal - 1)‖ ≤ M2 * (2 * s) := by
      intro t ht
      have hnt_mem : -t ∈ Set.Icc (-δ) δ := ⟨by linarith [ht.2, hs.2], by linarith [ht.1]⟩
      have ht_mem : t ∈ Set.Icc (-δ) δ := ⟨by linarith [ht.1], le_trans ht.2 hs.2⟩
      have ha1 : 0 ≤ alphaVal + 1 := by linarith [alphaVal_pos]
      have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => -alphaVal * (c₀ + u) ^ (-alphaVal - 1))
        (f' := fun u => alphaVal * (alphaVal + 1) * (c₀ + u) ^ (-alphaVal - 2))
        (C := M2)
        (fun u hu => (hf2 u hu).hasDerivWithinAt)
        (fun u hu => by
          have hcu : m₀ ≤ c₀ + u := by dsimp [m₀, c₀]; linarith [hu.1]
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg alphaVal_pos.le ha1)
            (Real.rpow_nonneg (hpos_t u hu).le _))]
          dsimp [M2]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hm₀ hcu (by norm_num [alphaVal] : -alphaVal - 2 ≤ 0))
            (mul_nonneg alphaVal_pos.le ha1))
        (convex_Icc (-δ) δ)
        hnt_mem ht_mem
      have hnorm : ‖t - -t‖ = 2 * t := by rw [sub_neg_eq_add, Real.norm_of_nonneg (by linarith [ht.1])]; ring
      rw [hnorm] at hd
      have htri : 2 * t ≤ 2 * s := by linarith [ht.2]
      have hM2_nn : 0 ≤ M2 := by dsimp [M2]; positivity [alphaVal_pos, hm₀]
      calc ‖-alphaVal * (c₀ + t) ^ (-alphaVal - 1) + alphaVal * (c₀ - t) ^ (-alphaVal - 1)‖
          = ‖-alphaVal * (c₀ + t) ^ (-alphaVal - 1) - -alphaVal * (c₀ + -t) ^ (-alphaVal - 1)‖ := by
            congr 1; ring
        _ ≤ M2 * (2 * t) := hd
        _ ≤ M2 * (2 * s) := mul_le_mul_of_nonneg_left htri hM2_nn
    have hg_bound : ‖g s‖ ≤ (2 * M2) * s ^ 2 := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := M2 * (2 * s))
        (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
        (fun t ht => hM2_g' t ht)
        (convex_Icc 0 s)
        ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩
      rw [hg0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1.le] at hmvt
      nlinarith
    have hspow : 0 < s ^ (1 + alphaVal) := Real.rpow_pos_of_pos hs.1 _
    have hg_eq : ((p + q + s) ^ (-alphaVal) + (p + q - s) ^ (-alphaVal) - 2 * (p + q) ^ (-alphaVal)) /
        s ^ (1 + alphaVal) = g s / s ^ (1 + alphaVal) := by
      dsimp [g, f, c₀]; simp only [add_zero]; rw [show p + q - s = p + q + -s by ring]
    rw [hg_eq, norm_div, Real.norm_of_nonneg hspow.le]
    calc ‖g s‖ / s ^ (1 + alphaVal)
        ≤ (2 * M2) * s ^ 2 / s ^ (1 + alphaVal) := div_le_div_of_nonneg_right hg_bound hspow.le
      _ = (2 * M2) * (s ^ (2 : ℝ) * s ^ (-(1 + alphaVal))) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hs.1.le, ← Real.rpow_natCast s 2,
            Nat.cast_ofNat]
      _ = (2 * M2) * s ^ (1 - alphaVal) := by
          rw [← Real.rpow_add hs.1]; congr 2; ring
  have hint_loc : IntegrableOn (hxIntegrand (fun a => kHom a.1 a.2) p q) (Set.Ioc 0 δ) := by
    have hint_pow : IntervalIntegrable (fun s : ℝ => (2 * M2) * s ^ (1 - alphaVal)) volume 0 δ :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal] : -1 < 1 - alphaVal)).const_mul _
    have hint_dom : IntegrableOn (fun s : ℝ => (2 * M2) * s ^ (1 - alphaVal)) (Set.Ioc 0 δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hint_pow
    refine hint_dom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc h_loc_bound)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro s hs
    have hne : s ≠ 0 := hs.1.ne'
    have hst : s < p := lt_of_le_of_lt hs.2 (half_lt_self hp)
    have ha : ContinuousAt (fun t : ℝ => hxIntegrand (fun a => kHom a.1 a.2) p q t) s := by
      have hev : ∀ᶠ t in 𝓝 s, hxIntegrand (fun a => kHom a.1 a.2) p q t =
          ((p + q + t) ^ (-alphaVal) + (p + q - t) ^ (-alphaVal) - 2 * (p + q) ^ (-alphaVal)) /
            t ^ (1 + alphaVal) := by
        filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := p)).mem_nhds ⟨hs.1, hst⟩] with t ht
        dsimp [hxIntegrand, kHom]
        have h1 : ¬(p + t = 0 ∧ q = 0) := fun h => by linarith [h.1, hp, ht.1]
        have h2 : ¬(p - t = 0 ∧ q = 0) := fun h => by linarith [h.2, hq]
        have h3 : ¬(p = 0 ∧ q = 0) := fun h => by linarith [h.1, hp]
        simp only [h1, h2, h3, ↓reduceIte, abs_of_pos hp, abs_of_pos hq,
          abs_of_pos (by linarith [ht.1] : 0 < p + t), abs_of_pos (by linarith [ht.2] : 0 < p - t)]
        ring_nf
      have hc1 : 0 < p + q + s := by linarith [hs.1, hp, hq]
      have hc2 : 0 < p + q - s := by linarith [hst, hq]
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev
      refine (((((continuousAt_const (y := p + q)).add continuousAt_id).rpow_const (Or.inl hc1.ne')).add
        (((continuousAt_const (y := p + q)).sub continuousAt_id).rpow_const (Or.inl hc2.ne'))).sub
        continuousAt_const).div (continuousAt_id.rpow_const (Or.inl hne)) (Real.rpow_pos_of_pos hs.1 _).ne'
    exact ha.continuousWithinAt
  have hint_tail : IntegrableOn (hxIntegrand (fun a => kHom a.1 a.2) p q) (Set.Ioi δ) := by
    have hpow : IntegrableOn (fun s : ℝ => (4 * q ^ (-alphaVal)) * s ^ (-1 - alphaVal)) (Set.Ioi δ) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1) hδ).const_mul _
    refine hpow.mono' ?_ ?_
    · have hk_meas : Measurable fun u : ℝ => kHom u q := by
        dsimp [kHom]
        have hset : MeasurableSet {u : ℝ | u = 0 ∧ q = 0} := by
          rw [show {u : ℝ | u = 0 ∧ q = 0} = ∅ by ext u; simp [hq.ne']]
          exact MeasurableSet.empty
        exact Measurable.ite hset measurable_const ((continuous_abs.measurable.add_const _).pow_const _)
      have hmeas : Measurable (fun s : ℝ => hxIntegrand (fun a => kHom a.1 a.2) p q s) := by
        dsimp [hxIntegrand]
        exact (((hk_meas.comp (measurable_const.add measurable_id)).add
          (hk_meas.comp (measurable_const.sub measurable_id))).sub measurable_const).div
          (measurable_id.pow_const _)
      exact hmeas.aestronglyMeasurable.restrict
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
      have hspos : 0 < s := lt_trans hδ hs
      have hspow : 0 < s ^ (1 + alphaVal) := Real.rpow_pos_of_pos hspos _
      have hb1 : |kHom (p + s) q| ≤ q ^ (-alphaVal) := by
        dsimp [kHom]
        split_ifs with h
        · rw [abs_zero]; positivity [hq]
        · rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact Real.rpow_le_rpow_of_nonpos hq (by linarith [abs_nonneg (p + s), abs_of_pos hq]) (by linarith [alphaVal_pos])
      have hb2 : |kHom (p - s) q| ≤ q ^ (-alphaVal) := by
        dsimp [kHom]
        split_ifs with h
        · rw [abs_zero]; positivity [hq]
        · rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact Real.rpow_le_rpow_of_nonpos hq (by linarith [abs_nonneg (p - s), abs_of_pos hq]) (by linarith [alphaVal_pos])
      have hb3 : |kHom p q| ≤ q ^ (-alphaVal) := by
        dsimp [kHom]
        split_ifs with h
        · rw [abs_zero]; positivity [hq]
        · rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact Real.rpow_le_rpow_of_nonpos hq (by linarith [abs_nonneg p, abs_of_pos hq]) (by linarith [alphaVal_pos])
      have hnum : ‖kHom (p + s) q + kHom (p - s) q - 2 * kHom p q‖ ≤ 4 * q ^ (-alphaVal) := by
        calc ‖kHom (p + s) q + kHom (p - s) q - 2 * kHom p q‖
            ≤ ‖kHom (p + s) q + kHom (p - s) q‖ + ‖2 * kHom p q‖ := norm_sub_le _ _
          _ ≤ ‖kHom (p + s) q‖ + ‖kHom (p - s) q‖ + ‖(2 : ℝ)‖ * ‖kHom p q‖ := by
              rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
          _ = |kHom (p + s) q| + |kHom (p - s) q| + 2 * |kHom p q| := by
              simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 4 * q ^ (-alphaVal) := by linarith
      rw [hxIntegrand, norm_div, Real.norm_of_nonneg hspow.le]
      calc ‖kHom (p + s) q + kHom (p - s) q - 2 * kHom p q‖ / s ^ (1 + alphaVal)
          ≤ (4 * q ^ (-alphaVal)) / s ^ (1 + alphaVal) := div_le_div_of_nonneg_right hnum hspow.le
        _ = (4 * q ^ (-alphaVal)) * s ^ (-1 - alphaVal) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hspos.le]; congr 2; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi hδ.le]
  exact hint_loc.union hint_tail

lemma hxOp_kHom_scale {r p q : ℝ} (hr : 0 < r) :
    hxOp (fun a => kHom a.1 a.2) (r * p) (r * q) =
      r ^ (-2 * alphaVal) * hxOp (fun a => kHom a.1 a.2) p q := by
  have hk_scale : ∀ u v : ℝ, kHom (r * u) (r * v) = r ^ (-alphaVal) * kHom u v := by
    intro u v
    dsimp [kHom]
    by_cases h : u = 0 ∧ v = 0
    · simp [h]
    · have h' : ¬(r * u = 0 ∧ r * v = 0) := fun ⟨hu, hv⟩ =>
        h ⟨(mul_eq_zero.mp hu).resolve_left hr.ne', (mul_eq_zero.mp hv).resolve_left hr.ne'⟩
      simp only [h, h', ↓reduceIte, abs_mul, abs_of_pos hr, ← mul_add]
      rw [Real.mul_rpow hr.le (by positivity)]
  have hint_eq : ∀ u : ℝ, 0 < u →
      hxIntegrand (fun a => kHom a.1 a.2) (r * p) (r * q) (r * u) =
        r ^ (-2 * alphaVal - 1) * hxIntegrand (fun a => kHom a.1 a.2) p q u := by
    intro u hu
    dsimp [hxIntegrand]
    rw [show r * p + r * u = r * (p + u) by ring, show r * p - r * u = r * (p - u) by ring,
        hk_scale, hk_scale, hk_scale, Real.mul_rpow hr.le hu.le]
    have hexp : r ^ (-alphaVal) / r ^ (1 + alphaVal) = r ^ (-2 * alphaVal - 1) := by
      rw [← Real.rpow_sub hr]; congr 1; ring
    calc (r ^ (-alphaVal) * kHom (p + u) q + r ^ (-alphaVal) * kHom (p - u) q - 2 * (r ^ (-alphaVal) * kHom p q)) /
          (r ^ (1 + alphaVal) * u ^ (1 + alphaVal))
        = (r ^ (-alphaVal) / r ^ (1 + alphaVal)) *
            ((kHom (p + u) q + kHom (p - u) q - 2 * kHom p q) / u ^ (1 + alphaVal)) := by ring
      _ = r ^ (-2 * alphaVal - 1) *
            ((kHom (p + u) q + kHom (p - u) q - 2 * kHom p q) / u ^ (1 + alphaVal)) := by rw [hexp]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (hxIntegrand (fun a => kHom a.1 a.2) (r * p) (r * q)) 0 hr
  rw [mul_zero] at hcomp
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), hxIntegrand (fun a => kHom a.1 a.2) (r * p) (r * q) (r * u)) =
      r ^ (-2 * alphaVal - 1) * hxOp (fun a => kHom a.1 a.2) p q := by
    dsimp [hxOp]
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => hint_eq u hu
  have heq_Ioi : hxOp (fun a => kHom a.1 a.2) (r * p) (r * q) =
      r * ∫ u in Set.Ioi (0 : ℝ), hxIntegrand (fun a => kHom a.1 a.2) (r * p) (r * q) (r * u) := by
    dsimp [hxOp]
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [heq_Ioi, hcongr, ← mul_assoc]
  congr 1
  calc r * r ^ (-2 * alphaVal - 1)
      = r ^ (1 : ℝ) * r ^ (-2 * alphaVal - 1) := by rw [Real.rpow_one]
    _ = r ^ (1 + (-2 * alphaVal - 1)) := (Real.rpow_add hr _ _).symm
    _ = r ^ (-2 * alphaVal) := by ring_nf

end C47aHardyLittlewoodUB
