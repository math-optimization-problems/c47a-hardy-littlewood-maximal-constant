module

public import HardyLittlewoodMaximalUB.RadialCutoff


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma kRad_ge_rVal_zero {u v : ℝ} (hge : rVal ≤ |u| + |v|) : kRad u v = 0 := by
  dsimp [kRad]
  by_cases hle : |u| + |v| ≤ rVal
  · have heq : |u| + |v| = rVal := le_antisymm hle hge
    have hne : ¬(u = 0 ∧ v = 0) := fun ⟨hu, hv⟩ => rVal_pos.ne' (by simpa [hu, hv] using heq.symm)
    simp [hne, heq]
  · simp [hle]

private lemma hxOp_kRad_exterior_both {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : rVal < x + y) :
    IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi (0 : ℝ)) ∧
      hxOp (fun a => kRad a.1 a.2) x y = extLineIntegral x y := by
  have hk0 : kRad x y = 0 :=
    kRad_ge_rVal_zero (by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy.le)
  have hkp : ∀ s : ℝ, 0 < s → kRad (x + s) y = 0 := fun s hs =>
    kRad_ge_rVal_zero (by rw [abs_of_pos (by linarith), abs_of_pos hy]; linarith)
  have hin_eq : ∀ s : ℝ, 0 < s →
      hxIntegrand (fun p => kRad p.1 p.2) x y s = kRad (x - s) y / s ^ (1 + alphaVal) := by
    intro s hs; simp [hxIntegrand, hk0, hkp s hs]
  dsimp only [extLineIntegral]
  by_cases hyR : y < rVal
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hyR)]
    let a : ℝ := x - (rVal - y)
    let b : ℝ := x + (rVal - y)
    have ha0 : 0 < a := by dsimp [a]; linarith
    have hax : a < x := by dsimp [a]; linarith
    have hxb : x < b := by dsimp [b]; linarith
    let fl : ℝ → ℝ := fun z => (z ^ (-alphaVal) - rVal ^ (-alphaVal)) / (x + y - z) ^ (1 + alphaVal)
    let fr : ℝ → ℝ := fun z => (z ^ (-alphaVal) - rVal ^ (-alphaVal)) / (x - y + z) ^ (1 + alphaVal)
    have hfl_cont : ContinuousOn fl (Set.Icc y rVal) := fun z hz => by
      have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
      have hden : 0 < x + y - z := by linarith [hz.2]
      exact (((continuousAt_id.rpow_const (Or.inl hz0.ne')).sub continuousAt_const).div
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hden.ne'))
        (Real.rpow_pos_of_pos hden _).ne').continuousWithinAt
    have hfr_cont : ContinuousOn fr (Set.Icc y rVal) := fun z hz => by
      have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
      have hden : 0 < x - y + z := by linarith [hz.1]
      exact (((continuousAt_id.rpow_const (Or.inl hz0.ne')).sub continuousAt_const).div
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hden.ne'))
        (Real.rpow_pos_of_pos hden _).ne').continuousWithinAt
    have hfl_int : IntervalIntegrable fl volume y rVal :=
      hfl_cont.intervalIntegrable_of_Icc hyR.le
    have hfr_int : IntervalIntegrable fr volume y rVal :=
      hfr_cont.intervalIntegrable_of_Icc hyR.le
    have hcomp_l : IntervalIntegrable (fun s => fl (x + y - s)) volume a x := by
      have hc := hfl_int.comp_sub_left (x + y)
      simpa only [show x + y - y = x by ring, show x + y - rVal = a by dsimp only [a]; ring] using hc.symm
    have hcomp_r : IntervalIntegrable (fun s => fr (s - (x - y))) volume x b := by
      have hc := hfr_int.comp_sub_right (x - y)
      simpa only [show y + (x - y) = x by ring, show rVal + (x - y) = b by dsimp only [b]; ring] using hc
    have heq_l : Set.EqOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (fun s => fl (x + y - s))
        (Set.Ioc a x) := by
      intro s hs
      have hs0 : 0 < s := lt_trans ha0 hs.1
      rw [hin_eq s hs0]
      have hle : |x - s| + |y| ≤ rVal := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_pos hy]; dsimp [a] at hs; linarith [hs.1]
      have hne0 : ¬(x - s = 0 ∧ y = 0) := fun h => by linarith [h.2]
      have habs : |x - s| + |y| = x + y - s := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_pos hy]; ring
      dsimp only [kRad, fl]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_right_of_eq_false _ _ (eq_false hne0),
        habs, show x + y - (x + y - s) = s by ring]
    have heq_r : Set.EqOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (fun s => fr (s - (x - y)))
        (Set.Ioc x b) := by
      intro s hs
      have hs0 : 0 < s := lt_trans (lt_trans ha0 hax) hs.1
      rw [hin_eq s hs0]
      have hle : |x - s| + |y| ≤ rVal := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1), abs_of_pos hy]
        dsimp [b] at hs; linarith [hs.2]
      have hne0 : ¬(x - s = 0 ∧ y = 0) := fun h => by linarith [h.2]
      have habs : |x - s| + |y| = s - (x - y) := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1), abs_of_pos hy]; ring
      dsimp only [kRad, fr]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_right_of_eq_false _ _ (eq_false hne0),
        habs, show x - y + (s - (x - y)) = s by ring]
    have h0a : Set.EqOn (hxIntegrand (fun p => kRad p.1 p.2) x y) 0 (Set.Ioc 0 a) := fun s hs => by
      dsimp only [Pi.zero_apply]
      rw [hin_eq s hs.1, kRad_ge_rVal_zero, zero_div]
      rw [abs_of_nonneg (by dsimp [a] at hs; linarith [hs.2]), abs_of_pos hy]
      dsimp [a] at hs; linarith [hs.2]
    have hbi : Set.EqOn (hxIntegrand (fun p => kRad p.1 p.2) x y) 0 (Set.Ioi b) := fun s hs => by
      have hs_b : b < s := hs
      dsimp only [Pi.zero_apply]
      rw [hin_eq s (by linarith [ha0, hax, hxb, hs_b]), kRad_ge_rVal_zero, zero_div]
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [b] at hs_b; linarith), abs_of_pos hy]
      dsimp [b] at hs_b; linarith
    have hint_0a : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioc 0 a) :=
      (integrableOn_zero.congr_fun (fun s hs => (h0a hs).symm) measurableSet_Ioc)
    have hint_bi : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioi b) :=
      (integrableOn_zero.congr_fun (fun s hs => (hbi hs).symm) measurableSet_Ioi)
    have hint_ax : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioc a x) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mp hcomp_l).congr_fun
        (fun s hs => (heq_l hs).symm) measurableSet_Ioc
    have hint_xb : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioc x b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxb.le).mp hcomp_r).congr_fun
        (fun s hs => (heq_r hs).symm) measurableSet_Ioc
    have hsplit : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioi (0 : ℝ)) ∧
        hxOp (fun p => kRad p.1 p.2) x y =
        (∫ s in a..x, fl (x + y - s)) + (∫ s in x..b, fr (s - (x - y))) := by
      have hU1 : Set.Ioc a x ∪ Set.Ioc x b = Set.Ioc a b := Set.Ioc_union_Ioc_eq_Ioc hax.le hxb.le
      have hU2 : Set.Ioc 0 a ∪ Set.Ioc a b = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc ha0.le (hax.le.trans hxb.le)
      have hU3 : Set.Ioc 0 b ∪ Set.Ioi b = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by linarith [ha0, hax, hxb])
      have hint_ab : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioc a b) := by
        rw [← hU1]; exact hint_ax.union hint_xb
      have hint_0b : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioc 0 b) := by
        rw [← hU2]; exact hint_0a.union hint_ab
      have hint_all : IntegrableOn (hxIntegrand (fun p => kRad p.1 p.2) x y) (Set.Ioi 0) := by
        rw [← hU3]; exact hint_0b.union hint_bi
      refine ⟨hint_all, ?_⟩
      dsimp only [hxOp]
      rw [← hU3, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_0b hint_bi,
        setIntegral_eq_zero_of_forall_eq_zero fun s hs => hbi hs, add_zero,
        ← hU2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_0a hint_ab,
        setIntegral_eq_zero_of_forall_eq_zero fun s hs => h0a hs, zero_add,
        ← hU1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_ax hint_xb,
        setIntegral_congr_fun measurableSet_Ioc heq_l,
        setIntegral_congr_fun measurableSet_Ioc heq_r,
        ← intervalIntegral.integral_of_le hax.le, ← intervalIntegral.integral_of_le hxb.le]
    have hsub1 : (∫ s in a..x, fl (x + y - s)) = ∫ z in y..rVal, fl z := by
      have h := intervalIntegral.integral_comp_sub_left fl (x + y) (a := a) (b := x)
      rw [show x + y - x = y by ring, show x + y - a = rVal by dsimp [a]; ring] at h
      exact h
    have hsub2 : (∫ s in x..b, fr (s - (x - y))) = ∫ z in y..rVal, fr z := by
      have h := intervalIntegral.integral_comp_sub_right fr (x - y) (a := x) (b := b)
      rw [show x - (x - y) = y by ring, show b - (x - y) = rVal by dsimp [b]; ring] at h
      exact h
    rw [hsplit.2, hsub1, hsub2, ← intervalIntegral.integral_add hfl_int hfr_int]
    let u : ℝ → ℝ := fun z => z ^ (-alphaVal) - rVal ^ (-alphaVal)
    let u' : ℝ → ℝ := fun z => -alphaVal * z ^ (-alphaVal - 1)
    let v : ℝ → ℝ := fun z => alphaVal⁻¹ * ((x + y - z) ^ (-alphaVal) - (x - y + z) ^ (-alphaVal))
    let v' : ℝ → ℝ := fun z => (x + y - z) ^ (-1 - alphaVal) + (x - y + z) ^ (-1 - alphaVal)
    have ha_ne : alphaVal ≠ 0 := alphaVal_pos.ne'
    have hu : ∀ z ∈ Set.uIcc y rVal, HasDerivAt u (u' z) z := fun z hz => by
      rw [Set.uIcc_of_le hyR.le] at hz
      have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
      have hd1 := (hasDerivAt_id' z).rpow_const (p := -alphaVal) (Or.inl hz0.ne')
      exact (hd1.sub_const (rVal ^ (-alphaVal))).congr_deriv (by dsimp [u']; ring)
    have hv : ∀ z ∈ Set.uIcc y rVal, HasDerivAt v (v' z) z := fun z hz => by
      rw [Set.uIcc_of_le hyR.le] at hz
      have h1 : 0 < x + y - z := by linarith [hz.2]
      have h2 : 0 < x - y + z := by linarith [hz.1]
      have hd1 := (((hasDerivAt_const z (x + y)).sub (hasDerivAt_id' z)).rpow_const
        (p := -alphaVal) (Or.inl h1.ne'))
      have hd2 := ((hasDerivAt_id' z).const_add (x - y)).rpow_const
        (p := -alphaVal) (Or.inl h2.ne')
      refine ((hd1.sub hd2).const_mul alphaVal⁻¹).congr_deriv ?_
      dsimp only [v', Pi.sub_apply]
      have hexp : (-alphaVal - 1 : ℝ) = -1 - alphaVal := by ring
      simp only [hexp]
      field_simp [ha_ne]
      ring
    have hu'_int : IntervalIntegrable u' volume y rVal := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hyR.le]
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
      exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hz0.ne'))).continuousWithinAt
    have hv'_int : IntervalIntegrable v' volume y rVal := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hyR.le]
      intro z hz
      have h1 : 0 < x + y - z := by linarith [hz.2]
      have h2 : 0 < x - y + z := by linarith [hz.1]
      exact (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1.ne')).add
        ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))).continuousWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hL : (∫ z in y..rVal, fl z + fr z) = ∫ z in y..rVal, u z * v' z := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le hyR.le] at hz
      have h1 : 0 < x + y - z := by linarith [hz.2]
      have h2 : 0 < x - y + z := by linarith [hz.1]
      dsimp only [fl, fr, u, v']
      rw [div_eq_mul_inv, ← Real.rpow_neg h1.le, div_eq_mul_inv, ← Real.rpow_neg h2.le]
      have he1 : -(1 + alphaVal) = -1 - alphaVal := by ring
      rw [he1]; ring
    have hR : (∫ z in y..rVal, u' z * v z) =
        - ∫ z in y..rVal, z ^ (-alphaVal - 1) * ((x + y - z) ^ (-alphaVal) - (x - y + z) ^ (-alphaVal)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z _ => ?_
      dsimp only [u', v]
      field_simp [ha_ne]
    refine ⟨hsplit.1, ?_⟩
    rw [hL, hibp, hR]
    have huR : u rVal = 0 := by dsimp [u]; ring
    have hvy : v y = 0 := by dsimp [v]; rw [show x + y - y = x by ring, show x - y + y = x by ring]; ring
    rw [huR, hvy, zero_mul, mul_zero, sub_self, zero_sub, neg_neg]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyR)]
    have hzero_all : ∀ s ∈ Set.Ioi (0 : ℝ), hxIntegrand (fun p => kRad p.1 p.2) x y s = 0 := fun s hs => by
      rw [hin_eq s hs, kRad_ge_rVal_zero, zero_div]
      calc rVal ≤ |y| := by rw [abs_of_pos hy]; exact le_of_not_gt hyR
        _ ≤ |x - s| + |y| := le_add_of_nonneg_left (abs_nonneg _)
    refine ⟨integrableOn_zero.congr_fun (fun s hs => (hzero_all s hs).symm) measurableSet_Ioi, ?_⟩
    dsimp [hxOp]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero_all

lemma hxOp_kRad_exterior_integrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : rVal < x + y) :
    IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi (0 : ℝ)) :=
  (hxOp_kRad_exterior_both hx hy hxy).1

lemma hxOp_kRad_exterior {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : rVal < x + y) :
    hxOp (fun a => kRad a.1 a.2) x y = extLineIntegral x y :=
  (hxOp_kRad_exterior_both hx hy hxy).2

theorem aOp_kRad_exterior {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : rVal < x + y) :
    aOp (fun a => kRad a.1 a.2) x y = 2 * (extLineIntegral x y + extLineIntegral y x) := by
  rw [aOp, hxOp_swap_kRad, hxOp_kRad_exterior hx hy hxy, hxOp_kRad_exterior hy hx (by linarith)]

end C47aHardyLittlewoodUB
