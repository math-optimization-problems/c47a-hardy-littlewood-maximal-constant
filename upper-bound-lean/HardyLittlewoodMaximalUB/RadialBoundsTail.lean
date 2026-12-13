module

public import HardyLittlewoodMaximalUB.RadialBoundsCert


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma part2a_int_bounds :
    (p2aAddLoN : ℝ) / scaleS - (p2aSubHiN : ℝ) / scaleS ≤
      (∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) ∧
    (∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) ≤
      (p2aAddHiN : ℝ) / scaleS - (p2aSubLoN : ℝ) / scaleS := by
  have hi1 : IntegrableOn (fun s : ℝ => s ^ (-1 - 2 * alphaVal)) (Set.Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)
  have hi2 : IntegrableOn (fun s : ℝ => 2 * s ^ (-1 - alphaVal)) (Set.Ioi (1 / 2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)).const_mul 2
  have hexact : (∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) =
      (80 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) - (160 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) := by
    rw [integral_sub hi1 hi2, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num),
      integral_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)]
    have hp1 : (1 / 2 : ℝ) ^ ((-1 - 2 * alphaVal) + 1) = 4 * (2 : ℝ) ^ ((7 : ℝ) / 20) := by
      calc (1 / 2 : ℝ) ^ ((-1 - 2 * alphaVal) + 1)
          = (2 : ℝ) ^ (-((-1 - 2 * alphaVal) + 1)) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num [alphaVal]
        _ = 4 * (2 : ℝ) ^ ((7 : ℝ) / 20) := by norm_num
    have hp2 : (1 / 2 : ℝ) ^ ((-1 - alphaVal) + 1) = 2 * (2 : ℝ) ^ ((7 : ℝ) / 40) := by
      calc (1 / 2 : ℝ) ^ ((-1 - alphaVal) + 1)
          = (2 : ℝ) ^ (-((-1 - alphaVal) + 1)) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num [alphaVal]
        _ = 2 * (2 : ℝ) ^ ((7 : ℝ) / 40) := by norm_num
    rw [hp1, hp2, show (-1 - 2 * alphaVal) + 1 = -(47 / 20 : ℝ) by norm_num [alphaVal],
      show (-1 - alphaVal) + 1 = -(47 / 40 : ℝ) by norm_num [alphaVal]]
    ring
  rw [hexact]
  have hS0 : (0 : ℝ) < scaleS := by dsimp [scaleS]; positivity
  have hb := two_rpow_7_20_bounds
  have ha := two_rpow_7_40_bounds
  have hAddLo : (p2aAddLoN : ℝ) / scaleS ≤ (80 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) := by
    have hd := nat_div_le_real (a := scaleS * 80 * bLoN) (b := 47 * bLoD) (by norm_num [bLoD])
    have hbD : (0 : ℝ) < bLoD := by norm_num [bLoD]
    dsimp [p2aAddLoN]
    calc (((scaleS * 80 * bLoN) / (47 * bLoD) : ℕ) : ℝ) / scaleS
        ≤ (((scaleS * 80 * bLoN : ℕ) : ℝ) / (47 * bLoD : ℕ)) / scaleS :=
          div_le_div_of_nonneg_right hd hS0.le
      _ = (80 / 47 : ℝ) * ((bLoN : ℝ) / bLoD) := by
          push_cast; field_simp [hS0.ne', hbD.ne']
      _ ≤ (80 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left hb.1 (by norm_num)
  have hAddHi : (80 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20) ≤ (p2aAddHiN : ℝ) / scaleS := by
    have hd := real_le_nat_cdiv (a := scaleS * 80 * bHiN) (b := 47 * bHiD) (by norm_num [bHiD])
    have hbD : (0 : ℝ) < bHiD := by norm_num [bHiD]
    dsimp [p2aAddHiN]
    calc (80 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 20)
        ≤ (80 / 47 : ℝ) * ((bHiN : ℝ) / bHiD) :=
          mul_le_mul_of_nonneg_left hb.2 (by norm_num)
      _ = (((scaleS * 80 * bHiN : ℕ) : ℝ) / (47 * bHiD : ℕ)) / scaleS := by
          push_cast; field_simp [hS0.ne', hbD.ne']
      _ ≤ (((scaleS * 80 * bHiN + 47 * bHiD - 1) / (47 * bHiD) : ℕ) : ℝ) / scaleS :=
          div_le_div_of_nonneg_right hd hS0.le
  have hSubLo : (p2aSubLoN : ℝ) / scaleS ≤ (160 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) := by
    have hd := nat_div_le_real (a := scaleS * 160 * aLoN) (b := 47 * aLoD) (by norm_num [aLoD])
    have haD : (0 : ℝ) < aLoD := by norm_num [aLoD]
    dsimp [p2aSubLoN]
    calc (((scaleS * 160 * aLoN) / (47 * aLoD) : ℕ) : ℝ) / scaleS
        ≤ (((scaleS * 160 * aLoN : ℕ) : ℝ) / (47 * aLoD : ℕ)) / scaleS :=
          div_le_div_of_nonneg_right hd hS0.le
      _ = (160 / 47 : ℝ) * ((aLoN : ℝ) / aLoD) := by
          push_cast; field_simp [hS0.ne', haD.ne']
      _ ≤ (160 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) :=
          mul_le_mul_of_nonneg_left ha.1 (by norm_num)
  have hSubHi : (160 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) ≤ (p2aSubHiN : ℝ) / scaleS := by
    have hd := real_le_nat_cdiv (a := scaleS * 160 * aHiN) (b := 47 * aHiD) (by norm_num [aHiD])
    have haD : (0 : ℝ) < aHiD := by norm_num [aHiD]
    dsimp [p2aSubHiN]
    calc (160 / 47 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40)
        ≤ (160 / 47 : ℝ) * ((aHiN : ℝ) / aHiD) :=
          mul_le_mul_of_nonneg_left ha.2 (by norm_num)
      _ = (((scaleS * 160 * aHiN : ℕ) : ℝ) / (47 * aHiD : ℕ)) / scaleS := by
          push_cast; field_simp [hS0.ne', haD.ne']
      _ ≤ (((scaleS * 160 * aHiN + 47 * aHiD - 1) / (47 * aHiD) : ℕ) : ℝ) / scaleS :=
          div_le_div_of_nonneg_right hd hS0.le
  exact ⟨sub_le_sub hAddLo hSubHi, sub_le_sub hAddHi hSubLo⟩

private lemma p2b_integral_eq :
    (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)) =
      ∫ u in Set.Ioc (0 : ℝ) (2 / 3), u ^ (2 * alphaVal - 1) * (1 - u) ^ (-1 - alphaVal) := by
  let g : ℝ → ℝ := fun u => u ^ (2 * alphaVal - 1) * (1 - u) ^ (-1 - alphaVal)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 / 3)) := by
    have h1 : ContinuousOn (fun u : ℝ => u ^ (2 * alphaVal - 1)) (Set.Icc (0 : ℝ) (2 / 3)) :=
      (continuous_id.rpow_const fun _ => Or.inr (by norm_num [alphaVal] : 0 ≤ 2 * alphaVal - 1)).continuousOn
    have h2 : ContinuousOn (fun u : ℝ => (1 - u) ^ (-1 - alphaVal)) (Set.Icc (0 : ℝ) (2 / 3)) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun u hu => by
        have hmem := Set.mem_Icc.mp hu
        exact Or.inl (by dsimp; linarith)
    exact h1.mul h2
  have hg_int_Icc : IntegrableOn g (Set.Icc (0 : ℝ) (2 / 3)) := hg_cont.integrableOn_Icc
  have hg_uIcc : IntegrableOn g (Set.uIcc (0 : ℝ) (2 / 3)) := by
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hp2b_int : IntegrableOn (fun s : ℝ => (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal))
      (Set.Ioi (1 / 2 : ℝ)) := by
    have hdom := integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -1 - alphaVal < -1)
      (by norm_num : (0 : ℝ) < 1 / 2)
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((continuousOn_const.add continuousOn_id).rpow_const fun s hs =>
          Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hs])).mul
        (continuousOn_id.rpow_const fun s hs => Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hs]))
    · have hs' : (1 / 2 : ℝ) < s := Set.mem_Ioi.mp hs
      have hs0 : 0 < s := by linarith
      have hpow1 : (1 + s) ^ (-alphaVal) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [alphaVal_pos])
      have hnn1 : 0 ≤ (1 + s) ^ (-alphaVal) := Real.rpow_nonneg (by linarith) _
      have hnn2 : 0 ≤ s ^ (-1 - alphaVal) := Real.rpow_nonneg hs0.le _
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_of_le_one_left hnn2 hpow1
  have hcov : ∀ b : ℝ, 1 / 2 < b →
      (∫ s in (1 / 2 : ℝ)..b, (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)) =
        ∫ u in (1 + b)⁻¹..(2 / 3 : ℝ), g u := fun b hb => by
    let f : ℝ → ℝ := fun s => (1 + s)⁻¹
    let f' : ℝ → ℝ := fun s => -1 / (1 + s) ^ 2
    have hf_cont : ContinuousOn f (Set.uIcc (1 / 2 : ℝ) b) := by
      rw [Set.uIcc_of_le hb.le]
      exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs => by
        dsimp; linarith [(Set.mem_Icc.mp hs).1]
    have hff' : ∀ x ∈ Set.Ioo (min (1 / 2 : ℝ) b) (max (1 / 2 : ℝ) b), HasDerivAt f (f' x) x := by
      rw [min_eq_left hb.le, max_eq_right hb.le]
      intro x hx
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      exact ((hasDerivAt_id x).const_add 1).inv h1x
    have hf' : ∀ x ∈ Set.Ioo (min (1 / 2 : ℝ) b) (max (1 / 2 : ℝ) b), f' x ≤ 0 := fun x _ =>
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    have hch := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g) hf_cont hff' hf'
    have hfa : f (1 / 2) = 2 / 3 := by dsimp [f]; norm_num
    have hsymm : (∫ u in f (1 / 2)..f b, g u) = -∫ u in f b..f (1 / 2), g u :=
      intervalIntegral.integral_symm _ _
    have hneg : (∫ s in (1 / 2 : ℝ)..b, (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)) =
        -(∫ s in (1 / 2 : ℝ)..b, (g ∘ f) s * f' s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hb.le] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have h1s : 0 < 1 + s := by linarith
      have hsub : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp [h1s.ne']; ring
      simp only [Function.comp_apply, f, f', g]
      rw [hsub, Real.inv_rpow h1s.le, Real.div_rpow hs0.le h1s.le,
        ← Real.rpow_neg h1s.le, div_eq_mul_inv, ← Real.rpow_neg h1s.le, neg_div, mul_neg, neg_neg,
        one_div, ← Real.rpow_natCast (1 + s) 2, Nat.cast_ofNat, ← Real.rpow_neg h1s.le,
        mul_comm (s ^ (-1 - alphaVal))]
      have hpow : (1 + s) ^ (-(2 * alphaVal - 1)) * (1 + s) ^ (-(-1 - alphaVal)) *
            (1 + s) ^ (-(2 : ℝ)) = (1 + s) ^ (-alphaVal) := by
        rw [← Real.rpow_add h1s, ← Real.rpow_add h1s]; congr 1; ring
      rw [← hpow]; ring
    rw [hneg, hch, hsymm, hfa, neg_neg]
  have ht_lhs : Filter.Tendsto (fun b : ℝ => ∫ s in (1 / 2 : ℝ)..b, (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal))
      Filter.atTop (𝓝 (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 / 2) hp2b_int Filter.tendsto_id
  have ht_inv : Filter.Tendsto (fun b : ℝ => (1 + b)⁻¹) Filter.atTop (𝓝[Set.Icc (0 : ℝ) (2 / 3)] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) Filter.tendsto_id), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 / 2 : ℝ)] with b hb
    exact ⟨inv_nonneg.mpr (by linarith), by
      rw [show (2 : ℝ) / 3 = (1 + 1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)⟩
  have hprim : ContinuousOn (fun x : ℝ => ∫ u in x..(2 / 3 : ℝ), g u) (Set.Icc (0 : ℝ) (2 / 3)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) hg_uIcc
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)] at hc
  have ht_rhs : Filter.Tendsto (fun b : ℝ => ∫ u in (1 + b)⁻¹..(2 / 3 : ℝ), g u)
      Filter.atTop (𝓝 (∫ u in Set.Ioc (0 : ℝ) (2 / 3), g u)) := by
    have h0 := (hprim (0 : ℝ) ⟨le_rfl, by norm_num⟩).tendsto.comp ht_inv
    rwa [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)] at h0
  have ht_eq : Filter.Tendsto (fun b : ℝ => ∫ u in (1 + b)⁻¹..(2 / 3 : ℝ), g u)
      Filter.atTop (𝓝 (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal))) :=
    ht_lhs.congr' (by
      filter_upwards [Filter.eventually_gt_atTop (1 / 2 : ℝ)] with b hb
      exact hcov b hb)
  exact tendsto_nhds_unique ht_eq ht_rhs

private lemma p2b_hi_tail_le (m : ℕ) (hcD : 0 < cHiD) (hS0 : (0 : ℝ) < scaleS)
    (hasc : ascBinom (1 + alphaVal) m ≤ ((ascNatHi 87 40 scaleS m : ℝ) / scaleS))
    (hc : ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) ≤ (cHiN : ℝ) / cHiD) :
    (ascBinom (1 + alphaVal) m * 320 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * (2 : ℝ) ^ m) /
        (9 * (3 : ℝ) ^ m * 1167) ≤
      (((ascNatHi 87 40 scaleS m * 320 * cHiN * 2 ^ m + 9 * 3 ^ m * 1167 * cHiD - 1) /
        (9 * 3 ^ m * 1167 * cHiD) : ℕ) : ℝ) / scaleS := by
  have hQ : 0 < 9 * 3 ^ m * 1167 := by positivity
  have hdenN : 0 < 9 * 3 ^ m * 1167 * cHiD := mul_pos hQ hcD
  have hcdiv := real_le_nat_cdiv (a := ascNatHi 87 40 scaleS m * 320 * cHiN * 2 ^ m) hdenN
  have hcD0 : (0 : ℝ) < cHiD := Nat.cast_pos.mpr hcD
  have hQ0 : (0 : ℝ) < 9 * 3 ^ m * 1167 := by positivity
  have hmid : (ascBinom (1 + alphaVal) m * 320 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * (2 : ℝ) ^ m) /
        (9 * (3 : ℝ) ^ m * 1167) ≤
      (((ascNatHi 87 40 scaleS m * 320 * cHiN * 2 ^ m : ℕ) : ℝ) /
        ((9 * 3 ^ m * 1167 * cHiD : ℕ) : ℝ)) / scaleS := by
    calc (ascBinom (1 + alphaVal) m * 320 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * (2 : ℝ) ^ m) /
          (9 * (3 : ℝ) ^ m * 1167)
        ≤ (((ascNatHi 87 40 scaleS m : ℝ) / scaleS) * 320 * ((cHiN : ℝ) / cHiD) * 2 ^ m) /
            (9 * 3 ^ m * 1167) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_right hasc (by norm_num))
              hc (Real.rpow_nonneg (by norm_num) _)
              (mul_nonneg (div_nonneg (by positivity) hS0.le) (by norm_num)))
            (by positivity)) hQ0.le
      _ = (((ascNatHi 87 40 scaleS m * 320 * cHiN * 2 ^ m : ℕ) : ℝ) /
            ((9 * 3 ^ m * 1167 * cHiD : ℕ) : ℝ)) / scaleS := by
          push_cast; field_simp [hS0.ne', hcD0.ne', hQ0.ne']
  exact le_trans hmid (div_le_div_of_nonneg_right hcdiv hS0.le)

lemma part2b_int_bounds :
    (p2bLoN : ℝ) / scaleS ≤
      (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)) ∧
    (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)) ≤
      (p2bHiN : ℝ) / scaleS := by
  rw [p2b_integral_eq]
  have ha0 : 0 ≤ 1 + alphaVal := by norm_num [alphaVal]
  have hS0 : (0 : ℝ) < scaleS := by dsimp [scaleS]; positivity
  have hintG : IntegrableOn (fun u : ℝ => u ^ (2 * alphaVal - 1) * (1 - u) ^ (-1 - alphaVal))
      (Set.Ioc (0 : ℝ) (2 / 3)) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
    exact ((continuous_id.rpow_const fun _ => Or.inr (by norm_num [alphaVal])).continuousOn).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun u hu =>
        Or.inl (by dsimp; linarith [(Set.mem_Icc.mp hu).2]))
  have hn_int : ∀ n ∈ Finset.range 56,
      IntegrableOn (fun u : ℝ => ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1))
        (Set.Ioc (0 : ℝ) (2 / 3)) := fun n _ =>
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal]; positivity))).const_mul _
  have hsum_int : IntegrableOn (fun u : ℝ =>
      ∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1))
      (Set.Ioc (0 : ℝ) (2 / 3)) := integrable_finsetSum _ hn_int
  have htail_int : IntegrableOn
      (fun u : ℝ => (4 * ascBinom (1 + alphaVal) 56) * u ^ ((56 : ℝ) + 2 * alphaVal - 1))
      (Set.Ioc (0 : ℝ) (2 / 3)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal]))).const_mul _
  have hlo_pt : ∀ u ∈ Set.Ioc (0 : ℝ) (2 / 3),
      (∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1)) ≤
        u ^ (2 * alphaVal - 1) * (1 - u) ^ (-1 - alphaVal) := fun u hu => by
    have hbd := (inv_one_sub_bounds hu.1.le hu.2).1
    have hup := Real.rpow_nonneg hu.1.le (2 * alphaVal - 1)
    have hmul := mul_le_mul_of_nonneg_left hbd hup
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun n _ => ?_
    calc ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1)
        = ascBinom (1 + alphaVal) n * (u ^ (2 * alphaVal - 1) * u ^ (n : ℝ)) := by
            rw [← Real.rpow_add hu.1]; congr 2; ring
      _ = u ^ (2 * alphaVal - 1) * (ascBinom (1 + alphaVal) n * u ^ n) := by
            rw [Real.rpow_natCast]; ring
  have hhi_pt : ∀ u ∈ Set.Ioc (0 : ℝ) (2 / 3),
      u ^ (2 * alphaVal - 1) * (1 - u) ^ (-1 - alphaVal) ≤
        (∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1)) +
          (4 * ascBinom (1 + alphaVal) 56) * u ^ ((56 : ℝ) + 2 * alphaVal - 1) := fun u hu => by
    have hbd := (inv_one_sub_bounds hu.1.le hu.2).2
    have hup := Real.rpow_nonneg hu.1.le (2 * alphaVal - 1)
    have hmul := mul_le_mul_of_nonneg_left hbd hup
    rw [mul_add, Finset.mul_sum] at hmul
    refine hmul.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      calc u ^ (2 * alphaVal - 1) * (ascBinom (1 + alphaVal) n * u ^ n)
          = ascBinom (1 + alphaVal) n * (u ^ (2 * alphaVal - 1) * u ^ (n : ℝ)) := by
              rw [Real.rpow_natCast]; ring
        _ = ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1) := by
              rw [← Real.rpow_add hu.1]; congr 2; ring
    · calc u ^ (2 * alphaVal - 1) * (4 * ascBinom (1 + alphaVal) 56 * u ^ 56)
          = (4 * ascBinom (1 + alphaVal) 56) * (u ^ (2 * alphaVal - 1) * u ^ ((56 : ℕ) : ℝ)) := by
              rw [Real.rpow_natCast]; ring
        _ = (4 * ascBinom (1 + alphaVal) 56) * u ^ ((56 : ℝ) + 2 * alphaVal - 1) := by
              rw [← Real.rpow_add hu.1]; push_cast; congr 2; ring
  have hrpow23 : ∀ n : ℕ, ((2 : ℝ) / 3) ^ (((n : ℝ) + 2 * alphaVal - 1) + 1) =
      (4 / 9 : ℝ) * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * ((2 : ℝ) ^ n / 3 ^ n) := fun n => by
    have h23 : (0 : ℝ) < 2 / 3 := by norm_num
    calc ((2 : ℝ) / 3) ^ (((n : ℝ) + 2 * alphaVal - 1) + 1)
        = ((2 : ℝ) / 3) ^ ((2 : ℝ) + (7 : ℝ) / 20 + (n : ℝ)) := by
            congr 1; norm_num [alphaVal]; ring
      _ = ((2 : ℝ) / 3) ^ (2 : ℝ) * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * ((2 : ℝ) / 3) ^ (n : ℝ) := by
            rw [Real.rpow_add h23, Real.rpow_add h23]
      _ = (4 / 9 : ℝ) * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * ((2 : ℝ) ^ n / 3 ^ n) := by
            rw [Real.rpow_natCast, div_pow]; norm_num
  have hint_sum_eq : (∫ u in Set.Ioc (0 : ℝ) (2 / 3),
      ∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1)) =
      ∑ n ∈ Finset.range 56,
        (ascBinom (1 + alphaVal) n * 80 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * 2 ^ n) /
          (9 * 3 ^ n * (47 + 20 * n)) := by
    rw [integral_finsetSum _ hn_int]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3),
      integral_rpow (Or.inl (by norm_num [alphaVal]; positivity)),
      Real.zero_rpow (by norm_num [alphaVal]; positivity), sub_zero, hrpow23 n,
      show ((n : ℝ) + 2 * alphaVal - 1) + 1 = (47 + 20 * n) / 20 by norm_num [alphaVal]; ring]
    have h3n : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hden : (47 + 20 * (n : ℝ)) ≠ 0 := by positivity
    field_simp [h3n, hden]; ring
  have hint_tail_eq : (∫ u in Set.Ioc (0 : ℝ) (2 / 3),
      (4 * ascBinom (1 + alphaVal) 56) * u ^ ((56 : ℝ) + 2 * alphaVal - 1)) =
      (ascBinom (1 + alphaVal) 56 * 320 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * 2 ^ 56) /
        (9 * 3 ^ 56 * 1167) := by
    have h56 := hrpow23 56
    rw [Nat.cast_ofNat] at h56
    rw [integral_const_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2 / 3),
      integral_rpow (Or.inl (by norm_num [alphaVal])),
      Real.zero_rpow (by norm_num [alphaVal]), sub_zero, h56,
      show ((56 : ℝ) + 2 * alphaVal - 1) + 1 = 1167 / 20 by norm_num [alphaVal]]
    have h3n : (3 : ℝ) ^ 56 ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h3n]; ring
  have hcbounds := two_thirds_rpow_7_20_bounds
  refine ⟨?_, ?_⟩
  · have hle := setIntegral_mono_on hsum_int hintG measurableSet_Ioc hlo_pt
    rw [hint_sum_eq] at hle
    refine le_trans ?_ hle
    calc (p2bLoN : ℝ) / scaleS
        ≤ ∑ n ∈ Finset.range 56,
            (((ascNatLo 87 40 scaleS n : ℝ) * 80 * cLoN * 2 ^ n) /
              ((9 * (3 : ℝ) ^ n * (47 + 20 * n)) * cLoD)) / scaleS := by
          dsimp [p2bLoN]; push_cast
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun n _ => ?_
          have hden : 0 < 9 * 3 ^ n * (47 + 20 * n) * cLoD :=
            mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _)) (by omega)) (by norm_num [cLoD])
          refine div_le_div_of_nonneg_right ((nat_div_le_real hden).trans_eq ?_) hS0.le
          push_cast; ring
      _ ≤ ∑ n ∈ Finset.range 56,
            (ascBinom (1 + alphaVal) n * 80 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * 2 ^ n) /
              (9 * 3 ^ n * (47 + 20 * n)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hdenn : (0 : ℝ) < 9 * 3 ^ n * (47 + 20 * n) := by positivity
          have hcD : (0 : ℝ) < cLoD := by norm_num [cLoD]
          have hasc := ascNatLo_le 87 40 scaleS (by norm_num) (by dsimp [scaleS]; positivity) n
          rw [show ((87 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = 1 + alphaVal by norm_num [alphaVal]] at hasc
          calc (((ascNatLo 87 40 scaleS n : ℝ) * 80 * cLoN * 2 ^ n) /
                  ((9 * (3 : ℝ) ^ n * (47 + 20 * n)) * cLoD)) / scaleS
              = ((ascNatLo 87 40 scaleS n : ℝ) / scaleS) * 80 * ((cLoN : ℝ) / cLoD) * (2 : ℝ) ^ n /
                  (9 * 3 ^ n * (47 + 20 * n)) := by
                field_simp [hS0.ne', hcD.ne', hdenn.ne']
            _ ≤ (ascBinom (1 + alphaVal) n * 80 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * 2 ^ n) /
                  (9 * 3 ^ n * (47 + 20 * n)) := by
                refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_right hasc (by norm_num))
                    hcbounds.1 (by norm_num [cLoN, cLoD]) (by positivity [ascBinom_nonneg ha0 n]))
                  (by positivity)) hdenn.le
  · have hsum_tail_int : IntegrableOn (fun u : ℝ =>
        (∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ ((n : ℝ) + 2 * alphaVal - 1)) +
          (4 * ascBinom (1 + alphaVal) 56) * u ^ ((56 : ℝ) + 2 * alphaVal - 1))
        (Set.Ioc (0 : ℝ) (2 / 3)) :=
      hsum_int.add htail_int
    have hle := setIntegral_mono_on hintG hsum_tail_int measurableSet_Ioc hhi_pt
    rw [integral_add hsum_int htail_int, hint_sum_eq, hint_tail_eq] at hle
    refine le_trans hle ?_
    unfold p2bHiN
    rw [Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · push_cast; rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n _ => ?_
      have hdenn : (0 : ℝ) < 9 * 3 ^ n * (47 + 20 * n) := by positivity
      have hcD : (0 : ℝ) < cHiD := by norm_num [cHiD]
      have hdenN : 0 < 9 * 3 ^ n * (47 + 20 * n) * cHiD :=
        mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (by norm_num) _)) (by omega)) (by norm_num [cHiD])
      have hcdiv := real_le_nat_cdiv (a := ascNatHi 87 40 scaleS n * 80 * cHiN * 2 ^ n) hdenN
      have hasc := ascBinom_le_ascNatHi 87 40 scaleS (by norm_num) (by dsimp [scaleS]; positivity) n
      rw [show ((87 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = 1 + alphaVal by norm_num [alphaVal]] at hasc
      have hmid : (ascBinom (1 + alphaVal) n * 80 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * 2 ^ n) /
            (9 * 3 ^ n * (47 + 20 * n)) ≤
          (((ascNatHi 87 40 scaleS n * 80 * cHiN * 2 ^ n : ℕ) : ℝ) /
            ((9 * 3 ^ n * (47 + 20 * n) * cHiD : ℕ) : ℝ)) / scaleS := by
        calc (ascBinom (1 + alphaVal) n * 80 * ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) * 2 ^ n) /
              (9 * 3 ^ n * (47 + 20 * n))
            ≤ (((ascNatHi 87 40 scaleS n : ℝ) / scaleS) * 80 * ((cHiN : ℝ) / cHiD) * 2 ^ n) /
                (9 * 3 ^ n * (47 + 20 * n)) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_right hasc (by norm_num))
                  hcbounds.2 (Real.rpow_nonneg (by norm_num) _)
                  (mul_nonneg (div_nonneg (by positivity) hS0.le) (by norm_num)))
                (by positivity)) hdenn.le
          _ = (((ascNatHi 87 40 scaleS n * 80 * cHiN * 2 ^ n : ℕ) : ℝ) /
                ((9 * 3 ^ n * (47 + 20 * n) * cHiD : ℕ) : ℝ)) / scaleS := by
              push_cast; field_simp [hS0.ne', hcD.ne', hdenn.ne']
      exact le_trans hmid (div_le_div_of_nonneg_right hcdiv hS0.le)
    · have hasc := ascBinom_le_ascNatHi 87 40 scaleS (by norm_num) (by dsimp [scaleS]; positivity) 56
      rw [show ((87 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = 1 + alphaVal by norm_num [alphaVal]] at hasc
      exact p2b_hi_tail_le 56 (by norm_num [cHiD]) hS0 hasc hcbounds.2

lemma cHom_ge_4239185 : (4239185 : ℝ) / 1000000 ≤ cHom := by
  have h1 := part1_int_bounds.1
  have h2a := part2a_int_bounds.1
  have h2b := part2b_int_bounds.1
  have hnat : (4239185 : ℝ) * 10 ^ 6 + 4 * p2aSubHiN ≤ 4 * (p1SumLoN + p2aAddLoN + p2bLoN) := by
    exact_mod_cast cHom_nat_bounds.1
  dsimp [cHom]
  rw [hxOp_kHom_half_eq]
  have hS : (scaleS : ℝ) = 10 ^ 12 := by dsimp [scaleS]; norm_num
  have hsum : (4 * (p1SumLoN + p2aAddLoN + p2bLoN : ℝ) - 4 * (p2aSubHiN : ℝ)) / scaleS ≤
      4 * ((∫ s in Set.Ioc (0 : ℝ) (1 / 2),
          ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal)) +
        ((∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) +
         (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)))) := by
    rw [sub_div, mul_div_assoc, mul_div_assoc, add_div, add_div]
    linarith
  refine le_trans ?_ hsum
  rw [le_div_iff₀ (by dsimp [scaleS]; positivity), hS]
  linarith

lemma cHom_le_4239187 : cHom ≤ (4239187 : ℝ) / 1000000 := by
  have h1 := part1_int_bounds.2
  have h2a := part2a_int_bounds.2
  have h2b := part2b_int_bounds.2
  have hnat : 4 * (p1SumHiN + p2aAddHiN + p2bHiN : ℝ) ≤ 4239187 * 10 ^ 6 + 4 * p2aSubLoN := by
    exact_mod_cast cHom_nat_bounds.2
  dsimp [cHom]
  rw [hxOp_kHom_half_eq]
  have hS : (scaleS : ℝ) = 10 ^ 12 := by dsimp [scaleS]; norm_num
  have hsum : 4 * ((∫ s in Set.Ioc (0 : ℝ) (1 / 2),
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal)) +
      ((∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) +
       (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)))) ≤
      (4 * (p1SumHiN + p2aAddHiN + p2bHiN : ℝ) - 4 * (p2aSubLoN : ℝ)) / scaleS := by
    rw [sub_div, mul_div_assoc, mul_div_assoc, add_div, add_div]
    linarith
  refine le_trans hsum ?_
  rw [div_le_iff₀ (by dsimp [scaleS]; positivity), hS]
  linarith

end C47aHardyLittlewoodUB
