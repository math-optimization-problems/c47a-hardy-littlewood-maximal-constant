module

public import HardyLittlewoodMaximalUB.RadialBounds


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma integrable_rpow_Ioc_zero {b r : ℝ} (hb : 0 ≤ b) (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioc 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)

private lemma integral_Ioc_zero_rpow {b r : ℝ} (hb : 0 < b) (hr : -1 < r) :
    (∫ x in Set.Ioc 0 b, x ^ r) = b ^ (r + 1) / (r + 1) := by
  rw [← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

lemma hxOp_kHom_half_eq :
    hxOp (fun p => kHom p.1 p.2) (1 / 2) (1 / 2) =
      (∫ s in Set.Ioc (0 : ℝ) (1 / 2),
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal)) +
      ((∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) +
       (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal))) := by
  have hint := @hxOp_kHom_integrable (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioi (1 / 2) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; exact (le_or_gt x (1 / 2)).imp (fun h => ⟨hx, h⟩) id
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  have hsplit : hxOp (fun p => kHom p.1 p.2) (1 / 2) (1 / 2) =
      (∫ s in Set.Ioc (0 : ℝ) (1 / 2), hxIntegrand (fun p => kHom p.1 p.2) (1 / 2) (1 / 2) s) +
      (∫ s in Set.Ioi (1 / 2 : ℝ), hxIntegrand (fun p => kHom p.1 p.2) (1 / 2) (1 / 2) s) := by
    dsimp [hxOp]
    rw [hunion]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))
  have hleft : (∫ s in Set.Ioc (0 : ℝ) (1 / 2), hxIntegrand (fun p => kHom p.1 p.2) (1 / 2) (1 / 2) s) =
      ∫ s in Set.Ioc (0 : ℝ) (1 / 2),
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    dsimp [hxIntegrand, kHom]
    have h1 : ¬((1 / 2 : ℝ) + s = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    have h2 : ¬((1 / 2 : ℝ) - s = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    have h3 : ¬((1 / 2 : ℝ) = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    simp only [h1, h2, h3, ↓reduceIte,
      abs_of_pos (by linarith [hs.1] : (0 : ℝ) < 1 / 2 + s),
      abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 / 2 - s),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum1 : 1 / 2 + s + 1 / 2 = 1 + s := by ring
    have hsum2 : 1 / 2 - s + 1 / 2 = 1 - s := by ring
    have hsum3 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hsum1, hsum2, hsum3, Real.one_rpow, mul_one, div_eq_mul_inv,
      ← Real.rpow_neg hs.1.le, show -(1 + alphaVal) = -1 - alphaVal by ring]
  have hf1 : IntegrableOn (fun s : ℝ => s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))
      (Set.Ioi (1 / 2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)).sub
      ((integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)).const_mul 2)
  have hf2 : IntegrableOn (fun s : ℝ => (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal))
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
      have h1s : 1 ≤ 1 + s := by linarith
      have hpow1 : (1 + s) ^ (-alphaVal) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1s (by linarith [alphaVal_pos])
      have hnn1 : 0 ≤ (1 + s) ^ (-alphaVal) := Real.rpow_nonneg (by linarith) _
      have hnn2 : 0 ≤ s ^ (-1 - alphaVal) := Real.rpow_nonneg hs0.le _
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_of_le_one_left hnn2 hpow1
  have hright : (∫ s in Set.Ioi (1 / 2 : ℝ), hxIntegrand (fun p => kHom p.1 p.2) (1 / 2) (1 / 2) s) =
      (∫ s in Set.Ioi (1 / 2 : ℝ), (s ^ (-1 - 2 * alphaVal) - 2 * s ^ (-1 - alphaVal))) +
      (∫ s in Set.Ioi (1 / 2 : ℝ), (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal)) := by
    rw [← integral_add hf1 hf2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    dsimp [hxIntegrand, kHom]
    have hs' : (1 / 2 : ℝ) < s := Set.mem_Ioi.mp hs
    have hs0 : 0 < s := by linarith
    have h1 : ¬((1 / 2 : ℝ) + s = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    have h2 : ¬((1 / 2 : ℝ) - s = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    have h3 : ¬((1 / 2 : ℝ) = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    simp only [h1, h2, h3, ↓reduceIte,
      abs_of_pos (by linarith : (0 : ℝ) < 1 / 2 + s),
      abs_of_neg (by linarith : (1 / 2 : ℝ) - s < 0),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum1 : 1 / 2 + s + 1 / 2 = 1 + s := by ring
    have hsum2 : -(1 / 2 - s) + 1 / 2 = s := by ring
    have hsum3 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hsum1, hsum2, hsum3, Real.one_rpow, mul_one, sub_div, add_div]
    have hsdiv : s ^ (-alphaVal) / s ^ (1 + alphaVal) = s ^ (-1 - 2 * alphaVal) := by
      rw [← Real.rpow_sub hs0]; congr 1; ring
    have h2div : 2 / s ^ (1 + alphaVal) = 2 * s ^ (-1 - alphaVal) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, show -(1 + alphaVal) = -1 - alphaVal by ring]
    have h1div : (1 + s) ^ (-alphaVal) / s ^ (1 + alphaVal) =
        (1 + s) ^ (-alphaVal) * s ^ (-1 - alphaVal) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, show -(1 + alphaVal) = -1 - alphaVal by ring]
    rw [hsdiv, h2div, h1div]; ring
  rw [hsplit, hleft, hright]

lemma two_rpow_7_40_bounds :
    (aLoN : ℝ) / aLoD ≤ (2 : ℝ) ^ ((7 : ℝ) / 40) ∧ (2 : ℝ) ^ ((7 : ℝ) / 40) ≤ (aHiN : ℝ) / aHiD := by
  have hrc := root_checks_norm
  refine rpow_pow_bounds (q := 2) (e := 40) (by norm_num)
    (by dsimp [aLoN, aLoD]; positivity) (by dsimp [aHiN, aHiD]; positivity) (by omega) ?_ ?_
  · rw [div_pow, div_le_iff₀ (by dsimp [aLoD]; positivity)]
    exact_mod_cast hrc.1
  · rw [div_pow, le_div_iff₀ (by dsimp [aHiD]; positivity)]
    exact_mod_cast hrc.2.1

lemma two_rpow_7_20_bounds :
    (bLoN : ℝ) / bLoD ≤ (2 : ℝ) ^ ((7 : ℝ) / 20) ∧ (2 : ℝ) ^ ((7 : ℝ) / 20) ≤ (bHiN : ℝ) / bHiD := by
  have hrc := root_checks_norm
  refine rpow_pow_bounds (q := 2) (e := 20) (by norm_num)
    (by dsimp [bLoN, bLoD]; positivity) (by dsimp [bHiN, bHiD]; positivity) (by omega) ?_ ?_
  · rw [div_pow, div_le_iff₀ (by dsimp [bLoD]; positivity)]
    exact_mod_cast hrc.2.2.1
  · rw [div_pow, le_div_iff₀ (by dsimp [bHiD]; positivity)]
    exact_mod_cast hrc.2.2.2.1

lemma two_thirds_rpow_7_20_bounds :
    (cLoN : ℝ) / cLoD ≤ ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) ∧
      ((2 : ℝ) / 3) ^ ((7 : ℝ) / 20) ≤ (cHiN : ℝ) / cHiD := by
  have hrc := root_checks_norm
  refine rpow_pow_bounds (q := 2 / 3) (e := 20) (by norm_num)
    (by dsimp [cLoN, cLoD]; positivity) (by dsimp [cHiN, cHiD]; positivity) (by omega) ?_ ?_
  · rw [div_pow, div_pow, div_le_div_iff₀ (by dsimp [cLoD]; positivity) (by positivity)]
    exact_mod_cast hrc.2.2.2.2.1
  · rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by dsimp [cHiD]; positivity)]
    exact_mod_cast hrc.2.2.2.2.2

lemma part1_int_bounds :
    (p1SumLoN : ℝ) / scaleS ≤
      (∫ s in Set.Ioc (0 : ℝ) (1 / 2),
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal)) ∧
    (∫ s in Set.Ioc (0 : ℝ) (1 / 2),
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal)) ≤
      (p1SumHiN : ℝ) / scaleS := by
  have ha0 : 0 ≤ alphaVal := alphaVal_pos.le
  have hS0 : (0 : ℝ) < scaleS := by dsimp [scaleS]; positivity
  have hintF : IntegrableOn (fun s : ℝ =>
      ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal))
      (Set.Ioc (0 : ℝ) (1 / 2)) := by
    have hfull := (@hxOp_kHom_integrable (1 / 2) (1 / 2) (by norm_num) (by norm_num)).mono_set
      (show Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Ioi 0 from fun s hs => hs.1)
    refine hfull.congr_fun (fun s hs => ?_) measurableSet_Ioc
    dsimp [hxIntegrand, kHom]
    have h1 : ¬((1 / 2 : ℝ) + s = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    have h2 : ¬((1 / 2 : ℝ) - s = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    have h3 : ¬((1 / 2 : ℝ) = 0 ∧ (1 / 2 : ℝ) = 0) := fun h => by norm_num at h
    simp only [h1, h2, h3, ↓reduceIte,
      abs_of_pos (by linarith [hs.1] : (0 : ℝ) < 1 / 2 + s),
      abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 / 2 - s),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [show 1 / 2 + s + 1 / 2 = 1 + s by ring, show 1 / 2 - s + 1 / 2 = 1 - s by ring,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.one_rpow, mul_one, div_eq_mul_inv,
      ← Real.rpow_neg hs.1.le, show -(1 + alphaVal) = -1 - alphaVal by ring]
  have hk_int : ∀ k ∈ Finset.Icc 1 12,
      IntegrableOn (fun s : ℝ => (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal))
        (Set.Ioc (0 : ℝ) (1 / 2)) := fun k hk => by
    rw [Finset.mem_Icc] at hk
    refine (integrable_rpow_Ioc_zero (by norm_num) ?_).const_mul _
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    norm_num [alphaVal]; linarith
  have hsum_int : IntegrableOn (fun s : ℝ =>
      ∑ k ∈ Finset.Icc 1 12, (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal))
      (Set.Ioc (0 : ℝ) (1 / 2)) := integrable_finsetSum _ hk_int
  have htail_int : IntegrableOn
      (fun s : ℝ => ((80 / 19 : ℝ) * ascBinom alphaVal 25) * s ^ ((24 : ℝ) - alphaVal))
      (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrable_rpow_Ioc_zero (by norm_num) (by norm_num [alphaVal])).const_mul _
  have hlo_pt : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (∑ k ∈ Finset.Icc 1 12, (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal)) ≤
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal) := fun s hs => by
    have hsp := Real.rpow_nonneg hs.1.le (-1 - alphaVal)
    have hbd := (symm_rpow_bounds hs.1 hs.2).1
    have hmul := mul_le_mul_of_nonneg_right hbd hsp
    rw [Finset.sum_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun k _ => ?_
    calc (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal)
        = (2 * ascBinom alphaVal (2 * k)) * (s ^ (2 * k : ℝ) * s ^ (-1 - alphaVal)) := by
            rw [← Real.rpow_add hs.1]; congr 2; ring
      _ = (2 * ascBinom alphaVal (2 * k) * s ^ (2 * k)) * s ^ (-1 - alphaVal) := by
            rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  have hhi_pt : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) * s ^ (-1 - alphaVal) ≤
        (∑ k ∈ Finset.Icc 1 12, (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal)) +
          ((80 / 19 : ℝ) * ascBinom alphaVal 25) * s ^ ((24 : ℝ) - alphaVal) := fun s hs => by
    have hsp := Real.rpow_nonneg hs.1.le (-1 - alphaVal)
    have hbd := (symm_rpow_bounds hs.1 hs.2).2
    have hmul := mul_le_mul_of_nonneg_right hbd hsp
    rw [add_mul, Finset.sum_mul] at hmul
    refine hmul.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      calc (2 * ascBinom alphaVal (2 * k) * s ^ (2 * k)) * s ^ (-1 - alphaVal)
          = (2 * ascBinom alphaVal (2 * k)) * (s ^ ((2 * k : ℕ) : ℝ) * s ^ (-1 - alphaVal)) := by
              rw [Real.rpow_natCast]; ring
        _ = (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal) := by
              rw [← Real.rpow_add hs.1]; push_cast; congr 2; ring
    · calc ((80 / 19 : ℝ) * ascBinom alphaVal 25 * s ^ 25) * s ^ (-1 - alphaVal)
          = ((80 / 19 : ℝ) * ascBinom alphaVal 25) * (s ^ ((25 : ℕ) : ℝ) * s ^ (-1 - alphaVal)) := by
              rw [Real.rpow_natCast]; ring
        _ = ((80 / 19 : ℝ) * ascBinom alphaVal 25) * s ^ ((24 : ℝ) - alphaVal) := by
              rw [← Real.rpow_add hs.1]; push_cast; congr 2; ring
  have hint_sum_eq : (∫ s in Set.Ioc (0 : ℝ) (1 / 2),
      ∑ k ∈ Finset.Icc 1 12, (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal)) =
      ∑ k ∈ Finset.Icc 1 12,
        (ascBinom alphaVal (2 * k) * 160 * (2 : ℝ) ^ ((7 : ℝ) / 40)) / (2 ^ (2 * k) * (80 * k - 47)) := by
    rw [integral_finsetSum _ hk_int]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    rw [integral_const_mul, integral_Ioc_zero_rpow (by norm_num) (by norm_num [alphaVal]; linarith)]
    have hpow : (1 / 2 : ℝ) ^ (((2 * k : ℝ) - 1 - alphaVal) + 1) =
        2 * (2 : ℝ) ^ ((7 : ℝ) / 40) / (2 : ℝ) ^ (2 * k) := by
      calc (1 / 2 : ℝ) ^ (((2 * k : ℝ) - 1 - alphaVal) + 1)
          = (2 : ℝ) ^ (-(((2 * k : ℝ) - 1 - alphaVal) + 1)) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) * (2 : ℝ) ^ (-(2 * k : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; norm_num [alphaVal]; ring
        _ = 2 * (2 : ℝ) ^ ((7 : ℝ) / 40) / (2 : ℝ) ^ (2 * k) := by
              have h2pow : (2 : ℝ) ^ (-(2 * k : ℝ)) = ((2 : ℝ) ^ (2 * k))⁻¹ := by
                rw [Real.rpow_neg (by norm_num),
                  show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
              rw [Real.rpow_one, h2pow, div_eq_mul_inv]
              ring
    rw [hpow, show ((2 * k : ℝ) - 1 - alphaVal) + 1 = (80 * k - 47) / 40 by norm_num [alphaVal]; ring]
    have hden : (80 * (k : ℝ) - 47) ≠ 0 := by linarith
    field_simp [hden]; ring
  have hint_tail_eq : (∫ s in Set.Ioc (0 : ℝ) (1 / 2),
      ((80 / 19 : ℝ) * ascBinom alphaVal 25) * s ^ ((24 : ℝ) - alphaVal)) =
      (ascBinom alphaVal 25 * 6400 * (2 : ℝ) ^ ((7 : ℝ) / 40)) / (19 * 2 ^ 25 * 953) := by
    rw [integral_const_mul, integral_Ioc_zero_rpow (by norm_num) (by norm_num [alphaVal])]
    have hpow : (1 / 2 : ℝ) ^ (((24 : ℝ) - alphaVal) + 1) =
        2 * (2 : ℝ) ^ ((7 : ℝ) / 40) / (2 : ℝ) ^ 25 := by
      calc (1 / 2 : ℝ) ^ (((24 : ℝ) - alphaVal) + 1)
          = (2 : ℝ) ^ (-(((24 : ℝ) - alphaVal) + 1)) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 40) * (2 : ℝ) ^ (-(25 : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; norm_num [alphaVal]
        _ = 2 * (2 : ℝ) ^ ((7 : ℝ) / 40) / (2 : ℝ) ^ 25 := by
              have h2pow : (2 : ℝ) ^ (-(25 : ℝ)) = ((2 : ℝ) ^ 25)⁻¹ := by
                rw [Real.rpow_neg (by norm_num),
                  show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              rw [Real.rpow_one, h2pow, div_eq_mul_inv]
              ring
    rw [hpow, show ((24 : ℝ) - alphaVal) + 1 = 953 / 40 by norm_num [alphaVal]]; ring
  have h2bounds := two_rpow_7_40_bounds
  refine ⟨?_, ?_⟩
  · have hle := setIntegral_mono_on hsum_int hintF measurableSet_Ioc hlo_pt
    rw [hint_sum_eq] at hle
    refine le_trans ?_ hle
    calc (p1SumLoN : ℝ) / scaleS
        ≤ ∑ k ∈ Finset.Icc 1 12,
            (((ascNatLo 47 40 scaleS (2 * k) : ℝ) * 160 * aLoN) /
              (((2 : ℝ) ^ (2 * k) * (80 * (k : ℝ) - 47)) * aLoD)) / scaleS := by
          dsimp [p1SumLoN]; push_cast
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hden : 0 < 2 ^ (2 * k) * (80 * k - 47) * aLoD :=
            mul_pos (mul_pos (pow_pos (by norm_num) _) (by omega)) (by norm_num [aLoD])
          have hsub : ((80 * k - 47 : ℕ) : ℝ) = 80 * (k : ℝ) - 47 := by
            have hk1 : 1 ≤ k := hk.1
            rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
          have hd := nat_div_le_real (a := ascNatLo 47 40 scaleS (2 * k) * 160 * aLoN) hden
          refine div_le_div_of_nonneg_right (hd.trans_eq ?_) hS0.le
          push_cast; rw [hsub]
      _ ≤ ∑ k ∈ Finset.Icc 1 12,
            (ascBinom alphaVal (2 * k) * 160 * (2 : ℝ) ^ ((7 : ℝ) / 40)) /
              ((2 : ℝ) ^ (2 * k) * (80 * k - 47)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
          have hdenk : 0 < (2 : ℝ) ^ (2 * k) * (80 * (k : ℝ) - 47) :=
            mul_pos (pow_pos (by norm_num) _) (by linarith)
          have had0 : (0 : ℝ) < aLoD := by norm_num [aLoD]
          have hasc := ascNatLo_le 47 40 scaleS (by norm_num) (by dsimp [scaleS]; positivity) (2 * k)
          rw [show ((47 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = alphaVal by norm_num [alphaVal]] at hasc
          calc (((ascNatLo 47 40 scaleS (2 * k) : ℝ) * 160 * aLoN) /
                  (((2 : ℝ) ^ (2 * k) * (80 * (k : ℝ) - 47)) * aLoD)) / scaleS
              = ((ascNatLo 47 40 scaleS (2 * k) : ℝ) / scaleS) * 160 * ((aLoN : ℝ) / aLoD) /
                  ((2 : ℝ) ^ (2 * k) * (80 * k - 47)) := by
                field_simp [hS0.ne', had0.ne', hdenk.ne']
            _ ≤ (ascBinom alphaVal (2 * k) * 160 * (2 : ℝ) ^ ((7 : ℝ) / 40)) /
                  ((2 : ℝ) ^ (2 * k) * (80 * k - 47)) := by
                refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hasc (by norm_num))
                  h2bounds.1 (by norm_num [aLoN, aLoD]) (by positivity [ascBinom_nonneg ha0 (2 * k)])) hdenk.le
  · have hsum_tail_int : IntegrableOn (fun s : ℝ =>
        (∑ k ∈ Finset.Icc 1 12, (2 * ascBinom alphaVal (2 * k)) * s ^ ((2 * k : ℝ) - 1 - alphaVal)) +
          ((80 / 19 : ℝ) * ascBinom alphaVal 25) * s ^ ((24 : ℝ) - alphaVal)) (Set.Ioc (0 : ℝ) (1 / 2)) :=
      hsum_int.add htail_int
    have hle := setIntegral_mono_on hintF hsum_tail_int measurableSet_Ioc hhi_pt
    rw [integral_add hsum_int htail_int, hint_sum_eq, hint_tail_eq] at hle
    refine le_trans hle ?_
    dsimp [p1SumHiN]
    rw [Nat.cast_add, add_div]
    refine add_le_add ?_ ?_
    · push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hdenk : 0 < (2 : ℝ) ^ (2 * k) * (80 * (k : ℝ) - 47) :=
        mul_pos (pow_pos (by norm_num) _) (by linarith)
      have hsub : ((80 * k - 47 : ℕ) : ℝ) = 80 * (k : ℝ) - 47 := by
        have hk1 : 1 ≤ k := hk.1
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      have hdenN : 0 < 2 ^ (2 * k) * (80 * k - 47) * aHiD := by
        have h1 : 0 < 2 ^ (2 * k) := pow_pos (by norm_num) _
        have h2 : 0 < 80 * k - 47 := by omega
        have h3 : 0 < aHiD := by norm_num [aHiD]
        exact mul_pos (mul_pos h1 h2) h3
      have hcdiv := real_le_nat_cdiv (a := ascNatHi 47 40 scaleS (2 * k) * 160 * aHiN) hdenN
      have hasc := ascBinom_le_ascNatHi 47 40 scaleS (by norm_num) (by dsimp [scaleS]; positivity) (2 * k)
      rw [show ((47 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = alphaVal by norm_num [alphaVal]] at hasc
      have had0 : (0 : ℝ) < aHiD := by norm_num [aHiD]
      have hmid : (ascBinom alphaVal (2 * k) * 160 * (2 : ℝ) ^ ((7 : ℝ) / 40)) /
            ((2 : ℝ) ^ (2 * k) * (80 * k - 47)) ≤
          (((ascNatHi 47 40 scaleS (2 * k) : ℝ) * 160 * aHiN) /
            ((2 : ℝ) ^ (2 * k) * (80 * k - 47) * aHiD)) / scaleS := by
        calc (ascBinom alphaVal (2 * k) * 160 * (2 : ℝ) ^ ((7 : ℝ) / 40)) /
              ((2 : ℝ) ^ (2 * k) * (80 * k - 47))
            ≤ (((ascNatHi 47 40 scaleS (2 * k) : ℝ) / scaleS) * 160 * ((aHiN : ℝ) / aHiD)) /
                ((2 : ℝ) ^ (2 * k) * (80 * k - 47)) := by
              refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hasc (by norm_num))
                h2bounds.2 (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (div_nonneg (by positivity) hS0.le) (by norm_num))) hdenk.le
          _ = (((ascNatHi 47 40 scaleS (2 * k) : ℝ) * 160 * aHiN) /
                ((2 : ℝ) ^ (2 * k) * (80 * k - 47) * aHiD)) / scaleS := by
              field_simp [hS0.ne', had0.ne', hdenk.ne']
      refine le_trans hmid (div_le_div_of_nonneg_right ?_ hS0.le)
      have hc1 : (((ascNatHi 47 40 scaleS (2 * k) : ℝ) * 160 * aHiN) /
            ((2 : ℝ) ^ (2 * k) * (80 * k - 47) * aHiD)) =
          ((ascNatHi 47 40 scaleS (2 * k) * 160 * aHiN : ℕ) : ℝ) /
            ((2 ^ (2 * k) * (80 * k - 47) * aHiD : ℕ) : ℝ) := by
        push_cast; rw [hsub]
      rw [hc1]
      exact hcdiv
    · have hdenN : 0 < 19 * 2 ^ 25 * 953 * aHiD := by norm_num [aHiD]
      have hcdiv := real_le_nat_cdiv (a := ascNatHi 47 40 scaleS 25 * 6400 * aHiN) hdenN
      have hasc := ascBinom_le_ascNatHi 47 40 scaleS (by norm_num) (by dsimp [scaleS]; positivity) 25
      rw [show ((47 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) = alphaVal by norm_num [alphaVal]] at hasc
      have had0 : (0 : ℝ) < aHiD := by norm_num [aHiD]
      have hmid : (ascBinom alphaVal 25 * 6400 * (2 : ℝ) ^ ((7 : ℝ) / 40)) / (19 * 2 ^ 25 * 953) ≤
          (((ascNatHi 47 40 scaleS 25 : ℝ) * 6400 * aHiN) /
            ((19 * 2 ^ 25 * 953 : ℝ) * aHiD)) / scaleS := by
        calc (ascBinom alphaVal 25 * 6400 * (2 : ℝ) ^ ((7 : ℝ) / 40)) / (19 * 2 ^ 25 * 953)
            ≤ (((ascNatHi 47 40 scaleS 25 : ℝ) / scaleS) * 6400 * ((aHiN : ℝ) / aHiD)) /
                (19 * 2 ^ 25 * 953) := by
              refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hasc (by norm_num))
                h2bounds.2 (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (div_nonneg (by positivity) hS0.le) (by norm_num))) (by positivity)
          _ = (((ascNatHi 47 40 scaleS 25 : ℝ) * 6400 * aHiN) /
                ((19 * 2 ^ 25 * 953 : ℝ) * aHiD)) / scaleS := by
              field_simp [hS0.ne', had0.ne']
      refine le_trans hmid (div_le_div_of_nonneg_right ?_ hS0.le)
      have hc2 : (((ascNatHi 47 40 scaleS 25 : ℝ) * 6400 * aHiN) / ((19 * 2 ^ 25 * 953 : ℝ) * aHiD)) =
          ((ascNatHi 47 40 scaleS 25 * 6400 * aHiN : ℕ) : ℝ) /
            ((19 * 2 ^ 25 * 953 * aHiD : ℕ) : ℝ) := by
        push_cast; ring
      rw [hc2]
      exact hcdiv

end C47aHardyLittlewoodUB
