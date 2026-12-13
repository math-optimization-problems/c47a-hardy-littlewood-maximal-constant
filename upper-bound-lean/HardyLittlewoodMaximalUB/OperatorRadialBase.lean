module

public import HardyLittlewoodMaximalUB.RadialTailQuad
public import HardyLittlewoodMaximalUB.KernelCertBase


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def tailWeightWDeriv (k m : ℕ) (d w : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * (ascPoch (alphaVal + 1) j * (rVal + w) ^ (-alphaVal - 1 - j)) *
      (ascPoch (alphaVal + k) (m - j) * (d + w) ^ (-alphaVal - k - ((m - j : ℕ) : ℝ)))

lemma tailWeightWDeriv_zero (k : ℕ) (d w : ℝ) :
    tailWeightWDeriv k 0 d w = tailWeight k d w := by
  simp [tailWeightWDeriv, ascPoch, tailWeight]

lemma tailWeightWDeriv_sign (k m : ℕ) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    0 ≤ (-1 : ℝ) ^ m * tailWeightWDeriv k m d w := by
  dsimp only [tailWeightWDeriv]
  rw [← mul_assoc, ← pow_add, show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 0 ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ascPoch (alphaVal + 1) j * (rVal + w) ^ (-alphaVal - 1 - (j : ℝ)) :=
    mul_nonneg (ascPoch_nonneg (by linarith [alphaVal_pos]) j)
      (Real.rpow_nonneg (by linarith [rVal_pos]) _)
  have h3 : 0 ≤ ascPoch (alphaVal + k) (m - j) * (d + w) ^ (-alphaVal - k - ((m - j : ℕ) : ℝ)) :=
    mul_nonneg (ascPoch_nonneg (by linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]) _)
      (Real.rpow_nonneg (by linarith) _)
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma tailWeightWDeriv_hasDerivAt (k m : ℕ) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    HasDerivAt (tailWeightWDeriv k m d) (tailWeightWDeriv k (m + 1) d w) w := by
  let A : ℕ → ℝ → ℝ := fun j u => ascPoch (alphaVal + 1) j * (rVal + u) ^ (-alphaVal - 1 - j)
  let B : ℕ → ℝ → ℝ := fun r u => ascPoch (alphaVal + k) r * (d + u) ^ (-alphaVal - k - r)
  have hA : ∀ j : ℕ, HasDerivAt (A j) (-A (j + 1) w) w := fun j => by
    have hrw : 0 < rVal + w := by linarith [rVal_pos]
    have hd1 := ((hasDerivAt_id' w).const_add rVal).rpow_const (p := -alphaVal - 1 - j) (Or.inl hrw.ne')
    refine (hd1.const_mul (ascPoch (alphaVal + 1) j)).congr_deriv ?_
    dsimp only [A]; rw [ascPoch]
    have hexp : (-alphaVal - 1 - (j : ℝ) - 1) = -alphaVal - 1 - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]; ring
  have hB : ∀ r : ℕ, HasDerivAt (B r) (-B (r + 1) w) w := fun r => by
    have hdw : 0 < d + w := by linarith
    have hd1 := ((hasDerivAt_id' w).const_add d).rpow_const (p := -alphaVal - k - r) (Or.inl hdw.ne')
    refine (hd1.const_mul (ascPoch (alphaVal + k) r)).congr_deriv ?_
    dsimp only [B]; rw [ascPoch]
    have hexp : (-alphaVal - (k : ℝ) - (r : ℝ) - 1) = -alphaVal - k - ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]; ring
  have hd_each : ∀ j ∈ Finset.range (m + 1),
      HasDerivAt (fun u => (m.choose j : ℝ) * A j u * B (m - j) u)
        (-((m.choose j : ℝ) * A (j + 1) w * B (m - j) w +
           (m.choose j : ℝ) * A j w * B (m - j + 1) w)) w := fun j _ =>
    (((hA j).const_mul (m.choose j : ℝ)).mul (hB (m - j))).congr_deriv (by ring)
  have hsum : HasDerivAt (fun u => ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j u * B (m - j) u)
      (-(∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A (j + 1) w * B (m - j) w +
         ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j w * B (m - j + 1) w)) w :=
    (HasDerivAt.fun_sum hd_each).congr_deriv (by simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib])
  refine (hsum.const_mul ((-1 : ℝ) ^ m)).congr_deriv ?_
  dsimp only [tailWeightWDeriv]
  have hcomb : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A (j + 1) w * B (m - j) w) +
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j w * B (m - j + 1) w) =
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * A j w * B (m + 1 - j) w := by
    have hs1 : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A (j + 1) w * B (m - j) w) =
        ∑ r ∈ Finset.Ico 1 (m + 2), (m.choose (r - 1) : ℝ) * A r w * B (m + 1 - r) w :=
      Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h => by omega)
        (fun r hr => ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega),
          by rw [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [Finset.mem_range] at hj; simp only [Nat.add_sub_cancel]; rw [show m + 1 - (j + 1) = m - j by omega])
    have hr1 : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hr2 : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hr3 : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hs1, hr1, hr2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.choose_zero_right]
    simp only [Nat.cast_one, one_mul, Nat.sub_zero]
    rw [hr3, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.choose_self, show m + 1 - 1 = m by omega, Nat.choose_self, Nat.sub_self]
    simp only [Nat.cast_one, one_mul]
    have heq2 : (∑ j ∈ Finset.Ico 1 (m + 1), (m.choose j : ℝ) * A j w * B (m - j + 1) w) =
        ∑ j ∈ Finset.Ico 1 (m + 1), (m.choose j : ℝ) * A j w * B (m + 1 - j) w :=
      Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Ico] at hj; rw [show m - j + 1 = m + 1 - j by omega]
    rw [heq2]
    have hpas : ∑ j ∈ Finset.Ico 1 (m + 1),
          ((m.choose (j - 1) : ℝ) * A j w * B (m + 1 - j) w + (m.choose j : ℝ) * A j w * B (m + 1 - j) w) =
        ∑ j ∈ Finset.Ico 1 (m + 1), ((m + 1).choose j : ℝ) * A j w * B (m + 1 - j) w :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_Ico] at hj
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [Nat.succ_sub_one, Nat.choose_succ_succ m r]; push_cast; ring
    rw [Finset.sum_add_distrib] at hpas
    dsimp only [A, B] at *
    linarith [hpas]
  rw [mul_neg, ← show _ = ∑ j ∈ Finset.range (m + 2), _ from hcomb, pow_succ]; ring

lemma tailWeightWDeriv_one_eq (k : ℕ) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    tailWeightWDeriv k 1 d w =
      -tailWeight k d w * ((alphaVal + 1) / (rVal + w) + (alphaVal + k) / (d + w)) := by
  have hrw : 0 < rVal + w := by linarith [rVal_pos]
  have hdw : 0 < d + w := by linarith
  dsimp only [tailWeightWDeriv, tailWeight]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_zero,
    Nat.cast_one, sub_zero, pow_one, one_mul, ascPoch]
  have h1 : (rVal + w) ^ (-alphaVal - 1 - 1) = (rVal + w) ^ (-alphaVal - 1) / (rVal + w) := by
    rw [Real.rpow_sub hrw, Real.rpow_one]
  have h2 : (d + w) ^ (-alphaVal - (k : ℝ) - 1) = (d + w) ^ (-alphaVal - k) / (d + w) := by
    rw [Real.rpow_sub hdw, Real.rpow_one]
  rw [h1, h2]; ring

lemma tailWeight_split (k : ℕ) {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) :
    (∫ w in Set.Ioi (0 : ℝ), tailWeight k d w) =
      (∫ w in (0 : ℝ)..M, tailWeight k d w) + ∫ w in Set.Ioi M, tailWeight k d w := by
  have hint := tailWeight_integrable (k := k) hd
  rw [← Set.Ioc_union_Ioi_eq_Ioi hM, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hM)),
    ← intervalIntegral.integral_of_le hM]

lemma tailWeight_remainder_le (k : ℕ) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    0 ≤ ∫ w in Set.Ioi M, tailWeight k d w ∧
      ∫ w in Set.Ioi M, tailWeight k d w ≤ (2 * alphaVal + k)⁻¹ * M ^ (-2 * alphaVal - k) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun w hw => mul_nonneg
    (Real.rpow_nonneg (by linarith [rVal_pos, lt_trans hM hw]) _)
    (Real.rpow_nonneg (by linarith [lt_trans hM hw]) _), ?_⟩
  have he : (-1 - 2 * alphaVal - (k : ℝ) : ℝ) < -1 := by
    linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]
  have hmono := setIntegral_mono_on ((tailWeight_integrable (k := k) hd).mono_set (Set.Ioi_subset_Ioi hM.le))
    (integrableOn_Ioi_rpow_of_lt he hM) measurableSet_Ioi fun w hw => by
      have hw0 : 0 < w := lt_trans hM hw
      dsimp only [tailWeight]
      calc (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal - (k : ℝ))
          ≤ w ^ (-alphaVal - 1) * w ^ (-alphaVal - (k : ℝ)) := mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hw0 (by linarith [rVal_pos]) (by linarith [alphaVal_pos]))
            (Real.rpow_le_rpow_of_nonpos hw0 (by linarith) (by linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]))
            (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hw0.le _)
        _ = w ^ (-1 - 2 * alphaVal - (k : ℝ)) := by rw [← Real.rpow_add hw0]; congr 1; ring
  have heval := integral_Ioi_rpow_of_lt he hM
  rw [heval] at hmono
  have h2ak : 2 * alphaVal + (k : ℝ) ≠ 0 := by linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]
  have heq : -M ^ (-1 - 2 * alphaVal - (k : ℝ) + 1) / (-1 - 2 * alphaVal - (k : ℝ) + 1) =
      (2 * alphaVal + k)⁻¹ * M ^ (-2 * alphaVal - k) := by
    rw [show (-1 - 2 * alphaVal - (k : ℝ) + 1 : ℝ) = -(2 * alphaVal + k) by ring,
      show (-2 * alphaVal - (k : ℝ) : ℝ) = -(2 * alphaVal + k) by ring]
    field_simp [h2ak]
  linarith [hmono, heq]

lemma tailWeight_subinterval_cm4 (k : ℕ) {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / 2 * (tailWeight k d a + tailWeight k d b) -
        (b - a) ^ 2 / 12 * (tailWeightWDeriv k 1 d b - tailWeightWDeriv k 1 d a) ≤
      ∫ w in a..b, tailWeight k d w ∧
    ∫ w in a..b, tailWeight k d w ≤
      (b - a) / 6 * (tailWeight k d a + 4 * tailWeight k d ((a + b) / 2) + tailWeight k d b) := by
  have hc4 : ContinuousOn (tailWeightWDeriv k 4 d) (Set.uIcc a b) := fun w hw =>
    (tailWeightWDeriv_hasDerivAt k 4 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))).continuousAt.continuousWithinAt
  have hnn : ∀ w ∈ Set.uIcc a b, 0 ≤ tailWeightWDeriv k 4 d w := fun w hw => by
    have h4 := tailWeightWDeriv_sign k 4 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
    norm_num at h4; exact h4
  have hd01 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWeight k d) (tailWeightWDeriv k 1 d w) w := fun w hw => by
    convert tailWeightWDeriv_hasDerivAt k 0 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1)) using 1
    ext u; exact (tailWeightWDeriv_zero k d u).symm
  have hd12 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWeightWDeriv k 1 d) (tailWeightWDeriv k 2 d w) w := fun w hw =>
    tailWeightWDeriv_hasDerivAt k 1 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
  have hd23 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWeightWDeriv k 2 d) (tailWeightWDeriv k 3 d w) w := fun w hw =>
    tailWeightWDeriv_hasDerivAt k 2 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
  have hd34 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWeightWDeriv k 3 d) (tailWeightWDeriv k 4 d w) w := fun w hw =>
    tailWeightWDeriv_hasDerivAt k 3 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
  exact ⟨cm_ctrap_le hab hd01 hd12 hd23 hd34 hc4 hnn, cm_le_simpson hab hd01 hd12 hd23 hd34 hc4 hnn⟩

lemma tailIntegral_taylor3_lower {d₀ d : ℝ} (_hd₀ : 0 < d₀) (hd : 0 < d) (hd2 : d < 2 * d₀) :
    tailDeriv 0 d₀ + tailDeriv 1 d₀ * (d - d₀) + tailDeriv 2 d₀ / 2 * (d - d₀) ^ 2 +
        tailDeriv 3 d₀ / 6 * (d - d₀) ^ 3 ≤ tailIntegral d := by
  let δ : ℝ := |d - d₀|
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδlt : δ < d₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpos : ∀ x ∈ Set.Icc (d₀ - δ) (d₀ + δ), 0 < x := fun x hx => by linarith [hx.1, hδlt]
  have hmem : d ∈ Set.Icc (d₀ - δ) (d₀ + δ) := ⟨by dsimp [δ]; linarith [neg_le_abs (d - d₀)],
    by dsimp [δ]; linarith [le_abs_self (d - d₀)]⟩
  have hf4 : ∀ x ∈ Set.Icc (d₀ - δ) (d₀ + δ), 0 ≤ tailDeriv 4 x ∧ tailDeriv 4 x ≤ tailDeriv 4 (d₀ - δ) :=
    fun x hx => by
      have hnn := tailDeriv_sign 4 (hpos x hx)
      have hnn0 := tailDeriv_sign 4 (by linarith : 0 < d₀ - δ)
      have hanti := tailDeriv_antitone_abs (k := 4) (by linarith : 0 < d₀ - δ) hx.1
      norm_num at hnn hnn0 hanti
      exact ⟨hnn, hanti⟩
  have htb := (taylor4_bounds hδ0
    (fun x hx => tailDeriv_hasDerivAt 0 (hpos x hx))
    (fun x hx => tailDeriv_hasDerivAt 1 (hpos x hx))
    (fun x hx => tailDeriv_hasDerivAt 2 (hpos x hx))
    (fun x hx => tailDeriv_hasDerivAt 3 (hpos x hx))
    hf4 d hmem).1
  rw [tailDeriv_zero, tailDeriv_zero] at htb
  rw [tailDeriv_zero]
  norm_num at htb
  linarith

lemma extLine_ge_subinterval {x y yCut : ℝ} (_hx : 0 < x) (hy : 0 < y) (hxy : rVal < x + y)
    (hyc : y ≤ yCut) (hcr : yCut ≤ rVal) :
    (∫ z in yCut..rVal, extPosIntegrand x y z - extNegIntegrand x y z) ≤ extLineIntegral x y := by
  by_cases hyR : y < rVal
  · unfold extLineIntegral
    rw [ite_eq_left hyR]
    have hf_cont : ContinuousOn (fun z => extPosIntegrand x y z - extNegIntegrand x y z) (Set.Icc y rVal) := by
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
      have h1 : 0 < x + y - z := by linarith [hz.2]
      have h2 : 0 < x - y + z := by linarith [hz.1]
      exact ((continuousAt_id.rpow_const (Or.inl hz0.ne')).mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1.ne'))).sub
        ((continuousAt_id.rpow_const (Or.inl hz0.ne')).mul
          ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h2.ne'))) |>.continuousWithinAt
    have hi1 : IntervalIntegrable (fun z => extPosIntegrand x y z - extNegIntegrand x y z) volume y yCut :=
      (hf_cont.mono (Set.Icc_subset_Icc_right hcr)).intervalIntegrable_of_Icc hyc
    have hi2 : IntervalIntegrable (fun z => extPosIntegrand x y z - extNegIntegrand x y z) volume yCut rVal :=
      (hf_cont.mono (Set.Icc_subset_Icc_left hyc)).intervalIntegrable_of_Icc hcr
    have hEq : (∫ z in y..rVal, z ^ (-alphaVal - 1) * ((x + y - z) ^ (-alphaVal) - (x - y + z) ^ (-alphaVal))) =
        (∫ z in y..yCut, extPosIntegrand x y z - extNegIntegrand x y z) +
        (∫ z in yCut..rVal, extPosIntegrand x y z - extNegIntegrand x y z) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      refine intervalIntegral.integral_congr fun z _ => by dsimp [extPosIntegrand, extNegIntegrand]; ring
    rw [hEq]
    have hnn : 0 ≤ ∫ z in y..yCut, extPosIntegrand x y z - extNegIntegrand x y z := by
      refine intervalIntegral.integral_nonneg hyc fun z hz => ?_
      dsimp only [extPosIntegrand, extNegIntegrand]
      have hz0 : 0 < z := lt_of_lt_of_le hy hz.1
      have h1 : 0 < x + y - z := by linarith [hz.2, hcr]
      have hle : (x - y + z) ^ (-alphaVal) ≤ (x + y - z) ^ (-alphaVal) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith [hz.1]) (by linarith [alphaVal_pos])
      have hzn := Real.rpow_nonneg hz0.le (-alphaVal - 1)
      nlinarith
    linarith
  · have hyr_eq : y = rVal := le_antisymm (le_trans hyc hcr) (not_lt.mp hyR)
    have hcr_eq : yCut = rVal := le_antisymm hcr (hyr_eq ▸ hyc)
    unfold extLineIntegral
    rw [ite_eq_right hyR, hcr_eq, intervalIntegral.integral_same]

end C47aHardyLittlewoodUB
