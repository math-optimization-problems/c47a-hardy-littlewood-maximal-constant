module

public import HardyLittlewoodMaximalUB.RadialQuad


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

def ascPoch (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ascPoch a k * (a + k)

lemma ascPoch_nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ k : ℕ, 0 ≤ ascPoch a k
  | 0 => by simp [ascPoch]
  | k + 1 => mul_nonneg (ascPoch_nonneg ha k) (by linarith [Nat.cast_nonneg (α := ℝ) k])

noncomputable def tailWeight (k : ℕ) (d w : ℝ) : ℝ :=
  (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal - k)

lemma tailWeight_integrable {k : ℕ} {d : ℝ} (hd : 0 < d) :
    IntegrableOn (tailWeight k d) (Set.Ioi (0 : ℝ)) := by
  let m : ℝ := min rVal d
  have hm : 0 < m := lt_min rVal_pos hd
  have he : -1 - 2 * alphaVal - (k : ℝ) < -1 := by
    have := alphaVal_pos
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine (integrability_Ioi_rpow_shift hm he).mono' ?_ ?_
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
    rw [tailWeight, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _))]
    calc (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal - (k : ℝ))
        ≤ (m + w) ^ (-alphaVal - 1) * (m + w) ^ (-alphaVal - (k : ℝ)) :=
          mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_left rVal d])
              (by linarith [alphaVal_pos]))
            (Real.rpow_le_rpow_of_nonpos hmw (by dsimp [m]; linarith [min_le_right rVal d])
              (by linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]))
            (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg hmw.le _)
      _ = (m + w) ^ (-1 - 2 * alphaVal - (k : ℝ)) := by rw [← Real.rpow_add hmw]; congr 1; ring

noncomputable def tailDeriv (k : ℕ) (d : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * ascPoch alphaVal k * ∫ w in Set.Ioi (0 : ℝ), tailWeight k d w

lemma tailDeriv_zero (d : ℝ) : tailDeriv 0 d = tailIntegral d := by
  simp [tailDeriv, ascPoch, tailWeight, tailIntegral]

lemma tailDeriv_hasDerivAt (k : ℕ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (tailDeriv k) (tailDeriv (k + 1) d) d := by
  have hhalf : 0 < d / 2 := half_pos hd
  have hball : Metric.ball d (d / 2) ∈ 𝓝 d := Metric.ball_mem_nhds d hhalf
  let F : ℝ → ℝ → ℝ := fun u w => tailWeight k u w
  let F' : ℝ → ℝ → ℝ := fun u w => -(alphaVal + k) * tailWeight (k + 1) u w
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmem_pos : ∀ u ∈ Metric.ball d (d / 2), d / 2 < u := fun u hu => by
    rw [Metric.mem_ball, Real.dist_eq] at hu; linarith [(abs_lt.mp hu).1]
  have hF_meas : ∀ᶠ u in 𝓝 d, AEStronglyMeasurable (F u) μ :=
    Eventually.mono hball fun u hu => (tailWeight_integrable (lt_trans hhalf (hmem_pos u hu))).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂μ, ∀ u ∈ Metric.ball d (d / 2),
      ‖F' u w‖ ≤ (alphaVal + k) * tailWeight (k + 1) (d / 2) w := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw u hu => ?_
    have hw0 : 0 < w := hw
    have hu_gt : d / 2 < u := hmem_pos u hu
    have hhw : 0 < d / 2 + w := by linarith
    have huw : 0 < u + w := by linarith
    have hrw : 0 < rVal + w := by linarith [rVal_pos]
    have hak : 0 ≤ alphaVal + k := by linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]
    dsimp only [F', tailWeight]
    rw [neg_mul, norm_neg, Real.norm_of_nonneg (mul_nonneg hak (mul_nonneg (Real.rpow_nonneg hrw.le _) (Real.rpow_nonneg huw.le _)))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hhw (by linarith) ?_) (Real.rpow_nonneg hrw.le _)) hak
    push_cast; linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k]
  have h_diff : ∀ᵐ w ∂μ, ∀ u ∈ Metric.ball d (d / 2), HasDerivAt (fun x => F x w) (F' u w) u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw u hu => ?_
    have hw0 : 0 < w := hw; have hu_gt : d / 2 < u := hmem_pos u hu; have huw : 0 < u + w := by linarith
    refine (((((hasDerivAt_id' u).add_const w).rpow_const (p := -alphaVal - k) (Or.inl huw.ne')).const_mul ((rVal + w) ^ (-alphaVal - 1)))).congr_deriv ?_
    dsimp only [F', tailWeight]
    rw [show (-alphaVal - (k : ℝ) - 1) = -alphaVal - ((k + 1 : ℕ) : ℝ) by push_cast; ring]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas (tailWeight_integrable hd)
    ((tailWeight_integrable hd).const_mul (-(alphaVal + k))).aestronglyMeasurable
    h_bound ((tailWeight_integrable hhalf).const_mul _) h_diff).2
  refine (hmain.const_mul ((-1 : ℝ) ^ k * ascPoch alphaVal k)).congr_deriv ?_
  dsimp only [F', tailDeriv]; rw [integral_const_mul, pow_succ, ascPoch]; ring

lemma tailDeriv_sign (k : ℕ) {d : ℝ} (hd : 0 < d) : 0 ≤ (-1 : ℝ) ^ k * tailDeriv k d := by
  dsimp only [tailDeriv]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq,
    one_pow, one_mul]
  refine mul_nonneg (ascPoch_nonneg alphaVal_pos.le k) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun w hw => ?_
  have hw0 : 0 < w := hw
  exact mul_nonneg (Real.rpow_nonneg (by linarith [rVal_pos]) _)
    (Real.rpow_nonneg (by linarith) _)

lemma tailDeriv_antitone_abs {k : ℕ} {d1 d2 : ℝ} (hd1 : 0 < d1) (h12 : d1 ≤ d2) :
    (-1 : ℝ) ^ k * tailDeriv k d2 ≤ (-1 : ℝ) ^ k * tailDeriv k d1 := by
  have hd2 : 0 < d2 := lt_of_lt_of_le hd1 h12
  dsimp only [tailDeriv]
  have hsq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ascPoch alphaVal k) = ascPoch alphaVal k := by
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ascPoch alphaVal k)
        = ((-1 : ℝ) ^ k) ^ 2 * ascPoch alphaVal k := by ring
      _ = ((-1 : ℝ) ^ 2) ^ k * ascPoch alphaVal k := by rw [← pow_mul, mul_comm k 2, pow_mul]
      _ = ascPoch alphaVal k := by norm_num
  rw [← mul_assoc, hsq, ← mul_assoc, hsq]
  refine mul_le_mul_of_nonneg_left ?_ (ascPoch_nonneg alphaVal_pos.le k)
  refine setIntegral_mono_on (tailWeight_integrable hd2) (tailWeight_integrable hd1)
    measurableSet_Ioi fun w hw => ?_
  have hw0 : 0 < w := hw
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [rVal_pos]) _)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    (by linarith [alphaVal_pos, Nat.cast_nonneg (α := ℝ) k])

noncomputable def tailWDeriv (m : ℕ) (d w : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * (ascPoch (alphaVal + 1) j * (rVal + w) ^ (-alphaVal - 1 - j)) *
      (ascPoch alphaVal (m - j) * (d + w) ^ (-alphaVal - ((m - j : ℕ) : ℝ)))

lemma tailWDeriv_zero (d w : ℝ) : tailWDeriv 0 d w = tailWeight 0 d w := by
  simp [tailWDeriv, ascPoch, tailWeight]

lemma tailWDeriv_sign (m : ℕ) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    0 ≤ (-1 : ℝ) ^ m * tailWDeriv m d w := by
  dsimp only [tailWDeriv]
  rw [← mul_assoc, ← pow_add, show m + m = 2 * m by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 0 ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ascPoch (alphaVal + 1) j * (rVal + w) ^ (-alphaVal - 1 - (j : ℝ)) :=
    mul_nonneg (ascPoch_nonneg (by linarith [alphaVal_pos]) j)
      (Real.rpow_nonneg (by linarith [rVal_pos]) _)
  have h3 : 0 ≤ ascPoch alphaVal (m - j) * (d + w) ^ (-alphaVal - ((m - j : ℕ) : ℝ)) :=
    mul_nonneg (ascPoch_nonneg alphaVal_pos.le _) (Real.rpow_nonneg (by linarith) _)
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma tailWDeriv_hasDerivAt (m : ℕ) {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    HasDerivAt (tailWDeriv m d) (tailWDeriv (m + 1) d w) w := by
  let A : ℕ → ℝ → ℝ := fun j u => ascPoch (alphaVal + 1) j * (rVal + u) ^ (-alphaVal - 1 - j)
  let B : ℕ → ℝ → ℝ := fun k u => ascPoch alphaVal k * (d + u) ^ (-alphaVal - k)
  have hA : ∀ j : ℕ, HasDerivAt (A j) (-A (j + 1) w) w := fun j => by
    have hrw : 0 < rVal + w := by linarith [rVal_pos]
    have hd1 := ((hasDerivAt_id' w).const_add rVal).rpow_const (p := -alphaVal - 1 - j) (Or.inl hrw.ne')
    refine (hd1.const_mul (ascPoch (alphaVal + 1) j)).congr_deriv ?_
    dsimp only [A]; rw [ascPoch]
    have hexp : (-alphaVal - 1 - (j : ℝ) - 1) = -alphaVal - 1 - ((j + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp]; ring
  have hB : ∀ k : ℕ, HasDerivAt (B k) (-B (k + 1) w) w := fun k => by
    have hdw : 0 < d + w := by linarith
    have hd1 := ((hasDerivAt_id' w).const_add d).rpow_const (p := -alphaVal - k) (Or.inl hdw.ne')
    refine (hd1.const_mul (ascPoch alphaVal k)).congr_deriv ?_
    dsimp only [B]; rw [ascPoch]
    have hexp : (-alphaVal - (k : ℝ) - 1) = -alphaVal - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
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
  dsimp only [tailWDeriv]
  have hcomb : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A (j + 1) w * B (m - j) w) +
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j w * B (m - j + 1) w) =
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * A j w * B (m + 1 - j) w := by
    have hs1 : (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A (j + 1) w * B (m - j) w) =
        ∑ k ∈ Finset.Ico 1 (m + 2), (m.choose (k - 1) : ℝ) * A k w * B (m + 1 - k) w :=
      Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
          by rw [Finset.mem_Ico] at hk; omega⟩)
        (fun j hj => by rw [Finset.mem_range] at hj; simp only [Nat.add_sub_cancel]; rw [show m + 1 - (j + 1) = m - j by omega])
    have hr1 : Finset.range (m + 2) = insert 0 (Finset.Ico 1 (m + 2)) := by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hr2 : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hr3 : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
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
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [Nat.succ_sub_one, Nat.choose_succ_succ m k]; push_cast; ring
    rw [Finset.sum_add_distrib] at hpas
    dsimp only [A, B] at *
    linarith [hpas]
  rw [mul_neg, ← show _ = ∑ j ∈ Finset.range (m + 2), _ from hcomb, pow_succ]; ring

lemma tailIntegral_split {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) :
    tailIntegral d = (∫ w in (0 : ℝ)..M, tailWeight 0 d w) + ∫ w in Set.Ioi M, tailWeight 0 d w := by
  have hint := tailWeight_integrable (k := 0) hd
  rw [tailIntegral, show (fun w : ℝ => (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal)) =
      tailWeight 0 d from funext fun w => by simp [tailWeight],
    ← Set.Ioc_union_Ioi_eq_Ioi hM, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hM)),
    ← intervalIntegral.integral_of_le hM]

lemma tail_remainder_le {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    0 ≤ ∫ w in Set.Ioi M, tailWeight 0 d w ∧
      ∫ w in Set.Ioi M, tailWeight 0 d w ≤ (2 * alphaVal)⁻¹ * M ^ (-2 * alphaVal) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun w hw => mul_nonneg
    (Real.rpow_nonneg (by linarith [rVal_pos, lt_trans hM hw]) _)
    (Real.rpow_nonneg (by linarith [lt_trans hM hw]) _), ?_⟩
  have he : (-1 - 2 * alphaVal : ℝ) < -1 := by linarith [alphaVal_pos]
  have hmono := setIntegral_mono_on ((tailWeight_integrable (k := 0) hd).mono_set (Set.Ioi_subset_Ioi hM.le))
    (integrableOn_Ioi_rpow_of_lt he hM) measurableSet_Ioi fun w hw => by
      have hw0 : 0 < w := lt_trans hM hw
      dsimp only [tailWeight]; simp only [Nat.cast_zero, sub_zero]
      calc (rVal + w) ^ (-alphaVal - 1) * (d + w) ^ (-alphaVal)
          ≤ w ^ (-alphaVal - 1) * w ^ (-alphaVal) := mul_le_mul
            (Real.rpow_le_rpow_of_nonpos hw0 (by linarith [rVal_pos]) (by linarith [alphaVal_pos]))
            (Real.rpow_le_rpow_of_nonpos hw0 (by linarith) (by linarith [alphaVal_pos]))
            (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hw0.le _)
        _ = w ^ (-1 - 2 * alphaVal) := by rw [← Real.rpow_add hw0]; congr 1; ring
  have heval := integral_Ioi_rpow_of_lt he hM
  rw [heval] at hmono
  have heq : -M ^ (-1 - 2 * alphaVal + 1) / (-1 - 2 * alphaVal + 1) = (2 * alphaVal)⁻¹ * M ^ (-2 * alphaVal) := by
    have h2a : alphaVal ≠ 0 := alphaVal_pos.ne'
    rw [show (-1 - 2 * alphaVal + 1 : ℝ) = -2 * alphaVal by ring]; field_simp [h2a]
  linarith [hmono, heq]

lemma tail_subinterval_cm4 {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) / 2 * (tailWeight 0 d a + tailWeight 0 d b) -
        (b - a) ^ 2 / 12 * (tailWDeriv 1 d b - tailWDeriv 1 d a) ≤
      ∫ w in a..b, tailWeight 0 d w ∧
    ∫ w in a..b, tailWeight 0 d w ≤
      (b - a) / 6 * (tailWeight 0 d a + 4 * tailWeight 0 d ((a + b) / 2) + tailWeight 0 d b) := by
  have hc4 : ContinuousOn (tailWDeriv 4 d) (Set.uIcc a b) := fun w hw =>
    (tailWDeriv_hasDerivAt 4 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))).continuousAt.continuousWithinAt
  have hnn : ∀ w ∈ Set.uIcc a b, 0 ≤ tailWDeriv 4 d w := fun w hw => by
    have h4 := tailWDeriv_sign 4 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
    norm_num at h4; exact h4
  have hd01 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWeight 0 d) (tailWDeriv 1 d w) w := fun w hw => by
    convert tailWDeriv_hasDerivAt 0 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1)) using 1
    ext u; exact (tailWDeriv_zero d u).symm
  have hd12 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWDeriv 1 d) (tailWDeriv 2 d w) w := fun w hw =>
    tailWDeriv_hasDerivAt 1 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
  have hd23 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWDeriv 2 d) (tailWDeriv 3 d w) w := fun w hw =>
    tailWDeriv_hasDerivAt 2 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
  have hd34 : ∀ w ∈ Set.uIcc a b, HasDerivAt (tailWDeriv 3 d) (tailWDeriv 4 d w) w := fun w hw =>
    tailWDeriv_hasDerivAt 3 hd (le_trans ha ((Set.uIcc_of_le hab ▸ hw).1))
  exact ⟨cm_ctrap_le hab hd01 hd12 hd23 hd34 hc4 hnn, cm_le_simpson hab hd01 hd12 hd23 hd34 hc4 hnn⟩

lemma extLine_antitone {x1 x2 y1 y2 : ℝ} (hx1 : 0 < x1) (hx12 : x1 ≤ x2)
    (hy1 : 0 < y1) (hy12 : y1 ≤ y2) (hxy1 : rVal < x1 + y1) :
    extLineIntegral x2 y2 ≤ extLineIntegral x1 y1 := by
  let f : ℝ → ℝ → ℝ → ℝ := fun x y z => z ^ (-alphaVal - 1) * ((x + y - z) ^ (-alphaVal) - (x - y + z) ^ (-alphaVal))
  have hf_nn : ∀ {x y z : ℝ}, 0 < x → 0 < y → rVal < x + y → y ≤ z → z ≤ rVal → 0 ≤ f x y z :=
    fun {_ y z} _ hy hxy hyz hzr => mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hy hyz).le _)
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith [alphaVal_pos])))
  have hf_cont : ∀ {x y : ℝ}, 0 < x → 0 < y → rVal < x + y → y ≤ rVal → ContinuousOn (f x y) (Set.Icc y rVal) :=
    fun {x y} _ hy hxy _ z hz =>
      ((continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le hy hz.1).ne')).mul
        (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by linarith [hz.2] : 0 < x + y - z).ne')).sub
         ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by linarith [hz.1] : 0 < x - y + z).ne')))).continuousWithinAt
  have hx_step : ∀ {x a b y : ℝ}, 0 < x → a ≤ b → x ≤ a → 0 < y → rVal < x + y → extLineIntegral b y ≤ extLineIntegral a y := by
    intro x a b y hx hab hxa hy hxy
    have ha : 0 < a := lt_of_lt_of_le hx hxa; have hb : 0 < b := lt_of_lt_of_le ha hab
    have hay : rVal < a + y := by linarith
    have hby : rVal < b + y := by linarith
    dsimp only [extLineIntegral]; split_ifs with hyR
    · refine intervalIntegral.integral_mono_on hyR.le
        (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hyR.le]; exact hf_cont hb hy hby hyR.le))
        (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hyR.le]; exact hf_cont ha hy hay hyR.le)) fun z hz => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (lt_of_lt_of_le hy hz.1).le _)
      let g : ℝ → ℝ := fun u => u ^ (-alphaVal) - (u + 2 * (z - y)) ^ (-alphaVal)
      let g' : ℝ → ℝ := fun u => -alphaVal * (u ^ (-alphaVal - 1) - (u + 2 * (z - y)) ^ (-alphaVal - 1))
      have hg_deriv : ∀ u ∈ Set.Icc (a + y - z) (b + y - z), HasDerivAt g (g' u) u := fun u hu =>
        (((hasDerivAt_id' u).rpow_const (p := -alphaVal) (Or.inl (by linarith [hu.1, hz.2] : 0 < u).ne')).sub
          (((hasDerivAt_id' u).add_const (2 * (z - y))).rpow_const (p := -alphaVal)
            (Or.inl (by linarith [hu.1, hz.1, hz.2] : 0 < u + 2 * (z - y)).ne'))).congr_deriv (by dsimp [g']; ring)
      have hanti : AntitoneOn g (Set.Icc (a + y - z) (b + y - z)) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc _ _)
          (fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hg_deriv u (interior_subset hu)).hasDerivWithinAt)
          (fun u hu => by
            have hu1 : a + y - z ≤ u := (interior_subset hu).1
            have hu_pos : 0 < u := by linarith [hu1, hay, hz.2]
            have hd : 0 ≤ u ^ (-alphaVal - 1) - (u + 2 * (z - y)) ^ (-alphaVal - 1) :=
              sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hu_pos (by linarith [hz.1]) (by linarith [alphaVal_pos]))
            dsimp only [g']; nlinarith [alphaVal_pos])
      convert hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith) using 2 <;> ring
    · exact le_rfl
  have hx2 : 0 < x2 := lt_of_lt_of_le hx1 hx12
  have h1 := hx_step hx1 hx12 le_rfl hy1 hxy1
  have hy_step : extLineIntegral x2 y2 ≤ extLineIntegral x2 y1 := by
    have hxy21 : rVal < x2 + y1 := by linarith
    have hxy22 : rVal < x2 + y2 := by linarith
    dsimp only [extLineIntegral]; by_cases hy1R : y1 < rVal
    · simp only [hy1R, ↓reduceIte]; by_cases hy2R : y2 < rVal
      · simp only [hy2R, ↓reduceIte]
        have hi2 : IntervalIntegrable (f x2 y2) volume y2 rVal := ContinuousOn.intervalIntegrable
          (by rw [Set.uIcc_of_le hy2R.le]; exact hf_cont hx2 (lt_of_lt_of_le hy1 hy12) hxy22 hy2R.le)
        have hi1a : IntervalIntegrable (f x2 y1) volume y1 y2 := ContinuousOn.intervalIntegrable
          (by rw [Set.uIcc_of_le hy12]; exact (hf_cont hx2 hy1 hxy21 hy1R.le).mono (Set.Icc_subset_Icc_right hy2R.le))
        have hi1b : IntervalIntegrable (f x2 y1) volume y2 rVal := ContinuousOn.intervalIntegrable
          (by rw [Set.uIcc_of_le hy2R.le]; exact (hf_cont hx2 hy1 hxy21 hy1R.le).mono (Set.Icc_subset_Icc_left hy12))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1a hi1b
        have hpiece : 0 ≤ ∫ z in y1..y2, f x2 y1 z :=
          intervalIntegral.integral_nonneg hy12 fun z hz => hf_nn hx2 hy1 hxy21 hz.1 (le_trans hz.2 hy2R.le)
        have hmono : ∫ z in y2..rVal, f x2 y2 z ≤ ∫ z in y2..rVal, f x2 y1 z :=
          intervalIntegral.integral_mono_on hy2R.le hi2 hi1b fun z hz => mul_le_mul_of_nonneg_left
            (sub_le_sub (Real.rpow_le_rpow_of_nonpos (by linarith [hz.2]) (by linarith) (by linarith [alphaVal_pos]))
              (Real.rpow_le_rpow_of_nonpos (by linarith [hz.1]) (by linarith) (by linarith [alphaVal_pos])))
            (Real.rpow_nonneg (lt_of_lt_of_le (lt_of_lt_of_le hy1 hy12) hz.1).le _)
        linarith
      · simp only [hy2R, ↓reduceIte]
        exact intervalIntegral.integral_nonneg hy1R.le fun z hz => hf_nn hx2 hy1 hxy21 hz.1 hz.2
    · simp only [hy1R, (by linarith : ¬y2 < rVal), ↓reduceIte]; exact le_rfl
  exact le_trans hy_step h1

noncomputable def extPosIntegrand (x y z : ℝ) : ℝ :=
  z ^ (-alphaVal - 1) * (x + y - z) ^ (-alphaVal)

noncomputable def extNegIntegrand (x y z : ℝ) : ℝ :=
  z ^ (-alphaVal - 1) * (x - y + z) ^ (-alphaVal)

private lemma logProdPow_conv {c1 c2 s1 s2 e1 e2 a b : ℝ} (hs1 : s1 ^ 2 = 1) (hs2 : s2 ^ 2 = 1)
    (he1 : e1 ≤ 0) (he2 : e2 ≤ 0) (hab : a ≤ b)
    (hp1 : ∀ z ∈ Set.uIcc a b, 0 < c1 + s1 * z)
    (hp2 : ∀ z ∈ Set.uIcc a b, 0 < c2 + s2 * z) :
    (b - a) * (((a + b) / 2 |> fun m => (c1 + s1 * m) ^ e1 * (c2 + s2 * m) ^ e2)) ≤
      (∫ z in a..b, (c1 + s1 * z) ^ e1 * (c2 + s2 * z) ^ e2) ∧
    (∫ z in a..b, (c1 + s1 * z) ^ e1 * (c2 + s2 * z) ^ e2) ≤
      (b - a) / 2 * ((c1 + s1 * a) ^ e1 * (c2 + s2 * a) ^ e2 +
        (c1 + s1 * b) ^ e1 * (c2 + s2 * b) ^ e2) := by
  let f : ℝ → ℝ := fun z => (c1 + s1 * z) ^ e1 * (c2 + s2 * z) ^ e2
  let u : ℝ → ℝ := fun z => e1 * s1 / (c1 + s1 * z) + e2 * s2 / (c2 + s2 * z)
  let u' : ℝ → ℝ := fun z => -(e1 * s1 ^ 2) / (c1 + s1 * z) ^ 2 - (e2 * s2 ^ 2) / (c2 + s2 * z) ^ 2
  let f' : ℝ → ℝ := fun z => u z * f z
  let f'' : ℝ → ℝ := fun z => (u' z + u z ^ 2) * f z
  have l1 : ∀ z : ℝ, HasDerivAt (fun t => c1 + s1 * t) s1 z := fun z => by
    convert ((hasDerivAt_id' z).const_mul s1).const_add c1 using 1; ring
  have l2 : ∀ z : ℝ, HasDerivAt (fun t => c2 + s2 * t) s2 z := fun z => by
    convert ((hasDerivAt_id' z).const_mul s2).const_add c2 using 1; ring
  have hf1 : ∀ z ∈ Set.uIcc a b, HasDerivAt f (f' z) z := fun z hz => by
    have p1 := (hp1 z hz).ne'
    have p2 := (hp2 z hz).ne'
    have d1 := ((l1 z).rpow_const (p := e1) (Or.inl p1)).mul ((l2 z).rpow_const (p := e2) (Or.inl p2))
    refine d1.congr_deriv ?_
    have r1 : (c1 + s1 * z) ^ (e1 - 1) = (c1 + s1 * z) ^ e1 / (c1 + s1 * z) := by
      rw [Real.rpow_sub (hp1 z hz), Real.rpow_one]
    have r2 : (c2 + s2 * z) ^ (e2 - 1) = (c2 + s2 * z) ^ e2 / (c2 + s2 * z) := by
      rw [Real.rpow_sub (hp2 z hz), Real.rpow_one]
    dsimp only [f', u, f]
    rw [r1, r2]; field_simp [p1, p2]
  have hu1 : ∀ z ∈ Set.uIcc a b, HasDerivAt u (u' z) z := fun z hz => by
    have p1 := (hp1 z hz).ne'
    have p2 := (hp2 z hz).ne'
    have d1 := ((hasDerivAt_const z (e1 * s1)).div (l1 z) p1).add
      ((hasDerivAt_const z (e2 * s2)).div (l2 z) p2)
    refine d1.congr_deriv ?_
    dsimp only [u']; field_simp [p1, p2]; ring
  have hf2 : ∀ z ∈ Set.uIcc a b, HasDerivAt f' (f'' z) z := fun z hz =>
    ((hu1 z hz).mul (hf1 z hz)).congr_deriv (by dsimp [f'', f']; ring)
  have hc : ContinuousOn f'' (Set.uIcc a b) := fun z hz => by
    have hc1 : ContinuousAt (fun t => c1 + s1 * t) z := (l1 z).continuousAt
    have hc2 : ContinuousAt (fun t => c2 + s2 * t) z := (l2 z).continuousAt
    have hcf : ContinuousAt f z := (hc1.rpow_const (Or.inl (hp1 z hz).ne')).mul
      (hc2.rpow_const (Or.inl (hp2 z hz).ne'))
    have hcu : ContinuousAt u z := (continuousAt_const.div hc1 (hp1 z hz).ne').add
      (continuousAt_const.div hc2 (hp2 z hz).ne')
    have hcu' : ContinuousAt u' z :=
      (continuousAt_const.div (hc1.pow 2) (pow_ne_zero 2 (hp1 z hz).ne')).sub
        (continuousAt_const.div (hc2.pow 2) (pow_ne_zero 2 (hp2 z hz).ne'))
    exact ((hcu'.add (hcu.pow 2)).mul hcf).continuousWithinAt
  have hnn : ∀ z ∈ Set.uIcc a b, 0 ≤ f'' z := fun z hz => by
    have hp := mul_pos (Real.rpow_pos_of_pos (hp1 z hz) e1) (Real.rpow_pos_of_pos (hp2 z hz) e2)
    have hu' : 0 ≤ u' z := by
      dsimp only [u']; rw [hs1, hs2, mul_one, mul_one]
      have ha : 0 ≤ -e1 / (c1 + s1 * z) ^ 2 := div_nonneg (neg_nonneg.mpr he1) (sq_nonneg _)
      have hb : 0 ≤ -e2 / (c2 + s2 * z) ^ 2 := div_nonneg (neg_nonneg.mpr he2) (sq_nonneg _)
      rw [show -e1 / (c1 + s1 * z) ^ 2 - e2 / (c2 + s2 * z) ^ 2 =
        (-e1) / (c1 + s1 * z) ^ 2 + (-e2) / (c2 + s2 * z) ^ 2 by ring]
      exact add_nonneg ha hb
    dsimp only [f'']
    exact mul_nonneg (add_nonneg hu' (sq_nonneg _)) hp.le
  exact ⟨conv_midpoint_le hab hf1 hf2 hc hnn, conv_le_trapezoid hab hf1 hf2 hc hnn⟩

lemma extLine_subinterval_bounds {x y a b : ℝ} (_hy : 0 < y) (_hay : y ≤ a) (hab : a ≤ b)
    (hbxy : b < x + y) (_hxmy : 0 < x - y + a) :
    (b - a) * extPosIntegrand x y ((a + b) / 2) -
        (b - a) / 2 * (extNegIntegrand x y a + extNegIntegrand x y b) ≤
      (∫ z in a..b, extPosIntegrand x y z - extNegIntegrand x y z) ∧
    (∫ z in a..b, extPosIntegrand x y z - extNegIntegrand x y z) ≤
      (b - a) / 2 * (extPosIntegrand x y a + extPosIntegrand x y b) -
        (b - a) * extNegIntegrand x y ((a + b) / 2) := by
  have hp1 : ∀ z ∈ Set.uIcc a b, 0 < 0 + (1 : ℝ) * z := fun z hz => by rw [Set.uIcc_of_le hab] at hz; linarith [hz.1]
  have hp2 : ∀ z ∈ Set.uIcc a b, 0 < (x + y) + (-1 : ℝ) * z := fun z hz => by rw [Set.uIcc_of_le hab] at hz; linarith [hz.2]
  have hp3 : ∀ z ∈ Set.uIcc a b, 0 < (x - y) + (1 : ℝ) * z := fun z hz => by rw [Set.uIcc_of_le hab] at hz; linarith [hz.1]
  have hP := logProdPow_conv (c1 := 0) (c2 := x + y) (s1 := 1) (s2 := -1)
    (e1 := -alphaVal - 1) (e2 := -alphaVal) (by norm_num) (by norm_num)
    (by linarith [alphaVal_pos]) (by linarith [alphaVal_pos]) hab hp1 hp2
  have hN := logProdPow_conv (c1 := 0) (c2 := x - y) (s1 := 1) (s2 := 1)
    (e1 := -alphaVal - 1) (e2 := -alphaVal) (by norm_num) (by norm_num)
    (by linarith [alphaVal_pos]) (by linarith [alphaVal_pos]) hab hp1 hp3
  have hiP : IntervalIntegrable (extPosIntegrand x y) volume a b := ContinuousOn.intervalIntegrable fun z hz => by
    have hz1 := hp1 z hz; have hz2 := hp2 z hz
    simp only [zero_add, one_mul, neg_mul] at hz1 hz2
    exact ((continuousAt_id.rpow_const (Or.inl hz1.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl hz2.ne'))).continuousWithinAt
  have hiN : IntervalIntegrable (extNegIntegrand x y) volume a b := ContinuousOn.intervalIntegrable fun z hz => by
    have hz1 := hp1 z hz; have hz3 := hp3 z hz
    simp only [zero_add, one_mul] at hz1 hz3
    exact ((continuousAt_id.rpow_const (Or.inl hz1.ne')).mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hz3.ne'))).continuousWithinAt
  rw [intervalIntegral.integral_sub hiP hiN]
  have eP : ∀ z, ((0 : ℝ) + 1 * z) ^ (-alphaVal - 1) * ((x + y) + (-1) * z) ^ (-alphaVal) =
      extPosIntegrand x y z := fun z => by dsimp only [extPosIntegrand]; ring_nf
  have eN : ∀ z, ((0 : ℝ) + 1 * z) ^ (-alphaVal - 1) * ((x - y) + 1 * z) ^ (-alphaVal) =
      extNegIntegrand x y z := fun z => by dsimp only [extNegIntegrand]; ring_nf
  simp_rw [eP, eN] at hP hN
  exact ⟨by linarith [hP.1, hN.2], by linarith [hP.2, hN.1]⟩

end C47aHardyLittlewoodUB
