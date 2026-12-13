module

public import HardyLittlewoodMaximalUB.BalayageMollifier


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Convolution

namespace C47aHardyLittlewoodUB

noncomputable def dirDiff (k : ℝ × ℝ → ℝ) (e z : ℝ × ℝ) (s : ℝ) : ℝ :=
  (k (z + s • e) + k (z - s • e) - 2 * k z) / s ^ (1 + alphaVal)

noncomputable def dirTrunc (η : ℝ) (k : ℝ × ℝ → ℝ) (e z : ℝ × ℝ) : ℝ :=
  ∫ s in Set.Ioi η, dirDiff k e z s

noncomputable def hxTrunc (η : ℝ) (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in Set.Ioi η, hxIntegrand k x y s

noncomputable def hyTrunc (η : ℝ) (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  hxTrunc η (fun p => k (p.2, p.1)) y x

noncomputable def aOpTrunc (η : ℝ) (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  2 * (hxTrunc η k x y + hyTrunc η k x y)

lemma hxTrunc_eq_dirTrunc (η : ℝ) (k : ℝ × ℝ → ℝ) (x y : ℝ) :
    hxTrunc η k x y = dirTrunc η k (1, 0) (x, y) := by
  dsimp only [hxTrunc, dirTrunc, hxIntegrand, dirDiff]
  congr 1; funext s; simp [Prod.smul_mk]

lemma hyTrunc_eq_dirTrunc (η : ℝ) (k : ℝ × ℝ → ℝ) (x y : ℝ) :
    hyTrunc η k x y = dirTrunc η k (0, 1) (x, y) := by
  dsimp only [hyTrunc, hxTrunc, dirTrunc, hxIntegrand, dirDiff]
  congr 1; funext s; simp [Prod.smul_mk]

lemma second_diff_le_of_deriv2 {G G' G'' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt G (G' t) t) (h2 : ∀ t, HasDerivAt G' (G'' t) t) (hc2 : Continuous G'')
    {u s M₂ : ℝ} (hs : 0 ≤ s) (hM2 : 0 ≤ M₂)
    (hb2 : ∀ τ ∈ Set.Icc (u - s) (u + s), |G'' τ| ≤ M₂) :
    |G (u + s) + G (u - s) - 2 * G u| ≤ 2 * M₂ * s ^ 2 := by
  have hcont1 : Continuous G' := continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt
  have hderiv : ∀ t ∈ Set.uIcc 0 s,
      HasDerivAt (fun τ => G (u + τ) + G (u - τ) - 2 * G u) (G' (u + t) - G' (u - t)) t := fun t _ => by
    have d1 := (h1 (u + t)).comp t ((hasDerivAt_id' t).const_add u)
    have d2 := (h1 (u - t)).comp t ((hasDerivAt_const t u).sub (hasDerivAt_id' t))
    exact ((d1.add d2).sub_const _).congr_deriv (by ring)
  have hcont : Continuous fun t => G' (u + t) - G' (u - t) :=
    (hcont1.comp (continuous_const.add continuous_id)).sub
      (hcont1.comp (continuous_const.sub continuous_id))
  have hid : G (u + s) + G (u - s) - 2 * G u = ∫ t in (0 : ℝ)..s, (G' (u + t) - G' (u - t)) := by
    have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt
      hderiv hcont.continuousOn.intervalIntegrable).symm
    have hzero : G (u + 0) + G (u - 0) - 2 * G u = 0 := by simp only [add_zero, sub_zero]; ring
    linarith [heq, hzero]
  rw [hid, ← Real.norm_eq_abs]
  have hbd : ∀ t ∈ Set.uIoc 0 s, ‖G' (u + t) - G' (u - t)‖ ≤ 2 * M₂ * s := fun t ht => by
    rw [Set.uIoc_of_le hs, Set.mem_Ioc] at ht
    have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u - t) (b := u + t)
      (fun τ _ => h2 τ) hc2.continuousOn.intervalIntegrable).symm
    rw [heq]
    have hM2' : ∀ τ ∈ Set.uIoc (u - t) (u + t), ‖G'' τ‖ ≤ M₂ := fun τ hτ => by
      rw [Set.uIoc_of_le (by linarith [ht.1]), Set.mem_Ioc] at hτ
      rw [Real.norm_eq_abs]
      exact hb2 τ ⟨by linarith [hτ.1, ht.2], by linarith [hτ.2, ht.2]⟩
    calc ‖∫ τ in (u - t)..(u + t), G'' τ‖
        ≤ M₂ * |(u + t) - (u - t)| := intervalIntegral.norm_integral_le_of_norm_le_const hM2'
      _ = 2 * M₂ * t := by
          rw [show u + t - (u - t) = 2 * t by ring, abs_of_nonneg (by linarith [ht.1])]; ring
      _ ≤ 2 * M₂ * s := mul_le_mul_of_nonneg_left ht.2 (by linarith)
  calc ‖∫ t in (0 : ℝ)..s, (G' (u + t) - G' (u - t))‖
      ≤ (2 * M₂ * s) * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = 2 * M₂ * s ^ 2 := by rw [sub_zero, abs_of_nonneg hs]; ring

private lemma second_diff_bspline1D_le :
    ∃ M₀ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₂ ∧ (∀ t, |bspline1D t| ≤ M₀) ∧
      (∀ u s, 0 ≤ s → |bspline1D (u + s) + bspline1D (u - s) - 2 * bspline1D u| ≤ 2 * M₂ * s ^ 2) := by
  have hcont0 : Continuous bspline1D := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_bspline1D t).continuousAt
  have hne : (Set.Icc (-2 : ℝ) 2).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont0.abs.continuousOn
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn hne bspline1D_d2_continuous.abs.continuousOn
  have hM2 : ∀ τ, |bspline1D_d2 τ| ≤ |bspline1D_d2 t₂| := fun τ => by
    by_cases hmem : τ ∈ Set.Icc (-2 : ℝ) 2
    · exact ht₂ hmem
    · have h2 : 2 ≤ |τ| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · linarith [neg_le_abs τ]
        · exact h.le.trans (le_abs_self τ)
      rw [bspline1D_d2_zero_of_abs_ge_two h2, abs_zero]; exact abs_nonneg _
  refine ⟨|bspline1D t₀|, |bspline1D_d2 t₂|, abs_nonneg _, abs_nonneg _, fun t => ?_, fun u s hs => ?_⟩
  · by_cases hmem : t ∈ Set.Icc (-2 : ℝ) 2
    · exact ht₀ hmem
    · have h2 : 2 ≤ |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h | h
        · linarith [neg_le_abs t]
        · exact h.le.trans (le_abs_self t)
      rw [bspline1D_zero_of_abs_ge_two h2, abs_zero]; exact abs_nonneg _
  · exact second_diff_le_of_deriv2 hasDerivAt_bspline1D hasDerivAt_bspline1D_d1
      bspline1D_d2_continuous hs (abs_nonneg _) fun τ _ => hM2 τ

lemma hxTrunc_kSpline_abs_le :
    ∃ C_sp : ℝ, 0 ≤ C_sp ∧ ∀ η : ℝ, 0 < η → ∀ x y : ℝ,
      |hxTrunc η (fun a => kSpline a.1 a.2) x y| ≤ C_sp := by
  obtain ⟨M₀, M₂, hM0, hM2, hb0, hbsd⟩ := second_diff_bspline1D_le
  let S : Finset ℤ := Finset.Icc (-132 : ℤ) 132
  let W : ℝ := ∑ m ∈ S, ∑ n ∈ S, |(coeffScaled m n : ℝ) / coeffDen|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi1 : IntegrableOn (fun s : ℝ => s ^ (1 - alphaVal)) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal])
  have hi2 : IntegrableOn (fun s : ℝ => s ^ (-(1 + alphaVal))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) (by norm_num)
  let I₁ : ℝ := ∫ s in Set.Ioc (0 : ℝ) 1, s ^ (1 - alphaVal)
  let I₂ : ℝ := ∫ s in Set.Ioi (1 : ℝ), s ^ (-(1 + alphaVal))
  have hI1 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioc fun s hs => Real.rpow_nonneg hs.1.le _
  have hI2 : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    Real.rpow_nonneg (le_trans (by norm_num) hs.le) _
  let K₁ : ℝ := 2 * M₂ / hVal ^ 2
  let K₂ : ℝ := 4 * M₀
  let dom : ℝ → ℝ := fun s => W * M₀ * (if s ≤ 1 then K₁ * s ^ (1 - alphaVal) else K₂ * s ^ (-(1 + alphaVal)))
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => if hs1 : s ≤ 1 then Or.inl ⟨h, hs1⟩ else Or.inr (lt_of_not_ge hs1),
      fun h => h.elim (fun h1 => h1.1) (fun h2 => lt_trans (by norm_num) h2)⟩
  have hdom1 : IntegrableOn dom (Set.Ioc 0 1) :=
    IntegrableOn.congr_fun ((hi1.const_mul K₁).const_mul (W * M₀))
      (fun s hs => by simp [dom, hs.2]) measurableSet_Ioc
  have hdom2 : IntegrableOn dom (Set.Ioi 1) :=
    IntegrableOn.congr_fun ((hi2.const_mul K₂).const_mul (W * M₀))
      (fun s hs => by simp [dom, not_le.mpr hs]) measurableSet_Ioi
  have hdom : IntegrableOn dom (Set.Ioi (0 : ℝ)) := by rw [hun]; exact hdom1.union hdom2
  have hdom_int : ∫ s in Set.Ioi (0 : ℝ), dom s = W * M₀ * (K₁ * I₁ + K₂ * I₂) := by
    rw [hun, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hdom1 hdom2]
    have e1 : ∫ s in Set.Ioc (0 : ℝ) 1, dom s = W * M₀ * (K₁ * I₁) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun s => W * M₀ * (K₁ * s ^ (1 - alphaVal)))
        (fun s hs => by simp [dom, hs.2]), integral_const_mul, integral_const_mul]
    have e2 : ∫ s in Set.Ioi (1 : ℝ), dom s = W * M₀ * (K₂ * I₂) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => W * M₀ * (K₂ * s ^ (-(1 + alphaVal))))
        (fun s hs => by simp [dom, not_le.mpr hs]), integral_const_mul, integral_const_mul]
    rw [e1, e2]; ring
  refine ⟨W * M₀ * (K₁ * I₁ + K₂ * I₂), by positivity, fun η hη x y => ?_⟩
  have hnorm_le : ∀ s ∈ Set.Ioi (0 : ℝ), ‖hxIntegrand (fun a => kSpline a.1 a.2) x y s‖ ≤ dom s := fun s hs => by
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs]
    have hsum : kSpline (x + s) y + kSpline (x - s) y - 2 * kSpline x y =
        ∑ m ∈ S, ∑ n ∈ S, ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n) *
          (bspline1D (x / hVal - m + s / hVal) + bspline1D (x / hVal - m - s / hVal) -
            2 * bspline1D (x / hVal - m)) := by
      dsimp only [kSpline]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      have e1 : (x + s) / hVal - m = x / hVal - m + s / hVal := by field_simp [hVal_pos.ne']; ring
      have e2 : (x - s) / hVal - m = x / hVal - m - s / hVal := by field_simp [hVal_pos.ne']; ring
      rw [e1, e2]; ring
    dsimp only [hxIntegrand]
    rw [hsum, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hnum : |∑ m ∈ S, ∑ n ∈ S, ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n) *
        (bspline1D (x / hVal - m + s / hVal) + bspline1D (x / hVal - m - s / hVal) -
          2 * bspline1D (x / hVal - m))| ≤
        W * M₀ * (if s ≤ 1 then K₁ * s ^ 2 else K₂) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ S, |∑ n ∈ S, ((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n) *
          (bspline1D (x / hVal - m + s / hVal) + bspline1D (x / hVal - m - s / hVal) -
            2 * bspline1D (x / hVal - m))| ≤
          (∑ n ∈ S, |(coeffScaled m n : ℝ) / coeffDen|) * M₀ *
            (if s ≤ 1 then K₁ * s ^ 2 else K₂) := fun m _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ n ∈ S, |((coeffScaled m n : ℝ) / coeffDen) * bspline1D (y / hVal - n) *
              (bspline1D (x / hVal - m + s / hVal) + bspline1D (x / hVal - m - s / hVal) -
                2 * bspline1D (x / hVal - m))|
            ≤ ∑ n ∈ S, |(coeffScaled m n : ℝ) / coeffDen| * M₀ *
                (if s ≤ 1 then K₁ * s ^ 2 else K₂) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [abs_mul, abs_mul]
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hb0 _) (abs_nonneg _)) ?_
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM0)
              split_ifs
              · have hsdiv : 0 ≤ s / hVal := div_nonneg hs0.le hVal_pos.le
                have hsd := hbsd (x / hVal - m) (s / hVal) hsdiv
                have heq : 2 * M₂ * (s / hVal) ^ 2 = K₁ * s ^ 2 := by dsimp only [K₁]; ring
                linarith
              · have hb1 := hb0 (x / hVal - m + s / hVal)
                have hb2 := hb0 (x / hVal - m - s / hVal)
                have hb3 := hb0 (x / hVal - m)
                have t1 := abs_sub (bspline1D (x / hVal - m + s / hVal) + bspline1D (x / hVal - m - s / hVal))
                  (2 * bspline1D (x / hVal - m))
                have t2 := abs_add_le (bspline1D (x / hVal - m + s / hVal)) (bspline1D (x / hVal - m - s / hVal))
                have t3 : |2 * bspline1D (x / hVal - m)| = 2 * |bspline1D (x / hVal - m)| := by
                  rw [abs_mul, abs_of_pos (by norm_num)]
                dsimp only [K₂]; linarith
          _ = (∑ n ∈ S, |(coeffScaled m n : ℝ) / coeffDen|) * M₀ *
                (if s ≤ 1 then K₁ * s ^ 2 else K₂) := by simp only [← Finset.sum_mul]
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [← Finset.sum_mul]; rfl
    calc |∑ m ∈ S, _| / s ^ (1 + alphaVal)
        ≤ (W * M₀ * (if s ≤ 1 then K₁ * s ^ 2 else K₂)) / s ^ (1 + alphaVal) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hs0 _).le
      _ = dom s := by
          dsimp only [dom]; split_ifs
          · have hs2 : s ^ (2 : ℕ) = s ^ (2 : ℝ) := (Real.rpow_two s).symm
            rw [mul_div_assoc, mul_div_assoc, div_eq_mul_inv, hs2, ← Real.rpow_neg hs0.le,
              ← Real.rpow_add hs0, show (2 : ℝ) + -(1 + alphaVal) = 1 - alphaVal by ring]
          · rw [mul_div_assoc (W * M₀), div_eq_mul_inv, ← Real.rpow_neg hs0.le]
  calc |hxTrunc η (fun a => kSpline a.1 a.2) x y|
      = ‖hxTrunc η (fun a => kSpline a.1 a.2) x y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in Set.Ioi η, ‖hxIntegrand (fun a => kSpline a.1 a.2) x y s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖hxIntegrand (fun a => kSpline a.1 a.2) x y s‖ :=
        setIntegral_mono_set (hxOp_kSpline_integrable x y).norm
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ h => Set.Ioi_subset_Ioi hη.le h)
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), dom s :=
        setIntegral_mono_on (hxOp_kSpline_integrable x y).norm hdom measurableSet_Ioi hnorm_le
    _ = W * M₀ * (K₁ * I₁ + K₂ * I₂) := hdom_int

private lemma kRad_convex_second_diff_nonneg {x y s : ℝ} (hy : 0 < y) (hs : 0 ≤ s) (hsx : s ≤ x) :
    0 ≤ kRad (x + s) y + kRad (x - s) y - 2 * kRad x y := by
  let F : ℝ → ℝ := fun t => (x + t + y) ^ (-alphaVal) + (x - t + y) ^ (-alphaVal)
  let F' : ℝ → ℝ := fun t => (-alphaVal) * (x + t + y) ^ (-alphaVal - 1) +
    (-alphaVal) * (x - t + y) ^ (-alphaVal - 1) * (-1)
  have hderiv : ∀ t ∈ Set.uIcc 0 s, HasDerivAt F (F' t) t := fun t ht => by
    rw [Set.uIcc_of_le hs, Set.mem_Icc] at ht
    have hp1 : 0 < x + t + y := by linarith [ht.1, ht.2]
    have hp2 : 0 < x - t + y := by linarith [ht.1, ht.2]
    have h1 : HasDerivAt (fun τ => (x + τ + y) ^ (-alphaVal)) ((-alphaVal) * (x + t + y) ^ (-alphaVal - 1)) t := by
      have ha := (((hasDerivAt_const t x).add (hasDerivAt_id' t)).add_const y).rpow_const (p := -alphaVal) (Or.inl hp1.ne')
      exact ha.congr_deriv (by simp only [Pi.add_apply]; ring)
    have h2 : HasDerivAt (fun τ => (x - τ + y) ^ (-alphaVal)) ((-alphaVal) * (x - t + y) ^ (-alphaVal - 1) * (-1)) t := by
      have hb := (((hasDerivAt_const t x).sub (hasDerivAt_id' t)).add_const y).rpow_const (p := -alphaVal) (Or.inl hp2.ne')
      exact hb.congr_deriv (by simp only [Pi.sub_apply]; ring)
    exact (h1.add h2).congr_deriv rfl
  have hcont : ContinuousOn F' (Set.uIcc 0 s) := by
    dsimp only [F']
    rw [Set.uIcc_of_le hs]
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.rpow_const
        ((continuousOn_const.add continuousOn_id).add continuousOn_const) fun t ht => ?_)
      left; exact (by linarith [ht.1, ht.2, hs, hsx, hy] : (0 : ℝ) < x + t + y).ne'
    · refine (continuousOn_const.mul (ContinuousOn.rpow_const
        ((continuousOn_const.sub continuousOn_id).add continuousOn_const) fun t ht => ?_)).mul
        continuousOn_const
      left; exact (by linarith [ht.1, ht.2, hs, hsx, hy] : (0 : ℝ) < x - t + y).ne'
  have heq : F s - F 0 = ∫ t in (0 : ℝ)..s, F' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
  have hF_nonneg : 0 ≤ (x + s + y) ^ (-alphaVal) + (x - s + y) ^ (-alphaVal) -
      2 * (x + y) ^ (-alphaVal) := by
    have hpos_int : 0 ≤ ∫ t in (0 : ℝ)..s, F' t :=
      intervalIntegral.integral_nonneg hs fun t ht => by
        have hp2 : 0 < x - t + y := by linarith [ht.1, ht.2, hsx, hy]
        have hle : x - t + y ≤ x + t + y := by linarith [ht.1]
        have hpow := Real.rpow_le_rpow_of_nonpos hp2 hle (by norm_num [alphaVal] : -alphaVal - 1 ≤ 0)
        rw [show F' t = alphaVal * ((x - t + y) ^ (-alphaVal - 1) - (x + t + y) ^ (-alphaVal - 1))
          by dsimp only [F']; ring]
        exact mul_nonneg alphaVal_pos.le (sub_nonneg.mpr hpow)
    have h0 : F 0 = 2 * (x + y) ^ (-alphaVal) := by dsimp only [F]; ring
    dsimp only [F] at heq h0
    linarith [heq, h0]
  rw [kRad_eq_max_of_ne (Or.inr hy.ne'), kRad_eq_max_of_ne (Or.inr hy.ne'),
    kRad_eq_max_of_ne (Or.inr hy.ne')]
  simp only [abs_of_pos hy, abs_of_nonneg (by linarith : 0 ≤ x + s),
    abs_of_nonneg (by linarith : 0 ≤ x - s), abs_of_nonneg (by linarith : 0 ≤ x)]
  by_cases hc : (x + y) ^ (-alphaVal) - rVal ^ (-alphaVal) ≤ 0
  · rw [max_eq_right hc, mul_zero, sub_zero]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · rw [max_eq_left (not_le.mp hc).le]
    linarith [le_max_left ((x + s + y) ^ (-alphaVal) - rVal ^ (-alphaVal)) 0,
      le_max_left ((x - s + y) ^ (-alphaVal) - rVal ^ (-alphaVal)) 0]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (a - b), le_abs_self (a - b), neg_le_abs (a - b)]

lemma hxTrunc_kRad_lower_bound {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₁ C₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₀ ∧
      ∀ x y η : ℝ, 0 < x → 0 < y → x + y ≠ rVal → 0 < η → (θ ≤ x ∨ θ ≤ y) →
        -(C₁ * x ^ (1 - alphaVal) + C₀) ≤ hxTrunc η (fun a => kRad a.1 a.2) x y := by
  let C₀ : ℝ := 2 * θ ^ (-alphaVal) * ∫ s in Set.Ioi θ, s ^ (-(1 + alphaVal))
  let Lθ : ℝ := alphaVal * θ ^ (-alphaVal - 1)
  let C₁ : ℝ := 2 * Lθ / (alphaVal - 1)
  have hLθ : 0 ≤ Lθ := mul_nonneg alphaVal_pos.le (Real.rpow_nonneg hθ.le _)
  have hC0 : 0 ≤ C₀ := mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hθ.le _))
    (setIntegral_nonneg measurableSet_Ioi fun s hs => Real.rpow_nonneg (le_trans hθ.le hs.le) _)
  have hC1 : 0 ≤ C₁ := div_nonneg (mul_nonneg (by norm_num) hLθ) (by norm_num [alphaVal])
  refine ⟨C₁, C₀, hC1, hC0, fun x y η hx hy hne hη hxy => ?_⟩
  have hxint := hxOp_kRad_integrable hx hy hne
  let m : ℝ := max η x
  have hm0 : 0 < m := lt_of_lt_of_le hx (le_max_right _ _)
  have hsplit : ∫ s in Set.Ioi m, hxIntegrand (fun a => kRad a.1 a.2) x y s ≤
      hxTrunc η (fun a => kRad a.1 a.2) x y := by
    by_cases hmx : x ≤ η
    · dsimp only [m]; rw [max_eq_left hmx]; rfl
    · have hηx : η < x := lt_of_not_ge hmx
      have hun : Set.Ioi η = Set.Ioc η x ∪ Set.Ioi x := by
        ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h => if hsx : s ≤ x then Or.inl ⟨h, hsx⟩ else Or.inr (lt_of_not_ge hsx),
          fun h => h.elim (fun h1 => h1.1) (fun h2 => lt_trans hηx h2)⟩
      have hnn : 0 ≤ ∫ s in Set.Ioc η x, hxIntegrand (fun a => kRad a.1 a.2) x y s :=
        setIntegral_nonneg measurableSet_Ioc fun s hs =>
          div_nonneg (kRad_convex_second_diff_nonneg hy (lt_trans hη hs.1).le hs.2)
            (Real.rpow_pos_of_pos (lt_trans hη hs.1) _).le
      dsimp only [hxTrunc, m]
      rw [max_eq_right hηx.le, hun, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hxint.mono_set fun s hs => lt_trans hη hs.1) (hxint.mono_set (Set.Ioi_subset_Ioi hx.le))]
      linarith
  refine hsplit.trans' ?_
  have hxim : IntegrableOn (hxIntegrand (fun a => kRad a.1 a.2) x y) (Set.Ioi m) :=
    hxint.mono_set (Set.Ioi_subset_Ioi hm0.le)
  rcases hxy with hθx | hθy
  · have hmθ : θ ≤ m := hθx.trans (le_max_right _ _)
    have hdom_θ : IntegrableOn (fun s => -(2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal))) (Set.Ioi θ) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) hθ).const_mul _
    have hpt : ∀ s ∈ Set.Ioi m,
        -(2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal)) ≤
          hxIntegrand (fun a => kRad a.1 a.2) x y s := fun s hs => by
      have hs0 : 0 < s := lt_trans hm0 hs
      have hk1 := kRad_nonneg (x + s) y
      have hk2 := kRad_nonneg (x - s) y
      have hk0 : kRad x y ≤ θ ^ (-alphaVal) := (kRad_le_rpow_sum x y (Or.inl hx.ne')).trans
        (Real.rpow_le_rpow_of_nonpos hθ (by linarith [abs_of_pos hx, abs_of_pos hy]) (by linarith [alphaVal_pos]))
      dsimp only [hxIntegrand]
      calc -(2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal))
          = -(2 * θ ^ (-alphaVal)) / s ^ (1 + alphaVal) := by rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]
        _ ≤ (kRad (x + s) y + kRad (x - s) y - 2 * kRad x y) / s ^ (1 + alphaVal) :=
            div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hs0 _).le
    have hle_m := setIntegral_mono_on (hdom_θ.mono_set (Set.Ioi_subset_Ioi hmθ)) hxim measurableSet_Ioi hpt
    have hset : -C₀ ≤ ∫ s in Set.Ioi m, -(2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal)) := by
      have hpos : IntegrableOn (fun s => (2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal))) (Set.Ioi θ) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) hθ).const_mul _
      have hle_pos : ∫ s in Set.Ioi m, (2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal)) ≤ C₀ := by
        calc ∫ s in Set.Ioi m, (2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal))
            ≤ ∫ s in Set.Ioi θ, (2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal)) :=
              setIntegral_mono_set hpos (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
                mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hθ.le _))
                  (Real.rpow_nonneg (le_trans hθ.le hs.le) _))
                (Eventually.of_forall fun _ h => Set.Ioi_subset_Ioi hmθ h)
          _ = C₀ := integral_const_mul _ _
      have heq : ∫ s in Set.Ioi m, -(2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal)) =
          -(∫ s in Set.Ioi m, (2 * θ ^ (-alphaVal)) * s ^ (-(1 + alphaVal))) := by
        rw [← integral_neg]; congr 1; funext s; ring
      rw [heq]; linarith
    have hcx : 0 ≤ C₁ * x ^ (1 - alphaVal) := mul_nonneg hC1 (Real.rpow_nonneg hx.le _)
    linarith
  · have hlip : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |kRad u y - kRad v y| ≤ Lθ * |u - v| := fun u v hu hv => by
      rw [kRad_eq_max_of_ne (Or.inr hy.ne'), kRad_eq_max_of_ne (Or.inr hy.ne'),
        abs_of_nonneg hu, abs_of_nonneg hv, abs_of_pos hy]
      refine (abs_max_zero_sub_le _ _).trans ?_
      rw [show ((u + y) ^ (-alphaVal) - rVal ^ (-alphaVal)) -
          ((v + y) ^ (-alphaVal) - rVal ^ (-alphaVal)) =
          (u + y) ^ (-alphaVal) - (v + y) ^ (-alphaVal) by ring]
      have hle_uv : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          |(b + y) ^ (-alphaVal) - (a + y) ^ (-alphaVal)| ≤ Lθ * (b - a) := fun a b ha hab => by
        have hderiv : ∀ t ∈ Set.uIcc a b,
            HasDerivAt (fun τ => (τ + y) ^ (-alphaVal)) ((-alphaVal) * (t + y) ^ (-alphaVal - 1)) t :=
          fun t ht => by
            rw [Set.uIcc_of_le hab, Set.mem_Icc] at ht
            have hd := ((hasDerivAt_id' t).add_const y).rpow_const (p := -alphaVal) (Or.inl (by linarith [ht.1, hy]))
            exact hd.congr_deriv (by ring)
        have hcont : ContinuousOn (fun t => (-alphaVal) * (t + y) ^ (-alphaVal - 1)) (Set.uIcc a b) := by
          rw [Set.uIcc_of_le hab]
          exact continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
            fun t ht => Or.inl (by linarith [ht.1, hy] : (0 : ℝ) < t + y).ne')
        rw [← Real.norm_eq_abs, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Lθ) (fun t ht => ?_)).trans ?_
        · rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_neg (neg_lt_zero.mpr alphaVal_pos), neg_neg,
            abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.1, hy]) _)]
          dsimp only [Lθ]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hθ
            (by linarith [ha, ht.1, hθy]) (by norm_num [alphaVal] : -alphaVal - 1 ≤ 0)) alphaVal_pos.le
        · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      rcases le_total u v with huv | hvu
      · rw [abs_sub_comm ((u + y) ^ (-alphaVal)), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact hle_uv u v hu huv
      · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
        exact hle_uv v u hv hvu
    have hdom_x : IntegrableOn (fun s => -(2 * Lθ) * s ^ (-alphaVal)) (Set.Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) hx).const_mul _
    have hpt : ∀ s ∈ Set.Ioi m,
        -(2 * Lθ) * s ^ (-alphaVal) ≤ hxIntegrand (fun a => kRad a.1 a.2) x y s := fun s hs => by
      have hs0 : 0 < s := lt_trans hm0 hs
      have hsx : x ≤ s := (le_max_right _ _).trans hs.le
      have h1 := hlip (x + s) x (by linarith) hx.le
      have h2 : |kRad (x - s) y - kRad x y| ≤ Lθ * s := by
        rw [show kRad (x - s) y = kRad (s - x) y by
          rw [kRad_eq_max_of_ne (Or.inr hy.ne'), kRad_eq_max_of_ne (Or.inr hy.ne'), abs_sub_comm]]
        refine (hlip (s - x) x (sub_nonneg.mpr hsx) hx.le).trans ?_
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hLθ
      have hnum : -(2 * Lθ * s) ≤ kRad (x + s) y + kRad (x - s) y - 2 * kRad x y := by
        have ha1 := abs_le.mp h1
        have ha2 := abs_le.mp h2
        rw [show |x + s - x| = s by rw [show x + s - x = s by ring, abs_of_pos hs0]] at ha1
        linarith [ha1.1, ha2.1]
      dsimp only [hxIntegrand]
      calc -(2 * Lθ) * s ^ (-alphaVal)
          = -(2 * Lθ * s) / s ^ (1 + alphaVal) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, show -(1 + alphaVal) = -alphaVal + (-1 : ℝ) by ring,
              Real.rpow_add hs0, Real.rpow_neg_one]; field_simp [hs0.ne']
        _ ≤ (kRad (x + s) y + kRad (x - s) y - 2 * kRad x y) / s ^ (1 + alphaVal) :=
            div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hs0 _).le
    have hle_m := setIntegral_mono_on (hdom_x.mono_set (Set.Ioi_subset_Ioi (le_max_right _ _))) hxim
      measurableSet_Ioi hpt
    have hset : -(C₁ * x ^ (1 - alphaVal)) ≤ ∫ s in Set.Ioi m, -(2 * Lθ) * s ^ (-alphaVal) := by
      have hpos := integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -alphaVal < -1) hx
      have hle_pos : ∫ s in Set.Ioi m, (2 * Lθ) * s ^ (-alphaVal) ≤ C₁ * x ^ (1 - alphaVal) := by
        calc ∫ s in Set.Ioi m, (2 * Lθ) * s ^ (-alphaVal)
            ≤ ∫ s in Set.Ioi x, (2 * Lθ) * s ^ (-alphaVal) :=
              setIntegral_mono_set (hpos.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi
                fun s hs => mul_nonneg (mul_nonneg (by norm_num) hLθ) (Real.rpow_nonneg (le_trans hx.le hs.le) _))
                (Eventually.of_forall fun _ h => Set.Ioi_subset_Ioi (le_max_right _ _) h)
          _ = (2 * Lθ) * ∫ s in Set.Ioi x, s ^ (-alphaVal) := integral_const_mul _ _
          _ = C₁ * x ^ (1 - alphaVal) := by
              rw [integral_Ioi_rpow_of_lt (by norm_num [alphaVal]) hx,
                show (-alphaVal + 1 : ℝ) = 1 - alphaVal by ring]
              dsimp only [C₁]
              field_simp [(by norm_num [alphaVal] : alphaVal - 1 ≠ 0),
                (by norm_num [alphaVal] : 1 - alphaVal ≠ 0)]
              ring
      have heq : ∫ s in Set.Ioi m, -(2 * Lθ) * s ^ (-alphaVal) =
          -(∫ s in Set.Ioi m, (2 * Lθ) * s ^ (-alphaVal)) := by
        rw [← integral_neg]; congr 1; funext s; ring
      rw [heq]; linarith
    linarith

end C47aHardyLittlewoodUB
