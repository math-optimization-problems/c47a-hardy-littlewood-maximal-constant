module

public import HardyLittlewoodMaximalUB.BalayageK1
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Convolution

namespace C47aHardyLittlewoodUB

noncomputable def bump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def moll1D (u : ℝ) : ℝ := bump1D.normed volume u

noncomputable def moll0 (p : ℝ × ℝ) : ℝ := moll1D p.1 * moll1D p.2

noncomputable def moll (θ : ℝ) (p : ℝ × ℝ) : ℝ := θ ^ (-2 : ℝ) * moll0 (θ⁻¹ • p)

noncomputable def kCandMoll (θ : ℝ) : ℝ × ℝ → ℝ :=
  (moll θ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun p : ℝ × ℝ => kCand p.1 p.2)

lemma moll1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) moll1D := bump1D.contDiff_normed
lemma moll1D_nonneg (u : ℝ) : 0 ≤ moll1D u := bump1D.nonneg_normed u
lemma moll1D_integral : ∫ u : ℝ, moll1D u = 1 := bump1D.integral_normed

lemma moll1D_eq_zero_of_ge {u : ℝ} (hu : 1 ≤ |u|) : moll1D u = 0 := by
  by_contra hne
  have hmem : u ∈ Function.support moll1D := hne
  change u ∈ Function.support (bump1D.normed volume) at hmem
  rw [bump1D.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero,
    show bump1D.rOut = 1 from rfl] at hmem
  linarith

lemma moll0_contDiff : ContDiff ℝ (⊤ : ℕ∞) moll0 :=
  (moll1D_contDiff.comp contDiff_fst).mul (moll1D_contDiff.comp contDiff_snd)

lemma moll0_nonneg (p : ℝ × ℝ) : 0 ≤ moll0 p :=
  mul_nonneg (moll1D_nonneg p.1) (moll1D_nonneg p.2)

lemma moll0_eq_zero_of_outside {p : ℝ × ℝ} (hp : p ∉ Metric.closedBall (0 : ℝ × ℝ) 1) :
    moll0 p = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    not_le] at hp
  rcases lt_max_iff.mp hp with h1 | h2
  · simp [moll0, moll1D_eq_zero_of_ge h1.le]
  · simp [moll0, moll1D_eq_zero_of_ge h2.le]

private lemma inv_smul_notMem_closedBall_one {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ}
    (hp : p ∉ Metric.closedBall (0 : ℝ × ℝ) θ) :
    θ⁻¹ • p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ)]
  intro hle
  apply hp
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖p‖ = θ * (θ⁻¹ * ‖p‖) := by field_simp [hθ.ne']
    _ ≤ θ * 1 := mul_le_mul_of_nonneg_left hle hθ.le
    _ = θ := mul_one θ

lemma moll_contDiff (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (moll θ) :=
  contDiff_const.mul (moll0_contDiff.comp
    ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (id : ℝ × ℝ → ℝ × ℝ)).const_smul θ⁻¹))

lemma moll_nonneg {θ : ℝ} (hθ : 0 < θ) (p : ℝ × ℝ) : 0 ≤ moll θ p :=
  mul_nonneg (Real.rpow_nonneg hθ.le _) (moll0_nonneg _)

lemma moll_eq_zero_of_outside {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ}
    (hp : p ∉ Metric.closedBall (0 : ℝ × ℝ) θ) : moll θ p = 0 := by
  simp [moll, moll0_eq_zero_of_outside (inv_smul_notMem_closedBall_one hθ hp)]

lemma moll_hasCompactSupport {θ : ℝ} (hθ : 0 < θ) : HasCompactSupport (moll θ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 θ) fun _ hp => by
    by_contra hnot; exact hp (moll_eq_zero_of_outside hθ hnot)

lemma moll_integral {θ : ℝ} (hθ : 0 < θ) : ∫ p : ℝ × ℝ, moll θ p = 1 := by
  have hsq : θ ^ (-2 : ℝ) = θ⁻¹ * θ⁻¹ := by
    rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hθ, Real.rpow_neg_one]
  have heq : (fun p : ℝ × ℝ => moll θ p) =
      fun p => (θ⁻¹ * moll1D (θ⁻¹ * p.1)) * (θ⁻¹ * moll1D (θ⁻¹ * p.2)) := by
    ext p; dsimp only [moll, moll0, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hsq]; ring
  have h1d : ∫ u : ℝ, θ⁻¹ * moll1D (θ⁻¹ * u) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_mul_left moll1D θ⁻¹]
    simp only [inv_inv, smul_eq_mul, abs_of_pos hθ, moll1D_integral, mul_one]
    exact inv_mul_cancel₀ hθ.ne'
  change ∫ p : ℝ × ℝ, (fun q => moll θ q) p = 1
  rw [heq, Measure.volume_eq_prod]
  exact (MeasureTheory.integral_prod_mul (fun u => θ⁻¹ * moll1D (θ⁻¹ * u))
    (fun v => θ⁻¹ * moll1D (θ⁻¹ * v))).trans (by rw [h1d, one_mul])

lemma moll_integrable {θ : ℝ} (hθ : 0 < θ) : Integrable (moll θ) volume :=
  (moll_contDiff θ).continuous.integrable_of_hasCompactSupport (moll_hasCompactSupport hθ)

private instance volume_prod_isAddHaar :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance volume_prod_isNegInv :
    Measure.IsNegInvariant (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

lemma kCandMoll_contDiff {θ : ℝ} (hθ : 0 < θ) : ContDiff ℝ (⊤ : ℕ∞) (kCandMoll θ) :=
  (moll_hasCompactSupport hθ).contDiff_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ)
    (moll_contDiff θ) kCand_bound_l1.1.locallyIntegrable

lemma kCand_hasCompactSupport : HasCompactSupport (fun p : ℝ × ℝ => kCand p.1 p.2) := by
  let R₀ : ℝ := max rVal (134 * hVal)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-R₀) R₀ ×ˢ Set.Icc (-R₀) R₀)) fun p hp => ?_
  by_contra hnot
  apply hp
  have hgt : R₀ < |p.1| ∨ R₀ < |p.2| := by
    rw [Set.mem_prod, not_and_or, Set.mem_Icc, Set.mem_Icc, not_and_or, not_and_or,
      not_le, not_le, not_le, not_le] at hnot
    rcases hnot with h | h <;> rcases h with h | h
    · left; linarith [neg_le_abs p.1]
    · left; exact h.trans_le (le_abs_self p.1)
    · right; linarith [neg_le_abs p.2]
    · right; exact h.trans_le (le_abs_self p.2)
  have h134 : 134 * hVal ≤ |p.1| ∨ 134 * hVal ≤ |p.2| := by
    rcases hgt with h | h
    · left; exact le_trans (le_max_right _ _) h.le
    · right; exact le_trans (le_max_right _ _) h.le
  have hr_gt : rVal < |p.1| + |p.2| := by
    rcases hgt with h | h
    · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (le_add_of_nonneg_right (abs_nonneg _)))
    · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (le_add_of_nonneg_left (abs_nonneg _)))
  dsimp only [kCand, kRad]
  rw [kSpline_zero_of_outside h134, ite_eq_right_of_eq_false _ _ (eq_false (not_le_of_gt hr_gt)),
    mul_zero, add_zero]

lemma kCandMoll_hasCompactSupport {θ : ℝ} (hθ : 0 < θ) : HasCompactSupport (kCandMoll θ) :=
  (moll_hasCompactSupport hθ).convolution (L := ContinuousLinearMap.mul ℝ ℝ) kCand_hasCompactSupport

lemma kCandMoll_nonneg {θ : ℝ} (hθ : 0 < θ) (hC2 : ∀ x y, (x ≠ 0 ∨ y ≠ 0) → 0 ≤ kCand x y)
    (z : ℝ × ℝ) :
    0 ≤ kCandMoll θ z := by
  dsimp only [kCandMoll, convolution_def]
  have hsing : volume ({z} : Set (ℝ × ℝ)) = 0 := by
    have heq : ({z} : Set (ℝ × ℝ)) = {z.1} ×ˢ {z.2} := by ext p; simp [Prod.ext_iff]
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  refine integral_nonneg_of_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hsing] with ξ hξ
  have hne : (z - ξ).1 ≠ 0 ∨ (z - ξ).2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hξ (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
  exact mul_nonneg (moll_nonneg hθ ξ) (hC2 _ _ hne)

lemma kCandMoll_integral {θ : ℝ} (hθ : 0 < θ) :
    ∫ z : ℝ × ℝ, kCandMoll θ z = ∫ p : ℝ × ℝ, kCand p.1 p.2 := by
  dsimp only [kCandMoll]
  rw [MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
    (moll_integrable hθ) kCand_bound_l1.1]
  simp [moll_integral hθ]

private lemma contDiff_deriv_of_contDiff {F : ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv F) := by
  have h : deriv F = fun t => fderiv ℝ F t 1 := by
    ext t
    have hd := ((hcd.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt.hasFDerivAt
    rw [hd.fderiv]; simp
  rw [h]
  exact (hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma second_diff_le_of_bound {F : ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) F) {M₂ : ℝ}
    (hM2 : ∀ t, |deriv (deriv F) t| ≤ M₂) (x s : ℝ) (hs : 0 ≤ s) :
    |F (x + s) + F (x - s) - 2 * F x| ≤ M₂ * s ^ 2 := by
  let g : ℝ → ℝ := fun t => F (x + t) + F (x - t) - 2 * F x
  let g' : ℝ → ℝ := fun t => deriv F (x + t) - deriv F (x - t)
  have hd1 : ∀ t, HasDerivAt F (deriv F t) t := fun t =>
    (hcd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := contDiff_deriv_of_contDiff hcd
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv F)) := contDiff_deriv_of_contDiff hcd1
  have hd2 : ∀ t, HasDerivAt (deriv F) (deriv (deriv F) t) t := fun t =>
    (hcd1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have d1 := (hd1 (x + t)).comp t ((hasDerivAt_id' t).const_add x)
    have d2 := (hd1 (x - t)).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id' t))
    exact ((d1.add d2).sub_const _).congr_deriv (by dsimp [g']; ring)
  have hg'_bd : ∀ t ∈ Set.Icc 0 s, |g' t| ≤ 2 * M₂ * t := fun t ht => by
    have hxt : x - t ≤ x + t := by linarith [ht.1]
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x - t) (b := x + t)
      (fun u _ => hd2 u) (hcd2.continuous.intervalIntegrable _ _)
    change |deriv F (x + t) - deriv F (x - t)| ≤ 2 * M₂ * t
    rw [← hsub]
    calc |∫ u in (x - t)..(x + t), deriv (deriv F) u|
        = ‖∫ u in (x - t)..(x + t), deriv (deriv F) u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in (x - t)..(x + t), ‖deriv (deriv F) u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxt
      _ ≤ ∫ _ in (x - t)..(x + t), M₂ :=
          intervalIntegral.integral_mono_on hxt (hcd2.continuous.norm.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun u _ => by
              rw [Real.norm_eq_abs]; exact hM2 u
      _ = 2 * M₂ * t := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcont : Continuous g' :=
    ((hcd1.continuous.comp (continuous_const.add continuous_id)).sub
      (hcd1.continuous.comp (continuous_const.sub continuous_id)))
  rw [show F (x + s) + F (x - s) - 2 * F x = g s - g 0 by
        dsimp [g]; simp only [add_zero, sub_zero]; ring,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hcont.intervalIntegrable 0 s)]
  calc |∫ t in (0 : ℝ)..s, g' t|
      = ‖∫ t in (0 : ℝ)..s, g' t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in (0 : ℝ)..s, ‖g' t‖ := intervalIntegral.norm_integral_le_integral_norm hs
    _ ≤ ∫ t in (0 : ℝ)..s, 2 * M₂ * t :=
        intervalIntegral.integral_mono_on hs (hcont.norm.intervalIntegrable 0 s)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 s) fun t ht => by
            rw [Real.norm_eq_abs]; exact hg'_bd t ht
    _ = M₂ * s ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma fderiv_rescaled {ψ : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) ψ) {θ kpow : ℝ}
    (hθ : 0 < θ) (p e : ℝ × ℝ) :
    fderiv ℝ (fun x => θ ^ (-kpow) * ψ (θ⁻¹ • x)) p e =
      θ ^ (-(kpow + 1)) * fderiv ℝ ψ (θ⁻¹ • p) e := by
  have h1 : HasFDerivAt (fun x => θ⁻¹ • x) (θ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).const_smul θ⁻¹
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ (θ⁻¹ • p)) (θ⁻¹ • p) :=
    (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h3 : HasFDerivAt (fun x : ℝ × ℝ => θ ^ (-kpow) * ψ (θ⁻¹ • x))
      (θ ^ (-kpow) • (fderiv ℝ ψ (θ⁻¹ • p)).comp (θ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    (h2.comp p h1).const_mul (θ ^ (-kpow))
  rw [h3.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
  rw [← Real.rpow_neg_one θ, ← mul_assoc, ← Real.rpow_add hθ]; congr 2; ring

private lemma fderiv_convolution_apply {f : ℝ × ℝ → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) (e z : ℝ × ℝ) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun p : ℝ × ℝ => kCand p.1 p.2)) z e =
      ((fun p => fderiv ℝ f p e) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (fun p : ℝ × ℝ => kCand p.1 p.2)) z := by
  have hd := hf_supp.hasFDerivAt_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ)
    (hf_cd.of_le (by simp)) kCand_bound_l1.1.locallyIntegrable z
  rw [hd.fderiv]
  dsimp only [convolution_def]
  have hcd_fd : Continuous (fderiv ℝ f) := (hf_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous
  have hint_clm : Integrable (fun t : ℝ × ℝ =>
      ((ContinuousLinearMap.mul ℝ ℝ).precompL (ℝ × ℝ) (fderiv ℝ f t)) (kCand (z - t).1 (z - t).2))
      volume :=
    (hf_supp.fderiv ℝ).convolutionExists_left (L := (ContinuousLinearMap.mul ℝ ℝ).precompL (ℝ × ℝ))
      hcd_fd kCand_bound_l1.1.locallyIntegrable z
  rw [ContinuousLinearMap.integral_apply hint_clm e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [ContinuousLinearMap.precompL_apply]

lemma aOp_kCandMoll_bound :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ z : ℝ × ℝ, |aOp (kCandMoll θ) z.1 z.2| ≤ C_A * θ ^ (-2 * alphaVal) := by
  obtain ⟨hk_int, C_ball, hCb0, hCball⟩ := kCand_bound_l1
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let d1_moll0 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun e p => fderiv ℝ moll0 p e
  let d2_moll0 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun e p => fderiv ℝ (d1_moll0 e) p e
  have hd1_cd : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (d1_moll0 e) := fun e =>
    (moll0_contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd2_cd : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (d2_moll0 e) := fun e =>
    ((hd1_cd e).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd_supp : ∀ {H : ℝ × ℝ → ℝ}, (∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → H p = 0) →
      ∀ e p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → fderiv ℝ H p e = 0 := fun {H} hH e p hp => by
    have hev : H =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp) fun q hq => hH q hq
    simp [hev.fderiv_eq]
  have hm0_supp : ∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → moll0 p = 0 := fun _ hp =>
    moll0_eq_zero_of_outside hp
  have hd1_supp : ∀ e p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → d1_moll0 e p = 0 := hd_supp hm0_supp
  have hd2_supp : ∀ e p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → d2_moll0 e p = 0 := fun e =>
    hd_supp (hd1_supp e) e
  have hbd_compact : ∀ (ψ : ℝ × ℝ → ℝ), Continuous ψ →
      (∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → ψ p = 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p, |ψ p| ≤ M := fun ψ hc hzero => by
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hc.abs.continuousOn
    refine ⟨|ψ p₀|, abs_nonneg _, fun p => ?_⟩
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ × ℝ) 1
    · exact hp₀ hp
    · rw [hzero p hp, abs_zero]; exact abs_nonneg _
  obtain ⟨M0, hM0_nn, hM0⟩ := hbd_compact moll0 moll0_contDiff.continuous hm0_supp
  obtain ⟨Mx, hMx0, hMx⟩ := hbd_compact (d2_moll0 e1) (hd2_cd e1).continuous (hd2_supp e1)
  obtain ⟨My, _, hMy⟩ := hbd_compact (d2_moll0 e2) (hd2_cd e2).continuous (hd2_supp e2)
  let M2 : ℝ := max Mx My
  have hM2_nn : 0 ≤ M2 := le_trans hMx0 (le_max_left _ _)
  let C_A : ℝ := 4 * ((M2 * C_ball) / (2 - alphaVal) + 4 * (M0 * C_ball) / alphaVal) + 1
  refine ⟨C_A, by positivity [alphaVal_pos, alphaVal_lt_two], fun θ hθ hθ1 z => ?_⟩
  have hmoll_int_ball : ∀ {ψ : ℝ × ℝ → ℝ}, Continuous ψ → ∀ {M : ℝ}, 0 ≤ M →
      (∀ p, |ψ p| ≤ M) → (∀ p, p ∉ Metric.closedBall (0 : ℝ × ℝ) 1 → ψ p = 0) →
      ∀ (kpow : ℝ) (z0 : ℝ × ℝ),
        |((fun p => θ ^ (-kpow) * ψ (θ⁻¹ • p)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (fun p => kCand p.1 p.2)) z0| ≤
          M * C_ball * (θ ^ (-kpow) * θ ^ (2 - alphaVal)) := by
    intro ψ hψ_cont M hM hψ_bd hψ_supp kpow z0
    rw [convolution_eq_swap]
    simp only [ContinuousLinearMap.mul_apply']
    have hψ_supp_r : HasCompactSupport (fun p : ℝ × ℝ => θ ^ (-kpow) * ψ (θ⁻¹ • p)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 θ) fun p hp => by
        by_contra hnot; apply hp; change θ ^ (-kpow) * ψ (θ⁻¹ • p) = 0
        rw [hψ_supp _ (inv_smul_notMem_closedBall_one hθ hnot), mul_zero]
    have hex_int := convolutionExistsAt_iff_integrable_swap.mp
      (hψ_supp_r.convolutionExists_left (L := ContinuousLinearMap.mul ℝ ℝ)
        (continuous_const.mul (hψ_cont.comp (continuous_id.const_smul θ⁻¹)))
        hk_int.locallyIntegrable z0)
    dsimp only [ContinuousLinearMap.mul_apply'] at hex_int
    have hex_zero : ∀ t ∉ Metric.closedBall z0 θ,
        (θ ^ (-kpow) * ψ (θ⁻¹ • (z0 - t))) * kCand t.1 t.2 = 0 := fun t ht => by
      have hnt : z0 - t ∉ Metric.closedBall (0 : ℝ × ℝ) θ := fun h =>
        ht (by simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_sub_rev] using h)
      rw [hψ_supp _ (inv_smul_notMem_closedBall_one hθ hnt), mul_zero, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hex_zero]
    have hnorm_bd : ∀ t ∈ Metric.closedBall z0 θ,
        ‖(θ ^ (-kpow) * ψ (θ⁻¹ • (z0 - t))) * kCand t.1 t.2‖ ≤
          M * θ ^ (-kpow) * |kCand t.1 t.2| := fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hθ.le _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψ_bd _)
        (Real.rpow_nonneg hθ.le _)) (abs_nonneg _)).trans_eq (by ring)
    refine ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans ?_
    refine (setIntegral_mono_on hex_int.norm.integrableOn (hk_int.abs.const_mul _).integrableOn
      measurableSet_closedBall hnorm_bd).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hCball z0 θ hθ hθ1)
      (mul_nonneg hM (Real.rpow_nonneg hθ.le _))).trans_eq (by ring)
  have hF_bd : ∀ z0 : ℝ × ℝ, |kCandMoll θ z0| ≤ M0 * C_ball * θ ^ (-alphaVal) := fun z0 => by
    have h2 : θ ^ (-2 : ℝ) * θ ^ (2 - alphaVal) = θ ^ (-alphaVal) := by
      rw [← Real.rpow_add hθ]; congr 1; ring
    exact (hmoll_int_ball moll0_contDiff.continuous hM0_nn hM0 hm0_supp 2 z0).trans_eq (by rw [h2])
  have hF_d2_eq : ∀ e z0 : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ (kCandMoll θ) p e) z0 e =
      ((fun p => θ ^ (-4 : ℝ) * d2_moll0 e (θ⁻¹ • p)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (fun p => kCand p.1 p.2)) z0 := fun e z0 => by
    let f1 : ℝ × ℝ → ℝ := fun p => θ ^ (-3 : ℝ) * d1_moll0 e (θ⁻¹ • p)
    have hf1_eq : (fun p => fderiv ℝ (kCandMoll θ) p e) =
        (f1 ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun p => kCand p.1 p.2)) := by
      ext p; dsimp only [kCandMoll]
      rw [fderiv_convolution_apply (moll_contDiff θ) (moll_hasCompactSupport hθ) e p]
      congr 1; funext q
      exact (fderiv_rescaled moll0_contDiff hθ q e).trans (by dsimp [f1, d1_moll0]; norm_num)
    have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) f1 := contDiff_const.mul ((hd1_cd e).comp
      ((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (id : ℝ × ℝ → ℝ × ℝ)).const_smul θ⁻¹))
    have hf1_supp : HasCompactSupport f1 :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 θ) fun p hp => by
        by_contra hnot; apply hp
        dsimp [f1]; rw [hd1_supp e _ (inv_smul_notMem_closedBall_one hθ hnot), mul_zero]
    rw [hf1_eq, fderiv_convolution_apply hf1_cd hf1_supp e z0]
    congr 1; funext q
    exact (fderiv_rescaled (hd1_cd e) hθ q e).trans (by dsimp [d2_moll0, d1_moll0]; norm_num)
  have hF_d2_bd : ∀ e M, 0 ≤ M → (∀ p, |d2_moll0 e p| ≤ M) →
      ∀ z0, |fderiv ℝ (fun p => fderiv ℝ (kCandMoll θ) p e) z0 e| ≤
        M * C_ball * θ ^ (-2 - alphaVal) := fun e M hM hbd z0 => by
    have h4 : θ ^ (-4 : ℝ) * θ ^ (2 - alphaVal) = θ ^ (-2 - alphaVal) := by
      rw [← Real.rpow_add hθ]; congr 1; ring
    rw [hF_d2_eq e z0]
    exact (hmoll_int_ball (hd2_cd e).continuous hM hbd (hd2_supp e) 4 z0).trans_eq (by rw [h4])
  have hCD := kCandMoll_contDiff hθ
  have hLine_bd : ∀ (G : ℝ → ℝ) (z0 : ℝ), ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ t, |deriv (deriv G) t| ≤ M2 * C_ball * θ ^ (-2 - alphaVal)) →
      (∀ t, |G t| ≤ M0 * C_ball * θ ^ (-alphaVal)) →
      |∫ s in Set.Ioi (0 : ℝ), (G (z0 + s) + G (z0 - s) - 2 * G z0) / s ^ (1 + alphaVal)| ≤
        ((M2 * C_ball) / (2 - alphaVal) + 4 * (M0 * C_ball) / alphaVal) * θ ^ (-2 * alphaVal) := by
    intro G z0 hGd hG2 hG0
    let inv : ℝ → ℝ := fun s => (G (z0 + s) + G (z0 - s) - 2 * G z0) / s ^ (1 + alphaVal)
    have hmaj1 : IntegrableOn (fun s : ℝ => (M2 * C_ball * θ ^ (-2 - alphaVal)) * s ^ (1 - alphaVal))
        (Set.Ioc 0 θ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num [alphaVal])).const_mul _)
    have hmaj2 : IntegrableOn (fun s : ℝ => (4 * M0 * C_ball * θ ^ (-alphaVal)) * s ^ (-1 - alphaVal))
        (Set.Ioi θ) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal]) hθ).const_mul _
    have hc : ContinuousOn inv (Set.Ioi 0) :=
      ((((hGd.continuous.comp (continuous_const.add continuous_id)).add
        (hGd.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const).continuousOn.div
        (ContinuousOn.rpow_const continuousOn_id fun _ hs' => Or.inl (Set.mem_Ioi.mp hs').ne')
        fun _ hs' => (Real.rpow_pos_of_pos hs' _).ne')
    have hinv_bd1 : ∀ s ∈ Set.Ioc 0 θ,
        |inv s| ≤ (M2 * C_ball * θ ^ (-2 - alphaVal)) * s ^ (1 - alphaVal) := fun s hs => by
      have hsd := second_diff_le_of_bound hGd hG2 z0 s hs.1.le
      calc |inv s| = |G (z0 + s) + G (z0 - s) - 2 * G z0| / s ^ (1 + alphaVal) := by
            dsimp only [inv]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        _ ≤ (M2 * C_ball * θ ^ (-2 - alphaVal) * s ^ 2) / s ^ (1 + alphaVal) :=
            div_le_div_of_nonneg_right hsd (Real.rpow_nonneg hs.1.le _)
        _ = (M2 * C_ball * θ ^ (-2 - alphaVal)) * s ^ (1 - alphaVal) := by
            rw [← Real.rpow_natCast s 2, div_eq_mul_inv, ← Real.rpow_neg hs.1.le, mul_assoc,
              ← Real.rpow_add hs.1]; congr 2; ring
    have hinv_bd2 : ∀ s ∈ Set.Ioi θ,
        |inv s| ≤ (4 * M0 * C_ball * θ ^ (-alphaVal)) * s ^ (-1 - alphaVal) := fun s hs => by
      have hs0 : 0 < s := lt_trans hθ hs
      have h4 : |G (z0 + s) + G (z0 - s) - 2 * G z0| ≤ 4 * M0 * C_ball * θ ^ (-alphaVal) :=
        calc |G (z0 + s) + G (z0 - s) - 2 * G z0|
            = |(G (z0 + s) + G (z0 - s)) + -(2 * G z0)| := by ring_nf
          _ ≤ |G (z0 + s) + G (z0 - s)| + |-(2 * G z0)| := abs_add_le _ _
          _ ≤ (|G (z0 + s)| + |G (z0 - s)|) + 2 * |G z0| :=
              add_le_add (abs_add_le _ _)
                (by rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
          _ ≤ (M0 * C_ball * θ ^ (-alphaVal) + M0 * C_ball * θ ^ (-alphaVal)) +
                2 * (M0 * C_ball * θ ^ (-alphaVal)) :=
              add_le_add (add_le_add (hG0 _) (hG0 _))
                (mul_le_mul_of_nonneg_left (hG0 _) (by norm_num))
          _ = 4 * M0 * C_ball * θ ^ (-alphaVal) := by ring
      calc |inv s| = |G (z0 + s) + G (z0 - s) - 2 * G z0| / s ^ (1 + alphaVal) := by
            dsimp only [inv]; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
        _ ≤ (4 * M0 * C_ball * θ ^ (-alphaVal)) / s ^ (1 + alphaVal) :=
            div_le_div_of_nonneg_right h4 (Real.rpow_nonneg hs0.le _)
        _ = (4 * M0 * C_ball * θ ^ (-alphaVal)) * s ^ (-1 - alphaVal) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le]; congr 2; ring
    have h1_int := hmaj1.mono' ((hc.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by rw [Real.norm_eq_abs]; exact hinv_bd1 s hs)
    have h2_int := hmaj2.mono' ((hc.mono (Set.Ioi_subset_Ioi hθ.le)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by rw [Real.norm_eq_abs]; exact hinv_bd2 s hs)
    have h1 : |∫ s in Set.Ioc 0 θ, inv s| ≤ (M2 * C_ball) / (2 - alphaVal) * θ ^ (-2 * alphaVal) := by
      have hm1 := (setIntegral_mono_on h1_int.norm hmaj1 measurableSet_Ioc fun s hs => by
        rw [Real.norm_eq_abs]; exact hinv_bd1 s hs)
      have hr1 : ∫ s in Set.Ioc 0 θ, s ^ (1 - alphaVal) = θ ^ (2 - alphaVal) / (2 - alphaVal) := by
        rw [← intervalIntegral.integral_of_le hθ.le, integral_rpow (Or.inl (by norm_num [alphaVal])),
          Real.zero_rpow (by norm_num [alphaVal]), sub_zero, show (1 - alphaVal + 1 : ℝ) = 2 - alphaVal by ring]
      rw [integral_const_mul, hr1] at hm1
      refine ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans (hm1.trans_eq ?_)
      rw [show (M2 * C_ball * θ ^ (-2 - alphaVal)) * (θ ^ (2 - alphaVal) / (2 - alphaVal)) =
        (M2 * C_ball) / (2 - alphaVal) * (θ ^ (-2 - alphaVal) * θ ^ (2 - alphaVal)) by ring,
        ← Real.rpow_add hθ]; congr 2; ring
    have h2 : |∫ s in Set.Ioi θ, inv s| ≤ 4 * (M0 * C_ball) / alphaVal * θ ^ (-2 * alphaVal) := by
      have hm2 := (setIntegral_mono_on h2_int.norm hmaj2 measurableSet_Ioi fun s hs => by
        rw [Real.norm_eq_abs]; exact hinv_bd2 s hs)
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num [alphaVal]) hθ,
        show (-1 - alphaVal + 1 : ℝ) = -alphaVal by ring] at hm2
      refine ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)).trans (hm2.trans_eq ?_)
      rw [show (4 * M0 * C_ball * θ ^ (-alphaVal)) * (-(θ ^ (-alphaVal)) / (-alphaVal)) =
        4 * (M0 * C_ball) / alphaVal * (θ ^ (-alphaVal) * θ ^ (-alphaVal)) by ring,
        ← Real.rpow_add hθ]; congr 2; ring
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 θ ∪ Set.Ioi θ := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h => (le_or_gt s θ).imp (fun hle => ⟨h, hle⟩) id, fun h => h.elim (·.1) (lt_trans hθ)⟩
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1_int h2_int]
    exact (abs_add_le _ _).trans (by linarith)
  have deriv_line_eq : ∀ {H : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) H →
      ∀ (p0 e : ℝ × ℝ) (u : ℝ),
        deriv (fun v : ℝ => H (p0 + v • e)) u = fderiv ℝ H (p0 + u • e) e := fun {H} hH p0 e u =>
    ((hH.differentiable (by simp)).differentiableAt (x := p0 + u • e)).hasFDerivAt.comp_hasDerivAt u
      (by simpa using (hasDerivAt_id' u).smul_const e) |>.deriv
  have hline_bd2 : ∀ (p0 e : ℝ × ℝ) (M : ℝ), 0 ≤ M → (∀ p, |d2_moll0 e p| ≤ M) →
      ∀ t, |deriv (deriv fun v : ℝ => kCandMoll θ (p0 + v • e)) t| ≤
        M * C_ball * θ ^ (-2 - alphaVal) := fun p0 e M hM hbd t => by
    have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (kCandMoll θ) p e) :=
      (hCD.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hd1_eq : (fun u => deriv (fun v : ℝ => kCandMoll θ (p0 + v • e)) u) =
        fun u => fderiv ℝ (kCandMoll θ) (p0 + u • e) e :=
      funext fun u => deriv_line_eq hCD p0 e u
    change |deriv (fun u => deriv (fun v : ℝ => kCandMoll θ (p0 + v • e)) u) t| ≤ _
    rw [hd1_eq, deriv_line_eq hcd1 p0 e t]
    exact hF_d2_bd e M hM hbd (p0 + t • e)
  have hx_line : (fun u => kCandMoll θ (u, z.2)) = fun v => kCandMoll θ ((0, z.2) + v • e1) := by
    ext v; simp [e1]
  have hy_line : (fun u => kCandMoll θ (z.1, u)) = fun v => kCandMoll θ ((z.1, 0) + v • e2) := by
    ext v; simp [e2]
  have hx := hLine_bd (fun u => kCandMoll θ (u, z.2)) z.1
    (hCD.comp (contDiff_id.prodMk contDiff_const))
    (by simpa [hx_line] using hline_bd2 (0, z.2) e1 M2 hM2_nn fun p => (hMx p).trans (le_max_left _ _))
    fun u => hF_bd (u, z.2)
  have hy := hLine_bd (fun u => kCandMoll θ (z.1, u)) z.2
    (hCD.comp (contDiff_const.prodMk contDiff_id))
    (by simpa [hy_line] using hline_bd2 (z.1, 0) e2 M2 hM2_nn fun p => (hMy p).trans (le_max_right _ _))
    fun u => hF_bd (z.1, u)
  have hθ1 : 1 ≤ θ ^ (-2 * alphaVal) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ hθ1 (by linarith [alphaVal_pos])
  change |2 * (hxOp (kCandMoll θ) z.1 z.2 + hyOp (kCandMoll θ) z.1 z.2)| ≤ _
  have hadd : |2 * (hxOp (kCandMoll θ) z.1 z.2 + hyOp (kCandMoll θ) z.1 z.2)| ≤
      4 * ((M2 * C_ball) / (2 - alphaVal) + 4 * (M0 * C_ball) / alphaVal) * θ ^ (-2 * alphaVal) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hy))
      (by norm_num)).trans_eq (by ring)
  exact hadd.trans (by dsimp only [C_A]; nlinarith [hθ1])

end C47aHardyLittlewoodUB
