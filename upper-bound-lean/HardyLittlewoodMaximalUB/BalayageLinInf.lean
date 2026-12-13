module

public import HardyLittlewoodMaximalUB.BalayageHeat


@[expose] public section

open MeasureTheory Metric Set
open scoped Topology

namespace C47aHardyLittlewoodUB


noncomputable def tent1D (δ x₀ t : ℝ) : ℝ := max 0 (1 - |t - x₀| / δ)

lemma tent1D_nonneg (δ x₀ t : ℝ) : 0 ≤ tent1D δ x₀ t := le_max_left _ _

lemma tent1D_le_one {δ : ℝ} (hδ : 0 < δ) (x₀ t : ℝ) : tent1D δ x₀ t ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ |t - x₀| / δ := div_nonneg (abs_nonneg _) hδ.le
  linarith

lemma tent1D_continuous {δ : ℝ} (x₀ : ℝ) : Continuous (tent1D δ x₀) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))

lemma tent1D_eq_zero {δ : ℝ} (hδ : 0 < δ) (x₀ t : ℝ) (ht : δ ≤ |t - x₀|) :
    tent1D δ x₀ t = 0 := by
  refine max_eq_left ?_
  have h1 : 1 ≤ |t - x₀| / δ := (one_le_div hδ).mpr ht
  linarith

lemma tent1D_integrable {δ : ℝ} (hδ : 0 < δ) (x₀ : ℝ) : Integrable (tent1D δ x₀) volume := by
  refine (tent1D_continuous x₀).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ + x₀) (b := δ + x₀)) ?_
  intro t ht
  rw [Function.mem_support, ne_eq] at ht
  by_contra hnot
  apply ht
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  refine tent1D_eq_zero hδ x₀ t ?_
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma integral_tent1D {δ : ℝ} (hδ : 0 < δ) (x₀ : ℝ) : ∫ t : ℝ, tent1D δ x₀ t = δ := by
  have hsh : ∫ t : ℝ, tent1D δ x₀ t = ∫ t : ℝ, tent1D δ 0 t := by
    rw [← integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (tent1D δ 0) x₀]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp [tent1D])
  rw [hsh]
  have hsup : ∫ t : ℝ, tent1D δ 0 t = ∫ t in Ioc (-δ) δ, tent1D δ 0 t := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (-δ) δ
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      refine tent1D_eq_zero hδ 0 t ?_
      rw [sub_zero]
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  rw [hsup, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((tent1D_continuous 0).intervalIntegrable (-δ) 0)
      ((tent1D_continuous 0).intervalIntegrable 0 δ)]
  have hL : ∫ t in (-δ)..0, tent1D δ 0 t = ∫ t in (-δ)..0, (1 + δ⁻¹ * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : -δ ≤ 0), Set.mem_Icc] at ht
    simp only [tent1D, sub_zero, abs_of_nonpos ht.2]
    rw [max_eq_right (by have : (-t) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith); linarith)]
    ring
  have hR : ∫ t in (0)..δ, tent1D δ 0 t = ∫ t in (0)..δ, (1 - δ⁻¹ * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hδ.le, Set.mem_Icc] at ht
    simp only [tent1D, sub_zero, abs_of_nonneg ht.1]
    rw [max_eq_right (by have : t / δ ≤ 1 := (div_le_one hδ).mpr ht.2; linarith)]
    ring
  have hiL : IntervalIntegrable (fun t : ℝ => δ⁻¹ * t) volume (-δ) 0 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-δ) 0
  have hiR : IntervalIntegrable (fun t : ℝ => δ⁻¹ * t) volume 0 δ :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 δ
  have hevL : ∫ t in (-δ)..0, (1 + δ⁻¹ * t) = δ / 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hiL,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; field_simp [hδ.ne']; ring
  have hevR : ∫ t in (0)..δ, (1 - δ⁻¹ * t) = δ / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hiR,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; field_simp [hδ.ne']; ring
  linarith

noncomputable def tent2D (δ : ℝ) (x₀ x : ℝ × ℝ) : ℝ :=
  (δ ^ 2)⁻¹ * (tent1D δ x₀.1 x.1 * tent1D δ x₀.2 x.2)

lemma tent2D_nonneg (δ : ℝ) (x₀ x : ℝ × ℝ) : 0 ≤ tent2D δ x₀ x :=
  mul_nonneg (by positivity) (mul_nonneg (tent1D_nonneg _ _ _) (tent1D_nonneg _ _ _))

lemma tent2D_eq_zero {δ : ℝ} (hδ : 0 < δ) (x₀ x : ℝ × ℝ)
    (hx : δ ≤ max |x.1 - x₀.1| |x.2 - x₀.2|) : tent2D δ x₀ x = 0 := by
  unfold tent2D
  rcases le_max_iff.mp hx with h1 | h2
  · rw [tent1D_eq_zero hδ x₀.1 x.1 h1, zero_mul, mul_zero]
  · rw [tent1D_eq_zero hδ x₀.2 x.2 h2, mul_zero, mul_zero]

lemma tent2D_heatAdm {δ : ℝ} (hδ : 0 < δ) (x₀ : ℝ × ℝ) : HeatAdm (tent2D δ x₀) := by
  have hc : Continuous (tent2D δ x₀) :=
    continuous_const.mul (((tent1D_continuous x₀.1).comp continuous_fst).mul
      ((tent1D_continuous x₀.2).comp continuous_snd))
  have hi : Integrable (tent2D δ x₀) volume := by
    rw [Measure.volume_eq_prod]
    exact ((tent1D_integrable hδ x₀.1).mul_prod (tent1D_integrable hδ x₀.2)).const_mul _
  refine ⟨hc, hi, (δ ^ 2)⁻¹, by positivity, fun x => ?_⟩
  rw [abs_of_nonneg (tent2D_nonneg δ x₀ x)]
  refine mul_le_of_le_one_right (by positivity) ?_
  nlinarith [tent1D_le_one hδ x₀.1 x.1, tent1D_nonneg δ x₀.1 x.1,
    tent1D_le_one hδ x₀.2 x.2, tent1D_nonneg δ x₀.2 x.2]

lemma integral_tent2D {δ : ℝ} (hδ : 0 < δ) (x₀ : ℝ × ℝ) : ∫ x : ℝ × ℝ, tent2D δ x₀ x = 1 := by
  rw [show tent2D δ x₀ = fun x => (δ ^ 2)⁻¹ * (tent1D δ x₀.1 x.1 * tent1D δ x₀.2 x.2) from rfl,
    integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (tent1D δ x₀.1) (tent1D δ x₀.2),
    integral_tent1D hδ x₀.1, integral_tent1D hδ x₀.2]
  field_simp [hδ.ne']

lemma abs_integral_mul_le_l2 {f g : ℝ × ℝ → ℝ} (hf : HeatAdm f) (hg : HeatAdm g) :
    |∫ x : ℝ × ℝ, f x * g x| ^ 2 ≤ (∫ x : ℝ × ℝ, f x ^ 2) * ∫ x : ℝ × ℝ, g x ^ 2 := by
  set a : ℝ := ∫ x : ℝ × ℝ, f x ^ 2
  set b : ℝ := ∫ x : ℝ × ℝ, |f x * g x|
  set c : ℝ := ∫ x : ℝ × ℝ, g x ^ 2
  have ha0 : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun _ => abs_nonneg _
  have hc0 : 0 ≤ c := integral_nonneg fun _ => sq_nonneg _
  have hpoly : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c := fun t => by
    have h1 : Integrable (fun x : ℝ × ℝ => (|f x| - t * |g x|) ^ 2) volume :=
      (hf.abs.sub (hg.abs.smul t)).sq.2.1
    have h2 : ∀ x : ℝ × ℝ, (|f x| - t * |g x|) ^ 2 =
        f x ^ 2 - 2 * t * |f x * g x| + t ^ 2 * g x ^ 2 := fun x => by
      calc (|f x| - t * |g x|) ^ 2
          = |f x| ^ 2 - 2 * t * (|f x| * |g x|) + t ^ 2 * |g x| ^ 2 := by ring
        _ = f x ^ 2 - 2 * t * |f x * g x| + t ^ 2 * g x ^ 2 := by rw [sq_abs, sq_abs, abs_mul]
    have h3 : Integrable (fun x : ℝ × ℝ => f x ^ 2 - 2 * t * |f x * g x|) volume :=
      hf.sq.2.1.sub ((hf.mul hg).abs.2.1.const_mul (2 * t))
    have hnn := integral_nonneg (μ := (volume : Measure (ℝ × ℝ)))
      fun x => sq_nonneg (|f x| - t * |g x|)
    rw [integral_congr_ae (Filter.Eventually.of_forall h2),
      integral_add h3 (hg.sq.2.1.const_mul (t ^ 2)),
      integral_sub hf.sq.2.1 ((hf.mul hg).abs.2.1.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    change 0 ≤ a - 2 * t * b + t ^ 2 * c at hnn
    linarith
  have hbsq : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le hc0 with hc0' | hc_pos
    · have hb_eq : b = 0 := by
        by_contra hb_ne
        have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb_ne)
        have hbad := hpoly ((a + 1) / (2 * b))
        rw [← hc0', mul_zero, add_zero] at hbad
        have hcalc : 2 * ((a + 1) / (2 * b)) * b = a + 1 := by field_simp [hb_pos.ne']
        linarith
      rw [hb_eq, ← hc0']; simp
    · have hopt := hpoly (b / c)
      have hcalc : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by
        field_simp [hc_pos.ne']; ring
      rw [hcalc] at hopt
      exact (div_le_iff₀ hc_pos).mp (by linarith)
  have habs : |∫ x : ℝ × ℝ, f x * g x| ≤ b := by
    simpa [Real.norm_eq_abs, b] using norm_integral_le_integral_norm (fun x => f x * g x)
  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hbsq

noncomputable def cInfDecay : ℝ := (cL2Decay / 3) ^ (-2 / alphaVal)

lemma cInfDecay_pos : 0 < cInfDecay := by
  unfold cInfDecay; exact Real.rpow_pos_of_pos (div_pos cL2Decay_pos (by norm_num)) _

lemma balayageIter_linf_le_decay {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k)
    {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) (x₀ : ℝ × ℝ) :
    |balayageIter ε k u x₀| ≤
      cInfDecay * ((k : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y| := by
  set m : ℕ := k / 2
  have hm1 : 1 ≤ m := Nat.div_pos hk (by norm_num)
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have ht_pos : 0 < tStep ε := tStep_pos hε
  have hk_le_3m : (k : ℝ) ≤ 3 * (m : ℝ) := by
    have hk_le : k ≤ 2 * m + 1 := by omega
    have h1 : (1 : ℕ) ≤ m := hm1
    have : k ≤ 3 * m := by omega
    exact_mod_cast this
  have hpow_m : (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) ≤
      cInfDecay * ((k : ℝ) * tStep ε) ^ (-2 / alphaVal) := by
    have hcm : 0 < cL2Decay * (m : ℝ) * tStep ε :=
      mul_pos (mul_pos cL2Decay_pos (Nat.cast_pos.mpr hm1)) ht_pos
    have hck : 0 < (k : ℝ) * tStep ε := mul_pos (Nat.cast_pos.mpr (by omega)) ht_pos
    have h3 : (cL2Decay / 3) * ((k : ℝ) * tStep ε) ≤ cL2Decay * (m : ℝ) * tStep ε := by
      have : (k : ℝ) / 3 ≤ (m : ℝ) := by linarith
      have := cL2Decay_pos
      calc (cL2Decay / 3) * ((k : ℝ) * tStep ε) = cL2Decay * ((k : ℝ) / 3) * tStep ε := by ring
        _ ≤ cL2Decay * (m : ℝ) * tStep ε := by gcongr
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos cL2Decay_pos (by norm_num)) hck) h3
      (show -2 / alphaVal ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) ha_pos.le)
    rw [Real.mul_rpow (div_pos cL2Decay_pos (by norm_num)).le hck.le] at hle
    exact hle
  have heven : ∀ x : ℝ × ℝ, |balayageIter ε (2 * m) u x| ≤
      (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y| := by
    intro x
    set F := balayageIter ε (2 * m) u
    have hF : HeatAdm F := balayageIter_heatAdm hε (2 * m) hu
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hF.1.continuousAt η hη
    set δ : ℝ := min δ₀ 1 / 2
    have hδ : 0 < δ := by positivity
    set ψ := tent2D δ x
    have hψ := tent2D_heatAdm hδ x
    have hψ_l1 : ∫ y : ℝ × ℝ, |ψ y| = 1 := by
      simp_rw [show ∀ y : ℝ × ℝ, |ψ y| = ψ y from fun y => abs_of_nonneg (tent2D_nonneg δ x y)]
      exact integral_tent2D hδ x
    have hclose : |F x - ∫ y : ℝ × ℝ, ψ y * F y| ≤ η := by
      have hid : F x = ∫ y : ℝ × ℝ, ψ y * F x := by
        rw [integral_mul_const, integral_tent2D hδ x, one_mul]
      rw [hid, ← integral_sub (hψ.2.1.mul_const (F x)) (hψ.mul hF).2.1]
      have hsub_int : Integrable (fun y => ψ y * (F x - F y)) volume :=
        ((hψ.2.1.mul_const (F x)).sub (hψ.mul hF).2.1).congr
          (Filter.Eventually.of_forall fun y => by simp; ring)
      have hnm : ∀ y : ℝ × ℝ, |ψ y * (F x - F y)| ≤ η * ψ y := fun y => by
        by_cases hy : max |y.1 - x.1| |y.2 - x.2| < δ
        · have hdist : dist y x < δ₀ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact hy.trans_le (by dsimp [δ]; linarith [min_le_left δ₀ 1])
          have habs : |F x - F y| ≤ η := by
            rw [abs_sub_comm, ← Real.dist_eq]; exact (hball hdist).le
          rw [abs_mul, abs_of_nonneg (tent2D_nonneg δ x y)]
          exact (mul_le_mul_of_nonneg_left habs (tent2D_nonneg δ x y)).trans_eq (mul_comm _ _)
        · push Not at hy
          dsimp [ψ]
          rw [tent2D_eq_zero hδ x y hy, zero_mul, abs_zero, mul_zero]
      calc |∫ y : ℝ × ℝ, (ψ y * F x - ψ y * F y)|
          = |∫ y : ℝ × ℝ, ψ y * (F x - F y)| := by
            refine congrArg abs (integral_congr_ae (Filter.Eventually.of_forall fun y => by ring))
        _ ≤ ∫ y : ℝ × ℝ, ‖ψ y * (F x - F y)‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => ψ y * (F x - F y))
        _ ≤ ∫ y : ℝ × ℝ, η * ψ y := by
            refine integral_mono hsub_int.norm (hψ.2.1.const_mul η) fun y => ?_
            simpa [Real.norm_eq_abs] using hnm y
        _ = η := by rw [integral_const_mul, integral_tent2D hδ x, mul_one]
    have hmul_eq : ∫ y : ℝ × ℝ, ψ y * F y =
        ∫ y : ℝ × ℝ, balayageIter ε m ψ y * balayageIter ε m u y := by
      dsimp [F]
      rw [show 2 * m = m + m by ring, balayageIter_add]
      exact integral_mul_balayageIter hε m hψ (balayageIter_heatAdm hε m hu)
    have hcs := abs_integral_mul_le_l2 (balayageIter_heatAdm hε m hψ) (balayageIter_heatAdm hε m hu)
    have hL1 := integral_sq_balayageIter_le hε hm1 hψ
    have hL2 := integral_sq_balayageIter_le hε hm1 hu
    rw [hψ_l1, one_pow, mul_one] at hL1
    have hprod_sq : (∫ y : ℝ × ℝ, balayageIter ε m ψ y ^ 2) * (∫ y : ℝ × ℝ, balayageIter ε m u y ^ 2) ≤
        ((cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y|) ^ 2 := by
      have hr1 : 0 ≤ (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) :=
        Real.rpow_nonneg (by have := cL2Decay_pos; positivity) (-2 / alphaVal)
      calc _ ≤ (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) *
            ((cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * (∫ y : ℝ × ℝ, |u y|) ^ 2) :=
          mul_le_mul hL1 hL2 (integral_nonneg fun _ => sq_nonneg _) hr1
        _ = ((cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y|) ^ 2 := by ring
    have hpair : |∫ y : ℝ × ℝ, ψ y * F y| ≤
        (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y| := by
      rw [hmul_eq]
      have hr_nonneg : 0 ≤ (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y| :=
        mul_nonneg (Real.rpow_nonneg (by have := cL2Decay_pos; positivity) _)
          (integral_nonneg fun _ => abs_nonneg _)
      exact le_of_sq_le_sq (hcs.trans hprod_sq) hr_nonneg
    have hlt := abs_sub_le (F x) (∫ y : ℝ × ℝ, ψ y * F y) 0
    rw [sub_zero, sub_zero] at hlt
    linarith
  have hk_bd : (cL2Decay * (m : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y| ≤
      cInfDecay * ((k : ℝ) * tStep ε) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, |u y| :=
    mul_le_mul_of_nonneg_right hpow_m (integral_nonneg fun _ => abs_nonneg _)
  have hk_split : k = 2 * m ∨ k = 2 * m + 1 := by omega
  rcases hk_split with hk_eq | hk_eq
  · rw [hk_eq] at hk_bd ⊢
    exact (heven x₀).trans hk_bd
  · rw [hk_eq, balayageIter_succ]
    rw [hk_eq] at hk_bd
    exact (balayageP_bound hε (balayageIter_heatAdm hε (2 * m) hu) heven x₀).trans hk_bd

end C47aHardyLittlewoodUB
