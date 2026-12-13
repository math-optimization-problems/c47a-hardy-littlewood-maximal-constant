module

public import HardyLittlewoodMaximalUB.BalayageLinInf


@[expose] public section

open MeasureTheory Metric Set
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma HeatAdm.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ × ℝ → ℝ)
    (hF : ∀ i ∈ s, HeatAdm (F i)) : HeatAdm (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HeatAdm.zero
  | @insert a t ha ih =>
    have ha' := hF a (Finset.mem_insert_self a t)
    have ht' := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using ha'.add ht'

lemma balayageP_zero (ε : ℝ) (x : ℝ × ℝ) : balayageP ε (fun _ => (0 : ℝ)) x = 0 := by
  have hb0 : ∀ (r : ℝ) (y : ℝ × ℝ), boxAvg r (fun _ => (0 : ℝ)) y = 0 := fun _ _ => by simp [boxAvg]
  have hm0 : ∀ y : ℝ × ℝ, markovM ε (fun _ => (0 : ℝ)) y = 0 := fun y => by
    simp [markovM, axialJumpX, axialJumpY]
  unfold balayageP
  rw [show boxAvg (ε / 2) (fun _ => (0 : ℝ)) = fun _ => 0 from funext (hb0 _),
    show markovM ε (fun _ => (0 : ℝ)) = fun _ => 0 from funext hm0, hb0]

lemma balayageP_add {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (x : ℝ × ℝ) : balayageP ε (fun y => u y + v y) x = balayageP ε u x + balayageP ε v x := by
  have hb_add : ∀ {r : ℝ} {f g : ℝ × ℝ → ℝ}, 0 < r → HeatAdm f → HeatAdm g →
      ∀ y, boxAvg r (fun z => f z + g z) y = boxAvg r f y + boxAvg r g y := by
    intro r f g _ hf hg y
    have : IsFiniteMeasure (volume.restrict (boxSet r)) := isFiniteMeasure_boxSet r
    have hf_i : Integrable (fun z => f (y + z)) (volume.restrict (boxSet r)) :=
      (integrable_const hf.2.2.choose).mono' (hf.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hf.2.2.choose_spec.2 _)
    have hg_i : Integrable (fun z => g (y + z)) (volume.restrict (boxSet r)) :=
      (integrable_const hg.2.2.choose).mono' (hg.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hg.2.2.choose_spec.2 _)
    simp only [boxAvg]; rw [integral_add hf_i hg_i, mul_add]
  have hx_add : ∀ {f g : ℝ × ℝ → ℝ}, HeatAdm f → HeatAdm g →
      ∀ y, axialJumpX ε (fun z => f z + g z) y = axialJumpX ε f y + axialJumpX ε g y := by
    intro f g hf hg y
    have hf_i : Integrable (fun s => jumpKernel ε s * (f (y.1 + s, y.2) + f (y.1 - s, y.2))) volume :=
      ((jumpKernel_integrable hε).mul_const (2 * hf.2.2.choose)).mono'
        ((jumpKernel_measurable ε).aestronglyMeasurable.mul
          ((hf.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hf.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
            linarith [hf.2.2.choose_spec.2 (y.1 + s, y.2), hf.2.2.choose_spec.2 (y.1 - s, y.2)]))
            (jumpKernel_nonneg hε s))
    have hg_i : Integrable (fun s => jumpKernel ε s * (g (y.1 + s, y.2) + g (y.1 - s, y.2))) volume :=
      ((jumpKernel_integrable hε).mul_const (2 * hg.2.2.choose)).mono'
        ((jumpKernel_measurable ε).aestronglyMeasurable.mul
          ((hg.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hg.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
            linarith [hg.2.2.choose_spec.2 (y.1 + s, y.2), hg.2.2.choose_spec.2 (y.1 - s, y.2)]))
            (jumpKernel_nonneg hε s))
    simp only [axialJumpX]
    rw [show (fun s => jumpKernel ε s * (f (y.1 + s, y.2) + g (y.1 + s, y.2) +
          (f (y.1 - s, y.2) + g (y.1 - s, y.2)))) =
        fun s => jumpKernel ε s * (f (y.1 + s, y.2) + f (y.1 - s, y.2)) +
          jumpKernel ε s * (g (y.1 + s, y.2) + g (y.1 - s, y.2)) from funext fun s => by ring]
    exact integral_add hf_i hg_i
  have hm_add : ∀ {f g : ℝ × ℝ → ℝ}, HeatAdm f → HeatAdm g →
      ∀ y, markovM ε (fun z => f z + g z) y = markovM ε f y + markovM ε g y := by
    intro f g hf hg y
    have hy_add : axialJumpY ε (fun z => f z + g z) y = axialJumpY ε f y + axialJumpY ε g y :=
      hx_add hf.swap hg.swap (y.2, y.1)
    unfold markovM
    rw [hx_add hf hg y, hy_add]; ring
  have hbu := boxAvg_heatAdm (half_pos hε) hu
  have hbv := boxAvg_heatAdm (half_pos hε) hv
  unfold balayageP
  rw [show boxAvg (ε / 2) (fun y => u y + v y) = fun y => boxAvg (ε / 2) u y + boxAvg (ε / 2) v y
      from funext (hb_add (half_pos hε) hu hv),
    show markovM ε (fun y => boxAvg (ε / 2) u y + boxAvg (ε / 2) v y) =
      fun y => markovM ε (boxAvg (ε / 2) u) y + markovM ε (boxAvg (ε / 2) v) y from funext (hm_add hbu hbv),
    hb_add (half_pos hε) (markovM_heatAdm hε hbu) (markovM_heatAdm hε hbv)]

lemma balayageP_smul {ε : ℝ} (_hε : 0 < ε) (c : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    balayageP ε (fun y => c * u y) x = c * balayageP ε u x := by
  have hb : ∀ (r : ℝ) (w : ℝ × ℝ → ℝ) (y : ℝ × ℝ), boxAvg r (fun z => c * w z) y = c * boxAvg r w y := by
    intro r w y; simp only [boxAvg, integral_const_mul]; ring
  have hx : ∀ (w : ℝ × ℝ → ℝ) (y : ℝ × ℝ), axialJumpX ε (fun z => c * w z) y = c * axialJumpX ε w y := by
    intro w y; simp only [axialJumpX]
    rw [show (fun s => jumpKernel ε s * (c * w (y.1 + s, y.2) + c * w (y.1 - s, y.2))) =
      fun s => c * (jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))) from funext fun s => by ring,
      integral_const_mul]
  have hm : ∀ (w : ℝ × ℝ → ℝ) (y : ℝ × ℝ), markovM ε (fun z => c * w z) y = c * markovM ε w y := by
    intro w y; unfold markovM; rw [hx w y]
    rw [show axialJumpY ε (fun z => c * w z) y = c * axialJumpY ε w y from hx _ _]; ring
  unfold balayageP
  rw [show boxAvg (ε / 2) (fun y => c * u y) = fun y => c * boxAvg (ε / 2) u y from funext (hb _ _),
    show markovM ε (fun y => c * boxAvg (ε / 2) u y) = fun y => c * markovM ε (boxAvg (ε / 2) u) y
      from funext (hm _), hb]

lemma balayageP_sum {ε : ℝ} (hε : 0 < ε) {ι : Type*} (s : Finset ι)
    (F : ι → ℝ × ℝ → ℝ) (hF : ∀ i ∈ s, HeatAdm (F i)) (x : ℝ × ℝ) :
    balayageP ε (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, balayageP ε (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [balayageP_zero]
  | @insert a s ha ih =>
    have haF : HeatAdm (F a) := hF a (Finset.mem_insert_self a s)
    have hsF : HeatAdm (fun y => ∑ i ∈ s, F i y) :=
      HeatAdm.sum s F (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [balayageP_add hε haF hsF x, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

noncomputable def tailConst : ℝ := (1 / 2 : ℝ) ^ (1 - 2 / alphaVal) / (2 / alphaVal - 1)

lemma tailConst_pos : 0 < tailConst := by
  unfold tailConst
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have ha_lt2 : alphaVal < 2 := by norm_num [alphaVal]
  have h1 : 0 < 2 / alphaVal - 1 := sub_pos.mpr ((one_lt_div ha_pos).mpr ha_lt2)
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) h1

noncomputable def barrierV (ε : ℝ) (N : ℕ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  tStep ε * ∑ j ∈ Finset.range N, balayageIter ε j g x

lemma barrierV_zero (ε : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : barrierV ε 0 g x = 0 := by
  simp [barrierV]

lemma barrierV_nonneg {ε : ℝ} (hε : 0 < ε) (N : ℕ) {g : ℝ × ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (x : ℝ × ℝ) : 0 ≤ barrierV ε N g x :=
  mul_nonneg (tStep_pos hε).le (Finset.sum_nonneg fun j _ => balayageIter_nonneg hε j hg x)

lemma barrierV_heatAdm {ε : ℝ} (hε : 0 < ε) (N : ℕ) {g : ℝ × ℝ → ℝ} (hg : HeatAdm g) :
    HeatAdm (barrierV ε N g) :=
  (HeatAdm.sum (Finset.range N) (fun j => balayageIter ε j g)
    (fun j _ => balayageIter_heatAdm hε j hg)).smul (tStep ε)

lemma barrierV_succ {ε : ℝ} (hε : 0 < ε) (N : ℕ) {g : ℝ × ℝ → ℝ} (hg : HeatAdm g) (x : ℝ × ℝ) :
    barrierV ε (N + 1) g x = balayageP ε (barrierV ε N g) x + tStep ε * g x := by
  unfold barrierV
  rw [Finset.sum_range_succ', balayageP_smul hε,
    balayageP_sum hε (Finset.range N) (fun j => balayageIter ε j g)
      (fun j _ => balayageIter_heatAdm hε j hg) x]
  simp only [balayageIter_succ, balayageIter_zero]; ring

lemma barrierV_le_uniform {ε Mg : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hMg : 0 ≤ Mg)
    {g : ℝ × ℝ → ℝ} (hg : HeatAdm g) (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ Mg)
    (N : ℕ) (x : ℝ × ℝ) :
    barrierV ε N g x ≤ 2 * Mg + cInfDecay * tailConst * ∫ y : ℝ × ℝ, g y := by
  set t := tStep ε
  have ht_pos : 0 < t := tStep_pos hε
  have ht_lt_half : t < 1 / 2 := by
    have hpow : ε ^ alphaVal ≤ 1 := Real.rpow_le_one hε.le hε1 alphaVal_pos.le
    dsimp [t, tStep]; have : alphaVal < 8 := by norm_num [alphaVal]
    nlinarith [alphaVal_pos]
  set j₀ : ℕ := Nat.floor (1 / t) + 1
  have hj₀_ge2 : 2 ≤ j₀ := by
    have h1 : (1 : ℝ) < 1 / t := (one_lt_div ht_pos).mpr (by linarith)
    have h2 : 1 ≤ Nat.floor (1 / t) := Nat.le_floor (by norm_cast; exact h1.le)
    omega
  have hj₀_lb : 1 / 2 ≤ ((j₀ - 1 : ℕ) : ℝ) * t := by
    have hlt : 1 / t < (j₀ : ℝ) := by dsimp [j₀]; push_cast; exact Nat.lt_floor_add_one (1 / t)
    have h1 : 1 < (j₀ : ℝ) * t := (div_lt_iff₀ ht_pos).mp hlt
    rw [Nat.cast_sub (by omega : 1 ≤ j₀), Nat.cast_one]
    linarith
  have hhead_le : ∀ M : ℕ, M ≤ j₀ → t * ∑ j ∈ Finset.range M, balayageIter ε j g x ≤ 2 * Mg := by
    intro M hMj
    have hbd : ∀ j ∈ Finset.range M, balayageIter ε j g x ≤ Mg := fun j _ =>
      (le_abs_self _).trans (balayageIter_bound hε j hg (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgM y) x)
    calc t * ∑ j ∈ Finset.range M, balayageIter ε j g x
        ≤ t * ∑ _ ∈ Finset.range M, Mg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbd) ht_pos.le
      _ = (t * (M : ℝ)) * Mg := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (t * (j₀ : ℝ)) * Mg := by gcongr
      _ ≤ 2 * Mg := by
          have hj_ub : (j₀ : ℝ) ≤ 1 / t + 1 := by
            have := Nat.floor_le (div_nonneg zero_le_one ht_pos.le)
            dsimp [j₀]; push_cast; linarith
          have htj : t * (j₀ : ℝ) ≤ 2 := by
            calc t * (j₀ : ℝ) ≤ t * (1 / t + 1) := mul_le_mul_of_nonneg_left hj_ub ht_pos.le
              _ = 1 + t := by field_simp [ht_pos.ne']
              _ ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_right htj hMg
  by_cases hNj : N ≤ j₀
  · have htail_nn : 0 ≤ cInfDecay * tailConst * ∫ y : ℝ × ℝ, g y :=
      mul_nonneg (mul_nonneg cInfDecay_pos.le tailConst_pos.le) (integral_nonneg hg0)
    have h0 : barrierV ε N g x ≤ 2 * Mg := hhead_le N hNj
    linarith
  · push Not at hNj
    have hsplit : barrierV ε N g x = (t * ∑ j ∈ Finset.range j₀, balayageIter ε j g x) +
        t * ∑ j ∈ Finset.Ico j₀ N, balayageIter ε j g x := by
      unfold barrierV; rw [← Finset.sum_range_add_sum_Ico _ hNj.le]; ring
    have hg_l1 : ∫ y : ℝ × ℝ, |g y| = ∫ y : ℝ × ℝ, g y :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => abs_of_nonneg (hg0 y))
    have htail_step : ∀ j ∈ Finset.Ico j₀ N,
        t * balayageIter ε j g x ≤ cInfDecay * (∫ y : ℝ × ℝ, g y) *
          ∫ s in ((j - 1 : ℕ) : ℝ) * t..((j : ℝ) * t), s ^ (-2 / alphaVal) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj2 : 2 ≤ j := hj₀_ge2.trans hj.1
      have hlinf := (le_abs_self _).trans (balayageIter_linf_le_decay hε hj2 hg x)
      rw [hg_l1] at hlinf
      have hs_lb : 1 / 2 ≤ ((j - 1 : ℕ) : ℝ) * t :=
        hj₀_lb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hj.1 1)) ht_pos.le)
      have ha_le : ((j - 1 : ℕ) : ℝ) * t ≤ (j : ℝ) * t :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) ht_pos.le
      have hstep_int : t * ((j : ℝ) * t) ^ (-2 / alphaVal) ≤
          ∫ s in ((j - 1 : ℕ) : ℝ) * t..((j : ℝ) * t), s ^ (-2 / alphaVal) := by
        have hc : ContinuousOn (fun s : ℝ => s ^ (-2 / alphaVal)) (uIcc (((j - 1 : ℕ) : ℝ) * t) ((j : ℝ) * t)) :=
          ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (by
            rw [Set.uIcc_of_le ha_le, Set.mem_Icc] at hs; linarith)
        have hi_c : IntervalIntegrable (fun _ : ℝ => ((j : ℝ) * t) ^ (-2 / alphaVal)) volume
            (((j - 1 : ℕ) : ℝ) * t) ((j : ℝ) * t) := intervalIntegrable_const
        have hi_r : IntervalIntegrable (fun s : ℝ => s ^ (-2 / alphaVal)) volume
            (((j - 1 : ℕ) : ℝ) * t) ((j : ℝ) * t) := hc.intervalIntegrable
        have hm := intervalIntegral.integral_mono_on ha_le hi_c hi_r fun s hs =>
          Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) hs.2
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) alphaVal_pos.le)
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show (j : ℝ) * t - ((j - 1 : ℕ) : ℝ) * t = t by
            rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]; ring] at hm
        linarith
      calc t * balayageIter ε j g x
          ≤ t * (cInfDecay * ((j : ℝ) * t) ^ (-2 / alphaVal) * ∫ y : ℝ × ℝ, g y) :=
            mul_le_mul_of_nonneg_left hlinf ht_pos.le
        _ = cInfDecay * (∫ y : ℝ × ℝ, g y) * (t * ((j : ℝ) * t) ^ (-2 / alphaVal)) := by ring
        _ ≤ cInfDecay * (∫ y : ℝ × ℝ, g y) *
              ∫ s in ((j - 1 : ℕ) : ℝ) * t..((j : ℝ) * t), s ^ (-2 / alphaVal) :=
            mul_le_mul_of_nonneg_left hstep_int (mul_nonneg cInfDecay_pos.le (integral_nonneg hg0))
    have htele : ∀ b : ℕ, j₀ ≤ b →
        ∑ j ∈ Finset.Ico j₀ b, ∫ s in ((j - 1 : ℕ) : ℝ) * t..((j : ℝ) * t), s ^ (-2 / alphaVal) =
          ∫ s in ((j₀ - 1 : ℕ) : ℝ) * t..((b - 1 : ℕ) : ℝ) * t, s ^ (-2 / alphaVal) := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih, show m + 1 - 1 = m from Nat.add_sub_cancel m 1]
        have hm1_le : ((j₀ - 1 : ℕ) : ℝ) * t ≤ ((m - 1 : ℕ) : ℝ) * t :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hm 1)) ht_pos.le
        have hm2_le : ((m - 1 : ℕ) : ℝ) * t ≤ (m : ℝ) * t :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) ht_pos.le
        have hi1 : IntervalIntegrable (fun s : ℝ => s ^ (-2 / alphaVal)) volume
            (((j₀ - 1 : ℕ) : ℝ) * t) (((m - 1 : ℕ) : ℝ) * t) := by
          refine ContinuousOn.intervalIntegrable ?_
          exact ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (by
            rw [Set.uIcc_of_le hm1_le, Set.mem_Icc] at hs; linarith)
        have hi2 : IntervalIntegrable (fun s : ℝ => s ^ (-2 / alphaVal)) volume
            (((m - 1 : ℕ) : ℝ) * t) ((m : ℝ) * t) := by
          refine ContinuousOn.intervalIntegrable ?_
          exact ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (by
            rw [Set.uIcc_of_le hm2_le, Set.mem_Icc] at hs; linarith)
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have htail_bound : ∑ j ∈ Finset.Ico j₀ N,
        ∫ s in ((j - 1 : ℕ) : ℝ) * t..((j : ℝ) * t), s ^ (-2 / alphaVal) ≤ tailConst := by
      rw [htele N hNj.le]
      have ha_le_b : ((j₀ - 1 : ℕ) : ℝ) * t ≤ ((N - 1 : ℕ) : ℝ) * t :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hNj.le 1)) ht_pos.le
      rw [intervalIntegral.integral_of_le ha_le_b]
      have hioi_int : IntegrableOn (fun s : ℝ => s ^ (-2 / alphaVal)) (Set.Ioi (1 / 2 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num [alphaVal] : -2 / alphaVal < -1) (by norm_num : (0 : ℝ) < 1 / 2)
      have hsub_ioi : Set.Ioc (((j₀ - 1 : ℕ) : ℝ) * t) (((N - 1 : ℕ) : ℝ) * t) ⊆ Set.Ioi (1 / 2 : ℝ) :=
        fun s hs => lt_of_le_of_lt hj₀_lb hs.1
      have hmono := setIntegral_mono_set hioi_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
          Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hs]) _)
        (Filter.Eventually.of_forall fun _ hs => hsub_ioi hs)
      have hval : ∫ s in Set.Ioi (1 / 2 : ℝ), s ^ (-2 / alphaVal) = tailConst := by
        rw [integral_Ioi_rpow_of_lt (by norm_num [alphaVal] : -2 / alphaVal < -1) (by norm_num : (0 : ℝ) < 1 / 2)]
        unfold tailConst
        rw [show (-2 / alphaVal + 1 : ℝ) = 1 - 2 / alphaVal by ring,
          show (2 / alphaVal - 1 : ℝ) = -(1 - 2 / alphaVal) by ring, div_neg]
        ring
      linarith
    calc barrierV ε N g x
        = (t * ∑ j ∈ Finset.range j₀, balayageIter ε j g x) +
            ∑ j ∈ Finset.Ico j₀ N, t * balayageIter ε j g x := by
          rw [hsplit]; congr 1; rw [Finset.mul_sum]
      _ ≤ 2 * Mg + cInfDecay * (∫ y : ℝ × ℝ, g y) *
            ∑ j ∈ Finset.Ico j₀ N, ∫ s in ((j - 1 : ℕ) : ℝ) * t..((j : ℝ) * t), s ^ (-2 / alphaVal) := by
          refine add_le_add (hhead_le j₀ le_rfl) ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum htail_step
      _ ≤ 2 * Mg + cInfDecay * (∫ y : ℝ × ℝ, g y) * tailConst :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_bound
            (mul_nonneg cInfDecay_pos.le (integral_nonneg hg0)))
      _ = 2 * Mg + cInfDecay * tailConst * ∫ y : ℝ × ℝ, g y := by ring

end C47aHardyLittlewoodUB
