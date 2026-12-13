module

public import HardyLittlewoodMaximalUB.BalayageNash


@[expose] public section

open MeasureTheory Metric Set
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def balayageIter (ε : ℝ) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, u => u
  | k + 1, u => balayageP ε (balayageIter ε k u)

lemma balayageIter_zero (ε : ℝ) (u : ℝ × ℝ → ℝ) : balayageIter ε 0 u = u := rfl

lemma balayageIter_succ (ε : ℝ) (k : ℕ) (u : ℝ × ℝ → ℝ) :
    balayageIter ε (k + 1) u = balayageP ε (balayageIter ε k u) := rfl

lemma balayageIter_add (ε : ℝ) (a b : ℕ) (u : ℝ × ℝ → ℝ) :
    balayageIter ε (a + b) u = balayageIter ε a (balayageIter ε b u) := by
  induction a with
  | zero => simp [balayageIter]
  | succ a ih => simp [Nat.succ_add, balayageIter, ih]

lemma balayageIter_heatAdm {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    HeatAdm (balayageIter ε k u) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact balayageP_heatAdm hε ih

lemma balayageIter_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : ∀ x, 0 ≤ u x) (x : ℝ × ℝ) : 0 ≤ balayageIter ε k u x := by
  induction k generalizing x with
  | zero => exact hu x
  | succ k ih => exact balayageP_nonneg hε ih x

lemma balayageIter_mono {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u v : ℝ × ℝ → ℝ}
    (hu : HeatAdm u) (hv : HeatAdm v) (huv : ∀ x, u x ≤ v x) (x : ℝ × ℝ) :
    balayageIter ε k u x ≤ balayageIter ε k v x := by
  induction k generalizing x with
  | zero => exact huv x
  | succ k ih =>
    exact balayageP_mono hε (balayageIter_heatAdm hε k hu) (balayageIter_heatAdm hε k hv) ih x

lemma balayageIter_shift (ε : ℝ) (k : ℕ) (u : ℝ × ℝ → ℝ) (h x : ℝ × ℝ) :
    balayageIter ε k (fun y => u (y + h)) x = balayageIter ε k u (x + h) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [balayageIter_succ, show balayageIter ε k (fun y => u (y + h)) =
      fun y => balayageIter ε k u (y + h) from funext ih, balayageP_shift, balayageIter_succ]

lemma balayageIter_l1_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, |balayageIter ε k u x| ≤ ∫ x : ℝ × ℝ, |u x| := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (balayageP_l1_le hε (balayageIter_heatAdm hε k hu)).trans ih

lemma integral_balayageIter {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, balayageIter ε k u x = ∫ x : ℝ × ℝ, u x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (integral_balayageP hε (balayageIter_heatAdm hε k hu)).trans ih

lemma integral_mul_balayageIter {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u v : ℝ × ℝ → ℝ}
    (hu : HeatAdm u) (hv : HeatAdm v) :
    ∫ x : ℝ × ℝ, u x * balayageIter ε k v x = ∫ x : ℝ × ℝ, balayageIter ε k u x * v x := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [balayageIter_add ε k 1 v, show balayageIter ε 1 v = balayageP ε v from rfl]
    rw [ih hu (balayageP_heatAdm hε hv), integral_mul_balayageP hε (balayageIter_heatAdm hε k hu) hv]; rfl

lemma balayageIter_bound {ε M : ℝ} (hε : 0 < ε) (k : ℕ) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u)
    (hM : ∀ x, |u x| ≤ M) (x : ℝ × ℝ) : |balayageIter ε k u x| ≤ M := by
  induction k generalizing x with
  | zero => exact hM x
  | succ k ih => exact balayageP_bound hε (balayageIter_heatAdm hε k hu) ih x


noncomputable def cL2Decay : ℝ :=
  min ((1 - (2 : ℝ) ^ (-alphaVal / 2)) * (16 / alphaVal))
    ((alphaVal / 2) * (2 : ℝ) ^ (-2 - alphaVal / 2) / nashConst)

lemma cL2Decay_pos : 0 < cL2Decay := by
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have hp : 0 < alphaVal / 2 := half_pos ha_pos
  have h2lt : (2 : ℝ) ^ (-alphaVal / 2) < 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (alphaVal / 2) := Real.one_lt_rpow (by norm_num) hp
    rw [show (-alphaVal / 2 : ℝ) = -(alphaVal / 2) by ring, Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ hgt
  have h1 : 0 < (1 - (2 : ℝ) ^ (-alphaVal / 2)) * (16 / alphaVal) :=
    mul_pos (sub_pos.mpr h2lt) (div_pos (by norm_num) ha_pos)
  have h2 : 0 < (alphaVal / 2) * (2 : ℝ) ^ (-2 - alphaVal / 2) / nashConst :=
    div_pos (mul_pos hp (Real.rpow_pos_of_pos (by norm_num) _)) nashConst_pos
  exact lt_min h1 h2

private lemma rpow_neg_gap_ge {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ha : 0 < a) (hab : a ≤ b) :
    p * b ^ (-1 - p) * (b - a) ≤ a ^ (-p) - b ^ (-p) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hgm := Real.geom_mean_le_arith_mean2_weighted (le_of_lt hp0) (sub_nonneg.mpr hp1)
    (div_nonneg ha.le hb.le) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at hgm
  have h1 : p * (b - a) / b ≤ 1 - (a / b) ^ p := by
    have : p * (a / b) + (1 - p) = 1 - p * (b - a) / b := by field_simp [hb.ne']; ring
    linarith
  have hmul : b ^ (-p) * (p * (b - a) / b) ≤ a ^ (-p) * (1 - (a / b) ^ p) :=
    mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hab (by linarith)) h1
      (by positivity) (Real.rpow_pos_of_pos ha _).le
  have hlhs : b ^ (-p) * (p * (b - a) / b) = p * b ^ (-1 - p) * (b - a) := by
    rw [show (-1 - p : ℝ) = -p + (-1) by ring, Real.rpow_add hb, Real.rpow_neg_one]; ring
  have hrhs : a ^ (-p) * (1 - (a / b) ^ p) = a ^ (-p) - b ^ (-p) := by
    rw [mul_sub, mul_one, Real.div_rpow ha.le hb.le, ← mul_div_assoc,
      ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg hb.le]
  linarith

lemma integral_sq_balayageIter_le {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, balayageIter ε k u x ^ 2 ≤
      (cL2Decay * (k : ℝ) * tStep ε) ^ (-2 / alphaVal) * (∫ y : ℝ × ℝ, |u y|) ^ 2 := by
  have ha_pos : 0 < alphaVal := alphaVal_pos
  have ht_pos : 0 < tStep ε := tStep_pos hε
  set L : ℝ := ∫ y : ℝ × ℝ, |u y|
  have hL0 : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  rcases eq_or_lt_of_le hL0 with hL_eq | hL_pos
  · have hu0 : ∀ y, u y = 0 := fun y => by
      by_contra hy
      have hpos : 0 < |u y| := abs_pos.mpr hy
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hu.1.abs.continuousAt (|u y| / 2) (half_pos hpos)
      set r : ℝ := min δ 1 / 2
      have hr : 0 < r := by positivity
      have hsub : ∀ z : ℝ × ℝ, z ∈ boxSet r → |u y| / 2 ≤ |u (y + z)| := fun z hz => by
        have hdist : dist (y + z) y < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have h1 : |y.1 + z.1 - y.1| = |z.1| := by rw [add_sub_cancel_left]
          have h2 : |y.2 + z.2 - y.2| = |z.2| := by rw [add_sub_cancel_left]
          have hm : max |(y + z).1 - y.1| |(y + z).2 - y.2| ≤ r := by
            change max |y.1 + z.1 - y.1| |y.2 + z.2 - y.2| ≤ r
            rw [h1, h2]; exact max_le (abs_le.mpr ⟨hz.1.1, hz.1.2⟩) (abs_le.mpr ⟨hz.2.1, hz.2.2⟩)
          have hrδ : r < δ := by dsimp [r]; linarith [min_le_left δ 1]
          linarith
        have hlt := hball hdist
        rw [Real.dist_eq, abs_lt] at hlt
        linarith [hlt.1]
      have havg_ge : |u y| / 2 ≤ boxAvg r (fun w => |u w|) y := by
        have : IsFiniteMeasure (volume.restrict (boxSet r)) := isFiniteMeasure_boxSet r
        have hci : Integrable (fun _ : ℝ × ℝ => |u y| / 2) (volume.restrict (boxSet r)) := integrable_const _
        have hui : Integrable (fun z => |u (y + z)|) (volume.restrict (boxSet r)) :=
          ((hu.shift y).abs.2.1.congr (Filter.Eventually.of_forall fun z => by simp [add_comm])).integrableOn
        calc |u y| / 2
            = (4 * r ^ 2)⁻¹ * ∫ _ in boxSet r, |u y| / 2 := by
              rw [setIntegral_const, volume_real_boxSet' hr.le, smul_eq_mul]; field_simp [hr.ne']
          _ ≤ (4 * r ^ 2)⁻¹ * ∫ z in boxSet r, |u (y + z)| :=
              mul_le_mul_of_nonneg_left (integral_mono_ae hci hui
                (ae_restrict_of_forall_mem (measurableSet_boxSet r) hsub)) (by positivity)
      have havg_le := boxAvg_linf_le hr hu.abs y
      have hL0' : ∫ z : ℝ × ℝ, |(|u z|)| = 0 := by simpa [abs_abs, L] using hL_eq.symm
      rw [hL0', mul_zero] at havg_le
      linarith [le_abs_self (boxAvg r (fun w => |u w|) y)]
    have hb0 : ∀ x, balayageIter ε k u x = 0 := fun x =>
      abs_nonpos_iff.mp (balayageIter_bound hε k hu (fun y => by rw [hu0 y, abs_zero]) x)
    have hint0 : ∫ x : ℝ × ℝ, balayageIter ε k u x ^ 2 = 0 := by simp [hb0]
    have := cL2Decay_pos
    rw [hint0]; positivity
  · set b : ℕ → ℝ := fun j => ∫ x : ℝ × ℝ, balayageIter ε j u x ^ 2
    have hb0 : ∀ j, 0 ≤ b j := fun j => integral_nonneg fun _ => sq_nonneg _
    have hb_dec : ∀ j, b (j + 1) ≤ b j := fun j =>
      integral_sq_balayageP_le hε (balayageIter_heatAdm hε j hu)
    have hb1 : b 1 ≤ ε⁻¹ ^ 2 * L ^ 2 := by
      have hbx := boxAvg_heatAdm (half_pos hε) hu
      have hm := markovM_heatAdm hε hbx
      have hl1_bx : ∫ y : ℝ × ℝ, |boxAvg (ε / 2) u y| ≤ L := by
        calc ∫ y : ℝ × ℝ, |boxAvg (ε / 2) u y|
            ≤ ∫ y : ℝ × ℝ, boxAvg (ε / 2) (fun z => |u z|) y := by
              refine integral_mono hbx.abs.2.1 (boxAvg_heatAdm (half_pos hε) hu.abs).2.1 fun x => ?_
              rw [boxAvg, boxAvg, abs_mul, abs_of_nonneg (by positivity)]
              have hnm : |∫ z in boxSet (ε / 2), u (x + z)| ≤ ∫ z in boxSet (ε / 2), |u (x + z)| := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (μ := volume.restrict (boxSet (ε / 2)))
                    (fun z => u (x + z))
              exact mul_le_mul_of_nonneg_left hnm (by positivity)
          _ = L := integral_boxAvg (half_pos hε) hu.abs
      have hl1_m : ∫ y : ℝ × ℝ, |markovM ε (boxAvg (ε / 2) u) y| ≤ L :=
        (markovM_l1_le hε hbx).trans hl1_bx
      exact (integral_sq_boxAvg_half_le_l1 hε hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg fun _ => abs_nonneg _) hl1_m 2) (by positivity))
    have hinv_p : ∀ j : ℕ, 1 ≤ j → b j = 0 ∨ cL2Decay * (j : ℝ) * tStep ε ≤ (b j / L ^ 2) ^ (-alphaVal / 2) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rcases eq_or_lt_of_le (hb0 (j + 1)) with hbj0 | hbj_pos
        · exact Or.inl hbj0.symm
        · right
          have hp_pos : 0 < alphaVal / 2 := half_pos ha_pos
          have hp_le1 : alphaVal / 2 ≤ 1 := by norm_num [alphaVal]
          have hbj_le1 : b (j + 1) ≤ b 1 := by
            clear ih hbj_pos; induction j with
            | zero => exact le_rfl
            | succ m ihm => exact (hb_dec (m + 1)).trans (ihm (Nat.le_add_left 1 m))
          have hv_pos : 0 < b (j + 1) / L ^ 2 := div_pos hbj_pos (sq_pos_of_pos hL_pos)
          have hv_top : b (j + 1) / L ^ 2 ≤ ε⁻¹ ^ 2 := by
            rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; exact hbj_le1.trans hb1
          have hv_lb : (16 / alphaVal) * tStep ε ≤ (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) := by
            have hpow := Real.rpow_le_rpow_of_nonpos hv_pos hv_top (show -alphaVal / 2 ≤ 0 by linarith)
            have hleft : (ε⁻¹ ^ 2) ^ (-alphaVal / 2) = (16 / alphaVal) * tStep ε := by
              rw [← Real.rpow_natCast ε⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hε.le),
                Real.inv_rpow hε.le, ← Real.rpow_neg hε.le,
                show -(((2 : ℕ) : ℝ) * (-alphaVal / 2)) = alphaVal by norm_num; ring]
              unfold tStep; field_simp [ha_pos.ne']
            linarith
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have hc1 : cL2Decay ≤ (16 / alphaVal) :=
              (min_le_left _ _).trans (mul_le_of_le_one_left (div_nonneg (by norm_num) ha_pos.le)
                (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-alphaVal / 2)]))
            calc cL2Decay * ((1 : ℕ) : ℝ) * tStep ε
                = cL2Decay * tStep ε := by simp
              _ ≤ (16 / alphaVal) * tStep ε := mul_le_mul_of_nonneg_right hc1 ht_pos.le
              _ ≤ (b 1 / L ^ 2) ^ (-alphaVal / 2) := hv_lb
          · have hprev := ih hj_pos
            have hbk_pos : 0 < b j := lt_of_lt_of_le hbj_pos (hb_dec j)
            have hu_pos : 0 < b j / L ^ 2 := div_pos hbk_pos (sq_pos_of_pos hL_pos)
            have ih_bound : cL2Decay * (j : ℝ) * tStep ε ≤ (b j / L ^ 2) ^ (-alphaVal / 2) :=
              hprev.resolve_left hbk_pos.ne'
            have huv : b (j + 1) / L ^ 2 ≤ b j / L ^ 2 :=
              div_le_div_of_nonneg_right (hb_dec j) (sq_pos_of_pos hL_pos).le
            have hstep : cL2Decay * tStep ε ≤ (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) -
                (b j / L ^ 2) ^ (-alphaVal / 2) := by
              by_cases hhalf : b (j + 1) / L ^ 2 < (b j / L ^ 2) / 2
              · have hu_gt : 2 * (b (j + 1) / L ^ 2) < b j / L ^ 2 := by linarith
                have h2p : (b j / L ^ 2) ^ (-alphaVal / 2) ≤
                    (2 : ℝ) ^ (-alphaVal / 2) * (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) := by
                  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hv_pos) hu_gt.le
                    (show -alphaVal / 2 ≤ 0 by linarith)
                  rwa [Real.mul_rpow (by norm_num) hv_pos.le] at h1
                have hcA : cL2Decay ≤ (1 - (2 : ℝ) ^ (-alphaVal / 2)) * (16 / alphaVal) := min_le_left _ _
                calc cL2Decay * tStep ε
                    ≤ (1 - (2 : ℝ) ^ (-alphaVal / 2)) * ((16 / alphaVal) * tStep ε) := by
                      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcA ht_pos.le
                  _ ≤ (1 - (2 : ℝ) ^ (-alphaVal / 2)) * (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) :=
                      mul_le_mul_of_nonneg_left hv_lb (by
                        linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
                          (show -alphaVal / 2 < 0 by linarith), Real.rpow_zero (2 : ℝ)])
                  _ ≤ (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) - (b j / L ^ 2) ^ (-alphaVal / 2) := by linarith
              · push Not at hhalf
                set r := L / Real.sqrt (b (j + 1))
                have hr_pos : 0 < r := div_pos hL_pos (Real.sqrt_pos.mpr hbj_pos)
                have hsqrt : Real.sqrt (b (j + 1)) ≤ ε⁻¹ * L := by
                  have hsq : b (j + 1) ≤ (ε⁻¹ * L) ^ 2 := by
                    calc b (j + 1) ≤ b 1 := hbj_le1
                      _ ≤ ε⁻¹ ^ 2 * L ^ 2 := hb1
                      _ = (ε⁻¹ * L) ^ 2 := by ring
                  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
                have hr_ge : ε ≤ r := by
                  dsimp [r]; rw [le_div_iff₀ (Real.sqrt_pos.mpr hbj_pos)]
                  calc ε * Real.sqrt (b (j + 1)) ≤ ε * (ε⁻¹ * L) := mul_le_mul_of_nonneg_left hsqrt hε.le
                    _ = L := by field_simp [hε.ne']
                have hnash := nash_balayageP_step hε hr_ge (balayageIter_heatAdm hε j hu)
                have hl1_j : ∫ y : ℝ × ℝ, |balayageIter ε j u y| ≤ L := balayageIter_l1_le hε j hu
                have hbox_half : (2 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |balayageIter ε j u y|) ^ 2 ≤
                    (1 / 2) * b (j + 1) := by
                  have h1 : (∫ y : ℝ × ℝ, |balayageIter ε j u y|) ^ 2 ≤ L ^ 2 :=
                    pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hl1_j 2
                  calc (2 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |balayageIter ε j u y|) ^ 2
                      ≤ (2 * r ^ 2)⁻¹ * L ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = (1 / 2) * b (j + 1) := by
                        dsimp [r]; rw [div_pow, Real.sq_sqrt hbj_pos.le]; field_simp [hL_pos.ne', hbj_pos.ne']
                have hr_pow : r ^ alphaVal = (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) := by
                  have hsq_eq : r ^ (2 : ℝ) = (b (j + 1) / L ^ 2)⁻¹ := by
                    rw [show r ^ (2 : ℝ) = r ^ 2 from Real.rpow_natCast r 2]
                    dsimp [r]; rw [div_pow, Real.sq_sqrt hbj_pos.le]; field_simp [hL_pos.ne', hbj_pos.ne']
                  calc r ^ alphaVal
                      = (r ^ (2 : ℝ)) ^ (alphaVal / 2) := by rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
                    _ = ((b (j + 1) / L ^ 2)⁻¹) ^ (alphaVal / 2) := by rw [hsq_eq]
                    _ = (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) := by
                        rw [show (-alphaVal / 2 : ℝ) = -(alphaVal / 2) by ring,
                          Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le]
                have hdiff_eq : (1 / 2) * b (j + 1) ≤
                    nashConst * (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) * ((b j - b (j + 1)) / tStep ε) := by
                  change b (j + 1) ≤ (2 * r ^ 2)⁻¹ * (∫ y : ℝ × ℝ, |balayageIter ε j u y|) ^ 2 +
                    nashConst * r ^ alphaVal * ((b j - b (j + 1)) / tStep ε) at hnash
                  rw [hr_pow] at hnash; linarith
                have hdiff_uv : (tStep ε / (2 * nashConst)) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2) ≤
                    b j / L ^ 2 - b (j + 1) / L ^ 2 := by
                  have hdivL : (1 / 2) * (b (j + 1) / L ^ 2) ≤
                      nashConst * (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) *
                        ((b j / L ^ 2 - b (j + 1) / L ^ 2) / tStep ε) := by
                    calc (1 / 2) * (b (j + 1) / L ^ 2)
                        = ((1 / 2) * b (j + 1)) / L ^ 2 := by ring
                      _ ≤ (nashConst * (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) * ((b j - b (j + 1)) / tStep ε)) /
                            L ^ 2 := div_le_div_of_nonneg_right hdiff_eq (sq_pos_of_pos hL_pos).le
                      _ = _ := by ring
                  have hvp := Real.rpow_pos_of_pos hv_pos (alphaVal / 2)
                  have hmul2 := mul_le_mul_of_nonneg_right hdivL hvp.le
                  have hinv1 : (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) * (b (j + 1) / L ^ 2) ^ (alphaVal / 2) = 1 := by
                    rw [← Real.rpow_add hv_pos, show -alphaVal / 2 + alphaVal / 2 = 0 by ring, Real.rpow_zero]
                  have hL1 : (1 / 2) * (b (j + 1) / L ^ 2) * (b (j + 1) / L ^ 2) ^ (alphaVal / 2) =
                      (1 / 2) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2) := by
                    rw [Real.rpow_add hv_pos, Real.rpow_one]; ring
                  have hR1 : nashConst * (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) *
                      ((b j / L ^ 2 - b (j + 1) / L ^ 2) / tStep ε) * (b (j + 1) / L ^ 2) ^ (alphaVal / 2) =
                      (nashConst / tStep ε) * (b j / L ^ 2 - b (j + 1) / L ^ 2) := by
                    calc _ = nashConst * ((b (j + 1) / L ^ 2) ^ (-alphaVal / 2) *
                          (b (j + 1) / L ^ 2) ^ (alphaVal / 2)) *
                          ((b j / L ^ 2 - b (j + 1) / L ^ 2) / tStep ε) := by ring
                      _ = _ := by rw [hinv1]; ring
                  rw [hL1, hR1] at hmul2
                  calc (tStep ε / (2 * nashConst)) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2)
                      = (tStep ε / nashConst) * ((1 / 2) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2)) := by ring
                    _ ≤ (tStep ε / nashConst) * ((nashConst / tStep ε) * (b j / L ^ 2 - b (j + 1) / L ^ 2)) :=
                        mul_le_mul_of_nonneg_left hmul2 (div_nonneg ht_pos.le nashConst_pos.le)
                    _ = b j / L ^ 2 - b (j + 1) / L ^ 2 := by field_simp [ht_pos.ne', nashConst_pos.ne']
                have hgap := rpow_neg_gap_ge hp_pos hp_le1 hv_pos huv
                have hu_2v : (2 : ℝ) ^ (-1 - alphaVal / 2) * (b (j + 1) / L ^ 2) ^ (-1 - alphaVal / 2) ≤
                    (b j / L ^ 2) ^ (-1 - alphaVal / 2) := by
                  have h1 := Real.rpow_le_rpow_of_nonpos hu_pos (by linarith : b j / L ^ 2 ≤ 2 * (b (j + 1) / L ^ 2))
                    (show -1 - alphaVal / 2 ≤ 0 by linarith)
                  rwa [Real.mul_rpow (by norm_num) hv_pos.le] at h1
                have hprod : ((alphaVal / 2) * ((2 : ℝ) ^ (-1 - alphaVal / 2) *
                    (b (j + 1) / L ^ 2) ^ (-1 - alphaVal / 2))) *
                    ((tStep ε / (2 * nashConst)) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2)) ≤
                    (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) - (b j / L ^ 2) ^ (-alphaVal / 2) := by
                  have hc1 : (alphaVal / 2) * ((2 : ℝ) ^ (-1 - alphaVal / 2) *
                      (b (j + 1) / L ^ 2) ^ (-1 - alphaVal / 2)) ≤
                      (alphaVal / 2) * (b j / L ^ 2) ^ (-1 - alphaVal / 2) :=
                    mul_le_mul_of_nonneg_left hu_2v hp_pos.le
                  have := nashConst_pos
                  exact (mul_le_mul hc1 hdiff_uv (by positivity) (by positivity)).trans
                    (hgap.trans_eq (by rw [neg_div]))
                have hsimp : ((alphaVal / 2) * ((2 : ℝ) ^ (-1 - alphaVal / 2) *
                    (b (j + 1) / L ^ 2) ^ (-1 - alphaVal / 2))) *
                    ((tStep ε / (2 * nashConst)) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2)) =
                    ((alphaVal / 2) * (2 : ℝ) ^ (-2 - alphaVal / 2) / nashConst) * tStep ε := by
                  have h1 : (b (j + 1) / L ^ 2) ^ (-1 - alphaVal / 2) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2) = 1 := by
                    rw [← Real.rpow_add hv_pos, show -1 - alphaVal / 2 + (1 + alphaVal / 2) = 0 by ring, Real.rpow_zero]
                  have h2 : (2 : ℝ) ^ (-2 - alphaVal / 2) = (2 : ℝ) ^ (-1 - alphaVal / 2) * (2 : ℝ)⁻¹ := by
                    rw [show (-2 - alphaVal / 2 : ℝ) = (-1 - alphaVal / 2) + (-1) by ring,
                      Real.rpow_add (by norm_num), Real.rpow_neg_one]
                  calc _ = ((alphaVal / 2) * ((2 : ℝ) ^ (-1 - alphaVal / 2) * (2 : ℝ)⁻¹) / nashConst) * tStep ε *
                        ((b (j + 1) / L ^ 2) ^ (-1 - alphaVal / 2) * (b (j + 1) / L ^ 2) ^ (1 + alphaVal / 2)) := by
                          field_simp [nashConst_pos.ne']
                    _ = _ := by rw [← h2, h1, mul_one]
                have hcB : cL2Decay ≤ (alphaVal / 2) * (2 : ℝ) ^ (-2 - alphaVal / 2) / nashConst := min_le_right _ _
                calc cL2Decay * tStep ε
                    ≤ ((alphaVal / 2) * (2 : ℝ) ^ (-2 - alphaVal / 2) / nashConst) * tStep ε :=
                      mul_le_mul_of_nonneg_right hcB ht_pos.le
                  _ ≤ _ := by linarith
            calc cL2Decay * ((j + 1 : ℕ) : ℝ) * tStep ε
                = cL2Decay * (j : ℝ) * tStep ε + cL2Decay * tStep ε := by push_cast; ring
              _ ≤ (b j / L ^ 2) ^ (-alphaVal / 2) +
                    ((b (j + 1) / L ^ 2) ^ (-alphaVal / 2) - (b j / L ^ 2) ^ (-alphaVal / 2)) :=
                  add_le_add ih_bound hstep
              _ = (b (j + 1) / L ^ 2) ^ (-alphaVal / 2) := by ring
    rcases hinv_p k hk with hbk0 | hinv
    · have := cL2Decay_pos; change b k ≤ _; rw [hbk0]; positivity
    · have hc_pos : 0 < cL2Decay * (k : ℝ) * tStep ε :=
        mul_pos (mul_pos cL2Decay_pos (Nat.cast_pos.mpr hk)) ht_pos
      have hdiv_le : b k / L ^ 2 ≤ (cL2Decay * (k : ℝ) * tStep ε) ^ (-2 / alphaVal) := by
        rcases eq_or_lt_of_le (hb0 k) with h0 | hpos
        · rw [← h0, zero_div]; exact (Real.rpow_pos_of_pos hc_pos _).le
        · have hv_pos : 0 < b k / L ^ 2 := div_pos hpos (sq_pos_of_pos hL_pos)
          have hrp : ((b k / L ^ 2) ^ (-alphaVal / 2)) ^ (-2 / alphaVal) ≤
              (cL2Decay * (k : ℝ) * tStep ε) ^ (-2 / alphaVal) :=
            Real.rpow_le_rpow_of_nonpos hc_pos hinv (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha_pos.le)
          have hid : ((b k / L ^ 2) ^ (-alphaVal / 2)) ^ (-2 / alphaVal) = b k / L ^ 2 := by
            rw [← Real.rpow_mul hv_pos.le,
              show (-alphaVal / 2) * (-2 / alphaVal) = 1 by field_simp [ha_pos.ne'], Real.rpow_one]
          linarith
      change b k ≤ _
      exact (div_le_iff₀ (sq_pos_of_pos hL_pos)).mp hdiv_le

end C47aHardyLittlewoodUB
