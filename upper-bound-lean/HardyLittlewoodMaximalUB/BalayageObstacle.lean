module

public import HardyLittlewoodMaximalUB.BalayageBarrier
public import Mathlib.Analysis.Calculus.MeanValue


@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma balayageP_sub {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ} (hu : HeatAdm u) (hv : HeatAdm v)
    (x : ℝ × ℝ) : balayageP ε (fun y => u y - v y) x = balayageP ε u x - balayageP ε v x := by
  have heq : (fun y => u y - v y) = fun y => u y + (-1 : ℝ) * v y := by ext y; ring
  rw [heq, balayageP_add hε hu (hv.smul (-1)) x, balayageP_smul hε (-1) v x]; ring

noncomputable def obstacleW (ε : ℝ) (rhs : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => max 0 (balayageP ε (obstacleW ε rhs n) x + tStep ε * (rhs x - 1))

lemma obstacleW_zero (ε : ℝ) (rhs : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : obstacleW ε rhs 0 x = 0 := rfl

lemma obstacleW_nonneg (ε : ℝ) (rhs : ℝ × ℝ → ℝ) (n : ℕ) (x : ℝ × ℝ) :
    0 ≤ obstacleW ε rhs n x := by
  cases n with
  | zero => simp [obstacleW]
  | succ _ => exact le_max_left _ _

lemma obstacleW_heatAdm_and_le {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) :
    ∀ n : ℕ, HeatAdm (obstacleW ε rhs n) ∧
      ∀ x : ℝ × ℝ, obstacleW ε rhs n x ≤ barrierV ε n rhs x := by
  intro n
  induction n with
  | zero => exact ⟨HeatAdm.zero, fun x => by simp [obstacleW, barrierV_zero]⟩
  | succ k ih =>
      have hk := ih.1
      have hP : HeatAdm (balayageP ε (obstacleW ε rhs k)) := balayageP_heatAdm hε hk
      have hcont : Continuous (obstacleW ε rhs (k + 1)) := by
        change Continuous fun x : ℝ × ℝ => max 0 (balayageP ε (obstacleW ε rhs k) x + tStep ε * (rhs x - 1))
        convert Continuous.max continuous_const
          (hP.1.add (continuous_const.mul (hrhs.1.sub continuous_const))) using 1
      have hle : ∀ x : ℝ × ℝ, obstacleW ε rhs (k + 1) x ≤ barrierV ε (k + 1) rhs x := by
        intro x
        unfold obstacleW
        rw [barrierV_succ hε k hrhs x]
        refine max_le (barrierV_succ hε k hrhs x ▸ barrierV_nonneg hε (k + 1) hrhs0 x) ?_
        have hPm := balayageP_mono hε hk (barrierV_heatAdm hε k hrhs) ih.2 x
        have htm := mul_le_mul_of_nonneg_left (sub_le_self (rhs x) zero_le_one) (tStep_pos hε).le
        linarith
      have hV := barrierV_heatAdm hε (k + 1) hrhs
      obtain ⟨M, hM0, hMb⟩ := hV.2.2
      have hint : Integrable (obstacleW ε rhs (k + 1)) volume :=
        hV.2.1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          simp only [Real.norm_eq_abs, abs_of_nonneg (obstacleW_nonneg ε rhs (k + 1) x)]
          exact hle x)
      exact ⟨⟨hcont, hint, M, hM0, fun x => by
        rw [abs_of_nonneg (obstacleW_nonneg ε rhs (k + 1) x)]
        exact (hle x).trans ((le_abs_self _).trans (hMb x))⟩, hle⟩

lemma obstacleW_heatAdm {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (n : ℕ) :
    HeatAdm (obstacleW ε rhs n) := (obstacleW_heatAdm_and_le hε hrhs hrhs0 n).1

lemma obstacleW_le_barrierV {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (n : ℕ) (x : ℝ × ℝ) :
    obstacleW ε rhs n x ≤ barrierV ε n rhs x := (obstacleW_heatAdm_and_le hε hrhs hrhs0 n).2 x

lemma obstacleW_le_uniform {ε Mg : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hMg : 0 ≤ Mg)
    {rhs : ℝ × ℝ → ℝ} (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (hrhsM : ∀ x, rhs x ≤ Mg)
    (n : ℕ) (x : ℝ × ℝ) :
    obstacleW ε rhs n x ≤ 2 * Mg + cInfDecay * tailConst * ∫ y : ℝ × ℝ, rhs y :=
  (obstacleW_le_barrierV hε hrhs hrhs0 n x).trans
    (barrierV_le_uniform hε hε1 hMg hrhs hrhs0 hrhsM n x)

lemma obstacleW_mono_succ {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (n : ℕ) (x : ℝ × ℝ) :
    obstacleW ε rhs n x ≤ obstacleW ε rhs (n + 1) x := by
  induction n generalizing x with
  | zero => exact obstacleW_nonneg ε rhs 1 x
  | succ k ih =>
      unfold obstacleW
      refine max_le_max_left 0 ?_
      have hPm := balayageP_mono hε
        (obstacleW_heatAdm hε hrhs hrhs0 k) (obstacleW_heatAdm hε hrhs hrhs0 (k + 1)) ih x
      linarith

lemma obstacleW_mono {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) {m n : ℕ} (hmn : m ≤ n) (x : ℝ × ℝ) :
    obstacleW ε rhs m x ≤ obstacleW ε rhs n x := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (obstacleW_mono_succ hε hrhs hrhs0 k x)

theorem volume_obstacleW_pos_le {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (n : ℕ) :
    volume {x : ℝ × ℝ | 0 < obstacleW ε rhs n x} ≤ ENNReal.ofReal (∫ x : ℝ × ℝ, rhs x) := by
  cases n with
  | zero =>
      have hem : {x : ℝ × ℝ | 0 < obstacleW ε rhs 0 x} = ∅ := by ext x; simp [obstacleW]
      rw [hem, measure_empty]; exact bot_le
  | succ k =>
      let t := tStep ε
      have ht : 0 < t := tStep_pos hε
      let w := obstacleW ε rhs k
      let w' := obstacleW ε rhs (k + 1)
      have hwk := obstacleW_heatAdm hε hrhs hrhs0 k
      have hwk' := obstacleW_heatAdm hε hrhs hrhs0 (k + 1)
      let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < w' x}
      have hS_meas : MeasurableSet S := (isOpen_lt continuous_const hwk'.1).measurableSet
      have hP0 : ∀ x, 0 ≤ balayageP ε w x := fun x => by
        have h0 := balayageP_mono hε HeatAdm.zero hwk (obstacleW_nonneg ε rhs k) x
        rwa [balayageP_zero] at h0
      let rhsExpr : ℝ × ℝ → ℝ := fun x => t * rhs x + (balayageP ε w x - w' x)
      have hrhs_t : Integrable (fun x => t * rhs x) volume := hrhs.2.1.const_mul t
      have hPw_sub : Integrable (fun x => balayageP ε w x - w' x) volume :=
        (balayageP_heatAdm hε hwk).2.1.sub hwk'.2.1
      have hrhsExpr_int : Integrable rhsExpr volume := hrhs_t.add hPw_sub
      have hpt : ∀ x, S.indicator (fun _ => t) x ≤ rhsExpr x := by
        intro x
        by_cases hx : x ∈ S
        · have hxpos : 0 < w' x := hx
          have hle : 0 ≤ balayageP ε w x + t * (rhs x - 1) := by
            by_contra hgt
            push Not at hgt
            have hw0 : w' x = 0 := by
              change max 0 (balayageP ε w x + t * (rhs x - 1)) = 0
              exact max_eq_left hgt.le
            linarith
          have hw_eq : w' x = balayageP ε w x + t * (rhs x - 1) := by
            change max 0 (balayageP ε w x + t * (rhs x - 1)) = _
            exact max_eq_right hle
          rw [Set.indicator_of_mem hx]
          dsimp [rhsExpr]; linarith
        · rw [Set.indicator_of_notMem hx]
          have hw0 : w' x = 0 := le_antisymm (not_lt.mp hx) (obstacleW_nonneg ε rhs (k + 1) x)
          dsimp [rhsExpr]; rw [hw0, sub_zero]
          exact add_nonneg (mul_nonneg ht.le (hrhs0 x)) (hP0 x)
      have hind_int : Integrable (S.indicator (fun _ => t)) volume := by
        refine hrhsExpr_int.mono' (aestronglyMeasurable_const.indicator hS_meas) ?_
        filter_upwards with x
        have hnn : 0 ≤ S.indicator (fun _ => t) x := Set.indicator_apply_nonneg fun _ => ht.le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hpt x
      have hS_ion : IntegrableOn (fun _ : ℝ × ℝ => t) S volume :=
        (integrable_indicator_iff hS_meas).mp hind_int
      have hS_lt_top : volume S < ⊤ := by
        rcases (integrableOn_const_iff (C := t) (s := S) (μ := volume) eNorm_ne_top).mp hS_ion with
          h0 | hfin
        · exact absurd (eNorm_eq_zero.mp h0) ht.ne'
        · exact hfin
      have hint_ind : ∫ x : ℝ × ℝ, S.indicator (fun _ => t) x = t * volume.real S := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]
      have hint_rhs : ∫ x : ℝ × ℝ, rhsExpr x ≤ t * ∫ x : ℝ × ℝ, rhs x := by
        have hadd : ∫ x : ℝ × ℝ, rhsExpr x =
            (∫ x : ℝ × ℝ, t * rhs x) + ∫ x : ℝ × ℝ, balayageP ε w x - w' x :=
          integral_add hrhs_t hPw_sub
        rw [integral_const_mul, integral_sub (balayageP_heatAdm hε hwk).2.1 hwk'.2.1,
          integral_balayageP hε hwk] at hadd
        have hmono_int : ∫ x : ℝ × ℝ, w x ≤ ∫ x : ℝ × ℝ, w' x :=
          integral_mono hwk.2.1 hwk'.2.1 (obstacleW_mono_succ hε hrhs hrhs0 k)
        linarith
      have hreal_le : volume.real S ≤ ∫ x : ℝ × ℝ, rhs x := by
        have hle := (integral_mono hind_int hrhsExpr_int hpt).trans hint_rhs
        rw [hint_ind] at hle
        exact le_of_mul_le_mul_left hle ht
      calc volume S = ENNReal.ofReal (volume.real S) := by
            rw [Measure.real_def, ENNReal.ofReal_toReal hS_lt_top.ne]
        _ ≤ ENNReal.ofReal (∫ x : ℝ × ℝ, rhs x) := ENNReal.ofReal_le_ofReal hreal_le

theorem obstacleW_shift_diff_le {ε : ℝ} (hε : 0 < ε) {rhs : ℝ × ℝ → ℝ}
    (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (h : ℝ × ℝ) :
    ∀ (n : ℕ) (x : ℝ × ℝ),
      |obstacleW ε rhs n (x + h) - obstacleW ε rhs n x| ≤
        barrierV ε n (fun y => |rhs (y + h) - rhs y|) x := by
  let g : ℝ × ℝ → ℝ := fun y => |rhs (y + h) - rhs y|
  have hg_adm : HeatAdm g := by
    have hs : HeatAdm (fun y => rhs (y + h) + (-1 : ℝ) * rhs y) := (hrhs.shift h).add (hrhs.smul (-1))
    have hfun : g = fun y => |rhs (y + h) + (-1 : ℝ) * rhs y| := by ext y; simp [g]; ring
    simpa only [hfun] using hs.abs
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact (by linarith : b ≤ -(a - b)).trans (neg_le_abs _)
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact (by linarith : a ≤ a - b).trans (le_abs_self _)
    · rw [max_eq_right ha, max_eq_right hb]
  intro n
  induction n with
  | zero => intro x; simp [obstacleW, barrierV_zero]
  | succ k ih =>
      intro x
      have hwk := obstacleW_heatAdm hε hrhs hrhs0 k
      have hVk := barrierV_heatAdm hε k hg_adm
      let d : ℝ × ℝ → ℝ := fun y => obstacleW ε rhs k (y + h) - obstacleW ε rhs k y
      have hd : HeatAdm d := by
        have hsub : (fun y => obstacleW ε rhs k (y + h) + (-1 : ℝ) * obstacleW ε rhs k y) = d := by
          ext y; simp [d]; ring
        rw [← hsub]
        exact (hwk.shift h).add (hwk.smul (-1))
      have hP_ub : balayageP ε (obstacleW ε rhs k) (x + h) - balayageP ε (obstacleW ε rhs k) x ≤
          balayageP ε (barrierV ε k g) x := by
        rw [← balayageP_shift ε (obstacleW ε rhs k) h x, ← balayageP_sub hε (hwk.shift h) hwk x]
        exact balayageP_mono hε hd hVk (fun y => (le_abs_self (d y)).trans (ih y)) x
      have hP_lb : -(balayageP ε (obstacleW ε rhs k) (x + h) - balayageP ε (obstacleW ε rhs k) x) ≤
          balayageP ε (barrierV ε k g) x := by
        rw [← balayageP_shift ε (obstacleW ε rhs k) h x, ← balayageP_sub hε (hwk.shift h) hwk x,
          ← neg_one_mul, ← balayageP_smul hε (-1) d x]
        exact balayageP_mono hε (hd.smul (-1)) hVk
          (fun y => by rw [neg_one_mul]; exact (neg_le_abs (d y)).trans (ih y)) x
      have hP_abs : |balayageP ε (obstacleW ε rhs k) (x + h) - balayageP ε (obstacleW ε rhs k) x| ≤
          balayageP ε (barrierV ε k g) x := abs_le.mpr ⟨by linarith, hP_ub⟩
      have hlin : |tStep ε * (rhs (x + h) - 1) - tStep ε * (rhs x - 1)| = tStep ε * g x := by
        rw [show tStep ε * (rhs (x + h) - 1) - tStep ε * (rhs x - 1) =
            tStep ε * (rhs (x + h) - rhs x) by ring, abs_mul, abs_of_pos (tStep_pos hε)]
      rw [obstacleW, obstacleW, barrierV_succ hε k hg_adm x]
      refine (hmax _ _).trans ?_
      rw [show (balayageP ε (obstacleW ε rhs k) (x + h) + tStep ε * (rhs (x + h) - 1)) -
            (balayageP ε (obstacleW ε rhs k) x + tStep ε * (rhs x - 1)) =
          (balayageP ε (obstacleW ε rhs k) (x + h) - balayageP ε (obstacleW ε rhs k) x) +
            (tStep ε * (rhs (x + h) - 1) - tStep ε * (rhs x - 1)) by ring]
      exact (abs_add_le _ _).trans (by rw [hlin]; exact add_le_add hP_abs le_rfl)

lemma contDiff_hasCompactSupport_lip {f : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : HasCompactSupport f) :
    ∃ (R L : ℝ), 0 ≤ R ∧ 0 ≤ L ∧ (∀ x : ℝ × ℝ, x ∉ boxSet R → f x = 0) ∧
      (∀ x y : ℝ × ℝ, |f y - f x| ≤ L * ‖y - x‖) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0
  have hzero : ∀ x : ℝ × ℝ, x ∉ boxSet R → f x = 0 := by
    intro x hx
    by_contra hne
    have hxball : x ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
      Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ (subset_tsupport f hne))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hxball
    exact hx ⟨abs_le.mp ((le_max_left _ _).trans hxball), abs_le.mp ((le_max_right _ _).trans hxball)⟩
  obtain ⟨C, hC⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous (hcd.continuous_fderiv (by simp))
  let L : ℝ := max C 0
  have hL0 : 0 ≤ L := le_max_right C 0
  let Lnn : NNReal := ⟨L, hL0⟩
  have hbound : ∀ x : ℝ × ℝ, ‖fderiv ℝ f x‖₊ ≤ Lnn := fun x => by
    change ‖fderiv ℝ f x‖ ≤ L
    exact (hC x).trans (le_max_left C 0)
  have hLip : LipschitzWith Lnn f :=
    lipschitzWith_of_nnNorm_fderiv_le (hcd.differentiable (by simp)) hbound
  refine ⟨R, L, le_max_right R₀ 0, hL0, hzero, fun x y => ?_⟩
  calc |f y - f x| = dist (f y) (f x) := (Real.dist_eq _ _).symm
    _ ≤ L * dist y x := hLip.dist_le_mul y x
    _ = L * ‖y - x‖ := by rw [dist_eq_norm]

theorem obstacleW_unif_lip {rhs : ℝ × ℝ → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) rhs)
    (hsupp : HasCompactSupport rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) :
    ∃ (C_Lip Mrhs : ℝ), 0 ≤ C_Lip ∧ 0 ≤ Mrhs ∧ (∀ x, rhs x ≤ Mrhs) ∧ HeatAdm rhs ∧
      (∀ ε, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (x y : ℝ × ℝ),
        |obstacleW ε rhs n y - obstacleW ε rhs n x| ≤ C_Lip * ‖y - x‖) := by
  obtain ⟨R, L, hR0, hL0, hzero, hLip⟩ := contDiff_hasCompactSupport_lip hcd hsupp
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let Mrhs : ℝ := max M₀ 0
  have hMrhs0 : 0 ≤ Mrhs := le_max_right M₀ 0
  have hrhs_int : Integrable rhs volume := hcd.continuous.integrable_of_hasCompactSupport hsupp
  have hrhs_adm : HeatAdm rhs := ⟨hcd.continuous, hrhs_int, Mrhs, hMrhs0, fun x =>
    (hM₀ x).trans (le_max_left M₀ 0)⟩
  let M_V : ℝ := 2 * Mrhs + cInfDecay * tailConst * ∫ y : ℝ × ℝ, rhs y
  let K₀ : ℝ := 2 * L + cInfDecay * tailConst * ((4 * (R + 1) ^ 2) * L)
  let C_Lip : ℝ := max K₀ (2 * M_V)
  have hK₀ : 0 ≤ K₀ := by positivity [hL0, hR0, cInfDecay_pos, tailConst_pos]
  refine ⟨C_Lip, Mrhs, le_trans hK₀ (le_max_left _ _), hMrhs0,
    fun x => (le_abs_self _).trans ((hM₀ x).trans (le_max_left M₀ 0)), hrhs_adm, ?_⟩
  intro ε hε hε1 n x y
  rcases le_or_gt ‖y - x‖ 1 with hle1 | hgt1
  · let h := y - x
    let g : ℝ × ℝ → ℝ := fun z => |rhs (z + h) - rhs z|
    have hg_adm : HeatAdm g := by
      have hs : HeatAdm (fun z => rhs (z + h) + (-1 : ℝ) * rhs z) := (hrhs_adm.shift h).add (hrhs_adm.smul (-1))
      have hfun : g = fun z => |rhs (z + h) + (-1 : ℝ) * rhs z| := by ext z; simp [g]; ring
      simpa only [hfun] using hs.abs
    have hg0 : ∀ z, 0 ≤ g z := fun _ => abs_nonneg _
    have hgM : ∀ z, g z ≤ L * ‖h‖ := fun z => by simpa [g, h] using hLip z (z + h)
    let bnd : ℝ × ℝ → ℝ := (boxSet (R + 1)).indicator (fun _ => L * ‖h‖)
    have hpt_bnd : ∀ z, g z ≤ bnd z := by
      intro z
      dsimp only [bnd]
      by_cases hz : z ∈ boxSet (R + 1)
      · rw [Set.indicator_of_mem hz]; exact hgM z
      · rw [Set.indicator_of_notMem hz]
        have hz_nrm : R + 1 < ‖z‖ := by
          by_contra hle; push Not at hle; rw [Prod.norm_def] at hle
          exact hz ⟨abs_le.mp ((le_max_left _ _).trans hle), abs_le.mp ((le_max_right _ _).trans hle)⟩
        have hz_out : z ∉ boxSet R := fun hmem => by
          have hz_le : ‖z‖ ≤ R := by rw [Prod.norm_def]; exact max_le (abs_le.mpr hmem.1) (abs_le.mpr hmem.2)
          linarith
        have hzh_out : z + h ∉ boxSet R := fun hmem => by
          have hzh_le : ‖z + h‖ ≤ R := by rw [Prod.norm_def]; exact max_le (abs_le.mpr hmem.1) (abs_le.mpr hmem.2)
          have htri : ‖z‖ ≤ ‖z + h‖ + ‖h‖ := by simpa using norm_sub_le (z + h) h
          linarith
        simp only [g, hzero z hz_out, hzero (z + h) hzh_out, sub_self, abs_zero, le_rfl]
    have hbox_lt : volume (boxSet (R + 1)) < ⊤ := by
      rw [volume_boxSet (by linarith)]; exact ENNReal.ofReal_lt_top
    have hbnd_int : Integrable bnd volume :=
      (integrable_indicator_iff (measurableSet_boxSet (R + 1))).mpr
        ((integrableOn_const_iff (C := L * ‖h‖) (s := boxSet (R + 1)) (μ := volume)
          eNorm_ne_top).mpr (Or.inr hbox_lt))
    have hg_int : ∫ z : ℝ × ℝ, g z ≤ (4 * (R + 1) ^ 2) * (L * ‖h‖) := by
      have h1 := integral_mono hg_adm.2.1 hbnd_int hpt_bnd
      have h2 : ∫ z : ℝ × ℝ, bnd z = (4 * (R + 1) ^ 2) * (L * ‖h‖) := by
        dsimp [bnd]
        rw [integral_indicator (measurableSet_boxSet (R + 1)), setIntegral_const, smul_eq_mul,
          volume_real_boxSet' (by linarith)]
      linarith
    have hV := barrierV_le_uniform hε hε1 (mul_nonneg hL0 (norm_nonneg h)) hg_adm hg0 hgM n x
    have hdiff := obstacleW_shift_diff_le hε hrhs_adm hrhs0 h n x
    rw [show x + h = y by dsimp [h]; abel] at hdiff
    have hK_bd : 2 * (L * ‖h‖) + cInfDecay * tailConst * ∫ z : ℝ × ℝ, g z ≤ K₀ * ‖h‖ := by
      have hmul := mul_le_mul_of_nonneg_left hg_int (mul_nonneg cInfDecay_pos.le tailConst_pos.le)
      dsimp [K₀]; linarith
    calc |obstacleW ε rhs n y - obstacleW ε rhs n x|
        ≤ barrierV ε n g x := hdiff
      _ ≤ 2 * (L * ‖h‖) + cInfDecay * tailConst * ∫ z : ℝ × ℝ, g z := hV
      _ ≤ K₀ * ‖h‖ := hK_bd
      _ ≤ C_Lip * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left K₀ (2 * M_V)) (norm_nonneg _)
  · have hy_bd := obstacleW_le_uniform hε hε1 hMrhs0 hrhs_adm hrhs0
      (fun z => (le_abs_self _).trans ((hM₀ z).trans (le_max_left M₀ 0))) n y
    have hx_bd := obstacleW_le_uniform hε hε1 hMrhs0 hrhs_adm hrhs0
      (fun z => (le_abs_self _).trans ((hM₀ z).trans (le_max_left M₀ 0))) n x
    have hsub : |obstacleW ε rhs n y - obstacleW ε rhs n x| ≤ 2 * M_V := by
      rw [abs_le]; constructor <;> linarith [obstacleW_nonneg ε rhs n y, obstacleW_nonneg ε rhs n x]
    have hMV0 : 0 ≤ M_V := add_nonneg (by linarith)
      (mul_nonneg (mul_nonneg cInfDecay_pos.le tailConst_pos.le) (integral_nonneg hrhs0))
    calc |obstacleW ε rhs n y - obstacleW ε rhs n x|
        ≤ 2 * M_V := hsub
      _ = (2 * M_V) * 1 := (mul_one _).symm
      _ ≤ (2 * M_V) * ‖y - x‖ := mul_le_mul_of_nonneg_left hgt1.le (by linarith)
      _ ≤ C_Lip * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_right K₀ (2 * M_V)) (norm_nonneg _)

theorem obstacleW_pigeonhole {ε Mrhs : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hMrhs : 0 ≤ Mrhs)
    {rhs : ℝ × ℝ → ℝ} (hrhs : HeatAdm rhs) (hrhs0 : ∀ x, 0 ≤ rhs x) (hrhsM : ∀ x, rhs x ≤ Mrhs) :
    ∃ n : ℕ,
      (∀ φ : ℝ × ℝ → ℝ, HeatAdm φ → (∀ x, 0 ≤ φ x) → ∀ Mφ : ℝ, (∀ x, φ x ≤ Mφ) →
        (∫ x : ℝ × ℝ, obstacleW ε rhs n x * ((balayageP ε φ x - φ x) / tStep ε)) +
          (∫ x : ℝ × ℝ, (rhs x - 1) * φ x) ≤
        Mφ * ε * (2 * Mrhs + cInfDecay * tailConst * ∫ y : ℝ × ℝ, rhs y) * ∫ y : ℝ × ℝ, rhs y) := by
  let t := tStep ε
  have ht : 0 < t := tStep_pos hε
  let M_V : ℝ := 2 * Mrhs + cInfDecay * tailConst * ∫ y : ℝ × ℝ, rhs y
  let I_r : ℝ := ∫ y : ℝ × ℝ, rhs y
  have hMV0 : 0 ≤ M_V := add_nonneg (by linarith)
    (mul_nonneg (mul_nonneg cInfDecay_pos.le tailConst_pos.le) (integral_nonneg hrhs0))
  have hIr0 : 0 ≤ I_r := integral_nonneg hrhs0
  let N : ℕ := Nat.ceil (1 / (ε * t)) + 1
  have hN_ge : 1 / (ε * t) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let d : ℕ → ℝ := fun k => (∫ x : ℝ × ℝ, obstacleW ε rhs (k + 1) x) - ∫ x : ℝ × ℝ, obstacleW ε rhs k x
  have hsum_d : ∑ k ∈ Finset.range N, d k ≤ M_V * I_r := by
    have htele : ∑ k ∈ Finset.range N, d k = ∫ x : ℝ × ℝ, obstacleW ε rhs N x := by
      simpa [d, obstacleW] using Finset.sum_range_sub (fun k => ∫ x : ℝ × ℝ, obstacleW ε rhs k x) N
    rw [htele]
    let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | 0 < obstacleW ε rhs N x}
    have hwN := obstacleW_heatAdm hε hrhs hrhs0 N
    have hS_meas : MeasurableSet S := (isOpen_lt continuous_const hwN.1).measurableSet
    have hpt : ∀ x, obstacleW ε rhs N x ≤ S.indicator (fun _ => M_V) x := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]; exact obstacleW_le_uniform hε hε1 hMrhs hrhs hrhs0 hrhsM N x
      · rw [Set.indicator_of_notMem hx, le_antisymm (not_lt.mp hx) (obstacleW_nonneg ε rhs N x)]
    have hvol_le := volume_obstacleW_pos_le hε hrhs hrhs0 N
    have hS_lt_top : volume S < ⊤ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
    have hind_int : Integrable (S.indicator (fun _ => M_V)) volume :=
      (integrable_indicator_iff hS_meas).mpr
        ((integrableOn_const_iff (C := M_V) (s := S) (μ := volume) eNorm_ne_top).mpr
          (Or.inr hS_lt_top))
    calc ∫ x : ℝ × ℝ, obstacleW ε rhs N x
        ≤ ∫ x : ℝ × ℝ, S.indicator (fun _ => M_V) x := integral_mono hwN.2.1 hind_int hpt
      _ = M_V * volume.real S := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ M_V * I_r := mul_le_mul_of_nonneg_left (by
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
          rwa [← Measure.real_def, ENNReal.toReal_ofReal hIr0] at hto) hMV0
  have hex_k : ∃ n ∈ Finset.range N, d n ≤ ε * t * (M_V * I_r) := by
    by_contra hall
    push Not at hall
    have hlt_sum : (N : ℝ) * (ε * t * (M_V * I_r)) < ∑ k ∈ Finset.range N, d k := by
      calc (N : ℝ) * (ε * t * (M_V * I_r))
          = ∑ _ ∈ Finset.range N, (ε * t * (M_V * I_r)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ < ∑ k ∈ Finset.range N, d k :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ hall
    have hge_one : M_V * I_r ≤ (N : ℝ) * (ε * t * (M_V * I_r)) := by
      have h1 : 1 ≤ (N : ℝ) * (ε * t) := (div_le_iff₀ (mul_pos hε ht)).mp hN_ge
      calc M_V * I_r = 1 * (M_V * I_r) := (one_mul _).symm
        _ ≤ ((N : ℝ) * (ε * t)) * (M_V * I_r) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hMV0 hIr0)
        _ = (N : ℝ) * (ε * t * (M_V * I_r)) := by ring
    linarith
  obtain ⟨n, _, hn_step⟩ := hex_k
  refine ⟨n, fun φ hφ hφ0 Mφ hφM => ?_⟩
  let w := obstacleW ε rhs n
  let w' := obstacleW ε rhs (n + 1)
  have hwn := obstacleW_heatAdm hε hrhs hrhs0 n
  have hwn' := obstacleW_heatAdm hε hrhs hrhs0 (n + 1)
  have hP := balayageP_heatAdm hε hwn
  have hPφ := balayageP_heatAdm hε hφ
  have hstep_pt : ∀ x, φ x * ((balayageP ε w x - w x) / t) + φ x * (rhs x - 1) ≤
      Mφ * ((w' x - w x) / t) := fun x => by
    have hdiv : (balayageP ε w x - w x) / t + (rhs x - 1) ≤ (w' x - w x) / t := by
      rw [← sub_nonneg, show (w' x - w x) / t - ((balayageP ε w x - w x) / t + (rhs x - 1)) =
          (w' x - (balayageP ε w x + t * (rhs x - 1))) / t by field_simp [ht.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr (le_max_right _ _)) ht.le
    have hdiff_nn : 0 ≤ (w' x - w x) / t :=
      div_nonneg (sub_nonneg.mpr (obstacleW_mono_succ hε hrhs hrhs0 n x)) ht.le
    calc φ x * ((balayageP ε w x - w x) / t) + φ x * (rhs x - 1)
        = φ x * ((balayageP ε w x - w x) / t + (rhs x - 1)) := by ring
      _ ≤ φ x * ((w' x - w x) / t) := mul_le_mul_of_nonneg_left hdiv (hφ0 x)
      _ ≤ Mφ * ((w' x - w x) / t) := mul_le_mul_of_nonneg_right (hφM x) hdiff_nn
  have hi_Pw : Integrable (fun x => φ x * balayageP ε w x) volume := (hφ.mul hP).2.1
  have hi_w : Integrable (fun x => φ x * w x) volume := (hφ.mul hwn).2.1
  have hi1 : Integrable (fun x => φ x * ((balayageP ε w x - w x) / t)) volume :=
    ((hi_Pw.sub hi_w).div_const t).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; ring)
  have hi2 : Integrable (fun x => φ x * (rhs x - 1)) volume :=
    ((hφ.mul hrhs).2.1.sub hφ.2.1).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; ring)
  have hiR : Integrable (fun x => Mφ * ((w' x - w x) / t)) volume :=
    ((hwn'.2.1.sub hwn.2.1).div_const t).const_mul Mφ
  have hL_eq : (∫ x : ℝ × ℝ, φ x * ((balayageP ε w x - w x) / t) + φ x * (rhs x - 1)) =
      (∫ x : ℝ × ℝ, w x * ((balayageP ε φ x - φ x) / t)) + ∫ x : ℝ × ℝ, (rhs x - 1) * φ x := by
    rw [integral_add hi1 hi2]
    have hpair : ∫ x : ℝ × ℝ, φ x * ((balayageP ε w x - w x) / t) =
        ∫ x : ℝ × ℝ, w x * ((balayageP ε φ x - φ x) / t) := by
      have hw_Pφ : Integrable (fun x => w x * balayageP ε φ x) volume := (hwn.mul hPφ).2.1
      have hw_φ : Integrable (fun x => w x * φ x) volume := (hwn.mul hφ).2.1
      rw [show (fun x => φ x * ((balayageP ε w x - w x) / t)) =
          fun x => (φ x * balayageP ε w x - φ x * w x) / t from funext fun x => by ring,
        show (fun x => w x * ((balayageP ε φ x - φ x) / t)) =
          fun x => (w x * balayageP ε φ x - w x * φ x) / t from funext fun x => by ring,
        integral_div, integral_div, integral_sub hi_Pw hi_w, integral_sub hw_Pφ hw_φ,
        integral_mul_balayageP hε hφ hwn,
        show (∫ x : ℝ × ℝ, w x * balayageP ε φ x) = ∫ x : ℝ × ℝ, balayageP ε φ x * w x from
          integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _),
        show (∫ x : ℝ × ℝ, w x * φ x) = ∫ x : ℝ × ℝ, φ x * w x from
          integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)]
    rw [hpair, show ∫ x : ℝ × ℝ, φ x * (rhs x - 1) = ∫ x : ℝ × ℝ, (rhs x - 1) * φ x from
      integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)]
  have hR_le : ∫ x : ℝ × ℝ, Mφ * ((w' x - w x) / t) ≤ Mφ * ε * M_V * I_r := by
    rw [integral_const_mul, integral_div, show (∫ x : ℝ × ℝ, w' x - w x) = d n from
      integral_sub hwn'.2.1 hwn.2.1]
    have hMφ0 : 0 ≤ Mφ := le_trans (hφ0 0) (hφM 0)
    have hdiv : d n / t ≤ ε * (M_V * I_r) := (div_le_iff₀ ht).mpr (by linarith)
    calc Mφ * (d n / t) ≤ Mφ * (ε * (M_V * I_r)) := mul_le_mul_of_nonneg_left hdiv hMφ0
      _ = Mφ * ε * M_V * I_r := by ring
  exact le_trans (le_trans hL_eq.symm.le (integral_mono (hi1.add hi2) hiR hstep_pt)) hR_le

end C47aHardyLittlewoodUB
