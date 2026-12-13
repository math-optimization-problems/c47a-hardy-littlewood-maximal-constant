module

public import HardyLittlewoodMaximalUB.BalayageJumps


@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace C47aHardyLittlewoodUB

lemma integral_sq_axialJumpX_le {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, axialJumpX ε u x ^ 2 ≤ ∫ x : ℝ × ℝ, u x ^ 2 := by
  have hpt : ∀ x : ℝ × ℝ, axialJumpX ε u x ^ 2 ≤ axialJumpX ε (fun y => u y ^ 2) x := by
    intro x
    let w : ℝ → ℝ := fun s => 2 * jumpKernel ε s
    let g : ℝ → ℝ := fun s => (u (x.1 + s, x.2) + u (x.1 - s, x.2)) / 2
    have hw0 : ∀ s, 0 ≤ w s := fun s => mul_nonneg (by norm_num) (jumpKernel_nonneg hε s)
    have hw1 : ∫ s : ℝ, w s = 1 := by
      dsimp [w]; rw [integral_const_mul, jumpKernel_two_integral hε]
    have hw : Integrable w volume := (jumpKernel_integrable hε).const_mul 2
    have ⟨_, _, M, _, hM⟩ := hu
    have hax : axialJumpX ε u x = ∫ s : ℝ, w s * g s := by
      unfold axialJumpX; refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp [w, g]; ring
    have hwg : Integrable (fun s => w s * g s) volume :=
      (hw.mul_const M).mono'
        (((jumpKernel_measurable ε).const_mul 2).aestronglyMeasurable.mul
          (((hu.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hu.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).div_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s)]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 s)
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith [abs_add_le (u (x.1 + s, x.2)) (u (x.1 - s, x.2)), hM (x.1 + s, x.2), hM (x.1 - s, x.2)])
    have hwg2 : Integrable (fun s => w s * g s ^ 2) volume :=
      (hw.mul_const (M ^ 2)).mono'
        (((jumpKernel_measurable ε).const_mul 2).aestronglyMeasurable.mul
          ((((hu.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hu.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).div_const 2).pow 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 s), abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (hw0 s)
          have hgM : |g s| ≤ M := by
            dsimp [g]; rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            linarith [abs_add_le (u (x.1 + s, x.2)) (u (x.1 - s, x.2)), hM (x.1 + s, x.2), hM (x.1 - s, x.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hgM 2)
    have hcs := sq_integral_weighted_le hw0 hw1 hw hwg hwg2
    rw [← hax] at hcs
    have hupper : Integrable (fun s => jumpKernel ε s * (u (x.1 + s, x.2) ^ 2 + u (x.1 - s, x.2) ^ 2)) volume := by
      have hi1 : Integrable (fun s => jumpKernel ε s * (2 * M ^ 2)) volume :=
        (jumpKernel_integrable hε).mul_const (2 * M ^ 2)
      refine hi1.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
      · exact (jumpKernel_measurable ε).aestronglyMeasurable.mul
          (((hu.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).pow 2).add
            ((hu.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const)).pow 2)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
        refine mul_le_mul_of_nonneg_left ?_ (jumpKernel_nonneg hε s)
        rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        have ha : u (x.1 + s, x.2) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
        have hb : u (x.1 - s, x.2) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
        linarith
    refine hcs.trans (integral_mono hwg2 hupper fun s => ?_)
    have hsq : ((u (x.1 + s, x.2) + u (x.1 - s, x.2)) / 2) ^ 2 ≤
        (u (x.1 + s, x.2) ^ 2 + u (x.1 - s, x.2) ^ 2) / 2 := by
      nlinarith [sq_nonneg (u (x.1 + s, x.2) - u (x.1 - s, x.2))]
    calc w s * g s ^ 2
        ≤ w s * ((u (x.1 + s, x.2) ^ 2 + u (x.1 - s, x.2) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hsq (hw0 s)
      _ = jumpKernel ε s * (u (x.1 + s, x.2) ^ 2 + u (x.1 - s, x.2) ^ 2) := by
          dsimp [w]; ring
  calc ∫ x : ℝ × ℝ, axialJumpX ε u x ^ 2
      ≤ ∫ x : ℝ × ℝ, axialJumpX ε (fun y => u y ^ 2) x :=
        integral_mono (axialJumpX_heatAdm hε hu).sq.2.1 (axialJumpX_heatAdm hε hu.sq).2.1 hpt
    _ = ∫ x : ℝ × ℝ, u x ^ 2 := integral_axialJumpX hε hu.sq

lemma integral_sq_axialJumpY_le {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, axialJumpY ε u x ^ 2 ≤ ∫ x : ℝ × ℝ, u x ^ 2 := by
  unfold axialJumpY
  rw [integral_swap_eq (f := fun p => axialJumpX ε (fun q => u (q.2, q.1)) p ^ 2)]
  exact (integral_sq_axialJumpX_le hε hu.swap).trans_eq (integral_swap_eq (f := fun y => u y ^ 2))

noncomputable def dirEnergyX (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, ∫ s : ℝ, jumpKernel ε s * (u (x.1 + s, x.2) - u x) ^ 2

noncomputable def dirEnergy (ε : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  dirEnergyX ε u + dirEnergyX ε (fun p => u (p.2, p.1))

lemma dirEnergyX_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ × ℝ → ℝ) : 0 ≤ dirEnergyX ε u :=
  integral_nonneg fun _ => integral_nonneg fun s => mul_nonneg (jumpKernel_nonneg hε s) (sq_nonneg _)

lemma dirEnergy_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ × ℝ → ℝ) : 0 ≤ dirEnergy ε u :=
  add_nonneg (dirEnergyX_nonneg hε u) (dirEnergyX_nonneg hε _)

noncomputable def axialDispX (u : ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, (u (x.1 + h, x.2) - u x) ^ 2

lemma axialDispX_nonneg (u : ℝ × ℝ → ℝ) (h : ℝ) : 0 ≤ axialDispX u h :=
  integral_nonneg fun _ => sq_nonneg _

lemma jump_prod_disp_integrable {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * (u (p.2.1 + p.1, p.2.2) - u p.2) ^ 2)
      (volume.prod volume) := by
  have h1 : Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * u (p.2.1 + p.1, p.2.2) ^ 2)
      (volume.prod volume) :=
    (jump_prod_signed_integrable 1 hε hu.sq).congr (Filter.Eventually.of_forall fun p => by simp)
  have h2 : Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * u p.2 ^ 2)
      (volume.prod volume) :=
    (jump_prod_mul_signed_integrable 0 hε hu hu).congr
      (Filter.Eventually.of_forall fun p => by simp; ring)
  have h3 : Integrable (fun p : ℝ × (ℝ × ℝ) => u p.2 * (jumpKernel ε p.1 * u (p.2.1 + p.1, p.2.2)))
      (volume.prod volume) :=
    (jump_prod_mul_signed_integrable 1 hε hu hu).congr (Filter.Eventually.of_forall fun p => by simp)
  exact ((h1.add h2).sub (h3.const_mul 2)).congr (Filter.Eventually.of_forall fun p => by simp; ring)

lemma dirEnergyX_eq_integral_axialDispX {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    dirEnergyX ε u = ∫ s : ℝ, jumpKernel ε s * axialDispX u s := by
  have hp : Integrable
      (fun p : (ℝ × ℝ) × ℝ => jumpKernel ε p.2 * (u (p.1.1 + p.2, p.1.2) - u p.1) ^ 2)
      (volume.prod volume) := (jump_prod_disp_integrable hε hu).swap
  unfold dirEnergyX axialDispX
  rw [integral_integral_swap hp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only; rw [integral_const_mul]

lemma dirEnergyX_eq_sub {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    dirEnergyX ε u = (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, u x * axialJumpX ε u x := by
  have hdisp := dirEnergyX_eq_integral_axialDispX hε hu
  have h1 : ∫ s : ℝ, jumpKernel ε s * axialDispX u s =
      (∫ s : ℝ, jumpKernel ε s * (2 * ∫ x : ℝ × ℝ, u x ^ 2)) -
        2 * ∫ s : ℝ, jumpKernel ε s * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2) := by
    have hsplit : ∀ s : ℝ, jumpKernel ε s * axialDispX u s =
        jumpKernel ε s * (2 * ∫ x : ℝ × ℝ, u x ^ 2) -
          2 * (jumpKernel ε s * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2)) := by
      intro s
      have hsx := HeatAdm.shiftX hu s
      have ha : ∫ x : ℝ × ℝ, (u (x.1 + s, x.2) - u x) ^ 2 =
          (2 * ∫ x : ℝ × ℝ, u x ^ 2) - 2 * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2) := by
        have hfun : (fun x : ℝ × ℝ => (u (x.1 + s, x.2) - u x) ^ 2) = fun x =>
            (u (x.1 + s, x.2) ^ 2 + u x ^ 2) - 2 * (u x * u (x.1 + s, x.2)) := by ext x; ring
        have hp1 : Integrable (fun x : ℝ × ℝ => u (x.1 + s, x.2) ^ 2 + u x ^ 2) volume :=
          hsx.sq.2.1.add hu.sq.2.1
        rw [hfun, integral_sub hp1 ((hu.mul hsx).2.1.const_mul 2),
          integral_add hsx.sq.2.1 hu.sq.2.1, integral_shift_x_eq (f := fun x => u x ^ 2) s,
          integral_const_mul]; ring
      rw [axialDispX, ha]; ring
    have iA : Integrable (fun s => jumpKernel ε s * (2 * ∫ x : ℝ × ℝ, u x ^ 2)) volume :=
      (jumpKernel_integrable hε).mul_const _
    have iB : Integrable (fun s => 2 * (jumpKernel ε s * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2))) volume := by
      have hp : Integrable (fun p : ℝ × (ℝ × ℝ) => jumpKernel ε p.1 * (u p.2 * u (p.2.1 + p.1, p.2.2)))
          (volume.prod volume) :=
        (jump_prod_mul_signed_integrable 1 hε hu hu).congr
          (Filter.Eventually.of_forall fun p => by simp; ring)
      have hi : Integrable (fun s => jumpKernel ε s * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2)) volume :=
        hp.integral_prod_left.congr (Filter.Eventually.of_forall fun s => by
          dsimp only; rw [integral_const_mul])
      exact hi.const_mul 2
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_sub iA iB, integral_const_mul]
  have h2 : ∫ x : ℝ × ℝ, u x * axialJumpX ε u x =
      2 * ∫ s : ℝ, jumpKernel ε s * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2) := by
    have hp : Integrable (fun p : (ℝ × ℝ) × ℝ =>
        u p.1 * (jumpKernel ε p.2 * (u (p.1.1 + p.2, p.1.2) + u (p.1.1 - p.2, p.1.2))))
        (volume.prod volume) := (jump_prod_mul_sum_integrable hε hu hu).swap
    rw [show (fun x => u x * axialJumpX ε u x) = fun x =>
        ∫ s, u x * (jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))) by
      ext x; simp only [axialJumpX, ← integral_const_mul]]
    rw [integral_integral_swap hp]
    have hinner : ∀ s : ℝ, ∫ x : ℝ × ℝ, u x * (jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))) =
        2 * (jumpKernel ε s * ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2)) := fun s => by
      have heq : ∀ x : ℝ × ℝ, u x * (jumpKernel ε s * (u (x.1 + s, x.2) + u (x.1 - s, x.2))) =
          jumpKernel ε s * (u x * u (x.1 + s, x.2) + u x * u (x.1 - s, x.2)) := fun x => by ring
      simp_rw [heq, integral_const_mul]
      rw [integral_add (hu.mul (HeatAdm.shiftX hu s)).2.1 (hu.mul (HeatAdm.shiftNegX hu s)).2.1]
      have hsub : ∫ x : ℝ × ℝ, u x * u (x.1 - s, x.2) = ∫ x : ℝ × ℝ, u x * u (x.1 + s, x.2) := by
        rw [← integral_shift_x_eq (f := fun x => u x * u (x.1 - s, x.2)) s]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
      rw [hsub]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_const_mul]
  rw [hdisp, h1, h2, integral_mul_const, jumpKernel_integral hε]; ring

lemma dirEnergy_eq_sub_markovM {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    (1 / 4) * dirEnergy ε u = (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, u x * markovM ε u x := by
  have hy : dirEnergyX ε (fun p => u (p.2, p.1)) =
      (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, u x * axialJumpY ε u x := by
    rw [dirEnergyX_eq_sub hε hu.swap]
    have hsq : ∫ x : ℝ × ℝ, (fun p => u (p.2, p.1)) x ^ 2 = ∫ x : ℝ × ℝ, u x ^ 2 :=
      integral_swap_eq (f := fun x => u x ^ 2)
    have hax : ∫ x : ℝ × ℝ, (fun p => u (p.2, p.1)) x * axialJumpX ε (fun p => u (p.2, p.1)) x =
        ∫ x : ℝ × ℝ, u x * axialJumpY ε u x := by
      rw [← integral_swap_eq (f := fun x => u x * axialJumpY ε u x)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [axialJumpY])
    rw [hsq, hax]
  have hm : (fun x => u x * markovM ε u x) = fun x =>
      (1 / 2) * u x ^ 2 + (1 / 4) * (u x * axialJumpX ε u x) + (1 / 4) * (u x * axialJumpY ε u x) := by
    ext x; unfold markovM; ring
  have i1 : Integrable (fun x => (1 / 2) * u x ^ 2) volume := hu.sq.2.1.const_mul _
  have i2 : Integrable (fun x => (1 / 4) * (u x * axialJumpX ε u x)) volume :=
    (hu.mul (axialJumpX_heatAdm hε hu)).2.1.const_mul _
  have i3 : Integrable (fun x => (1 / 4) * (u x * axialJumpY ε u x)) volume :=
    (hu.mul (axialJumpY_heatAdm hε hu)).2.1.const_mul _
  have i12 : Integrable (fun x => (1 / 2) * u x ^ 2 + (1 / 4) * (u x * axialJumpX ε u x)) volume := i1.add i2
  rw [hm, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, dirEnergy, dirEnergyX_eq_sub hε hu, hy]
  ring

lemma integral_sq_sub_markovM_ge {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    (1 / 4) * dirEnergy ε u ≤ (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, markovM ε u x ^ 2 := by
  let tavg : ℝ × ℝ → ℝ := fun x => (1 / 2) * (axialJumpX ε u x + axialJumpY ε u x)
  have htx : HeatAdm tavg := ((axialJumpX_heatAdm hε hu).add (axialJumpY_heatAdm hε hu)).smul (1 / 2)
  have ht2 : ∫ x : ℝ × ℝ, tavg x ^ 2 ≤ ∫ x : ℝ × ℝ, u x ^ 2 := by
    have hpt : ∀ x, tavg x ^ 2 ≤ (1 / 2) * (axialJumpX ε u x ^ 2 + axialJumpY ε u x ^ 2) := fun x => by
      dsimp [tavg]; nlinarith [sq_nonneg (axialJumpX ε u x - axialJumpY ε u x)]
    have hx2 := (axialJumpX_heatAdm hε hu).sq.2.1
    have hy2 := (axialJumpY_heatAdm hε hu).sq.2.1
    have hxy : Integrable (fun x => axialJumpX ε u x ^ 2 + axialJumpY ε u x ^ 2) volume := hx2.add hy2
    have hsum : Integrable (fun x => (1 / 2) * (axialJumpX ε u x ^ 2 + axialJumpY ε u x ^ 2)) volume :=
      hxy.const_mul _
    calc ∫ x : ℝ × ℝ, tavg x ^ 2
        ≤ ∫ x : ℝ × ℝ, (1 / 2) * (axialJumpX ε u x ^ 2 + axialJumpY ε u x ^ 2) :=
          integral_mono htx.sq.2.1 hsum hpt
      _ = (1 / 2) * ((∫ x : ℝ × ℝ, axialJumpX ε u x ^ 2) + ∫ x : ℝ × ℝ, axialJumpY ε u x ^ 2) := by
          rw [integral_const_mul, integral_add hx2 hy2]
      _ ≤ (1 / 2) * ((∫ x : ℝ × ℝ, u x ^ 2) + ∫ x : ℝ × ℝ, u x ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (integral_sq_axialJumpX_le hε hu)
            (integral_sq_axialJumpY_le hε hu)) (by norm_num)
      _ = ∫ x : ℝ × ℝ, u x ^ 2 := by ring
  have hid : (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, markovM ε u x ^ 2 =
      (1 / 2) * ((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, u x * tavg x) +
        (1 / 4) * ((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, tavg x ^ 2) := by
    have hpt : ∀ x : ℝ × ℝ, u x ^ 2 - markovM ε u x ^ 2 =
        (1 / 2) * (u x ^ 2 - u x * tavg x) + (1 / 4) * (u x ^ 2 - tavg x ^ 2) := fun x => by
      unfold markovM; dsimp [tavg]; ring
    have hu2 := hu.sq.2.1
    have hut := (hu.mul htx).2.1
    have htt := htx.sq.2.1
    have hA0 : Integrable (fun x => u x ^ 2 - u x * tavg x) volume := hu2.sub hut
    have hB0 : Integrable (fun x => u x ^ 2 - tavg x ^ 2) volume := hu2.sub htt
    have hA : Integrable (fun x => (1 / 2) * (u x ^ 2 - u x * tavg x)) volume := hA0.const_mul _
    have hB : Integrable (fun x => (1 / 4) * (u x ^ 2 - tavg x ^ 2)) volume := hB0.const_mul _
    calc (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, markovM ε u x ^ 2
        = ∫ x : ℝ × ℝ, (u x ^ 2 - markovM ε u x ^ 2) :=
          (integral_sub hu2 (markovM_heatAdm hε hu).sq.2.1).symm
      _ = ∫ x : ℝ × ℝ, ((1 / 2) * (u x ^ 2 - u x * tavg x) + (1 / 4) * (u x ^ 2 - tavg x ^ 2)) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (1 / 2) * ((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, u x * tavg x) +
            (1 / 4) * ((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, tavg x ^ 2) := by
          rw [integral_add hA hB, integral_const_mul, integral_const_mul,
            integral_sub hu2 hut, integral_sub hu2 htt]
  have hhalf : (1 / 2) * ((∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, u x * tavg x) =
      (1 / 4) * dirEnergy ε u := by
    rw [dirEnergy_eq_sub_markovM hε hu]
    have h1 : Integrable (fun x => (1 / 2) * u x ^ 2) volume := hu.sq.2.1.const_mul _
    have h2 : Integrable (fun x => (1 / 2) * (u x * tavg x)) volume := (hu.mul htx).2.1.const_mul _
    have hm : (fun x => u x * markovM ε u x) = fun x => (1 / 2) * u x ^ 2 + (1 / 2) * (u x * tavg x) := by
      ext x; unfold markovM; dsimp [tavg]; ring
    rw [hm, integral_add h1 h2, integral_const_mul, integral_const_mul]; ring
  linarith

lemma integral_sq_balayageP_le {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, balayageP ε u x ^ 2 ≤ ∫ x : ℝ × ℝ, u x ^ 2 := by
  have hb := boxAvg_heatAdm (half_pos hε) hu
  have hm := markovM_heatAdm hε hb
  calc ∫ x : ℝ × ℝ, balayageP ε u x ^ 2
      ≤ ∫ x : ℝ × ℝ, markovM ε (boxAvg (ε / 2) u) x ^ 2 := integral_sq_boxAvg_le (half_pos hε) hm
    _ ≤ ∫ x : ℝ × ℝ, boxAvg (ε / 2) u x ^ 2 := by
        linarith [integral_sq_sub_markovM_ge hε hb, dirEnergy_nonneg hε (boxAvg (ε / 2) u)]
    _ ≤ ∫ x : ℝ × ℝ, u x ^ 2 := integral_sq_boxAvg_le (half_pos hε) hu

lemma integral_sq_sub_balayageP_ge {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    (1 / 4) * dirEnergy ε (boxAvg (ε / 2) u) ≤
      (∫ x : ℝ × ℝ, u x ^ 2) - ∫ x : ℝ × ℝ, balayageP ε u x ^ 2 := by
  have hb := boxAvg_heatAdm (half_pos hε) hu
  have hm := markovM_heatAdm hε hb
  have h1 := integral_sq_boxAvg_le (half_pos hε) hm
  have h2 := integral_sq_sub_markovM_ge hε hb
  have h3 := integral_sq_boxAvg_le (half_pos hε) hu
  unfold balayageP
  linarith

lemma boxAvg_bound {r M : ℝ} (hr : 0 < r) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u)
    (hM : ∀ x, |u x| ≤ M) (x : ℝ × ℝ) : |boxAvg r u x| ≤ M := by
  have : IsFiniteMeasure (volume.restrict (boxSet r)) := isFiniteMeasure_boxSet r
  have hi : Integrable (fun z => u (x + z)) (volume.restrict (boxSet r)) :=
    (integrable_const (|M|)).mono'
      (hu.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [Real.norm_eq_abs]; exact (hM _).trans (le_abs_self M))
  rw [boxAvg, abs_mul, abs_of_nonneg (by positivity)]
  have hnorm : |∫ z in boxSet r, u (x + z)| ≤ (4 * r ^ 2) * M := by
    calc |∫ z in boxSet r, u (x + z)|
        ≤ ∫ z in boxSet r, ‖u (x + z)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volume.restrict (boxSet r)) (fun z => u (x + z))
      _ ≤ ∫ _ in boxSet r, M := integral_mono hi.norm (integrable_const M) fun z => by
          simpa [Real.norm_eq_abs] using hM (x + z)
      _ = (4 * r ^ 2) * M := by rw [setIntegral_const, volume_real_boxSet' hr.le, smul_eq_mul]
  calc (4 * r ^ 2)⁻¹ * |∫ z in boxSet r, u (x + z)|
      ≤ (4 * r ^ 2)⁻¹ * ((4 * r ^ 2) * M) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = M := by field_simp [hr.ne']

lemma markovM_bound {ε M : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u)
    (hM : ∀ x, |u x| ≤ M) (x : ℝ × ℝ) : |markovM ε u x| ≤ M := by
  have hax : ∀ {w : ℝ × ℝ → ℝ}, HeatAdm w → (∀ y, |w y| ≤ M) → ∀ y, |axialJumpX ε w y| ≤ M := by
    intro w hw hwM y
    have hhi : Integrable (fun s => jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))) volume := by
      refine ((jumpKernel_integrable hε).mul_const (2 * |M|)).mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
      · exact (jumpKernel_measurable ε).aestronglyMeasurable.mul
          ((hw.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hw.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
          linarith [hwM (y.1 + s, y.2), hwM (y.1 - s, y.2), le_abs_self M])) (jumpKernel_nonneg hε s)
    calc |axialJumpX ε w y|
        ≤ ∫ s : ℝ, ‖jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))‖ := by
          unfold axialJumpX
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s => jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2)))
      _ ≤ ∫ s : ℝ, jumpKernel ε s * (2 * M) :=
          integral_mono hhi.norm ((jumpKernel_integrable hε).mul_const _) fun s => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
            exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
              (by linarith [hwM (y.1 + s, y.2), hwM (y.1 - s, y.2)])) (jumpKernel_nonneg hε s)
      _ = M := by rw [integral_mul_const, jumpKernel_integral hε]; ring
  have h1 := hax hu hM x
  have h2 : |axialJumpY ε u x| ≤ M := hax hu.swap (fun p => hM (p.2, p.1)) (x.2, x.1)
  unfold markovM
  calc |(1 / 2) * u x + (1 / 4) * axialJumpX ε u x + (1 / 4) * axialJumpY ε u x|
      ≤ (|(1 / 2) * u x| + |(1 / 4) * axialJumpX ε u x|) + |(1 / 4) * axialJumpY ε u x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (1 / 2) * |u x| + (1 / 4) * |axialJumpX ε u x| + (1 / 4) * |axialJumpY ε u x| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    _ ≤ M := by linarith [hM x]

lemma balayageP_bound {ε M : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u)
    (hM : ∀ x, |u x| ≤ M) (x : ℝ × ℝ) : |balayageP ε u x| ≤ M :=
  boxAvg_bound (half_pos hε) (markovM_heatAdm hε (boxAvg_heatAdm (half_pos hε) hu))
    (markovM_bound hε (boxAvg_heatAdm (half_pos hε) hu) (boxAvg_bound (half_pos hε) hu hM)) x

lemma markovM_l1_le {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : HeatAdm u) :
    ∫ x : ℝ × ℝ, |markovM ε u x| ≤ ∫ x : ℝ × ℝ, |u x| := by
  have hax : ∀ {w : ℝ × ℝ → ℝ}, HeatAdm w → ∀ y, |axialJumpX ε w y| ≤ axialJumpX ε (fun z => |w z|) y := by
    intro w hw y
    have ⟨_, _, M, _, hM⟩ := hw
    have hhi : Integrable (fun s => jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))) volume := by
      refine ((jumpKernel_integrable hε).mul_const (2 * M)).mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
      · exact (jumpKernel_measurable ε).aestronglyMeasurable.mul
          ((hw.1.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hw.1.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
          (by linarith [hM (y.1 + s, y.2), hM (y.1 - s, y.2)])) (jumpKernel_nonneg hε s)
    have hha : Integrable (fun s => jumpKernel ε s * (|w (y.1 + s, y.2)| + |w (y.1 - s, y.2)|)) volume := by
      refine ((jumpKernel_integrable hε).mul_const (2 * M)).mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
      · exact (jumpKernel_measurable ε).aestronglyMeasurable.mul
          ((hw.1.abs.comp ((continuous_const.add continuous_id).prodMk continuous_const)).add
            (hw.1.abs.comp ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s),
          abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (by linarith [hM (y.1 + s, y.2), hM (y.1 - s, y.2)])
          (jumpKernel_nonneg hε s)
    calc |axialJumpX ε w y|
        ≤ ∫ s : ℝ, ‖jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2))‖ := by
          unfold axialJumpX
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s => jumpKernel ε s * (w (y.1 + s, y.2) + w (y.1 - s, y.2)))
      _ ≤ axialJumpX ε (fun z => |w z|) y := integral_mono hhi.norm hha fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpKernel_nonneg hε s)]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (jumpKernel_nonneg hε s)
  have hpt : ∀ x, |markovM ε u x| ≤ markovM ε (fun y => |u y|) x := fun x => by
    have h1 := hax hu x
    have h2 : |axialJumpY ε u x| ≤ axialJumpY ε (fun y => |u y|) x := hax hu.swap (x.2, x.1)
    unfold markovM
    calc |(1 / 2) * u x + (1 / 4) * axialJumpX ε u x + (1 / 4) * axialJumpY ε u x|
        ≤ (|(1 / 2) * u x| + |(1 / 4) * axialJumpX ε u x|) + |(1 / 4) * axialJumpY ε u x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = (1 / 2) * |u x| + (1 / 4) * |axialJumpX ε u x| + (1 / 4) * |axialJumpY ε u x| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ _ := by linarith
  exact (integral_mono (markovM_heatAdm hε hu).abs.2.1 (markovM_heatAdm hε hu.abs).2.1 hpt).trans_eq
    (integral_markovM hε hu.abs)

end C47aHardyLittlewoodUB
