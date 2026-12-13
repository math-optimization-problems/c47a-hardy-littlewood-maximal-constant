module

public import HardyLittlewoodMaximalUB.MaximalDefs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.ContinuousMapDense


@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise

namespace C47aHardyLittlewoodUB

def diamondBall (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | |y.1 - x.1| + |y.2 - x.2| ≤ r}

noncomputable def M_diamond (g : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ENNReal :=
  ⨆ r : {r : ℝ // 0 < r},
    (ENNReal.ofReal (2 * r.1 ^ 2))⁻¹ *
      ∫⁻ w in diamondBall u r.1, ENNReal.ofReal |g w|

noncomputable def rot45Equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
  left_inv p := by ext <;> ring
  right_inv q := by ext <;> ring
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  continuous_invFun :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)

lemma closedSquare_eq_closedBall (x : ℝ × ℝ) {r : ℝ} (_hr : 0 ≤ r) :
    closedSquare x r = Metric.closedBall x r := by
  ext y
  simp only [closedSquare, Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall,
    Prod.dist_eq, Real.dist_eq, sup_le_iff, abs_sub_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma measurableSet_closedSquare (x : ℝ × ℝ) (r : ℝ) : MeasurableSet (closedSquare x r) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma volume_closedSquare (x : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedSquare x r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [closedSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have h1 : x.1 + r - (x.1 - r) = 2 * r := by ring
  have h2 : x.2 + r - (x.2 - r) = 2 * r := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma abs_add_abs_le_iff (a b r : ℝ) :
    |a| + |b| ≤ r ↔ |a + b| ≤ r ∧ |a - b| ≤ r := by
  rw [abs_le, abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact ⟨fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h => by linarith⟩
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    exact ⟨fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h => by linarith⟩
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    exact ⟨fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h => by linarith⟩
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    exact ⟨fun h => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h => by linarith⟩

lemma rot45_preimage_closedSquare (u : ℝ × ℝ) (r : ℝ) :
    rot45Equiv ⁻¹' closedSquare (rot45Equiv u) r = diamondBall u r := by
  ext w
  simp only [Set.mem_preimage, closedSquare, diamondBall, Set.mem_prod, Set.mem_Icc,
    Set.mem_ofPred_eq, rot45Equiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hiff := abs_add_abs_le_iff (w.1 - u.1) (w.2 - u.2) r
  have h1 : w.1 + w.2 - (u.1 + u.2) = (w.1 - u.1) + (w.2 - u.2) := by ring
  have h2 : w.1 - w.2 - (u.1 - u.2) = (w.1 - u.1) - (w.2 - u.2) := by ring
  rw [← h1, ← h2] at hiff
  rw [hiff, abs_le, abs_le]
  exact ⟨fun ⟨a, b⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
         fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

lemma lintegral_real_mul_two (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x : ℝ, f (2 * x) ∂volume = ENNReal.ofReal (1 / 2) * ∫⁻ y : ℝ, f y ∂volume := by
  have hsm : Measurable (fun x : ℝ => 2 * x) := measurable_id.const_mul 2
  have hmap_eq : Measure.map (fun x : ℝ => 2 * x) volume = ENNReal.ofReal (1 / 2) • volume := by
    ext s hs
    rw [Measure.map_apply hsm hs, smul_apply, smul_eq_mul]
    have him : (2⁻¹ : ℝ) • s = (fun x : ℝ => 2 * x) ⁻¹' s := by
      ext x
      simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        convert hy using 1; ring
      · intro hx
        refine ⟨2 * x, hx, by ring⟩
    rw [← him, Measure.addHaar_smul (volume : Measure ℝ) (2⁻¹ : ℝ) s]
    congr 1
    simp only [Module.finrank_self, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    norm_num
  have hl := lintegral_map hf hsm (μ := (volume : Measure ℝ))
  rw [hmap_eq, lintegral_smul_measure] at hl
  simpa [smul_eq_mul] using hl.symm

lemma lintegral_rot45 (φ : ℝ × ℝ → ENNReal) (hφ : Measurable φ) :
    ∫⁻ x : ℝ × ℝ, φ x ∂volume = ENNReal.ofReal 2 * ∫⁻ u : ℝ × ℝ, φ (rot45Equiv u) ∂volume := by
  have hcomp : Measurable (fun u : ℝ × ℝ => φ (rot45Equiv u)) := hφ.comp rot45Equiv.continuous.measurable
  have hinner : ∀ u : ℝ,
      ∫⁻ v : ℝ, φ (rot45Equiv (u, v)) ∂volume = ∫⁻ s : ℝ, φ (s, 2 * u - s) ∂volume := by
    intro u
    have hadd := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun s => φ (s, 2 * u - s)) u
    rw [← hadd]
    refine lintegral_congr fun v => ?_
    simp only [rot45Equiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    congr 2 <;> ring
  have hm2 : Measurable (fun p : ℝ × ℝ => φ (p.2, 2 * p.1 - p.2)) :=
    hφ.comp (continuous_snd.prodMk ((continuous_const.mul continuous_fst).sub continuous_snd)).measurable
  have hswap : ∀ s : ℝ,
      ∫⁻ u : ℝ, φ (s, 2 * u - s) ∂volume = ENNReal.ofReal (1 / 2) * ∫⁻ t : ℝ, φ (s, t) ∂volume := by
    intro s
    have hm_t : Measurable (fun t : ℝ => φ (s, t)) :=
      hφ.comp (measurable_const.prodMk measurable_id)
    have hm_sh : Measurable (fun t : ℝ => φ (s, t - s)) :=
      hm_t.comp (measurable_id.sub measurable_const)
    have hsc := lintegral_real_mul_two (fun t => φ (s, t - s)) hm_sh
    rw [lintegral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun t => φ (s, t)) s] at hsc
    exact hsc
  have hLHS : ∫⁻ u : ℝ × ℝ, φ (rot45Equiv u) ∂volume =
      ENNReal.ofReal (1 / 2) * ∫⁻ x : ℝ × ℝ, φ x ∂volume := by
    calc
      ∫⁻ u : ℝ × ℝ, φ (rot45Equiv u) ∂volume
          = ∫⁻ u : ℝ, ∫⁻ v : ℝ, φ (rot45Equiv (u, v)) ∂volume ∂volume := by
            rw [Measure.volume_eq_prod, lintegral_prod _ hcomp.aemeasurable]
      _ = ∫⁻ u : ℝ, ∫⁻ s : ℝ, φ (s, 2 * u - s) ∂volume ∂volume := by
            simp_rw [hinner]
      _ = ∫⁻ p : ℝ × ℝ, φ (p.2, 2 * p.1 - p.2) ∂(volume.prod volume) :=
            (lintegral_prod _ hm2.aemeasurable).symm
      _ = ∫⁻ s : ℝ, ∫⁻ u : ℝ, φ (s, 2 * u - s) ∂volume ∂volume :=
            lintegral_prod_symm _ hm2.aemeasurable
      _ = ∫⁻ s : ℝ, ENNReal.ofReal (1 / 2) * ∫⁻ t : ℝ, φ (s, t) ∂volume ∂volume := by
            simp_rw [hswap]
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ s : ℝ, ∫⁻ t : ℝ, φ (s, t) ∂volume ∂volume :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right hφ)
      _ = ENNReal.ofReal (1 / 2) * ∫⁻ x : ℝ × ℝ, φ x ∂volume := by
            rw [Measure.volume_eq_prod, lintegral_prod _ hφ.aemeasurable]
  rw [hLHS, ← mul_assoc]
  have hmul : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hmul, one_mul]

lemma volume_rot45_image (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    volume (rot45Equiv '' s) = ENNReal.ofReal 2 * volume s := by
  have him : rot45Equiv '' s = (rot45Equiv.symm) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨rot45Equiv.symm x, hx, rot45Equiv.apply_symm_apply x⟩
  have hs' : MeasurableSet (rot45Equiv '' s) := by
    rw [him]
    exact hs.preimage rot45Equiv.symm.continuous.measurable
  have h := lintegral_rot45 ((rot45Equiv '' s).indicator 1) (measurable_const.indicator hs')
  rw [lintegral_indicator_one hs'] at h
  rw [h]
  congr 1
  rw [← lintegral_indicator_one hs]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ s
  · have hu' : rot45Equiv u ∈ rot45Equiv '' s := ⟨u, hu, rfl⟩
    rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]; rfl
  · have hu' : rot45Equiv u ∉ rot45Equiv '' s := by
      rintro ⟨v, hv, heq⟩
      exact hu (rot45Equiv.injective heq ▸ hv)
    rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]

lemma volume_rot45_preimage (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    volume (rot45Equiv ⁻¹' s) = (ENNReal.ofReal 2)⁻¹ * volume s := by
  have him : rot45Equiv '' (rot45Equiv ⁻¹' s) = s := rot45Equiv.image_preimage s
  have hpre : MeasurableSet (rot45Equiv ⁻¹' s) := hs.preimage rot45Equiv.continuous.measurable
  have h := volume_rot45_image (rot45Equiv ⁻¹' s) hpre
  rw [him] at h
  have h2ne : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [h, ← mul_assoc, ENNReal.inv_mul_cancel h2ne ENNReal.ofReal_ne_top, one_mul]

lemma M_diamond_eq_M2 (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) (hf : Measurable f) :
    M_diamond (fun w => f (rot45Equiv w)) u = M2 f (rot45Equiv u) := by
  simp only [M_diamond, M2]
  refine iSup_congr fun r => ?_
  have hr : 0 ≤ r.1 := r.2.le
  rw [volume_closedSquare _ hr]
  have hind : ∫⁻ x in closedSquare (rot45Equiv u) r.1, ENNReal.ofReal |f x| =
      ENNReal.ofReal 2 * ∫⁻ w in diamondBall u r.1, ENNReal.ofReal |f (rot45Equiv w)| := by
    have hm1 : Measurable (fun x => (closedSquare (rot45Equiv u) r.1).indicator (fun x => ENNReal.ofReal |f x|) x) :=
      (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hf)).indicator
        (measurableSet_closedSquare _ _)
    rw [← lintegral_indicator (measurableSet_closedSquare _ _)]
    have hpre : MeasurableSet (diamondBall u r.1) := by
      rw [← rot45_preimage_closedSquare]
      exact (measurableSet_closedSquare _ _).preimage rot45Equiv.continuous.measurable
    rw [← lintegral_indicator hpre]
    have hl := lintegral_rot45 _ hm1
    rw [hl]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [← rot45_preimage_closedSquare u r.1]
    simp only [Set.indicator]
    split_ifs <;> simp_all
  rw [hind, ← mul_assoc]
  have hinv : (ENNReal.ofReal (4 * r.1 ^ 2))⁻¹ * ENNReal.ofReal 2 = (ENNReal.ofReal (2 * r.1 ^ 2))⁻¹ := by
    have h4 : (ENNReal.ofReal (4 * r.1 ^ 2)) = ENNReal.ofReal 2 * ENNReal.ofReal (2 * r.1 ^ 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have _hpos : ENNReal.ofReal (2 * r.1 ^ 2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity [r.2])
    have h2ne : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hinv_left : (ENNReal.ofReal 2)⁻¹ * ENNReal.ofReal 2 = 1 :=
      ENNReal.inv_mul_cancel h2ne ENNReal.ofReal_ne_top
    rw [h4, ENNReal.mul_inv (Or.inl h2ne) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
    conv_lhs => rw [mul_comm (ENNReal.ofReal (2 * r.1 ^ 2))⁻¹, ← mul_assoc]
    rw [hinv_left, one_mul]
  rw [hinv]

private lemma weakType11_16_trunc (f : ℝ × ℝ → ℝ) (hf : Integrable f volume)
    {β : ℝ} (hβ : 0 < β) (α : ℝ) (hβα_lt : β < α) (N : ℕ) :
    ENNReal.ofReal β * volume ({x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} ∩
        Metric.closedBall (0 : ℝ × ℝ) N) ≤
      ENNReal.ofReal 16 * ∫⁻ y, ENNReal.ofReal |f y| := by
  classical
  have hlt : (∫⁻ y, ENNReal.ofReal |f y|) < ⊤ := hf.abs.lintegral_lt_top
  let M : ℝ := (∫⁻ y, ENNReal.ofReal |f y|).toReal + 1
  have hM_lt : (∫⁻ y, ENNReal.ofReal |f y|) < ENNReal.ofReal M := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hlt.ne]
    simp [M]
  let t : Set (ℝ × ℝ) :=
    {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x} ∩ Metric.closedBall (0 : ℝ × ℝ) N
  have hex : ∀ x : ℝ × ℝ, x ∈ t → ∃ r : {r : ℝ // 0 < r},
      ENNReal.ofReal β * volume (closedSquare x r.1) ≤
        ∫⁻ y in closedSquare x r.1, ENNReal.ofReal |f y| := by
    intro x hx
    have hlt_sup : ENNReal.ofReal β < M2 f x :=
      lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (lt_trans hβ hβα_lt) |>.mpr hβα_lt) hx.1
    rw [M2, lt_iSup_iff] at hlt_sup
    rcases hlt_sup with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hvpos : volume (closedSquare x r.1) ≠ 0 := by
      rw [volume_closedSquare _ r.2.le]
      exact (ENNReal.ofReal_pos.mpr (by positivity [r.2])).ne'
    have hvtop : volume (closedSquare x r.1) ≠ ⊤ := by
      rw [volume_closedSquare _ r.2.le]
      exact ENNReal.ofReal_ne_top
    have hmul := mul_le_mul_of_nonneg_left (a := volume (closedSquare x r.1)) hr.le zero_le
    rw [← mul_assoc, ENNReal.mul_inv_cancel hvpos hvtop, one_mul, mul_comm] at hmul
    exact hmul
  let rx : ℝ × ℝ → ℝ := fun x => if hx : x ∈ t then (hex x hx).choose.1 else 1
  have hrx_pos : ∀ x, 0 < rx x := by
    intro x
    dsimp [rx]
    split_ifs with hx
    · exact (hex x hx).choose.2
    · exact one_pos
  have hrx_est : ∀ x ∈ t,
      ENNReal.ofReal β * volume (closedSquare x (rx x)) ≤
        ∫⁻ y in closedSquare x (rx x), ENNReal.ofReal |f y| := by
    intro x hx
    dsimp [rx]
    rw [dite_eq_left hx]
    exact (hex x hx).choose_spec
  let R : ℝ := M / (4 * β) + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hrx_le : ∀ x ∈ t, rx x ≤ R := by
    intro x hx
    have hr_pos := hrx_pos x
    have h1 := hrx_est x hx
    have h2 : ENNReal.ofReal β * ENNReal.ofReal (4 * rx x ^ 2) ≤ ENNReal.ofReal M := by
      calc ENNReal.ofReal β * ENNReal.ofReal (4 * rx x ^ 2)
          = ENNReal.ofReal β * volume (closedSquare x (rx x)) := by rw [volume_closedSquare _ hr_pos.le]
        _ ≤ ∫⁻ y in closedSquare x (rx x), ENNReal.ofReal |f y| := h1
        _ ≤ ∫⁻ y, ENNReal.ofReal |f y| := setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal M := hM_lt.le
    rw [← ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_le_ofReal_iff hM_nonneg] at h2
    have hsq : rx x ^ 2 ≤ M / (4 * β) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rcases le_or_gt (rx x) 1 with hr1 | hr1
    · have h0 : 0 ≤ M / (4 * β) := by positivity
      exact le_trans hr1 (by dsimp [R]; linarith)
    · have : rx x ≤ rx x ^ 2 := by nlinarith
      exact le_trans this (le_trans hsq (by dsimp [R]; linarith))
  rcases Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      t id rx R hrx_le 4 (by norm_num) with ⟨u, hut, hudisj, hucov⟩
  have hu_cnt : u.Countable := by
    refine hudisj.countable_of_nonempty_interior fun b hb => ⟨b, ?_⟩
    exact ball_subset_interior_closedBall (mem_ball_self (hrx_pos b))
  have ht_cov : t ⊆ ⋃ b ∈ u, Metric.closedBall b (4 * rx b) := by
    intro a ha
    rcases hucov a ha with ⟨b, hbu, hsub⟩
    exact mem_biUnion hbu (hsub (mem_closedBall_self (hrx_pos a).le))
  have hvol_scale : ∀ b ∈ u,
      volume (Metric.closedBall b (4 * rx b)) = ENNReal.ofReal 16 * volume (Metric.closedBall b (rx b)) := by
    intro b _
    have hr := (hrx_pos b).le
    rw [← closedSquare_eq_closedBall b (by positivity), volume_closedSquare b (by positivity),
        ← closedSquare_eq_closedBall b hr, volume_closedSquare b hr, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hsum_step :
      volume t ≤ ENNReal.ofReal 16 * ∑' b : u, volume (Metric.closedBall b.1 (rx b.1)) := by
    calc volume t
        ≤ volume (⋃ b ∈ u, Metric.closedBall b (4 * rx b)) := measure_mono ht_cov
      _ ≤ ∑' b : u, volume (Metric.closedBall b.1 (4 * rx b.1)) := measure_biUnion_le volume hu_cnt _
      _ = ∑' b : u, (ENNReal.ofReal 16 * volume (Metric.closedBall b.1 (rx b.1))) := by
            refine tsum_congr fun b => hvol_scale b.1 b.2
      _ = ENNReal.ofReal 16 * ∑' b : u, volume (Metric.closedBall b.1 (rx b.1)) := ENNReal.tsum_mul_left
  calc ENNReal.ofReal β * volume t
      ≤ ENNReal.ofReal β * (ENNReal.ofReal 16 * ∑' b : u, volume (Metric.closedBall b.1 (rx b.1))) :=
          mul_le_mul_of_nonneg_left hsum_step zero_le
    _ = ENNReal.ofReal 16 * (ENNReal.ofReal β * ∑' b : u, volume (Metric.closedBall b.1 (rx b.1))) := by
          rw [mul_left_comm]
    _ = ENNReal.ofReal 16 * ∑' b : u, (ENNReal.ofReal β * volume (Metric.closedBall b.1 (rx b.1))) := by
          rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal 16 * ∑' b : u, ∫⁻ y in Metric.closedBall b.1 (rx b.1), ENNReal.ofReal |f y| := by
          refine mul_le_mul_of_nonneg_left (tsum_le_tsum fun b => ?_) zero_le
          rw [← closedSquare_eq_closedBall b.1 (hrx_pos b.1).le]
          exact hrx_est b.1 (hut b.2)
    _ = ENNReal.ofReal 16 * ∫⁻ y in ⋃ b ∈ u, Metric.closedBall b (rx b), ENNReal.ofReal |f y| := by
          congr 1
          exact (lintegral_biUnion hu_cnt (fun b _ => measurableSet_closedBall) hudisj
            (fun y => ENNReal.ofReal |f y|)).symm
    _ ≤ ENNReal.ofReal 16 * ∫⁻ y, ENNReal.ofReal |f y| :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le

theorem isWeakType11Const_16 : IsWeakType11Const 16 := by
  refine ⟨by norm_num, fun f hf α hα => ?_⟩
  let E : Set (ℝ × ℝ) := {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x}
  let S : ℕ → Set (ℝ × ℝ) := fun N => E ∩ Metric.closedBall (0 : ℝ × ℝ) N
  have hS_mono : Monotone S := by
    intro m n hmn x hx
    exact ⟨hx.1, Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hx.2⟩
  have hS_acc : ∀ N, Set.accumulate S N = S N := by
    intro N
    ext x
    simp only [Set.accumulate_def, Set.mem_iUnion]
    exact ⟨fun ⟨k, hk, hxk⟩ => hS_mono hk hxk, fun hx => ⟨N, le_rfl, hx⟩⟩
  have hE_eq : E = ⋃ N : ℕ, S N := by
    ext x
    simp only [Set.mem_iUnion, S, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      exact ⟨N, hx, hN⟩
    · rintro ⟨N, hx, _⟩
      exact hx
  have hvol_sup : volume E = ⨆ N : ℕ, volume (S N) := by
    rw [hE_eq, MeasureTheory.measure_iUnion_eq_iSup_accumulate]
    simp_rw [hS_acc]
  let seq : ℕ → ℝ := fun n => α * (((n : ℝ) + 1) / ((n : ℝ) + 2))
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n => by dsimp [seq]; positivity
  have hseq_lt : ∀ n : ℕ, seq n < α := fun n => by
    dsimp [seq]
    have : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hβ_est : ∀ n : ℕ, ENNReal.ofReal (seq n) * volume E ≤
      ENNReal.ofReal 16 * ∫⁻ y, ENNReal.ofReal |f y| := by
    intro n
    rw [hvol_sup, ENNReal.mul_iSup]
    exact iSup_le fun N => weakType11_16_trunc f hf (hseq_pos n) α (hseq_lt n) N
  let p : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (seq n)
  have hp_le : p ≤ ENNReal.ofReal α := iSup_le fun n => ENNReal.ofReal_le_ofReal (hseq_lt n).le
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp_le
  have hα_le_p : ENNReal.ofReal α ≤ p := by
    rw [ENNReal.ofReal_le_iff_le_toReal hp_ne_top]
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hlt) hα)
    have hmem : ENNReal.ofReal (seq n) ≤ p := le_iSup (fun m => ENNReal.ofReal (seq m)) n
    rw [ENNReal.ofReal_le_iff_le_toReal hp_ne_top] at hmem
    have hdiff : α - seq n = α / ((n : ℝ) + 2) := by
      dsimp [seq]; field_simp; ring
    have h12 : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    have hn2 : α / ((n : ℝ) + 2) < α - p.toReal := by
      have hmul : α * (1 / ((n : ℝ) + 1)) < α - p.toReal := by
        rw [← lt_div_iff₀' hα]
        exact hn
      have : α / ((n : ℝ) + 2) < α * (1 / ((n : ℝ) + 1)) := by
        rw [div_eq_mul_one_div]
        exact mul_lt_mul_of_pos_left h12 hα
      exact lt_trans this hmul
    linarith
  calc ENNReal.ofReal α * volume E
      ≤ p * volume E := mul_le_mul_of_nonneg_right hα_le_p zero_le
    _ = ⨆ n : ℕ, ENNReal.ofReal (seq n) * volume E := ENNReal.iSup_mul _ _
    _ ≤ ENNReal.ofReal 16 * ∫⁻ y, ENNReal.ofReal |f y| := iSup_le hβ_est

end C47aHardyLittlewoodUB
