module

public import HardyLittlewoodMaximal.MaximalDefs
public import HardyLittlewoodMaximal.AreaCover
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop


@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C47aHardyLittlewood

open Cert


theorem closedSquare_eq_closedBall (x : ℝ × ℝ) (r : ℝ) :
    closedSquare x r = Metric.closedBall x r := by
  ext y
  simp only [closedSquare, Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall,
    Prod.dist_eq, Real.dist_eq, max_le_iff, abs_sub_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem measurableSet_closedSquare (x : ℝ × ℝ) (r : ℝ) :
    MeasurableSet (closedSquare x r) := by
  rw [closedSquare_eq_closedBall]
  exact Metric.isClosed_closedBall.measurableSet

theorem volume_closedSquare (x : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedSquare x r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [closedSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem volume_Ico_prod {a b c d : ℝ} (hab : a ≤ b) :
    volume (Set.Ico a b ×ˢ Set.Ico c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 hab)]

theorem closedSquare_subset_of_mem {x p : ℝ × ℝ} {r ε : ℝ}
    (hp : p ∈ closedSquare x r) :
    closedSquare p ε ⊆ closedSquare x (r + ε) := by
  intro y hy
  simp only [closedSquare, Set.mem_prod, Set.mem_Icc] at hp hy ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩


theorem isWeakType11Const_16 : IsWeakType11Const 16 := by
  refine ⟨by norm_num, ?_⟩
  intro f hf α hα
  set E : Set (ℝ × ℝ) := {x : ℝ × ℝ | ENNReal.ofReal α ≤ M2 f x}
  set If : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal |f y|
  have hIf_lt : If < ⊤ := by
    have hfin := hf.hasFiniteIntegral
    simpa [If, HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin
  have hbeta : ∀ β : ℝ, 0 < β → β < α →
      ENNReal.ofReal β * volume E ≤ ENNReal.ofReal 16 * If := by
    intro β hβ hβα
    have hchoose : ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧
        ENNReal.ofReal β * volume (closedSquare x r) ≤
          ∫⁻ y in closedSquare x r, ENNReal.ofReal |f y| := by
      intro x hx
      have hlt : ENNReal.ofReal β < M2 f x :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hα).2 hβα) hx
      rw [M2, lt_iSup_iff] at hlt
      rcases hlt with ⟨⟨r, hr⟩, hgt⟩
      refine ⟨r, hr, ?_⟩
      have hv_pos : 0 < volume (closedSquare x r) := by
        rw [volume_closedSquare x hr.le]
        exact ENNReal.ofReal_pos.2 (by positivity)
      have hv_ne_top : volume (closedSquare x r) ≠ ⊤ := by
        rw [volume_closedSquare x hr.le]
        exact ENNReal.ofReal_ne_top
      have hle' : ENNReal.ofReal β ≤
          (volume (closedSquare x r))⁻¹ * ∫⁻ y in closedSquare x r, ENNReal.ofReal |f y| := hgt.le
      calc ENNReal.ofReal β * volume (closedSquare x r)
          ≤ ((volume (closedSquare x r))⁻¹ * ∫⁻ y in closedSquare x r, ENNReal.ofReal |f y|) *
              volume (closedSquare x r) := by gcongr
        _ = ((volume (closedSquare x r))⁻¹ * volume (closedSquare x r)) *
              ∫⁻ y in closedSquare x r, ENNReal.ofReal |f y| := by ring
        _ = ∫⁻ y in closedSquare x r, ENNReal.ofReal |f y| := by
              rw [ENNReal.inv_mul_cancel hv_pos.ne' hv_ne_top, one_mul]
    choose r hr_pos hr_int using hchoose
    let r' : ℝ × ℝ → ℝ := fun x => if hx : x ∈ E then r x hx else 0
    have hr'_pos : ∀ x ∈ E, 0 < r' x := fun x hx => by simp [r', hx, hr_pos x hx]
    let R : ℝ := Real.sqrt (If.toReal / (4 * β))
    have hr'_le : ∀ x ∈ E, r' x ≤ R := by
      intro x hx
      have h1 : ENNReal.ofReal β * volume (closedSquare x (r' x)) ≤ If := by
        calc ENNReal.ofReal β * volume (closedSquare x (r' x))
            ≤ ∫⁻ y in closedSquare x (r' x), ENNReal.ofReal |f y| := by
              simpa [r', hx] using hr_int x hx
          _ ≤ ∫⁻ y, ENNReal.ofReal |f y| := setLIntegral_le_lintegral _ _
      have hrp : 0 < r' x := hr'_pos x hx
      rw [volume_closedSquare x hrp.le, ← ENNReal.ofReal_mul hβ.le] at h1
      have h1' : ENNReal.ofReal (β * (4 * r' x ^ 2)) ≤ ENNReal.ofReal If.toReal := by
        rwa [ENNReal.ofReal_toReal hIf_lt.ne]
      have h2 : β * (4 * r' x ^ 2) ≤ If.toReal :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1'
      have h3 : r' x ^ 2 ≤ If.toReal / (4 * β) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h4 := Real.sqrt_le_sqrt h3
      rwa [Real.sqrt_sq hrp.le] at h4
    obtain ⟨u, huE, hu_disj, hu_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall E id r' R hr'_le 4 (by norm_num)
    have hu_cnt : u.Countable := by
      have hopen_disj : u.PairwiseDisjoint (fun x => Metric.ball x (r' x)) :=
        hu_disj.mono (fun x => Metric.ball_subset_closedBall)
      exact hopen_disj.countable_of_isOpen (fun x _ => Metric.isOpen_ball)
        (fun x hx => Metric.nonempty_ball.2 (hr'_pos x (huE hx)))
    have hE_sub : E ⊆ ⋃ x ∈ u, Metric.closedBall x (4 * r' x) := by
      intro x hx
      obtain ⟨b, hbu, hsub⟩ := hu_cov x hx
      exact Set.mem_biUnion hbu (hsub (Metric.mem_closedBall_self (hr'_pos x hx).le))
    have hvol_le : volume E ≤ ∑' x : u, volume (closedSquare x.1 (4 * r' x.1)) := by
      calc volume E
          ≤ volume (⋃ x ∈ u, Metric.closedBall x (4 * r' x)) := measure_mono hE_sub
        _ = volume (⋃ x : u, closedSquare x.1 (4 * r' x.1)) := by
            congr 1; ext y; simp [closedSquare_eq_closedBall]
        _ ≤ ∑' x : u, volume (closedSquare x.1 (4 * r' x.1)) := by
            have : Countable u := hu_cnt.to_subtype
            exact measure_iUnion_le _
    have hvol_scale : ∀ x : u,
        volume (closedSquare x.1 (4 * r' x.1)) = ENNReal.ofReal 16 * volume (closedSquare x.1 (r' x.1)) := by
      intro x
      have hrp : 0 ≤ r' x.1 := (hr'_pos x.1 (huE x.2)).le
      rw [volume_closedSquare x.1 (by linarith), volume_closedSquare x.1 hrp,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have hdisj_sub : Pairwise (Function.onFun Disjoint (fun x : u => closedSquare x.1 (r' x.1))) := by
      intro a b hab
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hd := hu_disj a.2 b.2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hya hyb
      rw [closedSquare_eq_closedBall] at hya hyb
      exact Set.disjoint_left.1 hd hya hyb
    have hsum_int :
        ∑' x : u, ∫⁻ y in closedSquare x.1 (r' x.1), ENNReal.ofReal |f y| ≤ If := by
      have : Countable u := hu_cnt.to_subtype
      have h_eq := lintegral_iUnion (μ := volume)
        (f := fun y => ENNReal.ofReal |f y|)
        (s := fun x : u => closedSquare x.1 (r' x.1))
        (fun x => measurableSet_closedSquare x.1 (r' x.1)) hdisj_sub
      rw [← h_eq]
      exact setLIntegral_le_lintegral _ _
    calc ENNReal.ofReal β * volume E
        ≤ ENNReal.ofReal β * ∑' x : u, volume (closedSquare x.1 (4 * r' x.1)) := by gcongr
      _ = ∑' x : u, ENNReal.ofReal β * volume (closedSquare x.1 (4 * r' x.1)) := by
          rw [ENNReal.tsum_mul_left]
      _ = ∑' x : u, ENNReal.ofReal 16 * (ENNReal.ofReal β * volume (closedSquare x.1 (r' x.1))) := by
          congr 1; ext x; rw [hvol_scale x]; ring
      _ = ENNReal.ofReal 16 * ∑' x : u, ENNReal.ofReal β * volume (closedSquare x.1 (r' x.1)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal 16 * ∑' x : u, ∫⁻ y in closedSquare x.1 (r' x.1), ENNReal.ofReal |f y| := by
          gcongr with x
          simpa [r', huE x.2] using hr_int x.1 (huE x.2)
      _ ≤ ENNReal.ofReal 16 * If := by gcongr
  have hsup : ENNReal.ofReal α = ⨆ n : ℕ, ENNReal.ofReal (α * ((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    apply le_antisymm
    · rw [ENNReal.ofReal_le_iff_le_toReal]
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (α / ε)
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hbn_le : ENNReal.ofReal (α * ((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤
            ⨆ m : ℕ, ENNReal.ofReal (α * ((m : ℝ) + 1) / ((m : ℝ) + 2)) :=
          le_iSup (fun m : ℕ => ENNReal.ofReal (α * ((m : ℝ) + 1) / ((m : ℝ) + 2))) n
        have htop : (⨆ m : ℕ, ENNReal.ofReal (α * ((m : ℝ) + 1) / ((m : ℝ) + 2))) ≠ ⊤ := by
          refine ne_top_of_le_ne_top (b := ENNReal.ofReal α) ENNReal.ofReal_ne_top (iSup_le fun m => ?_)
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hreal := ENNReal.toReal_mono htop hbn_le
        rw [ENNReal.toReal_ofReal (by positivity)] at hreal
        have hgap : α ≤ α * ((n : ℝ) + 1) / ((n : ℝ) + 2) + ε := by
          have h1 : α < (n : ℝ) * ε := (div_lt_iff₀ hε).1 hn
          have h2 : α < ε * ((n : ℝ) + 2) := by nlinarith
          have h3 : α / ((n : ℝ) + 2) < ε := (div_lt_iff₀ hpos).2 h2
          have h4 : α - α * ((n : ℝ) + 1) / ((n : ℝ) + 2) = α / ((n : ℝ) + 2) := by
            field_simp; ring
          linarith
        linarith
      · refine ne_top_of_le_ne_top (b := ENNReal.ofReal α) ENNReal.ofReal_ne_top (iSup_le fun m => ?_)
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  rw [hsup, ENNReal.iSup_mul]
  refine iSup_le fun n => hbeta _ (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith


noncomputable def smearFn (ε : ℝ) : List (ℝ × ℝ × ℝ) → (ℝ × ℝ → ℝ)
  | [] => fun _ => 0
  | (x, y, w) :: rest =>
      fun z => Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z +
               smearFn ε rest z

def listRealMass : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | (_, _, w) :: rest => w + listRealMass rest

theorem listRealMass_nonneg :
    ∀ (pts : List (ℝ × ℝ × ℝ)), (∀ p ∈ pts, 0 ≤ p.2.2) → 0 ≤ listRealMass pts := by
  intro pts
  induction pts with
  | nil => intro _; simp [listRealMass]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      intro hall
      exact add_nonneg (hall (x, y, w) (List.mem_cons_self ..))
        (ih fun q hq => hall q (List.mem_cons_of_mem _ hq))

theorem listRealMass_append (l1 l2 : List (ℝ × ℝ × ℝ)) :
    listRealMass (l1 ++ l2) = listRealMass l1 + listRealMass l2 := by
  induction l1 with
  | nil => simp [listRealMass]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      simp [listRealMass, ih, add_assoc]

theorem smearFn_nonneg {ε : ℝ} (hε : 0 < ε) :
    ∀ (pts : List (ℝ × ℝ × ℝ)), (∀ p ∈ pts, 0 ≤ p.2.2) → ∀ z, 0 ≤ smearFn ε pts z := by
  intro pts
  induction pts with
  | nil => intro _ _; simp [smearFn]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      intro hall z
      have hw : 0 ≤ w := hall (x, y, w) (List.mem_cons_self ..)
      have hrest := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) z
      have hind : 0 ≤ Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z := by
        by_cases hz : z ∈ closedSquare (x, y) ε
        · simp only [Set.indicator_of_mem hz]; positivity
        · simp [Set.indicator_of_notMem hz]
      exact add_nonneg hind hrest

theorem smearFn_measurable_ofReal_abs {ε : ℝ} (hε : 0 < ε) :
    ∀ (pts : List (ℝ × ℝ × ℝ)), (∀ p ∈ pts, 0 ≤ p.2.2) →
      Measurable (fun z => ENNReal.ofReal |smearFn ε pts z|) := by
  intro pts
  induction pts with
  | nil => intro _; simp [smearFn]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      intro hall
      have hw := hall (x, y, w) (List.mem_cons_self ..)
      have hrest := fun q hq => hall q (List.mem_cons_of_mem _ hq)
      have hstep : (fun z => ENNReal.ofReal |smearFn ε ((x, y, w) :: rest) z|) =
          (fun z => Set.indicator (closedSquare (x, y) ε) (fun _ => ENNReal.ofReal (w / (4 * ε ^ 2))) z +
                    ENNReal.ofReal |smearFn ε rest z|) := by
        ext z
        have hnn := smearFn_nonneg hε ((x, y, w) :: rest) hall z
        have hrnn := smearFn_nonneg hε rest hrest z
        rw [abs_of_nonneg hnn, abs_of_nonneg hrnn]
        by_cases hz : z ∈ closedSquare (x, y) ε
        · simp only [smearFn, Set.indicator_of_mem hz]
          exact ENNReal.ofReal_add (by positivity) hrnn
        · simp [smearFn, Set.indicator_of_notMem hz]
      rw [hstep]
      exact (measurable_const.indicator (measurableSet_closedSquare (x, y) ε)).add (ih hrest)

theorem smearFn_integrable {ε : ℝ} (hε : 0 < ε) :
    ∀ (pts : List (ℝ × ℝ × ℝ)), Integrable (smearFn ε pts) volume := by
  intro pts
  induction pts with
  | nil => exact integrable_zero _ _ _
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      have h1 : Integrable (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2))) volume := by
        rw [integrable_indicator_iff (measurableSet_closedSquare (x, y) ε)]
        refine integrableOn_const ?_
        rw [volume_closedSquare (x, y) hε.le]
        exact ENNReal.ofReal_ne_top
      exact h1.add ih

theorem lintegral_single_smear {ε : ℝ} (hε : 0 < ε) (x y w : ℝ) (hw : 0 ≤ w) :
    ∫⁻ z, ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z) =
      ENNReal.ofReal w := by
  have heq : (fun z => ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z)) =
      Set.indicator (closedSquare (x, y) ε) (fun _ => ENNReal.ofReal (w / (4 * ε ^ 2))) := by
    ext z
    by_cases hz : z ∈ closedSquare (x, y) ε <;> simp [hz]
  rw [heq, lintegral_indicator (measurableSet_closedSquare (x, y) ε), setLIntegral_const,
    volume_closedSquare (x, y) hε.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem lintegral_single_smear_set_of_subset {ε : ℝ} (hε : 0 < ε) {x y w : ℝ} (hw : 0 ≤ w)
    {Q : Set (ℝ × ℝ)} (hsub : closedSquare (x, y) ε ⊆ Q) :
    ∫⁻ z in Q, ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z) =
      ENNReal.ofReal w := by
  have heq : (fun z => ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z)) =
      Set.indicator (closedSquare (x, y) ε) (fun _ => ENNReal.ofReal (w / (4 * ε ^ 2))) := by
    ext z
    by_cases hz : z ∈ closedSquare (x, y) ε <;> simp [hz]
  rw [heq, lintegral_indicator (measurableSet_closedSquare (x, y) ε),
    Measure.restrict_restrict (measurableSet_closedSquare (x, y) ε),
    Set.inter_eq_left.2 hsub, setLIntegral_const, volume_closedSquare (x, y) hε.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem lintegral_smearFn {ε : ℝ} (hε : 0 < ε) :
    ∀ (pts : List (ℝ × ℝ × ℝ)), (∀ p ∈ pts, 0 ≤ p.2.2) →
      ∫⁻ z, ENNReal.ofReal |smearFn ε pts z| = ENNReal.ofReal (listRealMass pts) := by
  intro pts
  induction pts with
  | nil => intro _; simp [smearFn, listRealMass]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      intro hall
      have hw : 0 ≤ w := hall (x, y, w) (List.mem_cons_self ..)
      have hrest_nn : ∀ q ∈ rest, 0 ≤ q.2.2 := fun q hq => hall q (List.mem_cons_of_mem _ hq)
      have hfn_nn := smearFn_nonneg hε ((x, y, w) :: rest) hall
      have hrest_fn_nn := smearFn_nonneg hε rest hrest_nn
      have hind_nn : ∀ z, 0 ≤ Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z := by
        intro z
        by_cases hz : z ∈ closedSquare (x, y) ε
        · simp only [Set.indicator_of_mem hz]; positivity
        · simp [Set.indicator_of_notMem hz]
      have hstep : (fun z => ENNReal.ofReal |smearFn ε ((x, y, w) :: rest) z|) =
          (fun z => ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z) +
                    ENNReal.ofReal |smearFn ε rest z|) := by
        ext z
        rw [abs_of_nonneg (hfn_nn z), abs_of_nonneg (hrest_fn_nn z)]
        exact ENNReal.ofReal_add (hind_nn z) (hrest_fn_nn z)
      have hmeas : Measurable (fun z => ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z)) := by
        have heq : (fun z => ENNReal.ofReal (Set.indicator (closedSquare (x, y) ε) (fun _ => w / (4 * ε ^ 2)) z)) =
            Set.indicator (closedSquare (x, y) ε) (fun _ => ENNReal.ofReal (w / (4 * ε ^ 2))) := by
          ext z; by_cases hz : z ∈ closedSquare (x, y) ε <;> simp [hz]
        rw [heq]
        exact measurable_const.indicator (measurableSet_closedSquare (x, y) ε)
      rw [hstep, lintegral_add_left hmeas, lintegral_single_smear hε x y w hw, ih hrest_nn]
      rw [← ENNReal.ofReal_add hw (listRealMass_nonneg rest hrest_nn)]
      rfl

theorem smearFn_append (ε : ℝ) (l1 l2 : List (ℝ × ℝ × ℝ)) (z : ℝ × ℝ) :
    smearFn ε (l1 ++ l2) z = smearFn ε l1 z + smearFn ε l2 z := by
  induction l1 with
  | nil => simp [smearFn]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      simp [smearFn, ih, add_assoc]

theorem lintegral_smearFn_set_append {ε : ℝ} (hε : 0 < ε) (Q : Set (ℝ × ℝ))
    {l1 l2 : List (ℝ × ℝ × ℝ)} (h1 : ∀ p ∈ l1, 0 ≤ p.2.2) (h2 : ∀ p ∈ l2, 0 ≤ p.2.2) :
    ∫⁻ z in Q, ENNReal.ofReal |smearFn ε (l1 ++ l2) z| =
      (∫⁻ z in Q, ENNReal.ofReal |smearFn ε l1 z|) +
      (∫⁻ z in Q, ENNReal.ofReal |smearFn ε l2 z|) := by
  have h1nn := smearFn_nonneg hε l1 h1
  have h2nn := smearFn_nonneg hε l2 h2
  have hall : ∀ p ∈ l1 ++ l2, 0 ≤ p.2.2 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h1 p hp
    · exact h2 p hp
  have h12nn := smearFn_nonneg hε (l1 ++ l2) hall
  have hstep : (fun z => ENNReal.ofReal |smearFn ε (l1 ++ l2) z|) =
      (fun z => ENNReal.ofReal |smearFn ε l1 z| + ENNReal.ofReal |smearFn ε l2 z|) := by
    ext z
    rw [abs_of_nonneg (h12nn z), abs_of_nonneg (h1nn z), abs_of_nonneg (h2nn z),
      smearFn_append, ENNReal.ofReal_add (h1nn z) (h2nn z)]
  rw [hstep, lintegral_add_left (smearFn_measurable_ofReal_abs hε l1 h1)]


noncomputable def cellAtoms (tx ty : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℝ × ℝ × ℝ) :=
  l.map fun p =>
    (((tx * Px + p.1 : ℕ) : ℝ) / (SCALE : ℝ),
     ((ty * Py + p.2.1 : ℕ) : ℝ) / (SCALE : ℝ),
     (p.2.2 : ℝ) / (SCALE : ℝ))

theorem cellAtoms_cons (tx ty x y w : ℕ) (rest : List (ℕ × ℕ × ℕ)) :
    cellAtoms tx ty ((x, y, w) :: rest) =
      ((((tx * Px + x : ℕ) : ℝ) / (SCALE : ℝ),
        ((ty * Py + y : ℕ) : ℝ) / (SCALE : ℝ),
        (w : ℝ) / (SCALE : ℝ)) :: cellAtoms tx ty rest) := rfl

noncomputable def rowAtoms (K ty : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℝ × ℝ × ℝ) :=
  (List.range K).flatMap fun tx => cellAtoms tx ty l

noncomputable def tiledAtoms (K : ℕ) (l : List (ℕ × ℕ × ℕ)) : List (ℝ × ℝ × ℝ) :=
  (List.range K).flatMap fun ty => rowAtoms K ty l

theorem cellAtoms_nonneg (tx ty : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    ∀ p ∈ cellAtoms tx ty l, 0 ≤ p.2.2 := by
  intro p hp
  simp only [cellAtoms, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  positivity

theorem rowAtoms_nonneg (K ty : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    ∀ p ∈ rowAtoms K ty l, 0 ≤ p.2.2 := by
  intro p hp
  simp only [rowAtoms, List.mem_flatMap] at hp
  rcases hp with ⟨tx, _, hmem⟩
  exact cellAtoms_nonneg tx ty l p hmem

theorem tiledAtoms_nonneg (K : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    ∀ p ∈ tiledAtoms K l, 0 ≤ p.2.2 := by
  intro p hp
  simp only [tiledAtoms, List.mem_flatMap] at hp
  rcases hp with ⟨ty, _, hmem⟩
  exact rowAtoms_nonneg K ty l p hmem

theorem listRealMass_cellAtoms (tx ty : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    listRealMass (cellAtoms tx ty l) = (sumMass l : ℝ) / (SCALE : ℝ) := by
  induction l with
  | nil => simp [cellAtoms, listRealMass, sumMass]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      rw [cellAtoms_cons, listRealMass, ih]
      simp only [sumMass, Nat.cast_add, add_div]

theorem listRealMass_flatMap {α : Type*} (f : α → List (ℝ × ℝ × ℝ)) :
    ∀ (xs : List α), listRealMass (xs.flatMap f) = (xs.map (fun a => listRealMass (f a))).sum := by
  intro xs
  induction xs with
  | nil => simp [listRealMass]
  | cons a rest ih =>
      simp [List.flatMap_cons, listRealMass_append, ih]

theorem listRealMass_tiledAtoms (K : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    listRealMass (tiledAtoms K l) = (K : ℝ) ^ 2 * ((sumMass l : ℝ) / (SCALE : ℝ)) := by
  unfold tiledAtoms rowAtoms
  rw [listRealMass_flatMap]
  have hrow : ∀ ty : ℕ, listRealMass ((List.range K).flatMap fun tx => cellAtoms tx ty l) =
      (K : ℝ) * ((sumMass l : ℝ) / (SCALE : ℝ)) := by
    intro ty
    rw [listRealMass_flatMap]
    have hmap : (List.range K).map (fun tx => listRealMass (cellAtoms tx ty l)) =
        List.replicate K ((sumMass l : ℝ) / (SCALE : ℝ)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [listRealMass_cellAtoms]
    rw [hmap, List.sum_replicate, nsmul_eq_mul]
  have hmap2 : (List.range K).map (fun ty => listRealMass ((List.range K).flatMap fun tx => cellAtoms tx ty l)) =
      List.replicate K ((K : ℝ) * ((sumMass l : ℝ) / (SCALE : ℝ))) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [hrow]
  rw [hmap2, List.sum_replicate, nsmul_eq_mul]
  ring

theorem lintegral_smearFn_flatMap {ε : ℝ} (hε : 0 < ε) (Q : Set (ℝ × ℝ)) {α : Type*}
    (f : α → List (ℝ × ℝ × ℝ)) (hf : ∀ a, ∀ p ∈ f a, 0 ≤ p.2.2) :
    ∀ (xs : List α),
      ∫⁻ z in Q, ENNReal.ofReal |smearFn ε (xs.flatMap f) z| =
        (xs.map fun a => ∫⁻ z in Q, ENNReal.ofReal |smearFn ε (f a) z|).sum := by
  intro xs
  induction xs with
  | nil => simp [smearFn]
  | cons a rest ih =>
      have hrest : ∀ p ∈ rest.flatMap f, 0 ≤ p.2.2 := by
        intro p hp
        rcases List.mem_flatMap.1 hp with ⟨b, _, hpb⟩
        exact hf b p hpb
      rw [List.flatMap_cons, lintegral_smearFn_set_append hε Q (hf a) hrest, ih, List.map_cons,
        List.sum_cons]

theorem list_sum_range_ge_window (K base m : ℕ) (hfit : base + m ≤ K) (g : ℕ → ℝ≥0∞) :
    ((List.range m).map (fun k => g (base + k))).sum ≤
      ((List.range K).map g).sum := by
  have hsplit1 : List.range K =
      List.range (base + m) ++ (List.range (K - (base + m))).map ((base + m) + ·) := by
    have h1 : List.range ((base + m) + (K - (base + m))) =
        List.range (base + m) ++ (List.range (K - (base + m))).map ((base + m) + ·) :=
      List.range_add
    rwa [Nat.add_sub_of_le hfit] at h1
  have hsplit2 : List.range (base + m) = List.range base ++ (List.range m).map (base + ·) :=
    List.range_add
  rw [hsplit1, hsplit2, List.map_append, List.map_append, List.sum_append, List.sum_append,
    List.map_map]
  have hcomp : g ∘ (base + ·) = fun k => g (base + k) := rfl
  rw [hcomp]
  exact le_trans le_add_self le_self_add

theorem list_double_sum_swap (A B : List ℕ) (F : ℕ → ℕ → ℝ≥0∞) :
    (A.map fun a => (B.map fun b => F b a).sum).sum =
    (B.map fun b => (A.map fun a => F b a).sum).sum := by
  induction A with
  | nil =>
      rw [List.map_nil, List.sum_nil]
      induction B with
      | nil => rfl
      | cons b bs ihb => rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, zero_add, ihb]
  | cons a as iha =>
      rw [List.map_cons, List.sum_cons, iha]
      clear iha
      induction B with
      | nil => simp
      | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons] at ihb ⊢
          rw [← ihb]
          ac_rfl


theorem scale_ge_one : (1 : ℝ) ≤ (SCALE : ℝ) := by
  have : 1 ≤ SCALE := by decide
  exact_mod_cast this

theorem scale_pos : (0 : ℝ) < (SCALE : ℝ) := lt_of_lt_of_le zero_lt_one scale_ge_one

theorem max_r_ge_one : (1 : ℝ) ≤ (MAX_R : ℝ) := by
  have : 1 ≤ MAX_R := by decide
  exact_mod_cast this

theorem max_r_pos : (0 : ℝ) < (MAX_R : ℝ) := lt_of_lt_of_le zero_lt_one max_r_ge_one

theorem tot_mass_pos : (0 : ℝ) < (TOT_MASS : ℝ) := by
  have : 0 < TOT_MASS := by decide
  exact_mod_cast this

theorem cellSumInBox_le_lintegral {ε : ℝ} (hε : 0 < ε)
    {ti tj kx ky : ℕ} (hti : 2 ≤ ti) (htj : 2 ≤ tj)
    {w : Wit} {z : ℝ × ℝ}
    (hzu : ((ti * Px + w.u : ℕ) : ℝ) / (SCALE : ℝ) ≤ z.1)
    (hzv : z.1 ≤ ((ti * Px + w.v : ℕ) : ℝ) / (SCALE : ℝ))
    (hzs : ((tj * Py + w.s : ℕ) : ℝ) / (SCALE : ℝ) ≤ z.2)
    (hzt : z.2 ≤ ((tj * Py + w.t : ℕ) : ℝ) / (SCALE : ℝ))
    (hOFFa : OFF ≤ w.a + w.r) (hOFFc : OFF ≤ w.c + w.r)
    (l : List (ℕ × ℕ × ℕ)) :
    ENNReal.ofReal ((cellSumInBox w.a w.b w.c w.e kx ky l : ℝ) / (SCALE : ℝ)) ≤
      ∫⁻ y in closedSquare z ((w.r : ℝ) / (SCALE : ℝ) + ε),
        ENNReal.ofReal |smearFn ε (cellAtoms (ti - 2 + kx) (tj - 2 + ky) l) y| := by
  let Q := closedSquare z ((w.r : ℝ) / (SCALE : ℝ) + ε)
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  induction l with
  | nil => simp [cellSumInBox, cellAtoms, smearFn]
  | cons p rest ih =>
      rcases p with ⟨x, y, m⟩
      rw [cellSumInBox, cellAtoms_cons]
      set px : ℝ := (((ti - 2 + kx) * Px + x : ℕ) : ℝ) / (SCALE : ℝ)
      set py : ℝ := (((tj - 2 + ky) * Py + y : ℕ) : ℝ) / (SCALE : ℝ)
      set pm : ℝ := (m : ℝ) / (SCALE : ℝ)
      have hsplit : (px, py, pm) :: cellAtoms (ti - 2 + kx) (tj - 2 + ky) rest =
                    [(px, py, pm)] ++ cellAtoms (ti - 2 + kx) (tj - 2 + ky) rest := rfl
      rw [hsplit, lintegral_smearFn_set_append hε Q (by simp [pm]; positivity) (cellAtoms_nonneg _ _ _)]
      set hit := (w.a + 2 * Px <= OFF + kx * Px + x) && (OFF + kx * Px + x <= w.b + 2 * Px) &&
                 (w.c + 2 * Py <= OFF + ky * Py + y) && (OFF + ky * Py + y <= w.e + 2 * Py)
      cases hhit : hit
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact le_trans ih le_add_self
      · simp only [↓reduceIte, Nat.cast_add, add_div]
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add ?_ ih
        simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at hhit
        rcases hhit with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
        have hu_le : w.b ≤ OFF + w.r + w.u := by
          unfold Wit.u; split <;> omega
        have hv_le : w.v + OFF ≤ w.a + w.r := by
          have : w.v ≤ w.a + w.r - OFF := Nat.min_le_right _ _
          omega
        have hs_le : w.e ≤ OFF + w.r + w.s := by
          unfold Wit.s; split <;> omega
        have ht_le : w.t + OFF ≤ w.c + w.r := by
          have : w.t ≤ w.c + w.r - OFF := Nat.min_le_right _ _
          omega
        have htx : (ti - 2 + kx) * Px + x + 2 * Px = ti * Px + kx * Px + x := by
          rw [Nat.add_mul]
          have h1 : (ti - 2) * Px + 2 * Px = ti * Px := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hti]
          omega
        have hty : (tj - 2 + ky) * Py + y + 2 * Py = tj * Py + ky * Py + y := by
          rw [Nat.add_mul]
          have h1 : (tj - 2) * Py + 2 * Py = tj * Py := by
            rw [← Nat.add_mul, Nat.sub_add_cancel htj]
          omega
        set axN : ℕ := (ti - 2 + kx) * Px + x
        set ayN : ℕ := (tj - 2 + ky) * Py + y
        have hax_lo : ti * Px + w.v ≤ axN + w.r := by omega
        have hax_hi : axN ≤ ti * Px + w.u + w.r := by omega
        have hay_lo : tj * Py + w.t ≤ ayN + w.r := by omega
        have hay_hi : ayN ≤ tj * Py + w.s + w.r := by omega
        have hpt_in : (px, py) ∈ closedSquare z ((w.r : ℝ) / (SCALE : ℝ)) := by
          simp only [closedSquare, Set.mem_prod, Set.mem_Icc, px, py]
          have h1 : ((ti * Px + w.v : ℕ) : ℝ) ≤ (axN : ℝ) + (w.r : ℝ) := by
            have h := (Nat.cast_le (α := ℝ)).2 hax_lo
            rwa [Nat.cast_add axN w.r] at h
          have h2 : (axN : ℝ) ≤ ((ti * Px + w.u : ℕ) : ℝ) + (w.r : ℝ) := by
            have h := (Nat.cast_le (α := ℝ)).2 hax_hi
            rwa [Nat.cast_add (ti * Px + w.u) w.r] at h
          have h3 : ((tj * Py + w.t : ℕ) : ℝ) ≤ (ayN : ℝ) + (w.r : ℝ) := by
            have h := (Nat.cast_le (α := ℝ)).2 hay_lo
            rwa [Nat.cast_add ayN w.r] at h
          have h4 : (ayN : ℝ) ≤ ((tj * Py + w.s : ℕ) : ℝ) + (w.r : ℝ) := by
            have h := (Nat.cast_le (α := ℝ)).2 hay_hi
            rwa [Nat.cast_add (tj * Py + w.s) w.r] at h
          have hzu' : ((ti * Px + w.u : ℕ) : ℝ) ≤ z.1 * (SCALE : ℝ) := (div_le_iff₀ hSCALE_pos).1 hzu
          have hzv' : z.1 * (SCALE : ℝ) ≤ ((ti * Px + w.v : ℕ) : ℝ) := (le_div_iff₀ hSCALE_pos).1 hzv
          have hzs' : ((tj * Py + w.s : ℕ) : ℝ) ≤ z.2 * (SCALE : ℝ) := (div_le_iff₀ hSCALE_pos).1 hzs
          have hzt' : z.2 * (SCALE : ℝ) ≤ ((tj * Py + w.t : ℕ) : ℝ) := (le_div_iff₀ hSCALE_pos).1 hzt
          change (z.1 - (w.r : ℝ) / (SCALE : ℝ) ≤ (axN : ℝ) / (SCALE : ℝ) ∧
                  (axN : ℝ) / (SCALE : ℝ) ≤ z.1 + (w.r : ℝ) / (SCALE : ℝ)) ∧
                 (z.2 - (w.r : ℝ) / (SCALE : ℝ) ≤ (ayN : ℝ) / (SCALE : ℝ) ∧
                  (ayN : ℝ) / (SCALE : ℝ) ≤ z.2 + (w.r : ℝ) / (SCALE : ℝ))
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hSCALE_pos]; linarith
          · rw [div_le_iff₀ hSCALE_pos, add_mul, div_mul_cancel₀ _ hSCALE_pos.ne']; linarith
          · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hSCALE_pos]; linarith
          · rw [div_le_iff₀ hSCALE_pos, add_mul, div_mul_cancel₀ _ hSCALE_pos.ne']; linarith
        have hsubQ := closedSquare_subset_of_mem hpt_in (ε := ε)
        have h1 : (fun u => ENNReal.ofReal |smearFn ε [(px, py, pm)] u|) =
            (fun u => ENNReal.ofReal (Set.indicator (closedSquare (px, py) ε) (fun _ => pm / (4 * ε ^ 2)) u)) := by
          ext u
          have hind : 0 ≤ Set.indicator (closedSquare (px, py) ε) (fun _ => pm / (4 * ε ^ 2)) u := by
            by_cases hu : u ∈ closedSquare (px, py) ε
            · simp only [Set.indicator_of_mem hu, pm]; positivity
            · simp [Set.indicator_of_notMem hu]
          simp [smearFn, abs_of_nonneg hind]
        change ENNReal.ofReal pm ≤ ∫⁻ u in Q, ENNReal.ofReal |smearFn ε [(px, py, pm)] u|
        rw [h1, lintegral_single_smear_set_of_subset hε (by simp [pm]; positivity) hsubQ]

noncomputable def epsUniform : ℝ := 1 / (32 * (SCALE : ℝ) ^ 2 * (MAX_R : ℝ))

theorem epsUniform_pos : 0 < epsUniform := by
  have hS := scale_pos
  have hM := max_r_pos
  unfold epsUniform
  positivity

theorem witness_slack_eps_bound {r m : ℕ} (hr_max : r ≤ MAX_R) (hstrict : 4 * r * r < SCALE * m) :
    4 * ((r : ℝ) / (SCALE : ℝ) + epsUniform) ^ 2 ≤ (m : ℝ) / (SCALE : ℝ) := by
  have hS := scale_pos
  have hS1 := scale_ge_one
  have hM := max_r_pos
  have hM1 := max_r_ge_one
  have hstrict' : ((4 * r * r + 1 : ℕ) : ℝ) ≤ ((SCALE * m : ℕ) : ℝ) := by
    exact_mod_cast hstrict
  push_cast at hstrict'
  have hrmax : (r : ℝ) ≤ (MAX_R : ℝ) := by exact_mod_cast hr_max
  have h1 : 8 * ((r : ℝ) / (SCALE : ℝ)) * epsUniform ≤ 1 / (4 * (SCALE : ℝ) ^ 2) := by
    have heq : 8 * ((r : ℝ) / (SCALE : ℝ)) * epsUniform =
        ((r : ℝ) / (MAX_R : ℝ)) * (1 / (4 * (SCALE : ℝ) ^ 3)) := by
      unfold epsUniform; field_simp; ring
    rw [heq]
    have hfrac : (r : ℝ) / (MAX_R : ℝ) ≤ 1 := (div_le_one hM).2 hrmax
    have h2 : 1 / (4 * (SCALE : ℝ) ^ 3) ≤ 1 / (4 * (SCALE : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg (SCALE : ℝ)]
    have h3 : (0 : ℝ) ≤ 1 / (4 * (SCALE : ℝ) ^ 3) := by positivity
    nlinarith
  have h2 : 4 * epsUniform ^ 2 ≤ 1 / (4 * (SCALE : ℝ) ^ 2) := by
    have heq : 4 * epsUniform ^ 2 =
        1 / ((32 * (SCALE : ℝ) ^ 2 * (MAX_R : ℝ)) ^ 2 / 4) := by
      unfold epsUniform; field_simp
    rw [heq]
    apply one_div_le_one_div_of_le (by positivity)
    have hS2 : (1 : ℝ) ≤ (SCALE : ℝ) ^ 2 := by nlinarith
    have hM2 : (1 : ℝ) ≤ (MAX_R : ℝ) ^ 2 := by nlinarith
    have hprod : (SCALE : ℝ) ^ 2 ≤ (SCALE : ℝ) ^ 4 * (MAX_R : ℝ) ^ 2 := by
      have : (SCALE : ℝ) ^ 2 * 1 ≤ (SCALE : ℝ) ^ 2 * ((SCALE : ℝ) ^ 2 * (MAX_R : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      nlinarith
    nlinarith
  have hexp : 4 * ((r : ℝ) / (SCALE : ℝ) + epsUniform) ^ 2 =
      4 * ((r : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) +
      8 * ((r : ℝ) / (SCALE : ℝ)) * epsUniform + 4 * epsUniform ^ 2 := by ring
  rw [hexp]
  have h3 : (4 * (r : ℝ) ^ 2 + 1) / (SCALE : ℝ) ^ 2 ≤ (m : ℝ) / (SCALE : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hS]
    nlinarith
  have h4 : 4 * ((r : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) + 1 / (4 * (SCALE : ℝ) ^ 2) + 1 / (4 * (SCALE : ℝ) ^ 2) ≤
      (4 * (r : ℝ) ^ 2 + 1) / (SCALE : ℝ) ^ 2 := by
    have hd : (4 * (r : ℝ) ^ 2 + 1) / (SCALE : ℝ) ^ 2 -
        (4 * ((r : ℝ) ^ 2 / (SCALE : ℝ) ^ 2) + 1 / (4 * (SCALE : ℝ) ^ 2) + 1 / (4 * (SCALE : ℝ) ^ 2)) =
        1 / (2 * (SCALE : ℝ) ^ 2) := by field_simp; ring
    have hnn : (0 : ℝ) ≤ 1 / (2 * (SCALE : ℝ) ^ 2) := by positivity
    linarith
  linarith

theorem witness_point_M2_ge_one {K ti tj : ℕ}
    (hti : 2 ≤ ti) (hti_hi : ti + 4 ≤ K)
    (htj : 2 ≤ tj) (htj_hi : tj + 5 ≤ K)
    {w : Wit} (hw : checkWit atomGrid w = true)
    {z : ℝ × ℝ}
    (hzu : ((ti * Px + w.u : ℕ) : ℝ) / (SCALE : ℝ) ≤ z.1)
    (hzv : z.1 ≤ ((ti * Px + w.v : ℕ) : ℝ) / (SCALE : ℝ))
    (hzs : ((tj * Py + w.s : ℕ) : ℝ) / (SCALE : ℝ) ≤ z.2)
    (hzt : z.2 ≤ ((tj * Py + w.t : ℕ) : ℝ) / (SCALE : ℝ)) :
    ENNReal.ofReal 1 ≤ M2 (smearFn epsUniform (tiledAtoms K atomGrid.atoms)) z := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨hr_pos, hr_max⟩, _⟩, _⟩, hOFFa⟩, hOFFc⟩, hstrict⟩
  set R : ℝ := (w.r : ℝ) / (SCALE : ℝ) + epsUniform
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  have hR_pos : 0 < R := add_pos (div_pos (Nat.cast_pos.2 hr_pos) hSCALE_pos) epsUniform_pos
  have hQ_eq := lintegral_smearFn_flatMap epsUniform_pos (closedSquare z R)
    (fun ty => rowAtoms K ty atomGrid.atoms) (fun ty => rowAtoms_nonneg K ty atomGrid.atoms)
    (List.range K)
  have hcell_le : ∀ kx ky : ℕ,
      ENNReal.ofReal ((cellQuery atomGrid w.a w.b w.c w.e kx ky : ℝ) / (SCALE : ℝ)) ≤
        ∫⁻ y in closedSquare z R,
          ENNReal.ofReal |smearFn epsUniform (cellAtoms (ti - 2 + kx) (tj - 2 + ky) atomGrid.atoms) y| := by
    intro kx ky
    have hq := cellQuery_le_cellSumInBox atomGrid_ok rfl w.a w.b w.c w.e kx ky
    have hqR : (cellQuery atomGrid w.a w.b w.c w.e kx ky : ℝ) / (SCALE : ℝ) ≤
        (cellSumInBox w.a w.b w.c w.e kx ky atomGrid.atoms : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hq) hSCALE_pos.le
    exact le_trans (ENNReal.ofReal_le_ofReal hqR)
      (cellSumInBox_le_lintegral epsUniform_pos hti htj hzu hzv hzs hzt hOFFa hOFFc atomGrid.atoms)
  have hrow_le : ∀ kx : ℕ,
      ENNReal.ofReal ((periodicMassRow atomGrid w.a w.b w.c w.e kx : ℝ) / (SCALE : ℝ)) ≤
        ((List.range K).map fun ty =>
          ∫⁻ y in closedSquare z R,
            ENNReal.ofReal |smearFn epsUniform (cellAtoms (ti - 2 + kx) ty atomGrid.atoms) y|).sum := by
    intro kx
    have hwin := list_sum_range_ge_window K (tj - 2) 7 (by omega)
      (fun ty => ∫⁻ y in closedSquare z R,
        ENNReal.ofReal |smearFn epsUniform (cellAtoms (ti - 2 + kx) ty atomGrid.atoms) y|)
    refine le_trans ?_ hwin
    unfold periodicMassRow
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    simp only [Nat.cast_add, add_div]
    repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr <;> exact hcell_le kx _
  have hmass_le : ENNReal.ofReal ((periodicMass atomGrid w.a w.b w.c w.e : ℝ) / (SCALE : ℝ)) ≤
      ∫⁻ y in closedSquare z R,
        ENNReal.ofReal |smearFn epsUniform (tiledAtoms K atomGrid.atoms) y| := by
    unfold tiledAtoms
    rw [hQ_eq]
    have hinner : ∀ ty : ℕ,
        ∫⁻ y in closedSquare z R, ENNReal.ofReal |smearFn epsUniform (rowAtoms K ty atomGrid.atoms) y| =
        ((List.range K).map fun tx =>
          ∫⁻ y in closedSquare z R, ENNReal.ofReal |smearFn epsUniform (cellAtoms tx ty atomGrid.atoms) y|).sum :=
      fun ty => lintegral_smearFn_flatMap epsUniform_pos (closedSquare z R)
        (fun tx => cellAtoms tx ty atomGrid.atoms) (fun tx => cellAtoms_nonneg tx ty atomGrid.atoms) (List.range K)
    simp only [hinner]
    rw [list_double_sum_swap]
    have hwinx := list_sum_range_ge_window K (ti - 2) 6 (by omega)
      (fun tx => ((List.range K).map fun ty =>
        ∫⁻ y in closedSquare z R, ENNReal.ofReal |smearFn epsUniform (cellAtoms tx ty atomGrid.atoms) y|).sum)
    refine le_trans ?_ hwinx
    unfold periodicMass
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    simp only [Nat.cast_add, add_div]
    repeat rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr <;> exact hrow_le _
  have h4R2 : 4 * R ^ 2 ≤ (periodicMass atomGrid w.a w.b w.c w.e : ℝ) / (SCALE : ℝ) :=
    witness_slack_eps_bound hr_max hstrict
  refine le_iSup_of_le ⟨R, hR_pos⟩ ?_
  rw [volume_closedSquare z hR_pos.le]
  have hv_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 * R ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  have hv_top : ENNReal.ofReal (4 * R ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_one]
  calc (1 : ℝ≥0∞)
      = (ENNReal.ofReal (4 * R ^ 2))⁻¹ * ENNReal.ofReal (4 * R ^ 2) :=
        (ENNReal.inv_mul_cancel hv_pos.ne' hv_top).symm
    _ ≤ (ENNReal.ofReal (4 * R ^ 2))⁻¹ *
          ENNReal.ofReal ((periodicMass atomGrid w.a w.b w.c w.e : ℝ) / (SCALE : ℝ)) := by
        gcongr
    _ ≤ (ENNReal.ofReal (4 * R ^ 2))⁻¹ *
          ∫⁻ y in closedSquare z R, ENNReal.ofReal |smearFn epsUniform (tiledAtoms K atomGrid.atoms) y| := by
        gcongr


noncomputable def rectBox (ti tj u v s t : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico (((ti * Px + u : ℕ) : ℝ) / (SCALE : ℝ)) (((ti * Px + v : ℕ) : ℝ) / (SCALE : ℝ)) ×ˢ
  Set.Ico (((tj * Py + s : ℕ) : ℝ) / (SCALE : ℝ)) (((tj * Py + t : ℕ) : ℝ) / (SCALE : ℝ))

def RectValid (S : Set (ℝ × ℝ)) (ti tj : ℕ) (r : RectAccum) : Prop :=
  r.u ≤ r.v ∧ r.s ≤ r.t ∧
  ENNReal.ofReal ((r.area : ℝ) / (SCALE : ℝ) ^ 2) ≤ volume (S ∩ rectBox ti tj r.u r.v r.s r.t)

def StackValid (S : Set (ℝ × ℝ)) (ti tj : ℕ) (stk : List RectAccum) : Prop :=
  ∀ r ∈ stk, RectValid S ti tj r

private theorem rectBox_mono {ti tj u1 v1 s1 t1 u2 v2 s2 t2 : ℕ}
    (hu : u2 ≤ u1) (hv : v1 ≤ v2) (hs : s2 ≤ s1) (ht : t1 ≤ t2) :
    rectBox ti tj u1 v1 s1 t1 ⊆ rectBox ti tj u2 v2 s2 t2 := by
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  intro z hz
  simp only [rectBox, Set.mem_prod, Set.mem_Ico] at hz ⊢
  have huR : ((ti * Px + u2 : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((ti * Px + u1 : ℕ) : ℝ) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hu _) hSCALE_pos.le
  have hvR : ((ti * Px + v1 : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((ti * Px + v2 : ℕ) : ℝ) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hv _) hSCALE_pos.le
  have hsR : ((tj * Py + s2 : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((tj * Py + s1 : ℕ) : ℝ) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hs _) hSCALE_pos.le
  have htR : ((tj * Py + t1 : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((tj * Py + t2 : ℕ) : ℝ) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left ht _) hSCALE_pos.le
  exact ⟨⟨le_trans huR hz.1.1, lt_of_lt_of_le hz.1.2 hvR⟩,
         ⟨le_trans hsR hz.2.1, lt_of_lt_of_le hz.2.2 htR⟩⟩

private theorem measurableSet_rectBox (ti tj u v s t : ℕ) :
    MeasurableSet (rectBox ti tj u v s t) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem volume_inter_union_disj (S B1 B2 : Set (ℝ × ℝ))
    (hmeas2 : MeasurableSet B2) (hdisj : Disjoint B1 B2) :
    volume (S ∩ B1) + volume (S ∩ B2) = volume (S ∩ (B1 ∪ B2)) := by
  have hsp := measure_inter_add_sdiff (μ := volume) (S ∩ (B1 ∪ B2)) hmeas2
  have h1eq : (S ∩ (B1 ∪ B2)) ∩ B2 = S ∩ B2 := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have h2eq : (S ∩ (B1 ∪ B2)) \ B2 = S ∩ B1 := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨⟨hzS, hz1 | hz2⟩, hnot⟩
      · exact ⟨hzS, hz1⟩
      · exact absurd hz2 hnot
    · rintro ⟨hzS, hz1⟩
      exact ⟨⟨hzS, Or.inl hz1⟩, fun hz2 => Set.disjoint_left.1 hdisj hz1 hz2⟩
  rw [h1eq, h2eq] at hsp
  rw [add_comm, hsp]

theorem mergeX_rectValid {S : Set (ℝ × ℝ)} {ti tj : ℕ} {r1 r2 : RectAccum}
    (h1 : RectValid S ti tj r1) (h2 : RectValid S ti tj r2) (hsep : r1.v ≤ r2.u) :
    RectValid S ti tj ⟨r1.u, r2.v, min r1.s r2.s, max r1.t r2.t, r1.area + r2.area⟩ := by
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  refine ⟨le_trans h1.1 (le_trans hsep h2.1),
          le_trans (Nat.min_le_left _ _) (le_trans h1.2.1 (Nat.le_max_left _ _)), ?_⟩
  simp only [Nat.cast_add, add_div]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (add_le_add h1.2.2 h2.2.2) ?_
  have hdisj : Disjoint (rectBox ti tj r1.u r1.v r1.s r1.t) (rectBox ti tj r2.u r2.v r2.s r2.t) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [rectBox, Set.mem_prod, Set.mem_Ico] at hz1 hz2
    have hsepR : ((ti * Px + r1.v : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((ti * Px + r2.u : ℕ) : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hsep _) hSCALE_pos.le
    linarith [hz1.1.2, hz2.1.1]
  rw [volume_inter_union_disj S _ _ (measurableSet_rectBox ti tj r2.u r2.v r2.s r2.t) hdisj]
  apply measure_mono
  refine Set.inter_subset_inter_right S (Set.union_subset ?_ ?_)
  · exact rectBox_mono (le_refl _) (le_trans hsep h2.1) (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · exact rectBox_mono (le_trans h1.1 hsep) (le_refl _) (Nat.min_le_right _ _) (Nat.le_max_right _ _)

theorem mergeY_rectValid {S : Set (ℝ × ℝ)} {ti tj : ℕ} {r1 r2 : RectAccum}
    (h1 : RectValid S ti tj r1) (h2 : RectValid S ti tj r2) (hsep : r1.t ≤ r2.s) :
    RectValid S ti tj ⟨min r1.u r2.u, max r1.v r2.v, r1.s, r2.t, r1.area + r2.area⟩ := by
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  refine ⟨le_trans (Nat.min_le_left _ _) (le_trans h1.1 (Nat.le_max_left _ _)),
          le_trans h1.2.1 (le_trans hsep h2.2.1), ?_⟩
  simp only [Nat.cast_add, add_div]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (add_le_add h1.2.2 h2.2.2) ?_
  have hdisj : Disjoint (rectBox ti tj r1.u r1.v r1.s r1.t) (rectBox ti tj r2.u r2.v r2.s r2.t) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [rectBox, Set.mem_prod, Set.mem_Ico] at hz1 hz2
    have hsepR : ((tj * Py + r1.t : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((tj * Py + r2.s : ℕ) : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hsep _) hSCALE_pos.le
    linarith [hz1.2.2, hz2.2.1]
  rw [volume_inter_union_disj S _ _ (measurableSet_rectBox ti tj r2.u r2.v r2.s r2.t) hdisj]
  apply measure_mono
  refine Set.inter_subset_inter_right S (Set.union_subset ?_ ?_)
  · exact rectBox_mono (Nat.min_le_left _ _) (Nat.le_max_left _ _) (le_refl _) (le_trans hsep h2.2.1)
  · exact rectBox_mono (Nat.min_le_right _ _) (Nat.le_max_right _ _) (le_trans h1.2.1 hsep) (le_refl _)

theorem mergeStackCode_valid {S : Set (ℝ × ℝ)} {ti tj : ℕ} :
    ∀ (fuel : ℕ) (stk stk' : List RectAccum) (code : ℕ),
      StackValid S ti tj stk →
      mergeStackCode fuel stk code = some stk' →
      StackValid S ti tj stk' := by
  intro fuel
  induction fuel with
  | zero =>
      intro stk stk' _ hstk hrun
      simp only [mergeStackCode, Option.some.injEq] at hrun
      subst hrun
      exact hstk
  | succ f ih =>
      intro stk stk' code hstk hrun
      simp only [mergeStackCode] at hrun
      split at hrun
      · simp only [Option.some.injEq] at hrun
        subst hrun
        exact hstk
      · cases stk with
        | nil => simp only at hrun; cases hrun
        | cons r2 tail =>
            cases tail with
            | nil => simp only at hrun; cases hrun
            | cons r1 rem =>
                have hr2 : RectValid S ti tj r2 := hstk r2 (List.mem_cons_self ..)
                have hr1 : RectValid S ti tj r1 := hstk r1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hrem : StackValid S ti tj rem := fun r hr =>
                  hstk r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
                dsimp only at hrun
                split at hrun
                · split at hrun
                  · rename_i _ hsep
                    have hm := mergeX_rectValid hr1 hr2 hsep
                    apply ih _ stk' (code / 2) _ hrun
                    intro r hr
                    rcases List.mem_cons.1 hr with rfl | hmem
                    · exact hm
                    · exact hrem r hmem
                  · cases hrun
                · split at hrun
                  · rename_i _ hsep
                    have hm := mergeY_rectValid hr1 hr2 hsep
                    apply ih _ stk' (code / 2) _ hrun
                    intro r hr
                    rcases List.mem_cons.1 hr with rfl | hmem
                    · exact hm
                    · exact hrem r hmem
                  · cases hrun

theorem runTiles_valid {S : Set (ℝ × ℝ)} {ti tj : ℕ} {atlas : WitAtlas}
    (hwt : ∀ wid : ℕ,
      let w := atlas.get wid
      Set.Icc (((ti * Px + w.u : ℕ) : ℝ) / (SCALE : ℝ)) (((ti * Px + w.v : ℕ) : ℝ) / (SCALE : ℝ)) ×ˢ
      Set.Icc (((tj * Py + w.s : ℕ) : ℝ) / (SCALE : ℝ)) (((tj * Py + w.t : ℕ) : ℝ) / (SCALE : ℝ)) ⊆ S) :
    ∀ (ts : List RectTile) (stk stk' : List RectAccum),
      StackValid S ti tj stk →
      runTiles atlas stk ts = some stk' →
      StackValid S ti tj stk' := by
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  intro ts
  induction ts with
  | nil =>
      intro stk stk' hstk hrun
      simp only [runTiles, Option.some.injEq] at hrun
      subst hrun
      exact hstk
  | cons tile rest ih =>
      intro stk stk' hstk hrun
      simp only [runTiles] at hrun
      split at hrun
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, huv⟩, hst⟩
        have htile_valid :
            RectValid S ti tj ⟨tile.u, tile.v, tile.s, tile.t, (tile.v - tile.u) * (tile.t - tile.s)⟩ := by
          refine ⟨huv, hst, ?_⟩
          have hsub : rectBox ti tj tile.u tile.v tile.s tile.t ⊆ S := by
            refine Set.Subset.trans ?_ (hwt tile.wid)
            intro z hz
            simp only [rectBox, Set.mem_prod, Set.mem_Ico, Set.mem_Icc] at hz ⊢
            have hu1 : ((ti * Px + (atlas.get tile.wid).u : ℕ) : ℝ) / (SCALE : ℝ) ≤
                ((ti * Px + tile.u : ℕ) : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h1 _) hSCALE_pos.le
            have hv1 : ((ti * Px + tile.v : ℕ) : ℝ) / (SCALE : ℝ) ≤
                ((ti * Px + (atlas.get tile.wid).v : ℕ) : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h2 _) hSCALE_pos.le
            have hs1 : ((tj * Py + (atlas.get tile.wid).s : ℕ) : ℝ) / (SCALE : ℝ) ≤
                ((tj * Py + tile.s : ℕ) : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h3 _) hSCALE_pos.le
            have ht1 : ((tj * Py + tile.t : ℕ) : ℝ) / (SCALE : ℝ) ≤
                ((tj * Py + (atlas.get tile.wid).t : ℕ) : ℝ) / (SCALE : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h4 _) hSCALE_pos.le
            exact ⟨⟨le_trans hu1 hz.1.1, le_trans hz.1.2.le hv1⟩,
                   ⟨le_trans hs1 hz.2.1, le_trans hz.2.2.le ht1⟩⟩
          rw [Set.inter_eq_right.2 hsub]
          have huvR : ((ti * Px + tile.u : ℕ) : ℝ) / (SCALE : ℝ) ≤
              ((ti * Px + tile.v : ℕ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left huv _) hSCALE_pos.le
          rw [rectBox, volume_Ico_prod huvR]
          apply ENNReal.ofReal_le_ofReal
          have hdu : (((ti * Px + tile.v : ℕ) : ℝ) / (SCALE : ℝ) -
              ((ti * Px + tile.u : ℕ) : ℝ) / (SCALE : ℝ)) =
              ((tile.v - tile.u : ℕ) : ℝ) / (SCALE : ℝ) := by
            rw [Nat.cast_sub huv]; push_cast; ring
          have hds : (((tj * Py + tile.t : ℕ) : ℝ) / (SCALE : ℝ) -
              ((tj * Py + tile.s : ℕ) : ℝ) / (SCALE : ℝ)) =
              ((tile.t - tile.s : ℕ) : ℝ) / (SCALE : ℝ) := by
            rw [Nat.cast_sub hst]; push_cast; ring
          rw [hdu, hds, Nat.cast_mul]
          ring_nf; exact le_rfl
        have hstk1 : StackValid S ti tj
            (⟨tile.u, tile.v, tile.s, tile.t, (tile.v - tile.u) * (tile.t - tile.s)⟩ :: stk) := by
          intro r hr
          rcases List.mem_cons.1 hr with rfl | hmem
          · exact htile_valid
          · exact hstk r hmem
        cases hm : mergeStackCode 64
            (⟨tile.u, tile.v, tile.s, tile.t, (tile.v - tile.u) * (tile.t - tile.s)⟩ :: stk)
            tile.mcode with
        | none => rw [hm] at hrun; cases hrun
        | some stkMid =>
            rw [hm] at hrun
            exact ih stkMid stk' (mergeStackCode_valid 64 _ stkMid tile.mcode hstk1 hm) hrun
      · cases hrun

theorem runTileChunks_valid {S : Set (ℝ × ℝ)} {ti tj : ℕ} {atlas : WitAtlas}
    (hwt : ∀ wid : ℕ,
      let w := atlas.get wid
      Set.Icc (((ti * Px + w.u : ℕ) : ℝ) / (SCALE : ℝ)) (((ti * Px + w.v : ℕ) : ℝ) / (SCALE : ℝ)) ×ˢ
      Set.Icc (((tj * Py + w.s : ℕ) : ℝ) / (SCALE : ℝ)) (((tj * Py + w.t : ℕ) : ℝ) / (SCALE : ℝ)) ⊆ S) :
    ∀ (chunks : List (List RectTile)) (stk stk' : List RectAccum),
      StackValid S ti tj stk →
      runTileChunks atlas stk chunks = some stk' →
      StackValid S ti tj stk' := by
  intro chunks
  induction chunks with
  | nil =>
      intro stk stk' hstk hrun
      simp only [runTileChunks, Option.some.injEq] at hrun
      subst hrun
      exact hstk
  | cons ch rest ih =>
      intro stk stk' hstk hrun
      simp only [runTileChunks] at hrun
      cases hch : runTiles atlas stk ch with
      | none => rw [hch] at hrun; cases hrun
      | some stkMid =>
          rw [hch] at hrun
          exact ih stkMid stk' (runTiles_valid hwt ch stk stkMid hstk hch) hrun

theorem fullCover_le_volume {S : Set (ℝ × ℝ)} {ti tj : ℕ}
    (hwt : ∀ wid : ℕ,
      let w := witAtlas.get wid
      Set.Icc (((ti * Px + w.u : ℕ) : ℝ) / (SCALE : ℝ)) (((ti * Px + w.v : ℕ) : ℝ) / (SCALE : ℝ)) ×ˢ
      Set.Icc (((tj * Py + w.s : ℕ) : ℝ) / (SCALE : ℝ)) (((tj * Py + w.t : ℕ) : ℝ) / (SCALE : ℝ)) ⊆ S) :
    ENNReal.ofReal ((TOTAL_AREA : ℝ) / (SCALE : ℝ) ^ 2) ≤
      volume (S ∩ rectBox ti tj 0 Px 0 Py) := by
  have hempty : StackValid S ti tj [] := fun r hr => by cases hr
  have ho0 : RectValid S ti tj oct0Result :=
    runTileChunks_valid hwt oct0Chunks [] [oct0Result] hempty oct0_valid oct0Result (List.mem_cons_self ..)
  have ho1 : RectValid S ti tj oct1Result :=
    runTileChunks_valid hwt oct1Chunks [] [oct1Result] hempty oct1_valid oct1Result (List.mem_cons_self ..)
  have ho2 : RectValid S ti tj oct2Result :=
    runTileChunks_valid hwt oct2Chunks [] [oct2Result] hempty oct2_valid oct2Result (List.mem_cons_self ..)
  have ho3 : RectValid S ti tj oct3Result :=
    runTileChunks_valid hwt oct3Chunks [] [oct3Result] hempty oct3_valid oct3Result (List.mem_cons_self ..)
  have ho4 : RectValid S ti tj oct4Result :=
    runTileChunks_valid hwt oct4Chunks [] [oct4Result] hempty oct4_valid oct4Result (List.mem_cons_self ..)
  have ho5 : RectValid S ti tj oct5Result :=
    runTileChunks_valid hwt oct5Chunks [] [oct5Result] hempty oct5_valid oct5Result (List.mem_cons_self ..)
  have ho6 : RectValid S ti tj oct6Result :=
    runTileChunks_valid hwt oct6Chunks [] [oct6Result] hempty oct6_valid oct6Result (List.mem_cons_self ..)
  have ho7 : RectValid S ti tj oct7Result :=
    runTileChunks_valid hwt oct7Chunks [] [oct7Result] hempty oct7_valid oct7Result (List.mem_cons_self ..)
  have hbot01 := mergeX_rectValid ho0 ho1 (by decide)
  have hbot012 := mergeX_rectValid hbot01 ho2 (by decide)
  have hbot := mergeX_rectValid hbot012 ho3 (by decide)
  have htop45 := mergeX_rectValid ho4 ho5 (by decide)
  have htop456 := mergeX_rectValid htop45 ho6 (by decide)
  have htop := mergeX_rectValid htop456 ho7 (by decide)
  have hfull := mergeY_rectValid hbot htop (by decide)
  have harea :
      (((oct0Result.area + oct1Result.area) + oct2Result.area) + oct3Result.area) +
      (((oct4Result.area + oct5Result.area) + oct6Result.area) + oct7Result.area) = TOTAL_AREA :=
    total_area_eq
  have hvol := hfull.2.2
  dsimp only at hvol
  rw [harea] at hvol
  refine le_trans hvol (measure_mono (Set.inter_subset_inter_right S ?_))
  exact rectBox_mono (Nat.zero_le _) (by decide) (Nat.zero_le _) (by decide)

theorem sum_volume_inter_le {ι : Type*} (s : Finset ι) (S : Set (ℝ × ℝ)) (B : ι → Set (ℝ × ℝ))
    (hmeas : ∀ i ∈ s, MeasurableSet (B i))
    (hdisj : Set.PairwiseDisjoint (s : Set ι) B) :
    ∑ i ∈ s, volume (S ∩ B i) ≤ volume S := by
  classical
  have h1 : ∑ i ∈ s, volume (S ∩ B i) = volume (S ∩ ⋃ i ∈ s, B i) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
        have hmt : ∀ i ∈ t, MeasurableSet (B i) := fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
        have hdt : Set.PairwiseDisjoint (t : Set ι) B :=
          hdisj.subset (by simp)
        rw [Finset.sum_insert ha, ih hmt hdt]
        have hma : MeasurableSet (B a) := hmeas a (Finset.mem_insert_self a t)
        have hdisj_a : Disjoint (B a) (⋃ i ∈ t, B i) := by
          rw [Set.disjoint_iUnion₂_right]
          intro i hi
          exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
        have hsplit := measure_inter_add_sdiff (μ := volume) (S ∩ (B a ∪ ⋃ i ∈ t, B i)) hma
        have heq1 : (S ∩ (B a ∪ ⋃ i ∈ t, B i)) ∩ B a = S ∩ B a := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
        have heq2 : (S ∩ (B a ∪ ⋃ i ∈ t, B i)) \ B a = S ∩ ⋃ i ∈ t, B i := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
          constructor
          · rintro ⟨⟨hzS, hza | hzt⟩, hna⟩
            · exact absurd hza hna
            · exact ⟨hzS, hzt⟩
          · rintro ⟨hzS, hzt⟩
            exact ⟨⟨hzS, Or.inr hzt⟩, fun hza => Set.disjoint_left.1 hdisj_a hza hzt⟩
        rw [heq1, heq2] at hsplit
        rw [hsplit]
        congr 1
        ext z; simp
  rw [h1]
  exact measure_mono Set.inter_subset_left

theorem weakType11_ge_17080333_10000000 : ∀ c : ℝ, IsWeakType11Const c → (17080333 : ℝ) / 10000000 ≤ c := by
  intro c ⟨hc_nn, hc⟩
  set A : ℕ := TOTAL_AREA
  have hSCALE_pos : (0 : ℝ) < (SCALE : ℝ) := scale_pos
  have hMASS_pos : (0 : ℝ) < (TOT_MASS : ℝ) := tot_mass_pos
  have hK_bound : ∀ K : ℕ, 10 ≤ K →
      (((K - 6) * (K - 7) : ℕ) : ℝ) * ((A : ℝ) / (SCALE : ℝ) ^ 2) ≤
        c * ((K : ℝ) ^ 2 * ((TOT_MASS : ℝ) / (SCALE : ℝ))) := by
    intro K hK
    set f := smearFn epsUniform (tiledAtoms K atomGrid.atoms)
    set S := {z : ℝ × ℝ | ENNReal.ofReal 1 ≤ M2 f z}
    have hf_int : Integrable f volume := smearFn_integrable epsUniform_pos _
    have hweak := hc f hf_int 1 one_pos
    change ENNReal.ofReal 1 * volume S ≤ ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal |f y| at hweak
    have hnorm : ∫⁻ y, ENNReal.ofReal |f y| =
        ENNReal.ofReal ((K : ℝ) ^ 2 * ((TOT_MASS : ℝ) / (SCALE : ℝ))) := by
      rw [lintegral_smearFn epsUniform_pos _ (tiledAtoms_nonneg K atomGrid.atoms),
        listRealMass_tiledAtoms]
      have hrm := AtomGrid.mass_eq_sumMass atomGrid atomGrid_ok
      change ENNReal.ofReal ((K : ℝ) ^ 2 * ((sumMass atomGrid.atoms : ℝ) / (SCALE : ℝ))) = _
      have htot : sumMass atomGrid.atoms = TOT_MASS := hrm.symm
      rw [htot]
    rw [hnorm, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hc_nn] at hweak
    let tiles : Finset (ℕ × ℕ) := Finset.Ico 2 (K - 4) ×ˢ Finset.Ico 2 (K - 5)
    let cellBox : ℕ × ℕ → Set (ℝ × ℝ) := fun p => rectBox p.1 p.2 0 Px 0 Py
    have hdisj : Set.PairwiseDisjoint (tiles : Set (ℕ × ℕ)) cellBox := by
      intro p _ q _ hpq
      rw [Function.onFun, Set.disjoint_left]
      intro z hzp hzq
      simp only [cellBox, rectBox, Set.mem_prod, Set.mem_Ico] at hzp hzq
      have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
      rcases hne with hx | hy
      · rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
        · have h1 : p.1 * Px + Px ≤ q.1 * Px + 0 := by
            have : p.1 + 1 ≤ q.1 := hlt
            have := Nat.mul_le_mul_right Px this
            linarith
          have h1R : ((p.1 * Px + Px : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((q.1 * Px + 0 : ℕ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hSCALE_pos.le
          linarith [hzp.1.2, hzq.1.1]
        · have h1 : q.1 * Px + Px ≤ p.1 * Px + 0 := by
            have : q.1 + 1 ≤ p.1 := hgt
            have := Nat.mul_le_mul_right Px this
            linarith
          have h1R : ((q.1 * Px + Px : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((p.1 * Px + 0 : ℕ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hSCALE_pos.le
          linarith [hzq.1.2, hzp.1.1]
      · rcases Nat.lt_or_gt_of_ne hy with hlt | hgt
        · have h1 : p.2 * Py + Py ≤ q.2 * Py + 0 := by
            have : p.2 + 1 ≤ q.2 := hlt
            have := Nat.mul_le_mul_right Py this
            linarith
          have h1R : ((p.2 * Py + Py : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((q.2 * Py + 0 : ℕ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hSCALE_pos.le
          linarith [hzp.2.2, hzq.2.1]
        · have h1 : q.2 * Py + Py ≤ p.2 * Py + 0 := by
            have : q.2 + 1 ≤ p.2 := hgt
            have := Nat.mul_le_mul_right Py this
            linarith
          have h1R : ((q.2 * Py + Py : ℕ) : ℝ) / (SCALE : ℝ) ≤ ((p.2 * Py + 0 : ℕ) : ℝ) / (SCALE : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hSCALE_pos.le
          linarith [hzq.2.2, hzp.2.1]
    have hcell_vol : ∀ p ∈ tiles, ENNReal.ofReal ((A : ℝ) / (SCALE : ℝ) ^ 2) ≤ volume (S ∩ cellBox p) := by
      intro p hp
      simp only [tiles, Finset.mem_product, Finset.mem_Ico] at hp
      refine fullCover_le_volume (S := S) (ti := p.1) (tj := p.2) ?_
      intro wid
      dsimp only
      intro z hz
      simp only [Set.mem_prod, Set.mem_Icc] at hz
      exact witness_point_M2_ge_one hp.1.1 (by omega) hp.2.1 (by omega)
        (WitAtlas.get_ok witAtlas witAtlas_ok wid) hz.1.1 hz.1.2 hz.2.1 hz.2.2
    have hsum_le :
        (tiles.card : ℝ≥0∞) * ENNReal.ofReal ((A : ℝ) / (SCALE : ℝ) ^ 2) ≤ volume S := by
      calc (tiles.card : ℝ≥0∞) * ENNReal.ofReal ((A : ℝ) / (SCALE : ℝ) ^ 2)
          = ∑ _p ∈ tiles, ENNReal.ofReal ((A : ℝ) / (SCALE : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ tiles, volume (S ∩ cellBox p) := Finset.sum_le_sum hcell_vol
        _ ≤ volume S := sum_volume_inter_le tiles S cellBox
            (fun p _ => measurableSet_Ico.prod measurableSet_Ico) hdisj
    have hcard : tiles.card = (K - 6) * (K - 7) := by
      change (Finset.Ico 2 (K - 4) ×ˢ Finset.Ico 2 (K - 5)).card = (K - 6) * (K - 7)
      rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.sub_sub, Nat.sub_sub]
    rw [hcard] at hsum_le
    have hcomb := le_trans hsum_le hweak
    have hlhs : (((K - 6) * (K - 7) : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((A : ℝ) / (SCALE : ℝ) ^ 2) =
        ENNReal.ofReal ((((K - 6) * (K - 7) : ℕ) : ℝ) * ((A : ℝ) / (SCALE : ℝ) ^ 2)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [hlhs] at hcomb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
  have hL_le : (A : ℝ) / ((SCALE : ℝ) * (TOT_MASS : ℝ)) ≤ c := by
    by_contra hlt
    push Not at hlt
    set L : ℝ := (A : ℝ) / ((SCALE : ℝ) * (TOT_MASS : ℝ))
    set δ : ℝ := L - c
    have hδ : 0 < δ := sub_pos.2 hlt
    have hL_pos : 0 < L := lt_of_le_of_lt hc_nn hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (13 * L / δ)
    set K : ℕ := max 10 (N + 1)
    have hK10 : 10 ≤ K := le_max_left _ _
    have hK_gt : 13 * L / δ < (K : ℝ) := by
      have h1 : (N : ℝ) < (K : ℝ) := by
        have : N < K := lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _)
        exact_mod_cast this
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hbd := hK_bound K hK10
    have hsub : (((K - 6) * (K - 7) : ℕ) : ℝ) = ((K : ℝ) - 6) * ((K : ℝ) - 7) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    rw [hsub] at hbd
    have hrew : ((A : ℝ) / (SCALE : ℝ) ^ 2) = L * ((TOT_MASS : ℝ) / (SCALE : ℝ)) := by
      change (A : ℝ) / (SCALE : ℝ) ^ 2 = ((A : ℝ) / ((SCALE : ℝ) * (TOT_MASS : ℝ))) * ((TOT_MASS : ℝ) / (SCALE : ℝ))
      rw [div_mul_div_comm, mul_comm (A : ℝ) (TOT_MASS : ℝ), mul_comm (SCALE : ℝ) (TOT_MASS : ℝ),
        mul_assoc (TOT_MASS : ℝ), mul_div_mul_left _ _ hMASS_pos.ne', ← sq]
    rw [hrew] at hbd
    have hfac : (0 : ℝ) < (TOT_MASS : ℝ) / (SCALE : ℝ) := div_pos hMASS_pos hSCALE_pos
    have hbd2 : ((K : ℝ) - 6) * ((K : ℝ) - 7) * L ≤ c * (K : ℝ) ^ 2 := by
      nlinarith
    have hgap : 13 * L < (K : ℝ) * δ := (div_lt_iff₀ hδ).1 hK_gt
    nlinarith
  have hcert : ((17080333 * (SCALE * TOT_MASS) : ℕ) : ℝ) ≤ ((10000000 * A : ℕ) : ℝ) := by
    exact_mod_cast cert_beats_17080333_10000000
  push_cast at hcert
  have hbound : (17080333 : ℝ) / 10000000 ≤ (A : ℝ) / ((SCALE : ℝ) * (TOT_MASS : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact le_trans hbound hL_le

theorem c47_ge_17080333_10000000 : (17080333 : ℝ) / 10000000 ≤ C_47 :=
  le_csInf ⟨16, isWeakType11Const_16⟩ weakType11_ge_17080333_10000000

end C47aHardyLittlewood
