module

public import HardyLittlewoodMaximalUB.RadialBoundsTail


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma nonneg_on_Icc_of_hasDerivAt {b : ℝ} (hb : 0 ≤ b) {h h' : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc 0 b))
    (hd : ∀ t ∈ Set.Ioo 0 b, HasDerivAt h (h' t) t)
    (hnn : ∀ t ∈ Set.Ioo 0 b, 0 ≤ h' t) (h0 : 0 ≤ h 0) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ h t := by
  have hm : MonotoneOn h (Set.Icc 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := h') (convex_Icc 0 b) hc ?_ ?_
    · intro x hx; rw [interior_Icc] at hx; exact (hd x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact hnn x hx
  intro t ht
  exact le_trans h0 (hm ⟨le_rfl, hb⟩ ht ht.1)

private lemma taylor4_aux {c δ mult sgn B : ℝ} (hδ : 0 ≤ δ) (hsgn : sgn ^ 2 = 1)
    {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hd01 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f0 (f1 x) x)
    (hd12 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f1 (f2 x) x)
    (hd23 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f2 (f3 x) x)
    (hd34 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f3 (f4 x) x)
    (hB : ∀ x ∈ Set.Icc (c - δ) (c + δ), 0 ≤ mult * f4 x - B) :
    ∀ s ∈ Set.Icc 0 δ,
      B / 24 * s ^ 4 ≤ mult * (f0 (c + sgn * s) -
        (f0 c + sgn * f1 c * s + f2 c / 2 * s ^ 2 + sgn * f3 c / 6 * s ^ 3)) := by
  have hmem : ∀ s ∈ Set.Icc 0 δ, c + sgn * s ∈ Set.Icc (c - δ) (c + δ) := fun s hs => by
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;>
      exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  let g0 : ℝ → ℝ := fun s => mult * (f0 (c + sgn * s) -
    (f0 c + sgn * f1 c * s + f2 c / 2 * s ^ 2 + sgn * f3 c / 6 * s ^ 3)) - B / 24 * s ^ 4
  let g1 : ℝ → ℝ := fun s => mult * (sgn * f1 (c + sgn * s) -
    (sgn * f1 c + f2 c * s + sgn * f3 c / 2 * s ^ 2)) - B / 6 * s ^ 3
  let g2 : ℝ → ℝ := fun s => mult * (sgn ^ 2 * f2 (c + sgn * s) -
    (f2 c + sgn * f3 c * s)) - B / 2 * s ^ 2
  let g3 : ℝ → ℝ := fun s => mult * (sgn * f3 (c + sgn * s) - sgn * f3 c) - B * s
  let g4 : ℝ → ℝ := fun s => mult * f4 (c + sgn * s) - B
  have hlin : ∀ s : ℝ, HasDerivAt (fun t => c + sgn * t) sgn s := fun s => by
    simpa using ((hasDerivAt_id' s).const_mul sgn).const_add c
  have d01 : ∀ s ∈ Set.Icc 0 δ, HasDerivAt g0 (g1 s) s := fun s hs => by
    have hd := ((hd01 _ (hmem s hs)).comp s (hlin s)).const_mul mult
    have hp : HasDerivAt (fun t : ℝ => mult * (f0 c + sgn * f1 c * t + f2 c / 2 * t ^ 2 +
        sgn * f3 c / 6 * t ^ 3) + B / 24 * t ^ 4)
        (mult * (sgn * f1 c + f2 c * s + sgn * f3 c / 2 * s ^ 2) + B / 6 * s ^ 3) s := by
      have d1 := (hasDerivAt_const s (f0 c)).add ((hasDerivAt_id' s).const_mul (sgn * f1 c))
      have d2 := d1.add ((hasDerivAt_pow 2 s).const_mul (f2 c / 2))
      have d3 := (d2.add ((hasDerivAt_pow 3 s).const_mul (sgn * f3 c / 6))).const_mul mult
      convert d3.add ((hasDerivAt_pow 4 s).const_mul (B / 24)) using 1; ring
    exact ((hd.sub hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      dsimp [g0]; ring)).congr_deriv (by dsimp [g1]; ring)
  have d12 : ∀ s ∈ Set.Icc 0 δ, HasDerivAt g1 (g2 s) s := fun s hs => by
    have hd := ((hd12 _ (hmem s hs)).comp s (hlin s)).const_mul (mult * sgn)
    have hp : HasDerivAt (fun t : ℝ => mult * (sgn * f1 c + f2 c * t + sgn * f3 c / 2 * t ^ 2) +
        B / 6 * t ^ 3) (mult * (f2 c + sgn * f3 c * s) + B / 2 * s ^ 2) s := by
      have d1 := (hasDerivAt_const s (sgn * f1 c)).add ((hasDerivAt_id' s).const_mul (f2 c))
      have d2 := (d1.add ((hasDerivAt_pow 2 s).const_mul (sgn * f3 c / 2))).const_mul mult
      convert d2.add ((hasDerivAt_pow 3 s).const_mul (B / 6)) using 1; ring
    exact ((hd.sub hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      dsimp [g1]; ring)).congr_deriv (by dsimp [g2]; ring)
  have d23 : ∀ s ∈ Set.Icc 0 δ, HasDerivAt g2 (g3 s) s := fun s hs => by
    have hd := ((hd23 _ (hmem s hs)).comp s (hlin s)).const_mul (mult * sgn ^ 2)
    have hp : HasDerivAt (fun t : ℝ => mult * (f2 c + sgn * f3 c * t) + B / 2 * t ^ 2)
        (mult * (sgn * f3 c) + B * s) s := by
      have d1 := ((hasDerivAt_const s (f2 c)).add ((hasDerivAt_id' s).const_mul (sgn * f3 c))).const_mul mult
      convert d1.add ((hasDerivAt_pow 2 s).const_mul (B / 2)) using 1; ring
    refine ((hd.sub hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      dsimp [g2]; ring)).congr_deriv ?_
    dsimp [g3]
    calc mult * sgn ^ 2 * (f3 (c + sgn * s) * sgn) - (mult * (sgn * f3 c) + B * s)
        = mult * sgn * (sgn ^ 2 * f3 (c + sgn * s) - f3 c) - B * s := by ring
      _ = mult * (sgn * f3 (c + sgn * s) - sgn * f3 c) - B * s := by rw [hsgn]; ring
  have d34 : ∀ s ∈ Set.Icc 0 δ, HasDerivAt g3 (g4 s) s := fun s hs => by
    have hd := ((hd34 _ (hmem s hs)).comp s (hlin s)).const_mul (mult * sgn)
    have hp : HasDerivAt (fun t : ℝ => mult * (sgn * f3 c) + B * t) B s := by
      convert (hasDerivAt_const s (mult * (sgn * f3 c))).add ((hasDerivAt_id' s).const_mul B) using 1
      ring
    refine ((hd.sub hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      dsimp [g3]; ring)).congr_deriv ?_
    dsimp [g4]
    calc mult * sgn * (f4 (c + sgn * s) * sgn) - B
        = mult * sgn ^ 2 * f4 (c + sgn * s) - B := by ring
      _ = mult * f4 (c + sgn * s) - B := by rw [hsgn]; ring
  have h3 : ∀ s ∈ Set.Icc 0 δ, 0 ≤ g3 s :=
    nonneg_on_Icc_of_hasDerivAt hδ (fun s hs => (d34 s hs).continuousAt.continuousWithinAt)
      (fun s hs => d34 s (Ioo_subset_Icc_self hs))
      (fun s hs => hB _ (hmem s (Ioo_subset_Icc_self hs))) (by simp [g3])
  have h2 : ∀ s ∈ Set.Icc 0 δ, 0 ≤ g2 s :=
    nonneg_on_Icc_of_hasDerivAt hδ (fun s hs => (d23 s hs).continuousAt.continuousWithinAt)
      (fun s hs => d23 s (Ioo_subset_Icc_self hs))
      (fun s hs => h3 s (Ioo_subset_Icc_self hs)) (by simp [g2, hsgn])
  have h1 : ∀ s ∈ Set.Icc 0 δ, 0 ≤ g1 s :=
    nonneg_on_Icc_of_hasDerivAt hδ (fun s hs => (d12 s hs).continuousAt.continuousWithinAt)
      (fun s hs => d12 s (Ioo_subset_Icc_self hs))
      (fun s hs => h2 s (Ioo_subset_Icc_self hs)) (by simp [g1])
  have h0 := nonneg_on_Icc_of_hasDerivAt hδ (fun s hs => (d01 s hs).continuousAt.continuousWithinAt)
    (fun s hs => d01 s (Ioo_subset_Icc_self hs))
    (fun s hs => h1 s (Ioo_subset_Icc_self hs)) (by simp [g0])
  intro s hs
  exact sub_nonneg.mp (h0 s hs)

lemma taylor4_bounds {c δ lo hi : ℝ} (hδ : 0 ≤ δ)
    {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hd01 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f0 (f1 x) x)
    (hd12 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f1 (f2 x) x)
    (hd23 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f2 (f3 x) x)
    (hd34 : ∀ x ∈ Set.Icc (c - δ) (c + δ), HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ x ∈ Set.Icc (c - δ) (c + δ), lo ≤ f4 x ∧ f4 x ≤ hi) :
    ∀ d ∈ Set.Icc (c - δ) (c + δ),
      let t := d - c
      let p3 := f0 c + f1 c * t + f2 c / 2 * t ^ 2 + f3 c / 6 * t ^ 3
      p3 + lo / 24 * t ^ 4 ≤ f0 d ∧ f0 d ≤ p3 + hi / 24 * t ^ 4 := by
  intro d hd t p3
  rcases le_total c d with hcd | hdc
  · have hs : d - c ∈ Set.Icc 0 δ := ⟨sub_nonneg.mpr hcd, by linarith [hd.2]⟩
    have hlo := taylor4_aux (mult := 1) (sgn := 1) (B := lo) hδ (by norm_num)
      hd01 hd12 hd23 hd34 (fun x hx => by simp [(hf4 x hx).1]) (d - c) hs
    have hhi := taylor4_aux (mult := -1) (sgn := 1) (B := -hi) hδ (by norm_num)
      hd01 hd12 hd23 hd34 (fun x hx => by linarith [(hf4 x hx).2]) (d - c) hs
    simp only [one_mul, add_sub_cancel] at hlo hhi
    exact ⟨by dsimp [t, p3]; linarith, by dsimp [t, p3]; linarith⟩
  · have hs : c - d ∈ Set.Icc 0 δ := ⟨sub_nonneg.mpr hdc, by linarith [hd.1]⟩
    have hlo := taylor4_aux (mult := 1) (sgn := -1) (B := lo) hδ (by norm_num)
      hd01 hd12 hd23 hd34 (fun x hx => by simp [(hf4 x hx).1]) (c - d) hs
    have hhi := taylor4_aux (mult := -1) (sgn := -1) (B := -hi) hδ (by norm_num)
      hd01 hd12 hd23 hd34 (fun x hx => by linarith [(hf4 x hx).2]) (c - d) hs
    have heq : c + (-1 : ℝ) * (c - d) = d := by ring
    rw [heq] at hlo hhi
    dsimp [t, p3]
    constructor <;> linarith [show (c - d) ^ 2 = (d - c) ^ 2 by ring,
      show (c - d) ^ 3 = -(d - c) ^ 3 by ring, show (c - d) ^ 4 = (d - c) ^ 4 by ring]

private lemma ibp2_interval {a b : ℝ} {p p' p'' f f' f'' : ℝ → ℝ}
    (hp1 : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p' x) x)
    (hp2 : ∀ x ∈ Set.uIcc a b, HasDerivAt p' (p'' x) x)
    (hf1 : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.uIcc a b, HasDerivAt f' (f'' x) x)
    (hp'' : ContinuousOn p'' (Set.uIcc a b))
    (hf'' : ContinuousOn f'' (Set.uIcc a b)) :
    ∫ x in a..b, p x * f'' x =
      (p b * f' b - p a * f' a) - (p' b * f b - p' a * f a) + ∫ x in a..b, p'' x * f x := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp1 hf2
    (ContinuousOn.intervalIntegrable fun x hx => (hp2 x hx).continuousAt.continuousWithinAt)
    (ContinuousOn.intervalIntegrable hf'')
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp2 hf1
    (ContinuousOn.intervalIntegrable hp'')
    (ContinuousOn.intervalIntegrable fun x hx => (hf2 x hx).continuousAt.continuousWithinAt)
  linarith

lemma conv_le_trapezoid {a b : ℝ} (hab : a ≤ b) {f f' f'' : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.uIcc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Set.uIcc a b))
    (hnn : ∀ x ∈ Set.uIcc a b, 0 ≤ f'' x) :
    ∫ x in a..b, f x ≤ (b - a) / 2 * (f a + f b) := by
  let p : ℝ → ℝ := fun x => (x - a) * (b - x) / 2
  let p' : ℝ → ℝ := fun x => (a + b) / 2 - x
  let p'' : ℝ → ℝ := fun _ => -1
  have hp1 : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p' x) x := fun x _ => by
    have hd := ((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_const x b).sub (hasDerivAt_id' x))
    convert hd.div_const 2 using 1; dsimp [p']; ring
  have hp2 : ∀ x ∈ Set.uIcc a b, HasDerivAt p' (p'' x) x := fun x _ => by
    convert (hasDerivAt_const x ((a + b) / 2)).sub (hasDerivAt_id' x) using 1
    simp [p'']
  have hibp := ibp2_interval hp1 hp2 hf1 hf2 continuousOn_const hf''
  have hint_pos : 0 ≤ ∫ x in a..b, p x * f'' x := by
    refine intervalIntegral.integral_nonneg hab fun x hx => mul_nonneg ?_ (hnn x (Set.uIcc_of_le hab ▸ hx))
    dsimp [p]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (by norm_num)
  have hneg : ∫ x in a..b, p'' x * f x = -(∫ x in a..b, f x) := by
    simp [p'', intervalIntegral.integral_neg]
  have hpa : p a = 0 := by dsimp [p]; ring
  have hpb : p b = 0 := by dsimp [p]; ring
  have hp'a : p' a = (b - a) / 2 := by dsimp [p']; ring
  have hp'b : p' b = -((b - a) / 2) := by dsimp [p']; ring
  rw [hpa, hpb, hp'a, hp'b, hneg] at hibp
  linarith

lemma conv_midpoint_le {a b : ℝ} (hab : a ≤ b) {f f' f'' : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.uIcc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Set.uIcc a b))
    (hnn : ∀ x ∈ Set.uIcc a b, 0 ≤ f'' x) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have sub1 : Set.uIcc a m ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le ham, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hmb
  have sub2 : Set.uIcc m b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hmb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left ham
  let qL : ℝ → ℝ := fun x => (x - a) ^ 2 / 2
  let qL' : ℝ → ℝ := fun x => x - a
  let qR : ℝ → ℝ := fun x => (x - b) ^ 2 / 2
  let qR' : ℝ → ℝ := fun x => x - b
  have hqL1 : ∀ x ∈ Set.uIcc a m, HasDerivAt qL (qL' x) x := fun x _ => by
    convert (((hasDerivAt_id' x).sub_const a).pow 2).div_const 2 using 1; simp [qL']
  have hqL2 : ∀ x ∈ Set.uIcc a m, HasDerivAt qL' 1 x := fun x _ =>
    (hasDerivAt_id' x).sub_const a
  have hqR1 : ∀ x ∈ Set.uIcc m b, HasDerivAt qR (qR' x) x := fun x _ => by
    convert (((hasDerivAt_id' x).sub_const b).pow 2).div_const 2 using 1; simp [qR']
  have hqR2 : ∀ x ∈ Set.uIcc m b, HasDerivAt qR' 1 x := fun x _ =>
    (hasDerivAt_id' x).sub_const b
  have i1 := ibp2_interval hqL1 hqL2 (fun x hx => hf1 x (sub1 hx))
    (fun x hx => hf2 x (sub1 hx)) continuousOn_const (hf''.mono sub1)
  have i2 := ibp2_interval hqR1 hqR2 (fun x hx => hf1 x (sub2 hx))
    (fun x hx => hf2 x (sub2 hx)) continuousOn_const (hf''.mono sub2)
  have hp1 : 0 ≤ ∫ x in a..m, qL x * f'' x :=
    intervalIntegral.integral_nonneg ham fun x hx =>
      mul_nonneg (by dsimp [qL]; positivity) (hnn x (sub1 (Set.uIcc_of_le ham ▸ hx)))
  have hp2 : 0 ≤ ∫ x in m..b, qR x * f'' x :=
    intervalIntegral.integral_nonneg hmb fun x hx =>
      mul_nonneg (by dsimp [qR]; positivity) (hnn x (sub2 (Set.uIcc_of_le hmb ▸ hx)))
  have hfc1 : IntervalIntegrable f volume a m :=
    ContinuousOn.intervalIntegrable fun x hx => (hf1 x (sub1 hx)).continuousAt.continuousWithinAt
  have hfc2 : IntervalIntegrable f volume m b :=
    ContinuousOn.intervalIntegrable fun x hx => (hf1 x (sub2 hx)).continuousAt.continuousWithinAt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hfc1 hfc2
  have hm_eq : qL m = qR m := by dsimp [qL, qR, m]; ring
  have hqa : qL a = 0 := by dsimp [qL]; ring
  have hqb : qR b = 0 := by dsimp [qR]; ring
  have hqLa : qL' a = 0 := by dsimp [qL']; ring
  have hqRb : qR' b = 0 := by dsimp [qR']; ring
  have hqLm : qL' m = (b - a) / 2 := by dsimp [qL', m]; ring
  have hqRm : qR' m = -((b - a) / 2) := by dsimp [qR', m]; ring
  simp only [one_mul] at i1 i2
  rw [hqa, hqLa] at i1
  rw [hqb, hqRb, ← hm_eq] at i2
  rw [hqLm] at i1
  rw [hqRm] at i2
  linarith

private lemma cm4_id_aux {a b : ℝ} (hlt : a < b) {f0 f1 f2 f3 f4 q0 q1 q2 q3 : ℝ → ℝ}
    (hd01 : ∀ x ∈ Set.uIcc a b, HasDerivAt f0 (f1 x) x)
    (hd12 : ∀ x ∈ Set.uIcc a b, HasDerivAt f1 (f2 x) x)
    (hd23 : ∀ x ∈ Set.uIcc a b, HasDerivAt f2 (f3 x) x)
    (hd34 : ∀ x ∈ Set.uIcc a b, HasDerivAt f3 (f4 x) x)
    (hf4 : ContinuousOn f4 (Set.uIcc a b))
    (dq01 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q0 (q1 t) t)
    (dq12 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q1 (q2 t) t)
    (dq23 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q2 (q3 t) t)
    (dq34 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q3 1 t) :
    let m := (a + b) / 2
    let r := (b - a) / 2
    let h0 : ℝ → ℝ := fun t => f0 (m + r * t) + f0 (m - r * t)
    let h1 : ℝ → ℝ := fun t => r * (f1 (m + r * t) - f1 (m - r * t))
    let h2 : ℝ → ℝ := fun t => r ^ 2 * (f2 (m + r * t) + f2 (m - r * t))
    let h3 : ℝ → ℝ := fun t => r ^ 3 * (f3 (m + r * t) - f3 (m - r * t))
    let h4 : ℝ → ℝ := fun t => r ^ 4 * (f4 (m + r * t) + f4 (m - r * t))
    r * ∫ t in (0 : ℝ)..1, h0 t = ∫ w in a..b, f0 w ∧
    ∫ t in (0 : ℝ)..1, q0 t * h4 t =
      (q0 1 * h3 1 - q0 0 * h3 0) - (q1 1 * h2 1 - q1 0 * h2 0) +
      (q2 1 * h1 1 - q2 0 * h1 0) - (q3 1 * h0 1 - q3 0 * h0 0) + ∫ t in (0 : ℝ)..1, h0 t := by
  intro m r h0 h1 h2 h3 h4
  have hab := hlt.le
  have hr : r ≠ 0 := by dsimp [r]; linarith
  have sP : MapsTo (fun t : ℝ => m + r * t) (Set.Icc (0 : ℝ) 1) (Set.uIcc a b) := fun t ht => by
    rw [Set.uIcc_of_le hab]; dsimp [m, r]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have sM : MapsTo (fun t : ℝ => m - r * t) (Set.Icc (0 : ℝ) 1) (Set.uIcc a b) := fun t ht => by
    rw [Set.uIcc_of_le hab]; dsimp [m, r]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hmemP : ∀ t ∈ Set.uIcc (0 : ℝ) 1, m + r * t ∈ Set.uIcc a b := fun t ht =>
    sP (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hmemM : ∀ t ∈ Set.uIcc (0 : ℝ) 1, m - r * t ∈ Set.uIcc a b := fun t ht =>
    sM (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have lp : ∀ t : ℝ, HasDerivAt (fun s => m + r * s) r t := fun t => by
    convert ((hasDerivAt_id' t).const_mul r).const_add m using 1; ring
  have lm : ∀ t : ℝ, HasDerivAt (fun s => m - r * s) (-r) t := fun t => by
    convert (hasDerivAt_const t m).sub ((hasDerivAt_id' t).const_mul r) using 1; ring
  have dh01 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h0 (h1 t) t := fun t ht =>
    (((hd01 _ (hmemP t ht)).comp t (lp t)).add ((hd01 _ (hmemM t ht)).comp t (lm t))).congr_deriv
      (by dsimp [h1]; ring)
  have dh12 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h1 (h2 t) t := fun t ht =>
    ((((hd12 _ (hmemP t ht)).comp t (lp t)).sub ((hd12 _ (hmemM t ht)).comp t (lm t))).const_mul r).congr_deriv
      (by dsimp [h2]; ring)
  have dh23 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h2 (h3 t) t := fun t ht =>
    ((((hd23 _ (hmemP t ht)).comp t (lp t)).add ((hd23 _ (hmemM t ht)).comp t (lm t))).const_mul (r ^ 2)).congr_deriv
      (by dsimp [h3]; ring)
  have dh34 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h3 (h4 t) t := fun t ht =>
    ((((hd34 _ (hmemP t ht)).comp t (lp t)).sub ((hd34 _ (hmemM t ht)).comp t (lm t))).const_mul (r ^ 3)).congr_deriv
      (by dsimp [h4]; ring)
  have ch4 : ContinuousOn h4 (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ((hf4.comp ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) sP).add
      (hf4.comp ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn) sM)).const_mul _
  have hfc : ContinuousOn f0 (Set.uIcc a b) := fun x hx => (hd01 x hx).continuousAt.continuousWithinAt
  have hcov : r * ∫ t in (0 : ℝ)..1, h0 t = ∫ w in a..b, f0 w := by
    have hc1 : IntervalIntegrable (fun t => f0 (m + r * t)) volume 0 1 := ContinuousOn.intervalIntegrable
      (by rw [Set.uIcc_of_le zero_le_one]; exact hfc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn sP)
    have hc2 : IntervalIntegrable (fun t => f0 (m - r * t)) volume 0 1 := ContinuousOn.intervalIntegrable
      (by rw [Set.uIcc_of_le zero_le_one]; exact hfc.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn sM)
    rw [show (∫ t in (0 : ℝ)..1, h0 t) = (∫ t in 0..1, f0 (m + r * t)) + ∫ t in 0..1, f0 (m - r * t) from
      intervalIntegral.integral_add hc1 hc2, mul_add]
    have j1 : r * ∫ t in (0 : ℝ)..1, f0 (m + r * t) = ∫ w in m..b, f0 w := by
      have hc := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (c := r) hr m (f := f0)
      rw [show (fun t => f0 (r * t + m)) = fun t => f0 (m + r * t) from funext fun t => by ring_nf] at hc
      rw [hc, mul_zero, zero_add, mul_one, show r + m = b by dsimp [m, r]; ring, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
    have j2 : r * ∫ t in (0 : ℝ)..1, f0 (m - r * t) = ∫ w in a..m, f0 w := by
      have hc := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (c := -r) (neg_ne_zero.mpr hr) m (f := f0)
      rw [show (fun t => f0 (-r * t + m)) = fun t => f0 (m - r * t) from funext fun t => by ring_nf] at hc
      rw [hc, mul_zero, zero_add, mul_one, show -r + m = a by dsimp [m, r]; ring,
        intervalIntegral.integral_symm m a, smul_eq_mul]; field_simp [hr]
    have ha1 : IntervalIntegrable f0 volume a m := ContinuousOn.intervalIntegrable
      (hfc.mono (by rw [Set.uIcc_of_le (by dsimp [m]; linarith), Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (by dsimp [m]; linarith)))
    have ha2 : IntervalIntegrable f0 volume m b := ContinuousOn.intervalIntegrable
      (hfc.mono (by rw [Set.uIcc_of_le (by dsimp [m]; linarith), Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left (by dsimp [m]; linarith)))
    rw [j1, j2, add_comm, intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
  have i1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul dq01 dh34
    (ContinuousOn.intervalIntegrable fun t ht => (dq12 t ht).continuousAt.continuousWithinAt)
    (ContinuousOn.intervalIntegrable ch4)
  have i2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul dq12 dh23
    (ContinuousOn.intervalIntegrable fun t ht => (dq23 t ht).continuousAt.continuousWithinAt)
    (ContinuousOn.intervalIntegrable fun t ht => (dh34 t ht).continuousAt.continuousWithinAt)
  have i3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul dq23 dh12
    (ContinuousOn.intervalIntegrable fun t ht => (dq34 t ht).continuousAt.continuousWithinAt)
    (ContinuousOn.intervalIntegrable fun t ht => (dh23 t ht).continuousAt.continuousWithinAt)
  have i4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul dq34 dh01
    (ContinuousOn.intervalIntegrable continuousOn_const)
    (ContinuousOn.intervalIntegrable fun t ht => (dh12 t ht).continuousAt.continuousWithinAt)
  have h1mul : ∫ t in (0 : ℝ)..1, (1 : ℝ) * h0 t = ∫ t in (0 : ℝ)..1, h0 t := by
    simp only [one_mul]
  rw [h1mul] at i4
  exact ⟨hcov, by linarith⟩

lemma cm_ctrap_le {a b : ℝ} (hab : a ≤ b) {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hd01 : ∀ x ∈ Set.uIcc a b, HasDerivAt f0 (f1 x) x)
    (hd12 : ∀ x ∈ Set.uIcc a b, HasDerivAt f1 (f2 x) x)
    (hd23 : ∀ x ∈ Set.uIcc a b, HasDerivAt f2 (f3 x) x)
    (hd34 : ∀ x ∈ Set.uIcc a b, HasDerivAt f3 (f4 x) x)
    (hf4 : ContinuousOn f4 (Set.uIcc a b))
    (hnn : ∀ x ∈ Set.uIcc a b, 0 ≤ f4 x) :
    (b - a) / 2 * (f0 a + f0 b) - (b - a) ^ 2 / 12 * (f1 b - f1 a) ≤ ∫ w in a..b, f0 w := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let q0 : ℝ → ℝ := fun t => (1 - t ^ 2) ^ 2 / 24
    let q1 : ℝ → ℝ := fun t => (t ^ 3 - t) / 6
    let q2 : ℝ → ℝ := fun t => (3 * t ^ 2 - 1) / 6
    have dq01 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q0 (q1 t) t := fun t _ => by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).pow 2).div_const 24 using 1
      dsimp [q1]; ring
    have dq12 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q1 (q2 t) t := fun t _ =>
      ((hasDerivAt_pow 3 t).sub (hasDerivAt_id' t)).div_const 6 |>.congr_deriv (by dsimp [q2])
    have dq23 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q2 t t := fun t _ => by
      convert (((hasDerivAt_pow 2 t).const_mul 3).sub_const 1).div_const 6 using 1; ring
    obtain ⟨hcov, hibp⟩ := cm4_id_aux hlt hd01 hd12 hd23 hd34 hf4 dq01 dq12 dq23 (fun t _ => hasDerivAt_id' t)
    dsimp at hibp hcov
    have hpos : 0 ≤ ∫ t in (0 : ℝ)..1, q0 t * (((b - a) / 2) ^ 4 *
        (f4 ((a + b) / 2 + (b - a) / 2 * t) + f4 ((a + b) / 2 - (b - a) / 2 * t))) := by
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg (by dsimp [q0]; positivity) ?_
      have s1 : (a + b) / 2 + (b - a) / 2 * t ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      have s2 : (a + b) / 2 - (b - a) / 2 * t ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      exact mul_nonneg (by positivity) (add_nonneg (hnn _ s1) (hnn _ s2))
    dsimp [q0, q1, q2] at hibp
    have hm1p : (a + b) / 2 + (b - a) / 2 * (1 : ℝ) = b := by ring
    have hm1m : (a + b) / 2 - (b - a) / 2 * (1 : ℝ) = a := by ring
    have hm0p : (a + b) / 2 + (b - a) / 2 * (0 : ℝ) = (a + b) / 2 := by ring
    have hm0m : (a + b) / 2 - (b - a) / 2 * (0 : ℝ) = (a + b) / 2 := by ring
    rw [hm1p, hm1m, hm0p, hm0m] at hibp
    norm_num at hibp
    have hle : (f0 b + f0 a) - 1 / 3 * ((b - a) / 2 * (f1 b - f1 a)) ≤
        ∫ t in (0 : ℝ)..1, (f0 ((a + b) / 2 + (b - a) / 2 * t) + f0 ((a + b) / 2 - (b - a) / 2 * t)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (b - a) / 2 by linarith)
    rw [hcov] at hmul
    linarith [show (b - a) / 2 * (f0 b + f0 a - 1 / 3 * ((b - a) / 2 * (f1 b - f1 a))) =
      (b - a) / 2 * (f0 a + f0 b) - (b - a) ^ 2 / 12 * (f1 b - f1 a) by ring]

lemma cm_le_simpson {a b : ℝ} (hab : a ≤ b) {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hd01 : ∀ x ∈ Set.uIcc a b, HasDerivAt f0 (f1 x) x)
    (hd12 : ∀ x ∈ Set.uIcc a b, HasDerivAt f1 (f2 x) x)
    (hd23 : ∀ x ∈ Set.uIcc a b, HasDerivAt f2 (f3 x) x)
    (hd34 : ∀ x ∈ Set.uIcc a b, HasDerivAt f3 (f4 x) x)
    (hf4 : ContinuousOn f4 (Set.uIcc a b))
    (hnn : ∀ x ∈ Set.uIcc a b, 0 ≤ f4 x) :
    ∫ w in a..b, f0 w ≤ (b - a) / 6 * (f0 a + 4 * f0 ((a + b) / 2) + f0 b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let q0 : ℝ → ℝ := fun t => -(1 - t) ^ 3 * (t + 1 / 3) / 24
    let q1 : ℝ → ℝ := fun t => (t * (1 - t) ^ 2) / 6
    let q2 : ℝ → ℝ := fun t => (1 - 4 * t + 3 * t ^ 2) / 6
    let q3 : ℝ → ℝ := fun t => t - 2 / 3
    have dq01 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q0 (q1 t) t := fun t _ => by
      have d1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 3
      convert ((d1.neg.mul ((hasDerivAt_id' t).add_const (1 / 3 : ℝ))).div_const 24) using 1
      dsimp [q1]; ring
    have dq12 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q1 (q2 t) t := fun t _ => by
      convert ((hasDerivAt_id' t).mul (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 2)).div_const 6 using 1
      dsimp [q2]; ring
    have dq23 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q2 (q3 t) t := fun t _ => by
      convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 4)).add
        ((hasDerivAt_pow 2 t).const_mul 3)).div_const 6 using 1
      dsimp [q3]; ring
    have dq34 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q3 1 t := fun t _ =>
      (hasDerivAt_id' t).sub_const (2 / 3 : ℝ)
    obtain ⟨hcov, hibp⟩ := cm4_id_aux hlt hd01 hd12 hd23 hd34 hf4 dq01 dq12 dq23 dq34
    dsimp at hibp hcov
    have hnonpos : ∫ t in (0 : ℝ)..1, q0 t * (((b - a) / 2) ^ 4 *
        (f4 ((a + b) / 2 + (b - a) / 2 * t) + f4 ((a + b) / 2 - (b - a) / 2 * t))) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
      rw [← neg_mul]
      refine mul_nonneg ?_ ?_
      · dsimp [q0]; nlinarith [pow_nonneg (sub_nonneg.mpr ht.2) 3, ht.1]
      · have s1 : (a + b) / 2 + (b - a) / 2 * t ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
        have s2 : (a + b) / 2 - (b - a) / 2 * t ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
        exact mul_nonneg (by positivity) (add_nonneg (hnn _ s1) (hnn _ s2))
    have hq01 : q0 1 = 0 := by dsimp [q0]; ring
    have hq00 : q0 0 = -1 / 72 := by dsimp [q0]; ring
    dsimp [q1, q2, q3] at hibp
    have hm1p : (a + b) / 2 + (b - a) / 2 * (1 : ℝ) = b := by ring
    have hm1m : (a + b) / 2 - (b - a) / 2 * (1 : ℝ) = a := by ring
    have hm0p : (a + b) / 2 + (b - a) / 2 * (0 : ℝ) = (a + b) / 2 := by ring
    have hm0m : (a + b) / 2 - (b - a) / 2 * (0 : ℝ) = (a + b) / 2 := by ring
    rw [hq01, hq00, hm1p, hm1m, hm0p, hm0m] at hibp
    norm_num at hibp
    have hle : ∫ t in (0 : ℝ)..1, (f0 ((a + b) / 2 + (b - a) / 2 * t) + f0 ((a + b) / 2 - (b - a) / 2 * t)) ≤
        1 / 3 * (f0 b + f0 a) + 2 / 3 * (f0 ((a + b) / 2) + f0 ((a + b) / 2)) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (b - a) / 2 by linarith)
    rw [hcov] at hmul
    linarith [show (b - a) / 2 * (1 / 3 * (f0 b + f0 a) + 2 / 3 * (f0 ((a + b) / 2) + f0 ((a + b) / 2))) =
      (b - a) / 6 * (f0 a + 4 * f0 ((a + b) / 2) + f0 b) by ring]

end C47aHardyLittlewoodUB
