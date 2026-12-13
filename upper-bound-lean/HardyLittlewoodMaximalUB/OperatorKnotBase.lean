module

public import HardyLittlewoodMaximalUB.SplinePeano
public import HardyLittlewoodMaximalUB.BernsteinArithmetic
public import Mathlib.Analysis.Calculus.MeanValue


@[expose] public section

open scoped Topology

namespace C47aHardyLittlewoodUB

private lemma rolle3_on_Ioo {g1 g2 g3 g4 : ℝ → ℝ} {a b c d : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 1)
    (hc1 : ContinuousOn g1 (Set.Icc (-1) 1))
    (hd12 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g1 (g2 s) s)
    (hd23 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g2 (g3 s) s)
    (hd34 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g3 (g4 s) s)
    (z1 : g1 a = 0) (z2 : g1 b = 0) (z3 : g1 c = 0) (z4 : g1 d = 0) :
    ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, g4 ξ = 0 := by
  have hsub : ∀ {u v : ℝ}, -1 ≤ u → v ≤ 1 → Set.Icc u v ⊆ Set.Icc (-1) 1 := fun hu hv _ hx =>
    ⟨le_trans hu hx.1, le_trans hx.2 hv⟩
  have hsub_o : ∀ {u v : ℝ}, -1 ≤ u → v ≤ 1 → Set.Ioo u v ⊆ Set.Ioo (-1) 1 := fun hu hv _ hx =>
    ⟨lt_of_le_of_lt hu hx.1, lt_of_lt_of_le hx.2 hv⟩
  obtain ⟨d1, hd1_mem, hd1_z⟩ := exists_hasDerivAt_eq_zero hab (hc1.mono (hsub ha (by linarith)))
    (z1.trans z2.symm) (fun s hs => hd12 s (hsub_o ha (by linarith) hs))
  obtain ⟨d2, hd2_mem, hd2_z⟩ := exists_hasDerivAt_eq_zero hbc (hc1.mono (hsub (by linarith) (by linarith)))
    (z2.trans z3.symm) (fun s hs => hd12 s (hsub_o (by linarith) (by linarith) hs))
  obtain ⟨d3, hd3_mem, hd3_z⟩ := exists_hasDerivAt_eq_zero hcd (hc1.mono (hsub (by linarith) hd))
    (z3.trans z4.symm) (fun s hs => hd12 s (hsub_o (by linarith) hd hs))
  have hd12_lt : d1 < d2 := lt_trans hd1_mem.2 hd2_mem.1
  have hd23_lt : d2 < d3 := lt_trans hd2_mem.2 hd3_mem.1
  have hd1_gt : -1 < d1 := lt_of_le_of_lt ha hd1_mem.1
  have hd3_lt : d3 < 1 := lt_of_lt_of_le hd3_mem.2 hd
  have hc2 : ∀ {u v : ℝ}, -1 < u → v < 1 → ContinuousOn g2 (Set.Icc u v) := fun hu hv s hs =>
    (hd23 s ⟨lt_of_lt_of_le hu hs.1, lt_of_le_of_lt hs.2 hv⟩).continuousAt.continuousWithinAt
  obtain ⟨e1, he1_mem, he1_z⟩ := exists_hasDerivAt_eq_zero hd12_lt (hc2 hd1_gt (lt_trans hd23_lt hd3_lt))
    (hd1_z.trans hd2_z.symm) (fun s hs => hd23 s ⟨lt_trans hd1_gt hs.1, lt_trans hs.2 (lt_trans hd23_lt hd3_lt)⟩)
  obtain ⟨e2, he2_mem, he2_z⟩ := exists_hasDerivAt_eq_zero hd23_lt (hc2 (lt_trans hd1_gt hd12_lt) hd3_lt)
    (hd2_z.trans hd3_z.symm) (fun s hs => hd23 s ⟨lt_trans (lt_trans hd1_gt hd12_lt) hs.1, lt_trans hs.2 hd3_lt⟩)
  have he12_lt : e1 < e2 := lt_trans he1_mem.2 he2_mem.1
  have he1_gt : -1 < e1 := lt_trans hd1_gt he1_mem.1
  have he2_lt : e2 < 1 := lt_trans he2_mem.2 hd3_lt
  have hc3 : ContinuousOn g3 (Set.Icc e1 e2) := fun s hs =>
    (hd34 s ⟨lt_of_lt_of_le he1_gt hs.1, lt_of_le_of_lt hs.2 he2_lt⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_z⟩ := exists_hasDerivAt_eq_zero he12_lt hc3 (he1_z.trans he2_z.symm)
    (fun s hs => hd34 s ⟨lt_trans he1_gt hs.1, lt_trans hs.2 he2_lt⟩)
  exact ⟨ξ, ⟨lt_trans he1_gt hξ_mem.1, lt_trans hξ_mem.2 he2_lt⟩, hξ_z⟩

noncomputable def hermiteCubic (fm dm fp dp s : ℝ) : ℝ :=
  (1 - s) ^ 2 * (2 + s) / 4 * fm + (1 + s) ^ 2 * (2 - s) / 4 * fp +
    (1 + s) * (1 - s) ^ 2 / 4 * dm - (1 + s) ^ 2 * (1 - s) / 4 * dp

noncomputable def osculatingCubic (fm f0 d0 fp s : ℝ) : ℝ :=
  s ^ 2 * (1 - s) / 2 * fm + (1 - s ^ 2) * f0 + s * (1 - s ^ 2) * d0 + s ^ 2 * (1 + s) / 2 * fp

lemma hermite_lower_of_deriv4_nonneg {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hc0 : ContinuousOn f0 (Set.Icc (-1) 1))
    (hc1 : ContinuousOn f1 (Set.Icc (-1) 1))
    (hd01 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f0 (f1 s) s)
    (hd12 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f1 (f2 s) s)
    (hd23 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f2 (f3 s) s)
    (hd34 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f3 (f4 s) s)
    (hf4 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f4 s)
    {s₀ : ℝ} (hs1 : -1 ≤ s₀) (hs2 : s₀ ≤ 1) :
    hermiteCubic (f0 (-1)) (f1 (-1)) (f0 1) (f1 1) s₀ ≤ f0 s₀ := by
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · simp [hermiteCubic]; norm_num
  rcases eq_or_lt_of_le hs2 with rfl | hlt
  · simp [hermiteCubic]; norm_num
  have hden : 0 < (1 - s₀ ^ 2) ^ 2 := pow_pos (by nlinarith) 2
  let K : ℝ := (f0 s₀ - hermiteCubic (f0 (-1)) (f1 (-1)) (f0 1) (f1 1) s₀) / (1 - s₀ ^ 2) ^ 2
  let P : ℝ → ℝ := fun s => hermiteCubic (f0 (-1)) (f1 (-1)) (f0 1) (f1 1) s + K * (1 - s ^ 2) ^ 2
  let c0 : ℝ := (f0 1 + f0 (-1)) / 2 - (f1 1 - f1 (-1)) / 4 + K
  let c1 : ℝ := (f0 1 - f0 (-1)) / 2 - ((f1 1 + f1 (-1)) - (f0 1 - f0 (-1))) / 4
  let c2 : ℝ := (f1 1 - f1 (-1)) / 4 - 2 * K
  let c3 : ℝ := ((f1 1 + f1 (-1)) - (f0 1 - f0 (-1))) / 4
  have hP_eq : ∀ s, P s = c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + K * s ^ 4 := fun s => by
    dsimp [P, hermiteCubic, c0, c1, c2, c3]; ring
  let g0 : ℝ → ℝ := fun s => f0 s - P s
  let g1 : ℝ → ℝ := fun s => f1 s - (c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * K * s ^ 3)
  let g2 : ℝ → ℝ := fun s => f2 s - (2 * c2 + 6 * c3 * s + 12 * K * s ^ 2)
  let g3 : ℝ → ℝ := fun s => f3 s - (6 * c3 + 24 * K * s)
  let g4 : ℝ → ℝ := fun s => f4 s - 24 * K
  have hP1 : ∀ s, HasDerivAt P (c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * K * s ^ 3) s := fun s => by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall hP_eq)
    have d1 := (hasDerivAt_const s c0).add ((hasDerivAt_id' s).const_mul c1)
    have d2 := d1.add ((hasDerivAt_pow 2 s).const_mul c2)
    have d3 := d2.add ((hasDerivAt_pow 3 s).const_mul c3)
    exact (d3.add ((hasDerivAt_pow 4 s).const_mul K)).congr_deriv (by ring)
  have hP2 : ∀ s, HasDerivAt (fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * K * t ^ 3)
      (2 * c2 + 6 * c3 * s + 12 * K * s ^ 2) s := fun s => by
    have d1 := (hasDerivAt_const s c1).add ((hasDerivAt_id' s).const_mul (2 * c2))
    have d2 := d1.add ((hasDerivAt_pow 2 s).const_mul (3 * c3))
    exact (d2.add ((hasDerivAt_pow 3 s).const_mul (4 * K))).congr_deriv (by ring)
  have hP3 : ∀ s, HasDerivAt (fun t => 2 * c2 + 6 * c3 * t + 12 * K * t ^ 2) (6 * c3 + 24 * K * s) s := fun s => by
    have d1 := (hasDerivAt_const s (2 * c2)).add ((hasDerivAt_id' s).const_mul (6 * c3))
    exact (d1.add ((hasDerivAt_pow 2 s).const_mul (12 * K))).congr_deriv (by ring)
  have hP4 : ∀ s, HasDerivAt (fun t => 6 * c3 + 24 * K * t) (24 * K) s := fun s => by
    exact ((hasDerivAt_const s (6 * c3)).add ((hasDerivAt_id' s).const_mul (24 * K))).congr_deriv (by ring)
  have hg0_cont : ContinuousOn g0 (Set.Icc (-1) 1) :=
    hc0.sub (fun s _ => (hP1 s).continuousAt.continuousWithinAt)
  have hg1_cont : ContinuousOn g1 (Set.Icc (-1) 1) :=
    hc1.sub (fun s _ => (hP2 s).continuousAt.continuousWithinAt)
  have hgm1 : g0 (-1) = 0 := by dsimp [g0, P, hermiteCubic]; ring
  have hgp1 : g0 1 = 0 := by dsimp [g0, P, hermiteCubic]; ring
  have hgs0 : g0 s₀ = 0 := by dsimp [g0, P, K]; rw [div_mul_cancel₀ _ hden.ne']; ring
  have hg1m1 : g1 (-1) = 0 := by dsimp [g1, c1, c2, c3]; ring
  have hg1p1 : g1 1 = 0 := by dsimp [g1, c1, c2, c3]; ring
  obtain ⟨r1, hr1, hz1⟩ := exists_hasDerivAt_eq_zero hgt (hg0_cont.mono (Set.Icc_subset_Icc_right hlt.le))
    (hgm1.trans hgs0.symm) (fun s hs => (hd01 s ⟨hs.1.le, le_trans hs.2.le hlt.le⟩).sub (hP1 s))
  obtain ⟨r2, hr2, hz2⟩ := exists_hasDerivAt_eq_zero hlt (hg0_cont.mono (Set.Icc_subset_Icc_left hgt.le))
    (hgs0.trans hgp1.symm) (fun s hs => (hd01 s ⟨le_trans hgt.le hs.1.le, hs.2.le⟩).sub (hP1 s))
  obtain ⟨ξ, hξ_mem, hξ_z⟩ := rolle3_on_Ioo (le_rfl) hr1.1 (lt_trans hr1.2 hr2.1) hr2.2 (le_rfl)
    hg1_cont (fun s hs => (hd12 s hs).sub (hP2 s)) (fun s hs => (hd23 s hs).sub (hP3 s))
    (fun s hs => (hd34 s hs).sub (hP4 s)) hg1m1 hz1 hz2 hg1p1
  have hK0 : 0 ≤ K := by linarith [hf4 ξ hξ_mem, hξ_z]
  have heq : f0 s₀ - hermiteCubic (f0 (-1)) (f1 (-1)) (f0 1) (f1 1) s₀ = K * (1 - s₀ ^ 2) ^ 2 := by
    dsimp [K]; rw [div_mul_cancel₀ _ hden.ne']
  linarith [mul_nonneg hK0 hden.le]

lemma osculating_upper_of_deriv4_nonneg {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (hc0 : ContinuousOn f0 (Set.Icc (-1) 1))
    (hc1 : ContinuousOn f1 (Set.Icc (-1) 1))
    (hd01 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt f0 (f1 s) s)
    (hd12 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f1 (f2 s) s)
    (hd23 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f2 (f3 s) s)
    (hd34 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f3 (f4 s) s)
    (hf4 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f4 s)
    {s₀ : ℝ} (hs1 : -1 ≤ s₀) (hs2 : s₀ ≤ 1) :
    f0 s₀ ≤ osculatingCubic (f0 (-1)) (f0 0) (f1 0) (f0 1) s₀ := by
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · simp [osculatingCubic]
  rcases eq_or_lt_of_le hs2 with rfl | hlt
  · simp [osculatingCubic]
  rcases eq_or_ne s₀ 0 with rfl | hs0
  · simp [osculatingCubic]
  have hden : (s₀ ^ 2 - 1) * s₀ ^ 2 < 0 := mul_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_ne_zero hs0)
  let K : ℝ := (f0 s₀ - osculatingCubic (f0 (-1)) (f0 0) (f1 0) (f0 1) s₀) / ((s₀ ^ 2 - 1) * s₀ ^ 2)
  let P : ℝ → ℝ := fun s => osculatingCubic (f0 (-1)) (f0 0) (f1 0) (f0 1) s + K * ((s ^ 2 - 1) * s ^ 2)
  let c0 : ℝ := f0 0
  let c1 : ℝ := f1 0
  let c2 : ℝ := (f0 1 + f0 (-1)) / 2 - f0 0 - K
  let c3 : ℝ := (f0 1 - f0 (-1)) / 2 - f1 0
  have hP_eq : ∀ s, P s = c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + K * s ^ 4 := fun s => by
    dsimp [P, osculatingCubic, c0, c1, c2, c3]; ring
  let g0 : ℝ → ℝ := fun s => f0 s - P s
  let g1 : ℝ → ℝ := fun s => f1 s - (c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * K * s ^ 3)
  let g2 : ℝ → ℝ := fun s => f2 s - (2 * c2 + 6 * c3 * s + 12 * K * s ^ 2)
  let g3 : ℝ → ℝ := fun s => f3 s - (6 * c3 + 24 * K * s)
  let g4 : ℝ → ℝ := fun s => f4 s - 24 * K
  have hP1 : ∀ s, HasDerivAt P (c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * K * s ^ 3) s := fun s => by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.Eventually.of_forall hP_eq)
    have d1 := (hasDerivAt_const s c0).add ((hasDerivAt_id' s).const_mul c1)
    have d2 := d1.add ((hasDerivAt_pow 2 s).const_mul c2)
    have d3 := d2.add ((hasDerivAt_pow 3 s).const_mul c3)
    exact (d3.add ((hasDerivAt_pow 4 s).const_mul K)).congr_deriv (by ring)
  have hP2 : ∀ s, HasDerivAt (fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * K * t ^ 3)
      (2 * c2 + 6 * c3 * s + 12 * K * s ^ 2) s := fun s => by
    have d1 := (hasDerivAt_const s c1).add ((hasDerivAt_id' s).const_mul (2 * c2))
    have d2 := d1.add ((hasDerivAt_pow 2 s).const_mul (3 * c3))
    exact (d2.add ((hasDerivAt_pow 3 s).const_mul (4 * K))).congr_deriv (by ring)
  have hP3 : ∀ s, HasDerivAt (fun t => 2 * c2 + 6 * c3 * t + 12 * K * t ^ 2) (6 * c3 + 24 * K * s) s := fun s => by
    have d1 := (hasDerivAt_const s (2 * c2)).add ((hasDerivAt_id' s).const_mul (6 * c3))
    exact (d1.add ((hasDerivAt_pow 2 s).const_mul (12 * K))).congr_deriv (by ring)
  have hP4 : ∀ s, HasDerivAt (fun t => 6 * c3 + 24 * K * t) (24 * K) s := fun s => by
    exact ((hasDerivAt_const s (6 * c3)).add ((hasDerivAt_id' s).const_mul (24 * K))).congr_deriv (by ring)
  have hg0_cont : ContinuousOn g0 (Set.Icc (-1) 1) :=
    hc0.sub (fun s _ => (hP1 s).continuousAt.continuousWithinAt)
  have hg1_cont : ContinuousOn g1 (Set.Icc (-1) 1) :=
    hc1.sub (fun s _ => (hP2 s).continuousAt.continuousWithinAt)
  have hgm1 : g0 (-1) = 0 := by dsimp [g0, P, osculatingCubic]; ring
  have hg0z : g0 0 = 0 := by dsimp [g0, P, osculatingCubic]; ring
  have hgp1 : g0 1 = 0 := by dsimp [g0, P, osculatingCubic]; ring
  have hgs0 : g0 s₀ = 0 := by dsimp [g0, P, K]; rw [div_mul_cancel₀ _ hden.ne]; ring
  have hg1z : g1 0 = 0 := by dsimp [g1, c1]; ring
  have hK0 : 0 ≤ K := by
    rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · obtain ⟨r1, hr1, hz1⟩ := exists_hasDerivAt_eq_zero hgt (hg0_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
        (hgm1.trans hgs0.symm) (fun s hs => (hd01 s ⟨hs.1.le, by linarith [hs.2]⟩).sub (hP1 s))
      obtain ⟨r2, hr2, hz2⟩ := exists_hasDerivAt_eq_zero hs_neg (hg0_cont.mono (Set.Icc_subset_Icc hgt.le (by norm_num)))
        (hgs0.trans hg0z.symm) (fun s hs => (hd01 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub (hP1 s))
      obtain ⟨r3, hr3, hz3⟩ := exists_hasDerivAt_eq_zero zero_lt_one (hg0_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))
        (hg0z.trans hgp1.symm) (fun s hs => (hd01 s ⟨by linarith [hs.1], hs.2.le⟩).sub (hP1 s))
      obtain ⟨ξ, hξ_mem, hξ_z⟩ := rolle3_on_Ioo hr1.1.le (lt_trans hr1.2 hr2.1) hr2.2 hr3.1 hr3.2.le
        hg1_cont (fun s hs => (hd12 s hs).sub (hP2 s)) (fun s hs => (hd23 s hs).sub (hP3 s))
        (fun s hs => (hd34 s hs).sub (hP4 s)) hz1 hz2 hg1z hz3
      linarith [hf4 ξ hξ_mem, hξ_z]
    · obtain ⟨r1, hr1, hz1⟩ := exists_hasDerivAt_eq_zero (by norm_num : (-1 : ℝ) < 0)
        (hg0_cont.mono (Set.Icc_subset_Icc_right (by norm_num)))
        (hgm1.trans hg0z.symm) (fun s hs => (hd01 s ⟨hs.1.le, by linarith [hs.2]⟩).sub (hP1 s))
      obtain ⟨r2, hr2, hz2⟩ := exists_hasDerivAt_eq_zero hs_pos (hg0_cont.mono (Set.Icc_subset_Icc (by norm_num) hlt.le))
        (hg0z.trans hgs0.symm) (fun s hs => (hd01 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub (hP1 s))
      obtain ⟨r3, hr3, hz3⟩ := exists_hasDerivAt_eq_zero hlt (hg0_cont.mono (Set.Icc_subset_Icc_left (by linarith)))
        (hgs0.trans hgp1.symm) (fun s hs => (hd01 s ⟨by linarith [hs.1], hs.2.le⟩).sub (hP1 s))
      obtain ⟨ξ, hξ_mem, hξ_z⟩ := rolle3_on_Ioo hr1.1.le hr1.2 hr2.1 (lt_trans hr2.2 hr3.1) hr3.2.le
        hg1_cont (fun s hs => (hd12 s hs).sub (hP2 s)) (fun s hs => (hd23 s hs).sub (hP3 s))
        (fun s hs => (hd34 s hs).sub (hP4 s)) hz1 hg1z hz2 hz3
      linarith [hf4 ξ hξ_mem, hξ_z]
  have heq : f0 s₀ - osculatingCubic (f0 (-1)) (f0 0) (f1 0) (f0 1) s₀ = K * ((s₀ ^ 2 - 1) * s₀ ^ 2) := by
    dsimp [K]; rw [div_mul_cancel₀ _ hden.ne]
  nlinarith

lemma abs_rpow73_hermite_osculating {c r : ℝ} (hr : 0 ≤ r) (hsign : 0 ≤ c - r ∨ c + r ≤ 0)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let f0 : ℝ → ℝ := fun t => |c + r * t| ^ (3 - alphaVal)
    let f1 : ℝ → ℝ := fun t => r * (3 - alphaVal) * (c + r * t) * |c + r * t| ^ (1 - alphaVal)
    hermiteCubic (f0 (-1)) (f1 (-1)) (f0 1) (f1 1) s ≤ f0 s ∧
      f0 s ≤ osculatingCubic (f0 (-1)) (f0 0) (f1 0) (f0 1) s := by
  intro f0 f1
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [f0, f1, zero_mul, add_zero]
    constructor
    · dsimp [hermiteCubic]; ring_nf; exact le_rfl
    · dsimp [osculatingCubic]; ring_nf; exact le_rfl
  have hnz : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, c + r * t ≠ 0 := fun t ht => by
    rcases hsign with h | h <;> nlinarith [ht.1, ht.2]
  have hd01 : ∀ t, HasDerivAt f0 (f1 t) t := fun t => by
    have hlin : HasDerivAt (fun x => c + r * x) r t := by
      simpa using ((hasDerivAt_id' t).const_mul r).const_add c
    have hpeano := (hasDerivAt_peanoP2 (c + r * t)).comp t hlin
    have hscale : ∀ x, f0 x = ((2 - alphaVal) * (3 - alphaVal)) * peanoP2 (c + r * x) := fun x => by
      dsimp [f0, peanoP2]; have h23 : (2 - alphaVal) * (3 - alphaVal) ≠ 0 := by norm_num [alphaVal]
      rw [mul_div_cancel₀ _ h23]
    refine ((hpeano.const_mul ((2 - alphaVal) * (3 - alphaVal))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hscale)).congr_deriv ?_
    dsimp [f1, peanoP1]; have h2 : (2 - alphaVal) ≠ 0 := by norm_num [alphaVal]
    field_simp [h2]
  have hc0 : ContinuousOn f0 (Set.Icc (-1) 1) := fun t _ => (hd01 t).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn f1 (Set.Icc (-1) 1) := by
    have hcont : Continuous f1 := by
      have hlin : Continuous (fun x => c + r * x) := continuous_const.add (continuous_const.mul continuous_id)
      have heq : f1 = fun x => (r * (3 - alphaVal) * (2 - alphaVal)) * peanoP1 (c + r * x) := by
        ext x; dsimp [f1, peanoP1]; have h2 : (2 - alphaVal) ≠ 0 := by norm_num [alphaVal]
        field_simp [h2]
      rw [heq]; exact continuous_const.mul (continuous_peanoP1.comp hlin)
    exact hcont.continuousOn
  let σ : ℝ := if 0 ≤ c - r then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have habs_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < σ * (c + r * t) ∧ |c + r * t| = σ * (c + r * t) := fun t ht => by
    dsimp [σ]; split_ifs with h
    · have hp : 0 < c + r * t := by nlinarith [ht.1, ht.2]
      exact ⟨by linarith, by rw [one_mul, abs_of_pos hp]⟩
    · have hle : c + r ≤ 0 := hsign.resolve_left h
      have hn : c + r * t < 0 := by nlinarith [ht.1, ht.2]
      exact ⟨by linarith, by rw [abs_of_neg hn]; ring⟩
  let p : ℝ := 3 - alphaVal
  let f2 : ℝ → ℝ := fun t => r ^ 2 * p * (p - 1) * (σ * (c + r * t)) ^ (p - 2)
  let f3 : ℝ → ℝ := fun t => r ^ 3 * σ * p * (p - 1) * (p - 2) * (σ * (c + r * t)) ^ (p - 3)
  let f4 : ℝ → ℝ := fun t => r ^ 4 * p * (p - 1) * (p - 2) * (p - 3) * (σ * (c + r * t)) ^ (p - 4)
  have hlinσ : ∀ t, HasDerivAt (fun x => σ * (c + r * x)) (σ * r) t := fun t => by
    have := (((hasDerivAt_id' t).const_mul r).const_add c).const_mul σ
    exact this.congr_deriv (by ring)
  have hd12 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f1 (f2 t) t := fun t ht => by
    have hpos := (habs_eq t ht).1
    have hnb : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hev : f1 =ᶠ[𝓝 t] fun x => (r * p * σ) * (σ * (c + r * x)) ^ (p - 1) := by
      filter_upwards [hnb] with x hx
      obtain ⟨hxp, habs⟩ := habs_eq x hx
      dsimp [f1, p]
      rw [habs, show (3 - alphaVal - 1 : ℝ) = 1 + (1 - alphaVal) by ring,
        Real.rpow_add hxp, Real.rpow_one]
      calc r * (3 - alphaVal) * (c + r * x) * (σ * (c + r * x)) ^ (1 - alphaVal)
          = r * (3 - alphaVal) * (σ ^ 2 * (c + r * x)) * (σ * (c + r * x)) ^ (1 - alphaVal) := by rw [hσ2, one_mul]
        _ = r * (3 - alphaVal) * σ * (σ * (c + r * x) * (σ * (c + r * x)) ^ (1 - alphaVal)) := by ring
    refine (((hlinσ t).rpow_const (p := p - 1) (Or.inl hpos.ne')).const_mul (r * p * σ)).congr_of_eventuallyEq hev |>.congr_deriv ?_
    dsimp [f2, p]
    rw [show 3 - alphaVal - 1 - 1 = 3 - alphaVal - 2 by ring]
    trans (σ ^ 2 * (r ^ 2 * (3 - alphaVal) * (3 - alphaVal - 1) * (σ * (c + r * t)) ^ (3 - alphaVal - 2)))
    · ring
    · rw [hσ2, one_mul]
  have hd23 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f2 (f3 t) t := fun t ht => by
    have hpos := (habs_eq t ht).1
    refine (((hlinσ t).rpow_const (p := p - 2) (Or.inl hpos.ne')).const_mul (r ^ 2 * p * (p - 1))).congr_deriv ?_
    dsimp [f3, p]; rw [show 3 - alphaVal - 2 - 1 = 3 - alphaVal - 3 by ring]; ring
  have hd34 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f3 (f4 t) t := fun t ht => by
    have hpos := (habs_eq t ht).1
    refine (((hlinσ t).rpow_const (p := p - 3) (Or.inl hpos.ne')).const_mul (r ^ 3 * σ * p * (p - 1) * (p - 2))).congr_deriv ?_
    dsimp [f4, p]; rw [show 3 - alphaVal - 3 - 1 = 3 - alphaVal - 4 by ring]
    trans (σ ^ 2 * (r ^ 4 * (3 - alphaVal) * (3 - alphaVal - 1) * (3 - alphaVal - 2) *
      (3 - alphaVal - 3) * (σ * (c + r * t)) ^ (3 - alphaVal - 4)))
    · ring
    · rw [hσ2, one_mul]
  have hf4 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ f4 t := fun t ht => by
    dsimp [f4, p]
    have hcoeff : (0 : ℝ) ≤ (3 - alphaVal) * (3 - alphaVal - 1) * (3 - alphaVal - 2) * (3 - alphaVal - 3) := by
      norm_num [alphaVal]
    have hpow := Real.rpow_nonneg (habs_eq t ht).1.le (3 - alphaVal - 4)
    have hr4 : 0 ≤ r ^ 4 := pow_nonneg hr 4
    nlinarith [mul_nonneg hr4 hcoeff, mul_nonneg (mul_nonneg hr4 hcoeff) hpow]
  exact ⟨hermite_lower_of_deriv4_nonneg hc0 hc1 (fun t _ => hd01 t) hd12 hd23 hd34 hf4 hs1 hs2,
    osculating_upper_of_deriv4_nonneg hc0 hc1 (fun t _ => hd01 t) hd12 hd23 hd34 hf4 hs1 hs2⟩

lemma hermiteCubic_mono {fmLo fm dmLo dm fpLo fp dp dpHi s : ℝ}
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (hfm : fmLo ≤ fm) (hdm : dmLo ≤ dm) (hfp : fpLo ≤ fp) (hdp : dp ≤ dpHi) :
    hermiteCubic fmLo dmLo fpLo dpHi s ≤ hermiteCubic fm dm fp dp s := by
  dsimp only [hermiteCubic]
  have h1 : 0 ≤ (1 - s) ^ 2 * (2 + s) / 4 := by nlinarith [sq_nonneg (1 - s)]
  have h2 : 0 ≤ (1 + s) ^ 2 * (2 - s) / 4 := by nlinarith [sq_nonneg (1 + s)]
  have h3 : 0 ≤ (1 + s) * (1 - s) ^ 2 / 4 := by nlinarith [sq_nonneg (1 - s)]
  have h4 : 0 ≤ (1 + s) ^ 2 * (1 - s) / 4 := by nlinarith [sq_nonneg (1 + s)]
  nlinarith

lemma osculatingCubic_mono {fm fmHi f0 f0Hi d0Lo d0 d0Hi fp fpHi s : ℝ}
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1)
    (hfm : fm ≤ fmHi) (hf0 : f0 ≤ f0Hi) (hd0l : d0Lo ≤ d0) (hd0u : d0 ≤ d0Hi) (hfp : fp ≤ fpHi) :
    osculatingCubic fm f0 d0 fp s ≤
      osculatingCubic fmHi f0Hi ((d0Lo + d0Hi) / 2) fpHi s + (d0Hi - d0Lo) / 2 := by
  dsimp only [osculatingCubic]
  have h1 : 0 ≤ s ^ 2 * (1 - s) / 2 := by nlinarith [sq_nonneg s]
  have h2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h3 : 0 ≤ s ^ 2 * (1 + s) / 2 := by nlinarith [sq_nonneg s]
  have habs_s : |s * (1 - s ^ 2)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  have hdiff : |d0 - (d0Lo + d0Hi) / 2| ≤ (d0Hi - d0Lo) / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hprod : s * (1 - s ^ 2) * (d0 - (d0Lo + d0Hi) / 2) ≤ (d0Hi - d0Lo) / 2 := by
    have := le_abs_self (s * (1 - s ^ 2) * (d0 - (d0Lo + d0Hi) / 2))
    rw [abs_mul] at this
    nlinarith [abs_nonneg (s * (1 - s ^ 2)), abs_nonneg (d0 - (d0Lo + d0Hi) / 2)]
  nlinarith

def m11Weight (k a : Fin 4) : ℤ :=
  match k, a with
  | ⟨0, _⟩, _ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => -3
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => -1
  | ⟨2, _⟩, ⟨3, _⟩ => 3
  | ⟨3, _⟩, ⟨0, _⟩ => -3
  | ⟨3, _⟩, ⟨1, _⟩ => 3
  | ⟨3, _⟩, ⟨2, _⟩ => -3
  | ⟨3, _⟩, ⟨3, _⟩ => 3

private lemma m11Weight_eq (k : Fin 4) (s : ℝ) :
    3 * s ^ (k : ℕ) = ∑ a : Fin 4, (m11Weight k a : ℝ) * bernsteinBasis3 a ((s + 1) / 2) := by
  fin_cases k <;>
    simp only [Fin.sum_univ_four, m11Weight, bernsteinBasis3, Int.cast_neg, Int.cast_one, Int.cast_ofNat] <;>
    ring

lemma bern2d_centered_iv_nonneg (cLo cHi c : Fin 4 → Fin 4 → ℝ)
    (hlo : ∀ k l, cLo k l ≤ c k l) (hhi : ∀ k l, c k l ≤ cHi k l)
    (hctrl : ∀ a b : Fin 4, 0 ≤ ∑ k : Fin 4, ∑ l : Fin 4,
      let w : ℤ := m11Weight k a * m11Weight l b
      if 0 ≤ w then (w : ℝ) * cLo k l else (w : ℝ) * cHi k l)
    {s t : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, c k l * s ^ (k : ℕ) * t ^ (l : ℕ) := by
  suffices h9 : 0 ≤ 9 * ∑ k : Fin 4, ∑ l : Fin 4, c k l * s ^ (k : ℕ) * t ^ (l : ℕ) by linarith
  let u : ℝ := (s + 1) / 2
  let v : ℝ := (t + 1) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 := by dsimp [v]; linarith
  have hid : 9 * (∑ k : Fin 4, ∑ l : Fin 4, c k l * s ^ (k : ℕ) * t ^ (l : ℕ)) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ k : Fin 4, ∑ l : Fin 4, ((m11Weight k a * m11Weight l b : ℤ) : ℝ) * c k l) *
          (bernsteinBasis3 a u * bernsteinBasis3 b v) := by
    have hstep : ∀ k l : Fin 4,
        9 * (c k l * s ^ (k : ℕ) * t ^ (l : ℕ)) =
          ∑ a : Fin 4, ∑ b : Fin 4,
            (((m11Weight k a * m11Weight l b : ℤ) : ℝ) * c k l) *
              (bernsteinBasis3 a u * bernsteinBasis3 b v) := fun k l => by
      have hk := m11Weight_eq k s
      have hl := m11Weight_eq l t
      calc 9 * (c k l * s ^ (k : ℕ) * t ^ (l : ℕ))
          = c k l * ((3 * s ^ (k : ℕ)) * (3 * t ^ (l : ℕ))) := by ring
        _ = c k l * ((∑ a : Fin 4, (m11Weight k a : ℝ) * bernsteinBasis3 a u) *
              (∑ b : Fin 4, (m11Weight l b : ℝ) * bernsteinBasis3 b v)) := by rw [hk, hl]
        _ = ∑ a : Fin 4, ∑ b : Fin 4,
              (((m11Weight k a * m11Weight l b : ℤ) : ℝ) * c k l) *
                (bernsteinBasis3 a u * bernsteinBasis3 b v) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hstep]
    have hsw1 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F k l a b) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, F k l a b := fun F => by
      calc (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F k l a b)
          = ∑ k : Fin 4, ∑ a : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4, F k l a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4, F k l a b := Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ k : Fin 4, ∑ b : Fin 4, ∑ l : Fin 4, F k l a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, F k l a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_mul]
  rw [hid]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg ?_ (mul_nonneg (bernsteinBasis3_nonneg a hu0 hu1) (bernsteinBasis3_nonneg b hv0 hv1))
  refine le_trans (hctrl a b) (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_)
  dsimp only
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left (hlo k l) (by exact_mod_cast hw)
  · exact mul_le_mul_of_nonpos_left (hhi k l) (by exact_mod_cast le_of_not_ge hw)

end C47aHardyLittlewoodUB
