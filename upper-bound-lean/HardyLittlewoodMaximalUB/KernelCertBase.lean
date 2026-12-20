module

public import HardyLittlewoodMaximalUB.KernelCertTable
public import HardyLittlewoodMaximalUB.SplineKernel
public import HardyLittlewoodMaximalUB.RadialQuad


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma rpow_neg_taylor3_lower {e s₀ s : ℝ} (he : 0 < e) (hs₀ : 0 < s₀) (hs : 0 < s)
    (hs2 : s < 2 * s₀) :
    s₀ ^ (-e) * (1 - e * ((s - s₀) / s₀) + e * (e + 1) / 2 * ((s - s₀) / s₀) ^ 2 -
        e * (e + 1) * (e + 2) / 6 * ((s - s₀) / s₀) ^ 3) ≤ s ^ (-e) := by
  let δ : ℝ := |s - s₀|
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδlt : δ < s₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpos : ∀ x ∈ Set.Icc (s₀ - δ) (s₀ + δ), 0 < x := fun x hx => by linarith [hx.1, hδlt]
  let f0 : ℝ → ℝ := fun x => x ^ (-e)
  let f1 : ℝ → ℝ := fun x => -e * x ^ (-e - 1)
  let f2 : ℝ → ℝ := fun x => e * (e + 1) * x ^ (-e - 2)
  let f3 : ℝ → ℝ := fun x => -(e * (e + 1) * (e + 2)) * x ^ (-e - 3)
  let f4 : ℝ → ℝ := fun x => e * (e + 1) * (e + 2) * (e + 3) * x ^ (-e - 4)
  have hd01 : ∀ x ∈ Set.Icc (s₀ - δ) (s₀ + δ), HasDerivAt f0 (f1 x) x := fun x hx =>
    ((hasDerivAt_id' x).rpow_const (p := -e) (Or.inl (hpos x hx).ne')).congr_deriv (by dsimp [f1]; ring)
  have hd12 : ∀ x ∈ Set.Icc (s₀ - δ) (s₀ + δ), HasDerivAt f1 (f2 x) x := fun x hx =>
    (((hasDerivAt_id' x).rpow_const (p := -e - 1) (Or.inl (hpos x hx).ne')).const_mul (-e)).congr_deriv
      (by dsimp [f2]; rw [show -e - 1 - 1 = -e - 2 by ring]; ring)
  have hd23 : ∀ x ∈ Set.Icc (s₀ - δ) (s₀ + δ), HasDerivAt f2 (f3 x) x := fun x hx =>
    (((hasDerivAt_id' x).rpow_const (p := -e - 2) (Or.inl (hpos x hx).ne')).const_mul (e * (e + 1))).congr_deriv
      (by dsimp [f3]; rw [show -e - 2 - 1 = -e - 3 by ring]; ring)
  have hd34 : ∀ x ∈ Set.Icc (s₀ - δ) (s₀ + δ), HasDerivAt f3 (f4 x) x := fun x hx =>
    (((hasDerivAt_id' x).rpow_const (p := -e - 3) (Or.inl (hpos x hx).ne')).const_mul
      (-(e * (e + 1) * (e + 2)))).congr_deriv
      (by dsimp [f4]; rw [show -e - 3 - 1 = -e - 4 by ring]; ring)
  let M4 : ℝ := e * (e + 1) * (e + 2) * (e + 3) * (s₀ - δ) ^ (-e - 4)
  have hf4 : ∀ x ∈ Set.Icc (s₀ - δ) (s₀ + δ), 0 ≤ f4 x ∧ f4 x ≤ M4 := fun x hx => by
    have hc : 0 ≤ e * (e + 1) * (e + 2) * (e + 3) := by positivity
    refine ⟨mul_nonneg hc (Real.rpow_nonneg (hpos x hx).le _),
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (by linarith)) hc⟩
  have hmem : s ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by dsimp [δ]; linarith [neg_le_abs (s - s₀)],
    by dsimp [δ]; linarith [le_abs_self (s - s₀)]⟩
  have htb := (taylor4_bounds hδ0 hd01 hd12 hd23 hd34 hf4 s hmem).1
  have h1 : s₀ ^ (-e - 1) = s₀ ^ (-e) / s₀ := by rw [Real.rpow_sub hs₀, Real.rpow_one]
  have h2 : s₀ ^ (-e - 2) = s₀ ^ (-e) / s₀ ^ 2 := by
    rw [Real.rpow_sub hs₀, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s₀ ^ (-e - 3) = s₀ ^ (-e) / s₀ ^ 3 := by
    rw [Real.rpow_sub hs₀, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  dsimp only [f0, f1, f2, f3] at htb
  rw [h1, h2, h3] at htb
  have halg : s₀ ^ (-e) * (1 - e * ((s - s₀) / s₀) + e * (e + 1) / 2 * ((s - s₀) / s₀) ^ 2 -
        e * (e + 1) * (e + 2) / 6 * ((s - s₀) / s₀) ^ 3) =
      s₀ ^ (-e) + -e * (s₀ ^ (-e) / s₀) * (s - s₀) +
        e * (e + 1) * (s₀ ^ (-e) / s₀ ^ 2) / 2 * (s - s₀) ^ 2 +
        -(e * (e + 1) * (e + 2)) * (s₀ ^ (-e) / s₀ ^ 3) / 6 * (s - s₀) ^ 3 +
        0 / 24 * (s - s₀) ^ 4 := by
    field_simp [hs₀.ne']; ring
  linarith

lemma qPoly_nonneg_of_le_half {d : ℝ} (hd : d ≤ 1 / 2) :
    0 ≤ 1 - alphaVal * d + alphaVal * (alphaVal + 1) / 2 * d ^ 2 -
      alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * d ^ 3 := by
  have ha : alphaVal = 47 / 40 := rfl
  rw [ha]
  have h1 : 0 ≤ 1 / 2 - d := sub_nonneg.mpr hd
  have hpoly : 1 - (47 : ℝ) / 40 * d + (47 : ℝ) / 40 * ((47 : ℝ) / 40 + 1) / 2 * d ^ 2 -
        (47 : ℝ) / 40 * ((47 : ℝ) / 40 + 1) * ((47 : ℝ) / 40 + 2) / 6 * d ^ 3 =
      576419 / 1024000 + (1 / 2 - d) * (173101 / 128000 * (d - 113 / 508) ^ 2 + 209967001 / 260096000) := by
    ring
  rw [hpoly]
  positivity

lemma kSpline_local_eq {i j : ℤ} {x y : ℝ}
    (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ i + 1)
    (hy1 : (j : ℝ) ≤ y / hVal) (hy2 : y / hVal ≤ j + 1) :
    kSpline x y =
      ∑ m : Fin 4, ∑ n : Fin 4,
        ((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
          cubicBSplinePiece m (x / hVal - i) * cubicBSplinePiece n (y / hVal - j) := by
  let S : Finset ℤ := Finset.Icc (-160 : ℤ) 160
  let Sx : Finset ℤ := Finset.Icc (i - 1) (i + 2)
  let Sy : Finset ℤ := Finset.Icc (j - 1) (j + 2)
  have hrestrict : ∀ (F : ℤ → ℤ → ℝ),
      (∀ m n, (160 : ℤ) < |m| → F m n = 0) →
      (∀ m n, (160 : ℤ) < |n| → F m n = 0) →
      (∀ m n, m ∉ Sx → F m n = 0) →
      (∀ m n, n ∉ Sy → F m n = 0) →
      (∑ m ∈ S, ∑ n ∈ S, F m n) = ∑ m ∈ Sx, ∑ n ∈ Sy, F m n := by
    intro F hzm hzn hmx hny
    have hinner : ∀ m, (∑ n ∈ S, F m n) = ∑ n ∈ Sy, F m n := fun m => by
      have h1 : (∑ n ∈ S ∩ Sy, F m n) = ∑ n ∈ S, F m n :=
        Finset.sum_subset Finset.inter_subset_left fun n hn1 hn =>
          hny m n (fun h => hn (Finset.mem_inter.mpr ⟨hn1, h⟩))
      have h2 : (∑ n ∈ S ∩ Sy, F m n) = ∑ n ∈ Sy, F m n :=
        Finset.sum_subset Finset.inter_subset_right fun n hn2 hn => by
          have hn1 : n ∉ S := fun h => hn (Finset.mem_inter.mpr ⟨h, hn2⟩)
          exact hzn m n (by dsimp [S] at hn1; rw [Finset.mem_Icc] at hn1; rw [lt_abs]; omega)
      exact h1.symm.trans h2
    simp_rw [hinner]
    have h1 : (∑ m ∈ S ∩ Sx, ∑ n ∈ Sy, F m n) = ∑ m ∈ S, ∑ n ∈ Sy, F m n :=
      Finset.sum_subset Finset.inter_subset_left fun m hm1 hm =>
        Finset.sum_eq_zero fun n _ => hmx m n (fun h => hm (Finset.mem_inter.mpr ⟨hm1, h⟩))
    have h2 : (∑ m ∈ S ∩ Sx, ∑ n ∈ Sy, F m n) = ∑ m ∈ Sx, ∑ n ∈ Sy, F m n :=
      Finset.sum_subset Finset.inter_subset_right fun m hm2 hm =>
        Finset.sum_eq_zero fun n _ => by
          have hm1 : m ∉ S := fun h => hm (Finset.mem_inter.mpr ⟨h, hm2⟩)
          exact hzm m n (by dsimp [S] at hm1; rw [Finset.mem_Icc] at hm1; rw [lt_abs]; omega)
    exact h1.symm.trans h2
  dsimp only [kSpline]
  rw [hrestrict _
    (fun m n hm => by rw [coeffScaled_eq_zero_of_gt (by simpa [nSup] using hm)]; simp)
    (fun m n hn => by rw [coeffScaled_symm, coeffScaled_eq_zero_of_gt (by simpa [nSup] using hn)]; simp)
    (fun m n hm => by rw [bspline1D_eq_zero_of_sub_notMem_Icc hx1 hx2 hm]; simp)
    (fun m n hn => by rw [bspline1D_eq_zero_of_sub_notMem_Icc hy1 hy2 hn]; simp)]
  have hSx : Sx = Finset.image (fun m : Fin 4 => i + (m : ℕ) - 1) Finset.univ := by
    ext k; simp only [Sx, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨(k - i + 1).toNat, by omega⟩, ?_⟩
      dsimp only; rw [Int.toNat_of_nonneg (by omega)]; omega
    · rintro ⟨⟨m, hm⟩, rfl⟩; omega
  have hSy : Sy = Finset.image (fun n : Fin 4 => j + (n : ℕ) - 1) Finset.univ := by
    ext k; simp only [Sy, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨(k - j + 1).toNat, by omega⟩, ?_⟩
      dsimp only; rw [Int.toNat_of_nonneg (by omega)]; omega
    · rintro ⟨⟨n, hn⟩, rfl⟩; omega
  rw [hSx, hSy, Finset.sum_image (fun a _ b _ h => by ext; omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => by ext; omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu0 : 0 ≤ x / hVal - i := sub_nonneg.mpr hx1
  have hu1 : x / hVal - i ≤ 1 := by linarith
  have hv0 : 0 ≤ y / hVal - j := sub_nonneg.mpr hy1
  have hv1 : y / hVal - j ≤ 1 := by linarith
  have hbm : bspline1D (x / hVal - ((i + (m : ℕ) - 1 : ℤ) : ℝ)) = cubicBSplinePiece m (x / hVal - i) := by
    have h := bspline1D_piece_eq (m := m) hu0 hu1
    fin_cases m <;> dsimp only at h ⊢ <;> rw [← h] <;> congr 1 <;> push_cast <;> ring
  have hbn : bspline1D (y / hVal - ((j + (n : ℕ) - 1 : ℤ) : ℝ)) = cubicBSplinePiece n (y / hVal - j) := by
    have h := bspline1D_piece_eq (m := n) hv0 hv1
    fin_cases n <;> dsimp only at h ⊢ <;> rw [← h] <;> congr 1 <;> push_cast <;> ring
  rw [hbm, hbn]

def splineMonoScaled (m : Fin 4) (a w D : ℤ) (k : Fin 4) : ℤ :=
  match m, k with
  | ⟨0, _⟩, ⟨0, _⟩ => (D - a) ^ 3
  | ⟨0, _⟩, ⟨1, _⟩ => -3 * (D - a) ^ 2 * w
  | ⟨0, _⟩, ⟨2, _⟩ => 3 * (D - a) * w ^ 2
  | ⟨0, _⟩, ⟨3, _⟩ => -(w ^ 3)
  | ⟨1, _⟩, ⟨0, _⟩ => 4 * D ^ 3 - 6 * a ^ 2 * D + 3 * a ^ 3
  | ⟨1, _⟩, ⟨1, _⟩ => (-12 * a * D + 9 * a ^ 2) * w
  | ⟨1, _⟩, ⟨2, _⟩ => (-6 * D + 9 * a) * w ^ 2
  | ⟨1, _⟩, ⟨3, _⟩ => 3 * w ^ 3
  | ⟨2, _⟩, ⟨0, _⟩ => D ^ 3 + 3 * a * D ^ 2 + 3 * a ^ 2 * D - 3 * a ^ 3
  | ⟨2, _⟩, ⟨1, _⟩ => (3 * D ^ 2 + 6 * a * D - 9 * a ^ 2) * w
  | ⟨2, _⟩, ⟨2, _⟩ => (3 * D - 9 * a) * w ^ 2
  | ⟨2, _⟩, ⟨3, _⟩ => -3 * w ^ 3
  | ⟨3, _⟩, ⟨0, _⟩ => a ^ 3
  | ⟨3, _⟩, ⟨1, _⟩ => 3 * a ^ 2 * w
  | ⟨3, _⟩, ⟨2, _⟩ => 3 * a * w ^ 2
  | ⟨3, _⟩, ⟨3, _⟩ => w ^ 3

lemma splineMonoScaled_eq (m : Fin 4) (a w D : ℤ) (hD : (D : ℝ) ≠ 0) (s : ℝ) :
    6 * (D : ℝ) ^ 3 * cubicBSplinePiece m (((a : ℝ) + w * s) / D) =
      ∑ k : Fin 4, (splineMonoScaled m a w D k : ℝ) * s ^ (k : ℕ) := by
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases m <;>
    (simp only [Fin.sum_univ_four, splineMonoScaled, cubicBSplinePiece, h0, h1, h2, h3,
      pow_zero, pow_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_ofNat];
     field_simp [hD]; ring)

def m01Weight (k a : Fin 4) : ℤ :=
  match k.1, a.1 with
  | 0, _ => 3
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 2
  | 1, 3 => 3
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 3
  | 3, 3 => 3
  | _, _ => 0

private lemma m01Weight_eq (k : Fin 4) (s : ℝ) :
    3 * s ^ (k : ℕ) = ∑ a : Fin 4, (m01Weight k a : ℝ) * bernsteinBasis3 a s := by
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases k <;>
    simp only [Fin.sum_univ_four, m01Weight, bernsteinBasis3, h0, h1, h2, h3,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat] <;>
    ring

lemma sum4_swap_fin4 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F k l a b) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, F k l a b := by
  calc (∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, F k l a b)
      = ∑ k : Fin 4, ∑ a : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4, F k l a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4, F k l a b := Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ k : Fin 4, ∑ b : Fin 4, ∑ l : Fin 4, F k l a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, F k l a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma bern2d_nonneg_of_controls (M : Fin 4 → Fin 4 → ℤ)
    (hctrl : ∀ a b : Fin 4, 0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, m01Weight k a * m01Weight l b * M k l)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) := by
  suffices h9 : 0 ≤ 9 * ∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) by linarith
  have hid : 9 * (∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        ((∑ k : Fin 4, ∑ l : Fin 4, m01Weight k a * m01Weight l b * M k l : ℤ) : ℝ) *
          (bernsteinBasis3 a s * bernsteinBasis3 b t) := by
    have hstep : ∀ k l : Fin 4,
        9 * ((M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
          ∑ a : Fin 4, ∑ b : Fin 4,
            ((m01Weight k a : ℝ) * (m01Weight l b : ℝ) * (M k l : ℝ)) *
              (bernsteinBasis3 a s * bernsteinBasis3 b t) := fun k l => by
      have hk := m01Weight_eq k s
      have hl := m01Weight_eq l t
      calc 9 * ((M k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ))
          = (M k l : ℝ) * ((3 * s ^ (k : ℕ)) * (3 * t ^ (l : ℕ))) := by ring
        _ = (M k l : ℝ) * ((∑ a : Fin 4, (m01Weight k a : ℝ) * bernsteinBasis3 a s) *
              (∑ b : Fin 4, (m01Weight l b : ℝ) * bernsteinBasis3 b t)) := by rw [hk, hl]
        _ = ∑ a : Fin 4, ∑ b : Fin 4,
              ((m01Weight k a : ℝ) * (m01Weight l b : ℝ) * (M k l : ℝ)) *
                (bernsteinBasis3 a s * bernsteinBasis3 b t) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hstep]
    rw [sum4_swap_fin4]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [hid]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg ?_
    (mul_nonneg (bernsteinBasis3_nonneg a hs0 hs1) (bernsteinBasis3_nonneg b ht0 ht1))
  exact_mod_cast hctrl a b

def triWeight (p q k l : Nat) : ℤ :=
  if k ≤ p && l ≤ q && p + q ≤ 6 then
    (((Nat.factorial (6 - k - l) * Nat.factorial p * Nat.factorial q) /
      (Nat.factorial (p - k) * Nat.factorial (q - l)) : Nat) : ℤ)
  else 0

private lemma triWeight_monomial_id (k l : Fin 4) (u v : ℝ) :
    720 * (u ^ (k : ℕ) * v ^ (l : ℕ)) =
      ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p),
        (triWeight p q k l : ℝ) *
          (((720 / (Nat.factorial p * Nat.factorial q * Nat.factorial (6 - p - q)) : Nat) : ℝ) *
            u ^ p * v ^ q * (1 - u - v) ^ (6 - p - q)) := by
  fin_cases k <;> fin_cases l <;>
    (simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
      show 7 - 1 = 6 by rfl, show 7 - 2 = 5 by rfl, show 7 - 3 = 4 by rfl,
      show 7 - 4 = 3 by rfl, show 7 - 5 = 2 by rfl, show 7 - 6 = 1 by rfl];
     norm_num [triWeight, Nat.factorial]; ring)

lemma triBern6_nonneg_of_controls (M : Fin 4 → Fin 4 → ℤ)
    (hctrl : ∀ p ∈ Finset.range 7, ∀ q ∈ Finset.range (7 - p),
      0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, triWeight p q k l * M k l)
    {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huv : u + v ≤ 1) :
    0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * u ^ (k : ℕ) * v ^ (l : ℕ) := by
  suffices h720 : 0 ≤ 720 * ∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * u ^ (k : ℕ) * v ^ (l : ℕ) by linarith
  let B : Nat → Nat → ℝ := fun p q =>
    ((720 / (Nat.factorial p * Nat.factorial q * Nat.factorial (6 - p - q)) : Nat) : ℝ) *
      u ^ p * v ^ q * (1 - u - v) ^ (6 - p - q)
  have hBnn : ∀ p q, 0 ≤ B p q := fun p q => by
    dsimp only [B]
    have hw : 0 ≤ 1 - u - v := by linarith
    positivity
  have hid : 720 * (∑ k : Fin 4, ∑ l : Fin 4, (M k l : ℝ) * u ^ (k : ℕ) * v ^ (l : ℕ)) =
      ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p),
        ((∑ k : Fin 4, ∑ l : Fin 4, triWeight p q k l * M k l : ℤ) : ℝ) * B p q := by
    have hstep : ∀ k l : Fin 4,
        720 * ((M k l : ℝ) * u ^ (k : ℕ) * v ^ (l : ℕ)) =
          ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p),
            ((triWeight p q k l : ℝ) * (M k l : ℝ)) * B p q := fun k l => by
      calc 720 * ((M k l : ℝ) * u ^ (k : ℕ) * v ^ (l : ℕ))
          = (M k l : ℝ) * (720 * (u ^ (k : ℕ) * v ^ (l : ℕ))) := by ring
        _ = (M k l : ℝ) * ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p),
              (triWeight p q k l : ℝ) * B p q := by rw [triWeight_monomial_id k l u v]
        _ = ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p),
              ((triWeight p q k l : ℝ) * (M k l : ℝ)) * B p q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hstep]
    have hsw : ∀ (G : Fin 4 → Fin 4 → Nat → Nat → ℝ),
        (∑ k : Fin 4, ∑ l : Fin 4, ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p), G k l p q) =
        ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p), ∑ k : Fin 4, ∑ l : Fin 4, G k l p q := fun G => by
      calc (∑ k : Fin 4, ∑ l : Fin 4, ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p), G k l p q)
          = ∑ k : Fin 4, ∑ p ∈ Finset.range 7, ∑ l : Fin 4, ∑ q ∈ Finset.range (7 - p), G k l p q :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p ∈ Finset.range 7, ∑ k : Fin 4, ∑ l : Fin 4, ∑ q ∈ Finset.range (7 - p), G k l p q := Finset.sum_comm
        _ = ∑ p ∈ Finset.range 7, ∑ k : Fin 4, ∑ q ∈ Finset.range (7 - p), ∑ l : Fin 4, G k l p q :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p ∈ Finset.range 7, ∑ q ∈ Finset.range (7 - p), ∑ k : Fin 4, ∑ l : Fin 4, G k l p q :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [hid]
  refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => mul_nonneg ?_ (hBnn p q)
  exact_mod_cast hctrl p hp q hq

end C47aHardyLittlewoodUB
