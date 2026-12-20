module

public import HardyLittlewoodMaximalUB.OperatorSplineRows


@[expose] public section

namespace C47aHardyLittlewoodUB

lemma cbIntIv_sound (i aNum : ℤ) (dw : Nat) (b : Fin 4) :
    let D : ℝ := ((1 <<< (dw + 1) : Nat) : ℝ)
    let mN : ℤ := 2 * (aNum - i * ((1 <<< dw : Nat) : ℤ)) + 1
    let c : Fin 4 → ℝ := fun k => (splineMonoScaled b mN 1 ((1 <<< (dw + 1) : Nat) : ℤ) k : ℝ) / (6 * D ^ 3)
    (∀ k : Fin 4, ((cbIntIv i aNum dw b k).1 : ℝ) / opScale ≤ c k ∧
        c k ≤ ((cbIntIv i aNum dw b k).2 : ℝ) / opScale) ∧
    ∀ t : ℝ, cubicBSplinePiece b (((mN : ℝ) + t) / D) = ∑ k : Fin 4, c k * t ^ (k : ℕ) := by
  have hDpos : (0 : ℤ) < ((1 <<< (dw + 1) : Nat) : ℤ) := by
    rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hDR : (0 : ℝ) < ((1 <<< (dw + 1) : Nat) : ℝ) := by exact_mod_cast hDpos
  have hden_pos : (0 : ℤ) < 6 * ((1 <<< (dw + 1) : Nat) : ℤ) * ((1 <<< (dw + 1) : Nat) : ℤ) * ((1 <<< (dw + 1) : Nat) : ℤ) := by
    positivity
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  constructor
  · intro k
    unfold cbIntIv; dsimp only
    set D : ℤ := ((1 <<< (dw + 1) : Nat) : ℤ)
    set mN : ℤ := 2 * (aNum - i * ((1 <<< dw : Nat) : ℤ)) + 1
    set v : ℤ := splineMonoScaled b mN 1 D k * (opScale : ℤ)
    have hval : (v : ℝ) / ((6 * D * D * D : ℤ) : ℝ) / opScale =
        (splineMonoScaled b mN 1 D k : ℝ) / (6 * (D : ℝ) ^ 3) := by
      dsimp [v]; push_cast; field_simp [hsc.ne', hDR.ne']
    constructor
    · exact le_trans (div_le_div_of_nonneg_right (int_ediv_le_real v (6 * D * D * D) hden_pos) hsc.le) (le_of_eq hval)
    · exact le_trans (le_of_eq hval.symm) (div_le_div_of_nonneg_right (real_le_neg_int_ediv v (6 * D * D * D) hden_pos) hsc.le)
  · intro t
    dsimp only
    have h := splineMonoScaled_eq b (2 * (aNum - i * ((1 <<< dw : Nat) : ℤ)) + 1) 1 ((1 <<< (dw + 1) : Nat) : ℤ) hDR.ne' t
    simp only [Int.cast_one, one_mul, Int.cast_natCast] at h
    have h6D : (0 : ℝ) < (6 : ℝ) * ((1 <<< (dw + 1) : Nat) : ℝ) ^ 3 := by positivity
    rw [← mul_right_inj' h6D.ne', Finset.mul_sum, h]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [h6D.ne']

lemma buildSplineNet_sound {i j ax ay : ℤ} {dwx dwy : Nat} {vx vy : Row4Iv}
    (hx_in : i * ((1 <<< dwx : Nat) : ℤ) ≤ ax ∧ ax + 1 ≤ (i + 1) * ((1 <<< dwx : Nat) : ℤ))
    (hy_in : j * ((1 <<< dwy : Nat) : ℤ) ≤ ay ∧ ay + 1 ≤ (j + 1) * ((1 <<< dwy : Nat) : ℤ))
    (hvx : Row4Valid j ax dwx vx) (hvy : Row4Valid i ay dwy vy) :
    ∃ C : Fin 4 → Fin 4 → ℝ,
      (∀ k l : Fin 4,
        ((buildSplineNetEntry i j ax dwx ay dwy vx vy k l).1 : ℝ) / opScale ≤ C k l ∧
        C k l ≤ ((buildSplineNetEntry i j ax dwx ay dwy vx vy k l).2 : ℝ) / opScale) ∧
      ∀ {s t : ℝ}, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 →
        let u : ℝ := ((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)
        let v : ℝ := ((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)
        ∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ) ≤
          aOp (fun a => kSpline a.1 a.2) (u * hVal) (v * hVal) := by
  choose qx hqx_iv hqx_le using hvx
  choose qy hqy_iv hqy_le using hvy
  let Dx : ℝ := ((1 <<< (dwx + 1) : Nat) : ℝ)
  let Dy : ℝ := ((1 <<< (dwy + 1) : Nat) : ℝ)
  let mNx : ℤ := 2 * (ax - i * ((1 <<< dwx : Nat) : ℤ)) + 1
  let mNy : ℤ := 2 * (ay - j * ((1 <<< dwy : Nat) : ℤ)) + 1
  let bx : Fin 4 → Fin 4 → ℝ := fun b k =>
    (splineMonoScaled b mNx 1 ((1 <<< (dwx + 1) : Nat) : ℤ) k : ℝ) / (6 * Dx ^ 3)
  let by_ : Fin 4 → Fin 4 → ℝ := fun b l =>
    (splineMonoScaled b mNy 1 ((1 <<< (dwy + 1) : Nat) : ℤ) l : ℝ) / (6 * Dy ^ 3)
  let fac : ℝ := 2 * hVal ^ (-alphaVal) / (alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal))
  let C : Fin 4 → Fin 4 → ℝ := fun k l =>
    fac / (4 * opScale) * ∑ b : Fin 4, (qx b k * by_ b l + qy b l * bx b k)
  have hsc : (0 : ℝ) < opScale := by dsimp [opScale]; positivity
  have hfsc : (0 : ℝ) < facSplScale := by dsimp [facSplScale]; positivity
  have hdiv : (0 : ℤ) < divSpl := by dsimp [divSpl, opScale, facSplScale]; positivity
  refine ⟨C, fun k l => ?_, ?_⟩
  · have hstep_iv : ∀ b : Fin 4,
        let vxB := row4Get vx b; let vyB := row4Get vy b
        let byB := cbIntIv j ay dwy b l; let bxB := cbIntIv i ax dwx b k
        let (p1Lo, p1Hi) := ivMul (cubicGet vxB.1 k) (cubicGet vxB.2 k) byB.1 byB.2 1
        let (p2Lo, p2Hi) := ivMul (cubicGet vyB.1 l) (cubicGet vyB.2 l) bxB.1 bxB.2 1
        ((p1Lo + p2Lo : ℤ) : ℝ) ≤ (qx b k * by_ b l + qy b l * bx b k) * opScale ∧
        (qx b k * by_ b l + qy b l * bx b k) * opScale ≤ ((p1Hi + p2Hi : ℤ) : ℝ) := fun b => by
      dsimp only
      have hbx := (cbIntIv_sound i ax dwx b).1 k
      have hby := (cbIntIv_sound j ay dwy b).1 l
      have hm1 := ivMul_sound (by norm_num : (0 : ℤ) < 1) (hqx_iv b k).1 (hqx_iv b k).2
        ((div_le_iff₀ hsc).mp hby.1) ((le_div_iff₀ hsc).mp hby.2)
      have hm2 := ivMul_sound (by norm_num : (0 : ℤ) < 1) (hqy_iv b l).1 (hqy_iv b l).2
        ((div_le_iff₀ hsc).mp hbx.1) ((le_div_iff₀ hsc).mp hbx.2)
      simp only [Int.cast_one, div_one] at hm1 hm2
      have hmul_eq : (qx b k * by_ b l + qy b l * bx b k) * opScale =
          qx b k * (by_ b l * opScale) + qy b l * (bx b k * opScale) := by ring
      rw [hmul_eq]; push_cast
      exact ⟨add_le_add hm1.1 hm2.1, add_le_add hm1.2 hm2.2⟩
    obtain ⟨hfLo, hfHi⟩ := facSpl_real_bounds
    have hs0 := hstep_iv 0; have hs1 := hstep_iv 1; have hs2 := hstep_iv 2; have hs3 := hstep_iv 3
    dsimp only at hs0 hs1 hs2 hs3
    have hsum_lo : (((buildSplineNetEntry i j ax dwx ay dwy vx vy k l).1 : ℤ) : ℝ) / opScale ≤ C k l ∧
        C k l ≤ (((buildSplineNetEntry i j ax dwx ay dwy vx vy k l).2 : ℤ) : ℝ) / opScale := by
      unfold buildSplineNetEntry; dsimp only
      set S : ℝ := (∑ b : Fin 4, (qx b k * by_ b l + qy b l * bx b k)) * opScale
      have hS_lo : (((ivMul (cubicGet (row4Get vx 0).1 k) (cubicGet (row4Get vx 0).2 k) (cbIntIv j ay dwy 0 l).1 (cbIntIv j ay dwy 0 l).2 1).1 +
          (ivMul (cubicGet (row4Get vy 0).1 l) (cubicGet (row4Get vy 0).2 l) (cbIntIv i ax dwx 0 k).1 (cbIntIv i ax dwx 0 k).2 1).1 +
          ((ivMul (cubicGet (row4Get vx 1).1 k) (cubicGet (row4Get vx 1).2 k) (cbIntIv j ay dwy 1 l).1 (cbIntIv j ay dwy 1 l).2 1).1 +
          (ivMul (cubicGet (row4Get vy 1).1 l) (cubicGet (row4Get vy 1).2 l) (cbIntIv i ax dwx 1 k).1 (cbIntIv i ax dwx 1 k).2 1).1) +
          ((ivMul (cubicGet (row4Get vx 2).1 k) (cubicGet (row4Get vx 2).2 k) (cbIntIv j ay dwy 2 l).1 (cbIntIv j ay dwy 2 l).2 1).1 +
          (ivMul (cubicGet (row4Get vy 2).1 l) (cubicGet (row4Get vy 2).2 l) (cbIntIv i ax dwx 2 k).1 (cbIntIv i ax dwx 2 k).2 1).1) +
          ((ivMul (cubicGet (row4Get vx 3).1 k) (cubicGet (row4Get vx 3).2 k) (cbIntIv j ay dwy 3 l).1 (cbIntIv j ay dwy 3 l).2 1).1 +
          (ivMul (cubicGet (row4Get vy 3).1 l) (cubicGet (row4Get vy 3).2 l) (cbIntIv i ax dwx 3 k).1 (cbIntIv i ax dwx 3 k).2 1).1) : ℤ) : ℝ) ≤ S := by
        dsimp only [S]; rw [Fin.sum_univ_four, add_mul, add_mul, add_mul]
        push_cast at hs0 hs1 hs2 hs3 ⊢; linarith [hs0.1, hs1.1, hs2.1, hs3.1]
      have hS_hi : S ≤ (((ivMul (cubicGet (row4Get vx 0).1 k) (cubicGet (row4Get vx 0).2 k) (cbIntIv j ay dwy 0 l).1 (cbIntIv j ay dwy 0 l).2 1).2 +
          (ivMul (cubicGet (row4Get vy 0).1 l) (cubicGet (row4Get vy 0).2 l) (cbIntIv i ax dwx 0 k).1 (cbIntIv i ax dwx 0 k).2 1).2 +
          ((ivMul (cubicGet (row4Get vx 1).1 k) (cubicGet (row4Get vx 1).2 k) (cbIntIv j ay dwy 1 l).1 (cbIntIv j ay dwy 1 l).2 1).2 +
          (ivMul (cubicGet (row4Get vy 1).1 l) (cubicGet (row4Get vy 1).2 l) (cbIntIv i ax dwx 1 k).1 (cbIntIv i ax dwx 1 k).2 1).2) +
          ((ivMul (cubicGet (row4Get vx 2).1 k) (cubicGet (row4Get vx 2).2 k) (cbIntIv j ay dwy 2 l).1 (cbIntIv j ay dwy 2 l).2 1).2 +
          (ivMul (cubicGet (row4Get vy 2).1 l) (cubicGet (row4Get vy 2).2 l) (cbIntIv i ax dwx 2 k).1 (cbIntIv i ax dwx 2 k).2 1).2) +
          ((ivMul (cubicGet (row4Get vx 3).1 k) (cubicGet (row4Get vx 3).2 k) (cbIntIv j ay dwy 3 l).1 (cbIntIv j ay dwy 3 l).2 1).2 +
          (ivMul (cubicGet (row4Get vy 3).1 l) (cubicGet (row4Get vy 3).2 l) (cbIntIv i ax dwx 3 k).1 (cbIntIv i ax dwx 3 k).2 1).2) : ℤ) : ℝ) := by
        dsimp only [S]; rw [Fin.sum_univ_four, add_mul, add_mul, add_mul]
        push_cast at hs0 hs1 hs2 hs3 ⊢; linarith [hs0.2, hs1.2, hs2.2, hs3.2]
      have hmul := ivMul_sound (bLo := (facSplLo : ℤ)) (bHi := (facSplHi : ℤ)) (b := fac * facSplScale) hdiv hS_lo hS_hi
        (by rw [Int.cast_natCast]; exact (div_le_iff₀ hfsc).mp hfLo)
        (by rw [Int.cast_natCast]; exact (le_div_iff₀ hfsc).mp hfHi)
      have hC_eq : S * (fac * facSplScale) / (divSpl : ℝ) / opScale = C k l := by
        dsimp only [S, C, divSpl]; push_cast; field_simp [hsc.ne', hfsc.ne']
      constructor
      · exact (div_le_div_of_nonneg_right hmul.1 hsc.le).trans_eq hC_eq
      · exact hC_eq.symm.trans_le (div_le_div_of_nonneg_right hmul.2 hsc.le)
    exact hsum_lo
  · intro s t hs1 hs2 ht1 ht2
    dsimp only
    set u : ℝ := ((2 * ax + 1 : ℤ) : ℝ) / Dx + s / Dx
    set v : ℝ := ((2 * ay + 1 : ℤ) : ℝ) / Dy + t / Dy
    have hDx_pos : 0 < Dx := by dsimp [Dx]; rw [Nat.shiftLeft_eq, one_mul]; positivity
    have hDy_pos : 0 < Dy := by dsimp [Dy]; rw [Nat.shiftLeft_eq, one_mul]; positivity
    have hDx_eq : Dx = (2 : ℝ) * ((1 <<< dwx : Nat) : ℝ) := by
      dsimp only [Dx]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ']; push_cast; ring
    have hDy_eq : Dy = (2 : ℝ) * ((1 <<< dwy : Nat) : ℝ) := by
      dsimp only [Dy]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ']; push_cast; ring
    have hu_sh : u - (i : ℝ) = ((mNx : ℝ) + s) / Dx := by
      rw [eq_div_iff hDx_pos.ne']
      have hu_mul : u * Dx = ((2 * ax + 1 : ℤ) : ℝ) + s := by
        show (((2 * ax + 1 : ℤ) : ℝ) / Dx + s / Dx) * Dx = _
        rw [add_mul, div_mul_cancel₀ _ hDx_pos.ne', div_mul_cancel₀ _ hDx_pos.ne']
      rw [sub_mul, hu_mul, hDx_eq]
      show ((2 * ax + 1 : ℤ) : ℝ) + s - (i : ℝ) * ((2 : ℝ) * ((1 <<< dwx : Nat) : ℝ)) =
        ((2 * (ax - i * ((1 <<< dwx : Nat) : ℤ)) + 1 : ℤ) : ℝ) + s
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Nat.cast_ofNat]; ring
    have hv_sh : v - (j : ℝ) = ((mNy : ℝ) + t) / Dy := by
      rw [eq_div_iff hDy_pos.ne']
      have hv_mul : v * Dy = ((2 * ay + 1 : ℤ) : ℝ) + t := by
        show (((2 * ay + 1 : ℤ) : ℝ) / Dy + t / Dy) * Dy = _
        rw [add_mul, div_mul_cancel₀ _ hDy_pos.ne', div_mul_cancel₀ _ hDy_pos.ne']
      rw [sub_mul, hv_mul, hDy_eq]
      show ((2 * ay + 1 : ℤ) : ℝ) + t - (j : ℝ) * ((2 : ℝ) * ((1 <<< dwy : Nat) : ℝ)) =
        ((2 * (ay - j * ((1 <<< dwy : Nat) : ℤ)) + 1 : ℤ) : ℝ) + t
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast, Nat.cast_ofNat]; ring
    have hu1 : (i : ℝ) ≤ u := by
      have hm : (1 : ℤ) ≤ mNx := by dsimp only [mNx]; have := hx_in.1; omega
      have hmR : (1 : ℝ) ≤ (mNx : ℝ) := by exact_mod_cast hm
      rw [← sub_nonneg, hu_sh]; exact div_nonneg (by linarith) hDx_pos.le
    have hu2 : u ≤ (i : ℝ) + 1 := by
      have hsh : ((1 <<< (dwx + 1) : Nat) : ℤ) = 2 * ((1 <<< dwx : Nat) : ℤ) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ']; push_cast; ring
      have hmul : (i + 1) * ((1 <<< dwx : Nat) : ℤ) = i * ((1 <<< dwx : Nat) : ℤ) + ((1 <<< dwx : Nat) : ℤ) := by ring
      have hm : mNx + 1 ≤ ((1 <<< (dwx + 1) : Nat) : ℤ) := by dsimp only [mNx]; have := hx_in.2; omega
      have hmR : (mNx : ℝ) + 1 ≤ Dx := by
        have h' : ((mNx + 1 : ℤ) : ℝ) ≤ (((1 <<< (dwx + 1) : Nat) : ℤ) : ℝ) := Int.cast_le.mpr hm
        simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast] using h'
      have : u - (i : ℝ) ≤ 1 := by rw [hu_sh, div_le_one hDx_pos]; linarith
      linarith
    have hv1 : (j : ℝ) ≤ v := by
      have hm : (1 : ℤ) ≤ mNy := by dsimp only [mNy]; have := hy_in.1; omega
      have hmR : (1 : ℝ) ≤ (mNy : ℝ) := by exact_mod_cast hm
      rw [← sub_nonneg, hv_sh]; exact div_nonneg (by linarith) hDy_pos.le
    have hv2 : v ≤ (j : ℝ) + 1 := by
      have hsh : ((1 <<< (dwy + 1) : Nat) : ℤ) = 2 * ((1 <<< dwy : Nat) : ℤ) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ']; push_cast; ring
      have hmul : (j + 1) * ((1 <<< dwy : Nat) : ℤ) = j * ((1 <<< dwy : Nat) : ℤ) + ((1 <<< dwy : Nat) : ℤ) := by ring
      have hm : mNy + 1 ≤ ((1 <<< (dwy + 1) : Nat) : ℤ) := by dsimp only [mNy]; have := hy_in.2; omega
      have hmR : (mNy : ℝ) + 1 ≤ Dy := by
        have h' : ((mNy + 1 : ℤ) : ℝ) ≤ (((1 <<< (dwy + 1) : Nat) : ℤ) : ℝ) := Int.cast_le.mpr hm
        simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast] using h'
      have : v - (j : ℝ) ≤ 1 := by rw [hv_sh, div_le_one hDy_pos]; linarith
      linarith
    have hfac_pos : 0 < fac := by
      obtain ⟨hfLo, _⟩ := facSpl_real_bounds
      have : (0 : ℝ) < (facSplLo : ℝ) / facSplScale := by dsimp [facSplLo, facSplScale]; positivity
      exact lt_of_lt_of_le this hfLo
    rw [aOp_kSpline_eq, hxOp_kSpline_local (j := j) (by rw [mul_div_cancel_right₀ _ hVal_pos.ne']; exact hv1)
      (by rw [mul_div_cancel_right₀ _ hVal_pos.ne']; exact hv2),
      hxOp_kSpline_local (j := i) (by rw [mul_div_cancel_right₀ _ hVal_pos.ne']; exact hu1)
      (by rw [mul_div_cancel_right₀ _ hVal_pos.ne']; exact hu2)]
    simp only [mul_div_cancel_right₀ _ hVal_pos.ne']
    have hreidx : ∀ (j0 : ℤ) (w : ℝ) (F : ℤ → ℝ),
        (∑ n ∈ Finset.Icc (j0 - 1) (j0 + 2), bspline1D (w - n) * F n) =
        ∑ b : Fin 4, bspline1D (w - (j0 + (b : ℕ) - 1 : ℤ)) * F (j0 + (b : ℕ) - 1) := fun j0 w F => by
      have hS : Finset.Icc (j0 - 1) (j0 + 2) = Finset.image (fun b : Fin 4 => j0 + (b : ℕ) - 1) Finset.univ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨h1, h2⟩; refine ⟨⟨(k - j0 + 1).toNat, by omega⟩, ?_⟩
          dsimp only; rw [Int.toNat_of_nonneg (by omega)]; omega
        · rintro ⟨⟨b, hb⟩, rfl⟩; omega
      rw [hS, Finset.sum_image (fun a _ b _ h => by ext; omega)]
    rw [hreidx j v, hreidx i u]
    have hpoly_eq : (∑ k : Fin 4, ∑ l : Fin 4, C k l * s ^ (k : ℕ) * t ^ (l : ℕ)) =
        fac * ∑ b : Fin 4,
          (cubicBSplinePiece b (v - j) * ((∑ k : Fin 4, qx b k * s ^ (k : ℕ)) / (4 * opScale)) +
           cubicBSplinePiece b (u - i) * ((∑ l : Fin 4, qy b l * t ^ (l : ℕ)) / (4 * opScale))) := by
      have hbx_eq : ∀ b : Fin 4, cubicBSplinePiece b (u - i) = ∑ k : Fin 4, bx b k * s ^ (k : ℕ) := fun b => by
        rw [hu_sh]; exact (cbIntIv_sound i ax dwx b).2 s
      have hby_eq : ∀ b : Fin 4, cubicBSplinePiece b (v - j) = ∑ l : Fin 4, by_ b l * t ^ (l : ℕ) := fun b => by
        rw [hv_sh]; exact (cbIntIv_sound j ay dwy b).2 t
      simp_rw [hbx_eq, hby_eq]
      dsimp only [C]
      have hswap : (∑ k : Fin 4, ∑ l : Fin 4,
            (fac / (4 * opScale) * ∑ b : Fin 4, (qx b k * by_ b l + qy b l * bx b k)) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
          fac * ∑ b : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            ((by_ b l * t ^ (l : ℕ)) * (qx b k * s ^ (k : ℕ) / (4 * opScale)) +
             (bx b k * s ^ (k : ℕ)) * (qy b l * t ^ (l : ℕ) / (4 * opScale))) := by
        have hstep : ∀ k l : Fin 4,
            (fac / (4 * opScale) * ∑ b : Fin 4, (qx b k * by_ b l + qy b l * bx b k)) * s ^ (k : ℕ) * t ^ (l : ℕ) =
            ∑ b : Fin 4, fac * ((by_ b l * t ^ (l : ℕ)) * (qx b k * s ^ (k : ℕ) / (4 * opScale)) +
              (bx b k * s ^ (k : ℕ)) * (qy b l * t ^ (l : ℕ) / (4 * opScale))) := fun k l => by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hstep]
        rw [Finset.mul_sum]
        conv_rhs => arg 2; ext b; rw [Finset.mul_sum]; arg 2; ext k; rw [Finset.mul_sum]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap]; congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul_sum, Finset.sum_mul_sum]
      conv_lhs => arg 2; ext k; rw [Finset.sum_add_distrib]
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    rw [hpoly_eq]
    have hfac_rhs : 2 * ((∑ b : Fin 4, bspline1D (v - (j + (b : ℕ) - 1 : ℤ)) *
          (hVal ^ (-alphaVal) / (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
            ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (j + (b : ℕ) - 1) k : ℝ) * |u - k| ^ (3 - alphaVal))) +
          (∑ b : Fin 4, bspline1D (u - (i + (b : ℕ) - 1 : ℤ)) *
          (hVal ^ (-alphaVal) / (coeffDen * alphaVal * (alphaVal - 1) * (2 - alphaVal) * (3 - alphaVal)) *
            ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (i + (b : ℕ) - 1) k : ℝ) * |v - k| ^ (3 - alphaVal)))) =
        fac * ∑ b : Fin 4,
          (cubicBSplinePiece b (v - j) * ((1 / (coeffDen : ℝ)) *
            ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (j + (b : ℕ) - 1) k : ℝ) * |u - k| ^ (3 - alphaVal)) +
           cubicBSplinePiece b (u - i) * ((1 / (coeffDen : ℝ)) *
            ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (i + (b : ℕ) - 1) k : ℝ) * |v - k| ^ (3 - alphaVal))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbv : bspline1D (v - (j + (b : ℕ) - 1 : ℤ)) = cubicBSplinePiece b (v - j) := by
        have h := bspline1D_piece_eq (m := b) (sub_nonneg.mpr hv1) (by linarith)
        fin_cases b <;> dsimp only at h ⊢ <;> rw [← h] <;> congr 1 <;> push_cast <;> ring
      have hbu : bspline1D (u - (i + (b : ℕ) - 1 : ℤ)) = cubicBSplinePiece b (u - i) := by
        have h := bspline1D_piece_eq (m := b) (sub_nonneg.mpr hu1) (by linarith)
        fin_cases b <;> dsimp only at h ⊢ <;> rw [← h] <;> congr 1 <;> push_cast <;> ring
      rw [hbv, hbu]; dsimp only [fac]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hfac_rhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hfac_pos.le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hqx_le b hs1 hs2) (cubicBSplinePiece_nonneg b (sub_nonneg.mpr hv1) (by linarith)))
      (mul_le_mul_of_nonneg_left (hqy_le b ht1 ht2) (cubicBSplinePiece_nonneg b (sub_nonneg.mpr hu1) (by linarith)))

end C47aHardyLittlewoodUB
