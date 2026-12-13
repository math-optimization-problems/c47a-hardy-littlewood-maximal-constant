module

public import HardyLittlewoodMaximalUB.KernelCertBase


@[expose] public section

namespace C47aHardyLittlewoodUB

def sum4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3

lemma sum4_eq_sum (f : Fin 4 → ℤ) : sum4 f = ∑ k : Fin 4, f k := by
  simp only [sum4, Fin.sum_univ_four]

def splineNetInt (i j ax wx Dx ay wy Dy : ℤ) (k l : Fin 4) : ℤ :=
  sum4 fun m => sum4 fun n =>
    coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) *
      splineMonoScaled m ax wx Dx k * splineMonoScaled n ay wy Dy l

lemma splineNetInt_eq_sum (i j ax wx Dx ay wy Dy : ℤ) (k l : Fin 4) :
    splineNetInt i j ax wx Dx ay wy Dy k l =
      ∑ m : Fin 4, ∑ n : Fin 4,
        coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) *
          splineMonoScaled m ax wx Dx k * splineMonoScaled n ay wy Dy l := by
  simp only [splineNetInt, sum4_eq_sum]

def qTaylorNetInt (A B C E : ℤ) (k l : Fin 4) : ℤ :=
  match k.1, l.1 with
  | 0, 0 => 384000 * E ^ 3 - 451200 * E ^ 2 * A + 490680 * E * A ^ 2 - 519303 * A ^ 3
  | 1, 0 => -451200 * E ^ 2 * B + 981360 * E * A * B - 1557909 * A ^ 2 * B
  | 0, 1 => -451200 * E ^ 2 * C + 981360 * E * A * C - 1557909 * A ^ 2 * C
  | 2, 0 => 490680 * E * B ^ 2 - 1557909 * A * B ^ 2
  | 1, 1 => 981360 * E * B * C - 3115818 * A * B * C
  | 0, 2 => 490680 * E * C ^ 2 - 1557909 * A * C ^ 2
  | 3, 0 => -519303 * B ^ 3
  | 2, 1 => -1557909 * B ^ 2 * C
  | 1, 2 => -1557909 * B * C ^ 2
  | 0, 3 => -519303 * C ^ 3
  | _, _ => 0

lemma qTaylorNetInt_eq (A B C E : ℤ) (hE : (E : ℝ) ≠ 0) (s t : ℝ) :
    384000 * (E : ℝ) ^ 3 *
      (1 - alphaVal * (((A : ℝ) + B * s + C * t) / E) +
        alphaVal * (alphaVal + 1) / 2 * (((A : ℝ) + B * s + C * t) / E) ^ 2 -
        alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * (((A : ℝ) + B * s + C * t) / E) ^ 3) =
      ∑ k : Fin 4, ∑ l : Fin 4, (qTaylorNetInt A B C E k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) := by
  have ha : alphaVal = 47 / 40 := rfl
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [ha]
  simp only [Fin.sum_univ_four, qTaylorNetInt, h0, h1, h2, h3, pow_zero, pow_one,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
  field_simp [hE]; ring

lemma combined_poly_sum_eq (spl qt : Fin 4 → Fin 4 → ℤ) (cS cQ cK : ℤ) (s t : ℝ) :
    (∑ k : Fin 4, ∑ l : Fin 4,
      ((if k == 0 && l == 0 then spl k l * cS + cQ * qt k l - cK else spl k l * cS + cQ * qt k l : ℤ) : ℝ) *
        s ^ (k : ℕ) * t ^ (l : ℕ)) =
      (cS : ℝ) * (∑ k : Fin 4, ∑ l : Fin 4, (spl k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) +
      (cQ : ℝ) * (∑ k : Fin 4, ∑ l : Fin 4, (qt k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) -
      (cK : ℝ) := by
  have hpt : ∀ k l : Fin 4,
      ((if k == 0 && l == 0 then spl k l * cS + cQ * qt k l - cK else spl k l * cS + cQ * qt k l : ℤ) : ℝ) *
        s ^ (k : ℕ) * t ^ (l : ℕ) =
      ((cS : ℝ) * ((spl k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) +
       (cQ : ℝ) * ((qt k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ))) -
      (if k = 0 ∧ l = 0 then (cK : ℝ) else 0) := fun k l => by
    by_cases h0 : k = 0 ∧ l = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Fin.val_zero, pow_zero, mul_one, and_self]
      push_cast; ring
    · have hb : (k == 0 && l == 0) = false := by
        by_cases hk : k = 0
        · have hl : l ≠ 0 := fun h => h0 ⟨hk, h⟩
          simp [hk, hl]
        · simp [hk]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ite_eq_right h0]
      push_cast; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK : (∑ k : Fin 4, ∑ l : Fin 4, if k = 0 ∧ l = 0 then (cK : ℝ) else 0) = (cK : ℝ) := by
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hk]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hK]

def combinedNetInt (i j ax wx Dx ay wy Dy : ℤ) (m₀ : Nat) (target : ℤ) (k l : Fin 4) : ℤ :=
  let E : ℤ := (m₀ : ℤ) * Dx * Dy
  let A : ℤ := 2 * ((i + j) * Dx * Dy + ax * Dy + ay * Dx) - E
  let B : ℤ := 2 * wx * Dy
  let C : ℤ := 2 * wy * Dx
  let scSpl : ℤ := (pScale : ℤ) * 384000 * E ^ 3
  let scRad : ℤ := 36 * Dx ^ 3 * Dy ^ 3
  let base : ℤ := splineNetInt i j ax wx Dx ay wy Dy k l * scSpl +
    scRad * (cRadNum : ℤ) * (pLoVal m₀ : ℤ) * qTaylorNetInt A B C E k l
  if k == 0 && l == 0 then
    base - scRad * ((cRadNum : ℤ) * (rCutHi : ℤ) + target * (coeffDen : ℤ) * (pScale : ℤ)) *
      384000 * E ^ 3
  else base

def bern1D (a : Nat) (v0 v1 v2 v3 : ℤ) : ℤ :=
  match a with
  | 0 => 3 * v0
  | 1 => 3 * v0 + v1
  | 2 => 3 * v0 + 2 * v1 + v2
  | _ => 3 * (v0 + v1 + v2 + v3)

def bern2dCheck (M : Fin 4 → Fin 4 → ℤ) : Bool :=
  allRange (fun a =>
    let r0 := bern1D a (M 0 0) (M 1 0) (M 2 0) (M 3 0)
    let r1 := bern1D a (M 0 1) (M 1 1) (M 2 1) (M 3 1)
    let r2 := bern1D a (M 0 2) (M 1 2) (M 2 2) (M 3 2)
    let r3 := bern1D a (M 0 3) (M 1 3) (M 2 3) (M 3 3)
    decide (0 ≤ 3 * r0 ∧ 0 ≤ 3 * r0 + r1 ∧ 0 ≤ 3 * r0 + 2 * r1 + r2 ∧
      0 ≤ 3 * (r0 + r1 + r2 + r3))) 3 0 4

lemma bern2dCheck_spec (M : Fin 4 → Fin 4 → ℤ) (h : bern2dCheck M = true) (a b : Fin 4) :
    0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, m01Weight k a * m01Weight l b * M k l := by
  have ha := of_decide_eq_true (allRange_spec _ 2 0 4 (by norm_num) h a.1 (Nat.zero_le _) a.2)
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases a <;> fin_cases b <;>
    (simp only [Fin.sum_univ_four, m01Weight, bern1D, h0, h1, h2, h3] at ha ⊢; omega)

def triBern6Check (M : Fin 4 → Fin 4 → ℤ) : Bool :=
  allRange (fun p => allRange (fun q =>
    decide (0 ≤ sum4 fun k => sum4 fun l => triWeight p q k l * M k l)) 4 0 (7 - p)) 4 0 7

lemma triBern6Check_spec (M : Fin 4 → Fin 4 → ℤ) (h : triBern6Check M = true)
    (p : Nat) (hp : p ∈ Finset.range 7) (q : Nat) (hq : q ∈ Finset.range (7 - p)) :
    0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, triWeight p q k l * M k l := by
  rw [Finset.mem_range] at hp hq
  have h1 := allRange_spec _ 3 0 7 (by norm_num) h p (Nat.zero_le _) (by omega)
  have h2 := allRange_spec _ 3 0 (7 - p) (by omega) h1 q (Nat.zero_le _) (by omega)
  have h3 := of_decide_eq_true h2
  simpa only [sum4_eq_sum] using h3

def checkSqWithM0 (i j ax wx Dx ay wy Dy : ℤ) (m₀ : Nat) (target : ℤ) : Bool :=
  let E : ℤ := (m₀ : ℤ) * Dx * Dy
  let A : ℤ := 2 * ((i + j) * Dx * Dy + ax * Dy + ay * Dx) - E
  let B : ℤ := 2 * wx * Dy
  let C : ℤ := 2 * wy * Dx
  decide (1 ≤ m₀ ∧ m₀ ≤ 211 ∧ 2 * (A + B + C) ≤ E) &&
    bern2dCheck (combinedNetInt i j ax wx Dx ay wy Dy m₀ target)

private lemma checkSqWithM0_finish {Dx Dy E pL target : ℝ} {ks kr Q : ℝ}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hE : 0 < E)
    (hkr : (pL / pScale) * Q - (rCutHi : ℝ) / pScale ≤ kr)
    (hpoly : 0 ≤ (pScale : ℝ) * 384000 * E ^ 3 * (36 * (coeffDen : ℝ) * Dx ^ 3 * Dy ^ 3 * ks) +
        36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℝ) * pL * (384000 * E ^ 3 * Q) -
        36 * Dx ^ 3 * Dy ^ 3 * ((cRadNum : ℝ) * (rCutHi : ℝ) + target * (coeffDen : ℝ) * (pScale : ℝ)) *
          384000 * E ^ 3) :
    target ≤ ks + ((cRadNum : ℝ) / coeffDen) * kr := by
  let Dtot : ℝ := 36 * (coeffDen : ℝ) * Dx ^ 3 * Dy ^ 3 * (pScale : ℝ) * 384000 * E ^ 3
  have hDtot : 0 < Dtot := by dsimp [Dtot, coeffDen, pScale]; positivity
  have hcr : (0 : ℝ) ≤ 36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℝ) * (pScale : ℝ) * 384000 * E ^ 3 := by
    dsimp [cRadNum, pScale]; positivity
  have hmul := mul_le_mul_of_nonneg_left hkr hcr
  have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
  have hps : (pScale : ℝ) ≠ 0 := by norm_num [pScale]
  have halg : Dtot * (ks + ((cRadNum : ℝ) / coeffDen) * kr - target) =
      (pScale : ℝ) * 384000 * E ^ 3 * (36 * (coeffDen : ℝ) * Dx ^ 3 * Dy ^ 3 * ks) +
      (36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℝ) * (pScale : ℝ) * 384000 * E ^ 3) * kr -
      36 * Dx ^ 3 * Dy ^ 3 * (target * (coeffDen : ℝ) * (pScale : ℝ)) * 384000 * E ^ 3 := by
    dsimp only [Dtot]; field_simp [hcd]
  have halg2 : (36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℝ) * (pScale : ℝ) * 384000 * E ^ 3) *
        ((pL / pScale) * Q - (rCutHi : ℝ) / pScale) =
      36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℝ) * pL * (384000 * E ^ 3 * Q) -
      36 * Dx ^ 3 * Dy ^ 3 * ((cRadNum : ℝ) * (rCutHi : ℝ)) * 384000 * E ^ 3 := by
    field_simp [hps]
  have hsub_nn : 0 ≤ Dtot * (ks + ((cRadNum : ℝ) / coeffDen) * kr - target) := by linarith
  nlinarith

lemma checkSqWithM0_sound {i j ax wx Dx ay wy Dy : ℤ} {m₀ : Nat} {target : ℤ}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hax0 : 0 ≤ ax) (hax1 : ax + wx ≤ Dx) (hwx : 0 ≤ wx)
    (hay0 : 0 ≤ ay) (hay1 : ay + wy ≤ Dy) (hwy : 0 ≤ wy)
    (hchk : checkSqWithM0 i j ax wx Dx ay wy Dy m₀ target = true)
    {x y : ℝ} (hpos : 0 < x + y)
    (hx1 : (i : ℝ) + (ax : ℝ) / Dx ≤ x / hVal) (hx2 : x / hVal ≤ i + ((ax : ℝ) + wx) / Dx)
    (hy1 : (j : ℝ) + (ay : ℝ) / Dy ≤ y / hVal) (hy2 : y / hVal ≤ j + ((ay : ℝ) + wy) / Dy)
    (hxi : 0 ≤ x) (hyi : 0 ≤ y) :
    (target : ℝ) ≤ kCand x y := by
  unfold checkSqWithM0 at hchk
  rw [Bool.and_eq_true, decide_eq_true_iff] at hchk
  rcases hchk with ⟨⟨hm1, hm2, hdelta⟩, hbern⟩
  have hDxR : (0 : ℝ) < Dx := Int.cast_pos.mpr hDx
  have hDyR : (0 : ℝ) < Dy := Int.cast_pos.mpr hDy
  have haxR : (0 : ℝ) ≤ ax := by exact_mod_cast hax0
  have hayR : (0 : ℝ) ≤ ay := by exact_mod_cast hay0
  have hi1 : (i : ℝ) ≤ x / hVal := by linarith [div_nonneg haxR hDxR.le]
  have hi2 : x / hVal ≤ i + 1 := by
    have : ((ax : ℝ) + wx) / Dx ≤ 1 := (div_le_one hDxR).mpr (by exact_mod_cast hax1)
    linarith
  have hj1 : (j : ℝ) ≤ y / hVal := by linarith [div_nonneg hayR hDyR.le]
  have hj2 : y / hVal ≤ j + 1 := by
    have : ((ay : ℝ) + wy) / Dy ≤ 1 := (div_le_one hDyR).mpr (by exact_mod_cast hay1)
    linarith
  let s : ℝ := if wx = 0 then 0 else ((x / hVal - i) * Dx - ax) / wx
  let t : ℝ := if wy = 0 then 0 else ((y / hVal - j) * Dy - ay) / wy
  have hs0 : 0 ≤ s := by
    dsimp [s]; split_ifs with hw
    · exact le_rfl
    · have hw' : (0 : ℝ) < wx := Int.cast_pos.mpr (lt_of_le_of_ne hwx (Ne.symm hw))
      refine div_nonneg ?_ hw'.le
      have := (div_le_iff₀ hDxR).mp (by linarith : (ax : ℝ) / Dx ≤ x / hVal - i); linarith
  have hs1 : s ≤ 1 := by
    dsimp [s]; split_ifs with hw
    · exact zero_le_one
    · have hw' : (0 : ℝ) < wx := Int.cast_pos.mpr (lt_of_le_of_ne hwx (Ne.symm hw))
      rw [div_le_one hw']
      have := (le_div_iff₀ hDxR).mp (by linarith : x / hVal - i ≤ ((ax : ℝ) + wx) / Dx); linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]; split_ifs with hw
    · exact le_rfl
    · have hw' : (0 : ℝ) < wy := Int.cast_pos.mpr (lt_of_le_of_ne hwy (Ne.symm hw))
      refine div_nonneg ?_ hw'.le
      have := (div_le_iff₀ hDyR).mp (by linarith : (ay : ℝ) / Dy ≤ y / hVal - j); linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]; split_ifs with hw
    · exact zero_le_one
    · have hw' : (0 : ℝ) < wy := Int.cast_pos.mpr (lt_of_le_of_ne hwy (Ne.symm hw))
      rw [div_le_one hw']
      have := (le_div_iff₀ hDyR).mp (by linarith : y / hVal - j ≤ ((ay : ℝ) + wy) / Dy); linarith
  have hxeq : x / hVal - i = ((ax : ℝ) + wx * s) / Dx := by
    dsimp [s]; split_ifs with hw
    · subst hw; simp only [Int.cast_zero, add_zero, zero_mul] at hx1 hx2 ⊢; linarith
    · have hw' : (wx : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
      field_simp [hDxR.ne', hw']; ring
  have hyeq : y / hVal - j = ((ay : ℝ) + wy * t) / Dy := by
    dsimp [t]; split_ifs with hw
    · subst hw; simp only [Int.cast_zero, add_zero, zero_mul] at hy1 hy2 ⊢; linarith
    · have hw' : (wy : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hw
      field_simp [hDyR.ne', hw']; ring
  have hspl_eq : 36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 * kSpline x y =
      ∑ k : Fin 4, ∑ l : Fin 4, (splineNetInt i j ax wx Dx ay wy Dy k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ) := by
    rw [kSpline_local_eq hi1 hi2 hj1 hj2, hxeq, hyeq]
    have hcd : (coeffDen : ℝ) ≠ 0 := by norm_num [coeffDen]
    have hterm : ∀ m n : Fin 4,
        36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 *
          (((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
            cubicBSplinePiece m (((ax : ℝ) + wx * s) / Dx) *
            cubicBSplinePiece n (((ay : ℝ) + wy * t) / Dy)) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          ((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) *
            (splineMonoScaled m ax wx Dx k : ℝ) * (splineMonoScaled n ay wy Dy l : ℝ)) *
            s ^ (k : ℕ) * t ^ (l : ℕ) := fun m n => by
      have h1 := splineMonoScaled_eq m ax wx Dx hDxR.ne' s
      have h2 := splineMonoScaled_eq n ay wy Dy hDyR.ne' t
      have hmul : 36 * (coeffDen : ℝ) * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 *
            (((coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) / coeffDen) *
              cubicBSplinePiece m (((ax : ℝ) + wx * s) / Dx) *
              cubicBSplinePiece n (((ay : ℝ) + wy * t) / Dy)) =
          (coeffScaled (i + (m : ℕ) - 1) (j + (n : ℕ) - 1) : ℝ) *
            ((6 * (Dx : ℝ) ^ 3 * cubicBSplinePiece m (((ax : ℝ) + wx * s) / Dx)) *
              (6 * (Dy : ℝ) ^ 3 * cubicBSplinePiece n (((ay : ℝ) + wy * t) / Dy))) := by
        field_simp [hcd]; ring
      rw [hmul, h1, h2, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hterm]
    rw [sum4_swap_fin4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [splineNetInt_eq_sum]
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  let E : ℤ := (m₀ : ℤ) * Dx * Dy
  let A : ℤ := 2 * ((i + j) * Dx * Dy + ax * Dy + ay * Dx) - E
  let B : ℤ := 2 * wx * Dy
  let C : ℤ := 2 * wy * Dx
  have hEpos : (0 : ℝ) < E := by dsimp [E]; positivity
  let s₀ : ℝ := (m₀ : ℝ) / 128
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hdelta_eq : (x + y - s₀) / s₀ = ((A : ℝ) + B * s + C * t) / E := by
    have hx_val : x = ((i : ℝ) + ((ax : ℝ) + wx * s) / Dx) * hVal := by
      have := hxeq; field_simp [hVal_pos.ne'] at this ⊢; linarith
    have hy_val : y = ((j : ℝ) + ((ay : ℝ) + wy * t) / Dy) * hVal := by
      have := hyeq; field_simp [hVal_pos.ne'] at this ⊢; linarith
    rw [hx_val, hy_val, show hVal = 1 / 64 by norm_num [hVal, hInv]]
    dsimp [s₀, E, A, B, C]; push_cast
    have hm0ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0ne, hDxR.ne', hDyR.ne']; ring
  have hdelta_le : (x + y - s₀) / s₀ ≤ 1 / 2 := by
    rw [hdelta_eq, div_le_div_iff₀ hEpos (by norm_num)]
    have hB0 : (0 : ℝ) ≤ B := by dsimp [B]; positivity
    have hC0 : (0 : ℝ) ≤ C := by dsimp [C]; positivity
    have hle_int : (2 * (A + B + C) : ℝ) ≤ E := by exact_mod_cast hdelta
    nlinarith
  have hxy_lt2 : x + y < 2 * s₀ := by
    have := (div_le_iff₀ hs₀).mp hdelta_le; linarith
  have hQnn := qPoly_nonneg_of_le_half hdelta_le
  have hrad_t3 := rpow_neg_taylor3_lower alphaVal_pos hs₀ hpos hxy_lt2
  have hpLo := pLoVal_le_rpow_neg_alpha hm1 hm2
  have hrCut := rVal_rpow_neg_alpha_le
  have hne0 : x ≠ 0 ∨ y ≠ 0 := by by_contra h; push Not at h; linarith [h.1, h.2]
  have hkRad_lb : ((pLoVal m₀ : ℝ) / pScale) *
        (1 - alphaVal * ((x + y - s₀) / s₀) + alphaVal * (alphaVal + 1) / 2 * ((x + y - s₀) / s₀) ^ 2 -
          alphaVal * (alphaVal + 1) * (alphaVal + 2) / 6 * ((x + y - s₀) / s₀) ^ 3) -
      (rCutHi : ℝ) / pScale ≤ kRad x y := by
    rw [kRad_eq_max_of_ne hne0, abs_of_nonneg hxi, abs_of_nonneg hyi]
    refine le_trans ?_ (le_max_left _ _)
    have h1 := mul_le_mul_of_nonneg_right hpLo hQnn
    linarith
  have hpoly_nn := bern2d_nonneg_of_controls _ (bern2dCheck_spec _ hbern) hs0 hs1 ht0 ht1
  have hc := combined_poly_sum_eq (splineNetInt i j ax wx Dx ay wy Dy) (qTaylorNetInt A B C E)
    ((pScale : ℤ) * 384000 * E ^ 3) (36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℤ) * (pLoVal m₀ : ℤ))
    (36 * Dx ^ 3 * Dy ^ 3 * ((cRadNum : ℤ) * (rCutHi : ℤ) + target * (coeffDen : ℤ) * (pScale : ℤ)) * 384000 * E ^ 3) s t
  have hcomb_eq : (∑ k : Fin 4, ∑ l : Fin 4,
        (combinedNetInt i j ax wx Dx ay wy Dy m₀ target k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
      (pScale : ℝ) * 384000 * (E : ℝ) ^ 3 *
        (∑ k : Fin 4, ∑ l : Fin 4, (splineNetInt i j ax wx Dx ay wy Dy k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) +
      36 * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 * (cRadNum : ℝ) * (pLoVal m₀ : ℝ) *
        (∑ k : Fin 4, ∑ l : Fin 4, (qTaylorNetInt A B C E k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) -
      36 * (Dx : ℝ) ^ 3 * (Dy : ℝ) ^ 3 *
        ((cRadNum : ℝ) * (rCutHi : ℝ) + (target : ℝ) * (coeffDen : ℝ) * (pScale : ℝ)) *
        384000 * (E : ℝ) ^ 3 := by
    have hcongr : (∑ k : Fin 4, ∑ l : Fin 4,
          (combinedNetInt i j ax wx Dx ay wy Dy m₀ target k l : ℝ) * s ^ (k : ℕ) * t ^ (l : ℕ)) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          ((if k == 0 && l == 0 then
            splineNetInt i j ax wx Dx ay wy Dy k l * ((pScale : ℤ) * 384000 * E ^ 3) +
              36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℤ) * (pLoVal m₀ : ℤ) * qTaylorNetInt A B C E k l -
              36 * Dx ^ 3 * Dy ^ 3 * ((cRadNum : ℤ) * (rCutHi : ℤ) + target * (coeffDen : ℤ) * (pScale : ℤ)) * 384000 * E ^ 3
          else
            splineNetInt i j ax wx Dx ay wy Dy k l * ((pScale : ℤ) * 384000 * E ^ 3) +
              36 * Dx ^ 3 * Dy ^ 3 * (cRadNum : ℤ) * (pLoVal m₀ : ℤ) * qTaylorNetInt A B C E k l : ℤ) : ℝ) *
          s ^ (k : ℕ) * t ^ (l : ℕ) := rfl
    rw [hcongr, hc]; push_cast; ring
  rw [hcomb_eq, ← hspl_eq, ← qTaylorNetInt_eq A B C E hEpos.ne' s t, ← hdelta_eq] at hpoly_nn
  exact checkSqWithM0_finish hDxR hDyR hEpos hkRad_lb hpoly_nn

end C47aHardyLittlewoodUB
