module

public import HardyLittlewoodMaximalUB.OperatorCertSound
public import HardyLittlewoodMaximalUB.OperatorFarTable0
public import HardyLittlewoodMaximalUB.OperatorFarTable1
public import HardyLittlewoodMaximalUB.OperatorFarTable2
public import HardyLittlewoodMaximalUB.OperatorFarTable3
public import HardyLittlewoodMaximalUB.OperatorFarTable4
public import HardyLittlewoodMaximalUB.OperatorFarTable5
public import HardyLittlewoodMaximalUB.OperatorFarTable6
public import HardyLittlewoodMaximalUB.OperatorFarTable7
public import HardyLittlewoodMaximalUB.OperatorFarTable8
public import HardyLittlewoodMaximalUB.OperatorFarTable9
public import HardyLittlewoodMaximalUB.OperatorFarTable10
public import HardyLittlewoodMaximalUB.OperatorFarTable11
public import HardyLittlewoodMaximalUB.OperatorFarTable2_0
public import HardyLittlewoodMaximalUB.OperatorFarTable2_1
public import HardyLittlewoodMaximalUB.OperatorFarTable2_2
public import HardyLittlewoodMaximalUB.OperatorFarTable2_3
public import HardyLittlewoodMaximalUB.OperatorFarTable2_4
public import HardyLittlewoodMaximalUB.OperatorFarTable2_5
public import HardyLittlewoodMaximalUB.OperatorFarTable2_6
public import HardyLittlewoodMaximalUB.OperatorFarTable2_7
public import HardyLittlewoodMaximalUB.OperatorFarTable2_8
public import HardyLittlewoodMaximalUB.OperatorFarTable2_9
public import HardyLittlewoodMaximalUB.OperatorFarTable2_10
public import HardyLittlewoodMaximalUB.OperatorFarTable2_11
public import HardyLittlewoodMaximalUB.OperatorFarTable2_12
public import HardyLittlewoodMaximalUB.OperatorFarTable2_13
public import HardyLittlewoodMaximalUB.OperatorFarTable2_14
public import HardyLittlewoodMaximalUB.OperatorFarTable2_15
public import HardyLittlewoodMaximalUB.OperatorPlanTable


@[expose] public section

namespace C47aHardyLittlewoodUB


def farDAll (an mode : Nat) : Nat × Nat × Nat × Nat :=
  if an < 6 then farDS0 an mode
  else if an < 13 then farDS1 an mode
  else if an < 19 then farDS2 an mode
  else if an < 26 then farDS3 an mode
  else if an < 33 then farDS4 an mode
  else if an < 41 then farDS5 an mode
  else if an < 50 then farDS6 an mode
  else if an < 59 then farDS7 an mode
  else if an < 70 then farDS8 an mode
  else if an < 82 then farDS9 an mode
  else if an < 99 then farDS10 an mode
  else farDS11 an mode

private lemma farDAll_eq_spec {an mode : Nat} (han : an ≤ 132) (hm : mode < 3) :
    let L := farLen an
    let bp := biasPack L
    let pwP := packWPos an
    let pwN := packWNeg an
    let d := farDAll an mode
    d.1 + slicePack (pwN * packU mode 0) L = slicePack (pwP * packH mode 0) L + bp ∧
    d.2.1 + slicePack (pwN * packU mode 1) L = slicePack (pwP * packH mode 1) L + bp ∧
    d.2.2.1 + slicePack (pwN * packU mode 2) L = slicePack (pwP * packH mode 2) L + bp ∧
    d.2.2.2 + slicePack (pwN * packU mode 3) L = slicePack (pwP * packH mode 3) L + bp := by
  have hmode : ∀ {f : Nat → Bool} {g : Nat → Nat → Bool},
      (∀ x, f x = (g x 0 && g x 1 && g x 2)) → f an = true → g an mode = true := fun hdef hf => by
    rw [hdef an, Bool.and_eq_true, Bool.and_eq_true] at hf
    have h012 : mode = 0 ∨ mode = 1 ∨ mode = 2 := by omega
    rcases h012 with rfl | rfl | rfl
    · exact hf.1.1
    · exact hf.1.2
    · exact hf.2
  unfold farDAll
  by_cases h0 : an < 6
  · simp only [h0, ↓reduceIte]
    exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS0 6 0 6 (by norm_num) farTableS0_valid an (Nat.zero_le _) h0))
  · simp only [h0, ↓reduceIte]
    by_cases h1 : an < 13
    · simp only [h1, ↓reduceIte]
      exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS1 6 6 7 (by norm_num) farTableS1_valid an (by omega) h1))
    · simp only [h1, ↓reduceIte]
      by_cases h2 : an < 19
      · simp only [h2, ↓reduceIte]
        exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS2 6 13 6 (by norm_num) farTableS2_valid an (by omega) h2))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : an < 26
        · simp only [h3, ↓reduceIte]
          exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS3 6 19 7 (by norm_num) farTableS3_valid an (by omega) h3))
        · simp only [h3, ↓reduceIte]
          by_cases h4 : an < 33
          · simp only [h4, ↓reduceIte]
            exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS4 6 26 7 (by norm_num) farTableS4_valid an (by omega) h4))
          · simp only [h4, ↓reduceIte]
            by_cases h5 : an < 41
            · simp only [h5, ↓reduceIte]
              exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS5 6 33 8 (by norm_num) farTableS5_valid an (by omega) h5))
            · simp only [h5, ↓reduceIte]
              by_cases h6 : an < 50
              · simp only [h6, ↓reduceIte]
                exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS6 6 41 9 (by norm_num) farTableS6_valid an (by omega) h6))
              · simp only [h6, ↓reduceIte]
                by_cases h7 : an < 59
                · simp only [h7, ↓reduceIte]
                  exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS7 6 50 9 (by norm_num) farTableS7_valid an (by omega) h7))
                · simp only [h7, ↓reduceIte]
                  by_cases h8 : an < 70
                  · simp only [h8, ↓reduceIte]
                    exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS8 6 59 11 (by norm_num) farTableS8_valid an (by omega) h8))
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : an < 82
                    · simp only [h9, ↓reduceIte]
                      exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS9 6 70 12 (by norm_num) farTableS9_valid an (by omega) h9))
                    · simp only [h9, ↓reduceIte]
                      by_cases h10 : an < 99
                      · simp only [h10, ↓reduceIte]
                        exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS10 6 82 17 (by norm_num) farTableS10_valid an (by omega) h10))
                      · simp only [h10, ↓reduceIte]
                        exact of_decide_eq_true (hmode (fun _ => rfl) (allRange_spec checkFarS11 6 99 34 (by norm_num) farTableS11_valid an (by omega) (by omega)))

def fullConvFast (n i : ℤ) (mode : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 132 then (0, 0, 0, 0)
  else
    let sh := farBits * i.toNat
    let d := farDAll an mode
    ((((d.1 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ),
     (((d.2.1 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ),
     (((d.2.2.1 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ),
     (((d.2.2.2 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ))

lemma fullConvFast_eq {n i : ℤ} {mode : Nat}
    (hi0 : 0 ≤ i) (hiL : n.natAbs > 132 ∨ i.toNat < farLen n.natAbs) (hm : mode < 3) (c : Fin 4) :
    cubicGet (fullConvFast n i mode) c =
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
        let w := fourthDiffWeight n k
        let hu := knotHUMode mode i k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c := by
  unfold fullConvFast
  by_cases hgt : n.natAbs > 132
  · simp only [hgt, ↓reduceIte]
    have h0 : cubicGet (0, 0, 0, 0) c = 0 := by fin_cases c <;> rfl
    rw [h0]; symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : fourthDiffWeight n k = 0 :=
      fourthDiffWeight_eq_zero_of_gt (by dsimp [nSup]; rw [← Int.natCast_natAbs]; exact_mod_cast hgt)
    simp [hz]
  · simp only [hgt, ↓reduceIte]
    have han : n.natAbs ≤ 132 := by omega
    have hi_lt : i.toNat < farLen n.natAbs := by omega
    have hi136 : i.toNat < 136 := lt_of_lt_of_le hi_lt (Nat.min_le_left _ _)
    have hi_eq : ((i.toNat : Nat) : ℤ) = i := Int.toNat_of_nonneg hi0
    obtain ⟨hpP, hpN, hsP, hsN, hseq⟩ := packW_spec han
    obtain ⟨hpH, hpU, hbH, hbU⟩ := packH_spec hm c
    have hfd := farDAll_eq_spec han hm
    have hD_eq : (match c.1 with
        | 0 => (farDAll n.natAbs mode).1 | 1 => (farDAll n.natAbs mode).2.1
        | 2 => (farDAll n.natAbs mode).2.2.1 | _ => (farDAll n.natAbs mode).2.2.2) +
        slicePack (packWNeg n.natAbs * packU mode c) (farLen n.natAbs) =
        slicePack (packWPos n.natAbs * packH mode c) (farLen n.natAbs) + biasPack (farLen n.natAbs) := by
      fin_cases c
      · exact hfd.1
      · exact hfd.2.1
      · exact hfd.2.2.1
      · exact hfd.2.2.2
    have hLHS : cubicGet (
        ((((farDAll n.natAbs mode).1 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ),
        ((((farDAll n.natAbs mode).2.1 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ),
        ((((farDAll n.natAbs mode).2.2.1 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ),
        ((((farDAll n.natAbs mode).2.2.2 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ)) c =
        ((((match c.1 with
          | 0 => (farDAll n.natAbs mode).1 | 1 => (farDAll n.natAbs mode).2.1
          | 2 => (farDAll n.natAbs mode).2.2.1 | _ => (farDAll n.natAbs mode).2.2.2) >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ) := by
      fin_cases c <;> rfl
    rw [hLHS]
    have hex := kronecker_diff_extract (Nat.min_le_left _ _) hpP hpN hpH hpU hsP hsN
      (fun v hv => (hbH v hv).2) (fun v hv => (hbU v hv).2) hD_eq i.toNat hi_lt
    rw [hex, kronecker_signed_fullConv hseq (fun v hv => (hbH v hv).1) (fun v hv => (hbU v hv).1) hi136]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hi_eq, ← fourthDiffWeight_natAbs n k]


def farD2All (an q : Nat) : Nat × Nat × Nat × Nat :=
  if an < 5 then farD2S0 an q
  else if an < 9 then farD2S1 an q
  else if an < 14 then farD2S2 an q
  else if an < 19 then farD2S3 an q
  else if an < 24 then farD2S4 an q
  else if an < 29 then farD2S5 an q
  else if an < 35 then farD2S6 an q
  else if an < 41 then farD2S7 an q
  else if an < 47 then farD2S8 an q
  else if an < 54 then farD2S9 an q
  else if an < 61 then farD2S10 an q
  else if an < 70 then farD2S11 an q
  else if an < 79 then farD2S12 an q
  else if an < 90 then farD2S13 an q
  else if an < 104 then farD2S14 an q
  else farD2S15 an q

private lemma farD2All_eq_spec {an q : Nat} (han : an ≤ 132) (hq : q < 4) :
    let L := farLen an
    let bp := biasPack L
    let pwP := packWPos an
    let pwN := packWNeg an
    let d := farD2All an q
    d.1 + slicePack (pwN * packU2 q 0) L = slicePack (pwP * packH2 q 0) L + bp ∧
    d.2.1 + slicePack (pwN * packU2 q 1) L = slicePack (pwP * packH2 q 1) L + bp ∧
    d.2.2.1 + slicePack (pwN * packU2 q 2) L = slicePack (pwP * packH2 q 2) L + bp ∧
    d.2.2.2 + slicePack (pwN * packU2 q 3) L = slicePack (pwP * packH2 q 3) L + bp := by
  have hqsel : ∀ {f : Nat → Bool} {g : Nat → Nat → Bool},
      (∀ x, f x = (g x 0 && g x 1 && g x 2 && g x 3)) → f an = true → g an q = true := fun hdef hf => by
    rw [hdef an, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
    have h0123 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases h0123 with rfl | rfl | rfl | rfl
    · exact hf.1.1.1
    · exact hf.1.1.2
    · exact hf.1.2
    · exact hf.2
  unfold farD2All
  by_cases h0 : an < 5
  · simp only [h0, ↓reduceIte]
    exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S0 3 0 5 (by norm_num) farTable2S0_valid an (Nat.zero_le _) h0))
  · simp only [h0, ↓reduceIte]
    by_cases h1 : an < 9
    · simp only [h1, ↓reduceIte]
      exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S1 2 5 4 (by norm_num) farTable2S1_valid an (by omega) h1))
    · simp only [h1, ↓reduceIte]
      by_cases h2 : an < 14
      · simp only [h2, ↓reduceIte]
        exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S2 3 9 5 (by norm_num) farTable2S2_valid an (by omega) h2))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : an < 19
        · simp only [h3, ↓reduceIte]
          exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S3 3 14 5 (by norm_num) farTable2S3_valid an (by omega) h3))
        · simp only [h3, ↓reduceIte]
          by_cases h4 : an < 24
          · simp only [h4, ↓reduceIte]
            exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S4 3 19 5 (by norm_num) farTable2S4_valid an (by omega) h4))
          · simp only [h4, ↓reduceIte]
            by_cases h5 : an < 29
            · simp only [h5, ↓reduceIte]
              exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S5 3 24 5 (by norm_num) farTable2S5_valid an (by omega) h5))
            · simp only [h5, ↓reduceIte]
              by_cases h6 : an < 35
              · simp only [h6, ↓reduceIte]
                exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S6 3 29 6 (by norm_num) farTable2S6_valid an (by omega) h6))
              · simp only [h6, ↓reduceIte]
                by_cases h7 : an < 41
                · simp only [h7, ↓reduceIte]
                  exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S7 3 35 6 (by norm_num) farTable2S7_valid an (by omega) h7))
                · simp only [h7, ↓reduceIte]
                  by_cases h8 : an < 47
                  · simp only [h8, ↓reduceIte]
                    exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S8 3 41 6 (by norm_num) farTable2S8_valid an (by omega) h8))
                  · simp only [h8, ↓reduceIte]
                    by_cases h9 : an < 54
                    · simp only [h9, ↓reduceIte]
                      exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S9 3 47 7 (by norm_num) farTable2S9_valid an (by omega) h9))
                    · simp only [h9, ↓reduceIte]
                      by_cases h10 : an < 61
                      · simp only [h10, ↓reduceIte]
                        exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S10 3 54 7 (by norm_num) farTable2S10_valid an (by omega) h10))
                      · simp only [h10, ↓reduceIte]
                        by_cases h11 : an < 70
                        · simp only [h11, ↓reduceIte]
                          exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S11 4 61 9 (by norm_num) farTable2S11_valid an (by omega) h11))
                        · simp only [h11, ↓reduceIte]
                          by_cases h12 : an < 79
                          · simp only [h12, ↓reduceIte]
                            exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S12 4 70 9 (by norm_num) farTable2S12_valid an (by omega) h12))
                          · simp only [h12, ↓reduceIte]
                            by_cases h13 : an < 90
                            · simp only [h13, ↓reduceIte]
                              exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S13 4 79 11 (by norm_num) farTable2S13_valid an (by omega) h13))
                            · simp only [h13, ↓reduceIte]
                              by_cases h14 : an < 104
                              · simp only [h14, ↓reduceIte]
                                exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S14 4 90 14 (by norm_num) farTable2S14_valid an (by omega) h14))
                              · simp only [h14, ↓reduceIte]
                                exact of_decide_eq_true (hqsel (fun _ => rfl) (allRange_spec checkFar2S15 5 104 29 (by norm_num) farTable2S15_valid an (by omega) (by omega)))

def fullConvFast2 (n i : ℤ) (q : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 132 then (0, 0, 0, 0)
  else
    let sh := farBits * i.toNat
    let d := farD2All an q
    ((((d.1 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ),
     (((d.2.1 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ),
     (((d.2.2.1 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ),
     (((d.2.2.2 >>> sh) % farBase : Nat) : ℤ) - (farBias : ℤ))

lemma fullConvFast2_eq {n i : ℤ} {q : Nat}
    (hi0 : 0 ≤ i) (hiL : n.natAbs > 132 ∨ i.toNat < farLen n.natAbs) (hq : q < 4) (c : Fin 4) :
    cubicGet (fullConvFast2 n i q) c =
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
        let w := fourthDiffWeight n k
        let hu := knotHU2 q i k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c := by
  unfold fullConvFast2
  by_cases hgt : n.natAbs > 132
  · simp only [hgt, ↓reduceIte]
    have h0 : cubicGet (0, 0, 0, 0) c = 0 := by fin_cases c <;> rfl
    rw [h0]; symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : fourthDiffWeight n k = 0 :=
      fourthDiffWeight_eq_zero_of_gt (by dsimp [nSup]; rw [← Int.natCast_natAbs]; exact_mod_cast hgt)
    simp [hz]
  · simp only [hgt, ↓reduceIte]
    have han : n.natAbs ≤ 132 := by omega
    have hi_lt : i.toNat < farLen n.natAbs := by omega
    have hi136 : i.toNat < 136 := lt_of_lt_of_le hi_lt (Nat.min_le_left _ _)
    have hi_eq : ((i.toNat : Nat) : ℤ) = i := Int.toNat_of_nonneg hi0
    obtain ⟨hpP, hpN, hsP, hsN, hseq⟩ := packW_spec han
    obtain ⟨hpH, hpU, hbH, hbU⟩ := packH2_spec hq c
    have hfd := farD2All_eq_spec han hq
    have hD_eq : (match c.1 with
        | 0 => (farD2All n.natAbs q).1 | 1 => (farD2All n.natAbs q).2.1
        | 2 => (farD2All n.natAbs q).2.2.1 | _ => (farD2All n.natAbs q).2.2.2) +
        slicePack (packWNeg n.natAbs * packU2 q c) (farLen n.natAbs) =
        slicePack (packWPos n.natAbs * packH2 q c) (farLen n.natAbs) + biasPack (farLen n.natAbs) := by
      fin_cases c
      · exact hfd.1
      · exact hfd.2.1
      · exact hfd.2.2.1
      · exact hfd.2.2.2
    have hLHS : cubicGet (
        ((((farD2All n.natAbs q).1 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ),
        ((((farD2All n.natAbs q).2.1 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ),
        ((((farD2All n.natAbs q).2.2.1 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ),
        ((((farD2All n.natAbs q).2.2.2 >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ)) c =
        ((((match c.1 with
          | 0 => (farD2All n.natAbs q).1 | 1 => (farD2All n.natAbs q).2.1
          | 2 => (farD2All n.natAbs q).2.2.1 | _ => (farD2All n.natAbs q).2.2.2) >>> (farBits * i.toNat)) % farBase : Nat) : ℤ) - (farBias : ℤ) := by
      fin_cases c <;> rfl
    rw [hLHS]
    have hex := kronecker_diff_extract2 (Nat.min_le_left _ _) hpP hpN hpH hpU hsP hsN
      (fun v hv => (hbH v hv).2) (fun v hv => (hbU v hv).2) hD_eq i.toNat hi_lt
    rw [hex, kronecker_signed_fullConv2 hseq (fun v hv => (hbH v hv).1) (fun v hv => (hbU v hv).1) hi136]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hi_eq, ← fourthDiffWeight_natAbs n k]


def farConvFast (n i : ℤ) (mode : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 132 then (0, 0, 0, 0)
  else
    let fc := fullConvFast n i mode
    let nc := nearCoarseConvFast (wFastFromPack (packWPos an) (packWNeg an)) i mode
    subCubic fc nc

def farRow4Fast (j0 i0 : ℤ) (mode : Nat) : Row4 :=
  (farConvFast (j0 - 1) i0 mode, farConvFast j0 i0 mode, farConvFast (j0 + 1) i0 mode, farConvFast (j0 + 2) i0 mode)

private lemma wFastFromPack_out (pwP pwN : Nat) {k : ℤ} (hk : k < -134 ∨ 134 < k) :
    wFastFromPack pwP pwN k = 0 := by
  unfold wFastFromPack
  have hb : (decide (k < -134) || decide (k > 134)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  simp only [hb, ↓reduceIte]

lemma farConvFast_sound {n i : ℤ} {mode : Nat}
    (hi0 : 0 ≤ i) (hiL : n.natAbs > 132 ∨ i.toNat < farLen n.natAbs) (hm : mode < 3)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := match mode with
      | 0 => (i : ℝ) + (1 + s) / 2
      | 1 => (i : ℝ) + (1 + s) / 4
      | _ => (i : ℝ) + (3 + s) / 4
    evalCubicInt (farConvFast n i mode) s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
        if isNearKnot i k then 0 else (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
  unfold farConvFast
  by_cases hgt : n.natAbs > 132
  · simp only [hgt, ↓reduceIte]
    have hz : ∀ k ∈ Finset.Icc (-134 : ℤ) 134, fourthDiffWeight n k = 0 := fun k _ =>
      fourthDiffWeight_eq_zero_of_gt (by dsimp [nSup]; rw [← Int.natCast_natAbs]; exact_mod_cast hgt)
    rw [Finset.sum_eq_zero fun k hk => by simp [hz k hk]]; simp [evalCubicInt]
  · simp only [hgt, ↓reduceIte]
    have han : n.natAbs ≤ 132 := by omega
    set fc := fullConvFast n i mode
    set nc := nearCoarseConvFast (wFastFromPack (packWPos n.natAbs) (packWNeg n.natAbs)) i mode
    have hfc : ∀ c : Fin 4, cubicGet fc c =
        ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
          let w := fourthDiffWeight n k
          let hu := knotHUMode mode i k
          w * cubicGet (if w > 0 then hu.1 else hu.2) c :=
      fun c => fullConvFast_eq hi0 hiL hm c
    have hnc : ∀ c : Fin 4, cubicGet nc c =
        ∑ k ∈ Finset.Icc (-134 : ℤ) 134,
          if isNearKnot i k then
            let w := fourthDiffWeight n k
            let hu := knotHUMode mode i k
            w * cubicGet (if w > 0 then hu.1 else hu.2) c
          else 0 :=
      fun c => nearCoarseConvFast_eq hi0 (fun k _ _ => wFastFromPack_eq han k)
        (fun k hk => wFastFromPack_out _ _ hk) c
    have h := farConv_sound_of_sub (fc := fc) (nc := nc) hfc hnc hs1 hs2
    rcases mode with _ | _ | mode <;> exact h

def nearConvFastW (n i aNum : ℤ) (dw : Nat) : Cubic4 :=
  let an := n.natAbs
  if an > 132 then (0, 0, 0, 0)
  else nearConvFast (wFastFromPack (packWPos an) (packWNeg an)) i aNum dw

lemma nearConvFastW_eq (n i aNum : ℤ) (dw : Nat) :
    nearConvFastW n i aNum dw = nearConv n i aNum dw := by
  unfold nearConvFastW
  by_cases hgt : n.natAbs > 132
  · simp only [hgt, ↓reduceIte]; unfold nearConv; simp [hgt]
  · simp only [hgt, ↓reduceIte]
    exact nearConvFast_eq_nearConv (by omega) (wFastFromPack_eq (by omega))

def row4IvFromFarFast (j0 i0 aNum : ℤ) (dw : Nat) (shNum Dsh : ℤ) (farR : Row4) : Row4Iv :=
  let mk (n : ℤ) (fc : Cubic4) : CubicIv :=
    let (fLo, fHi) := restrictCubicIv fc shNum Dsh
    let nc := nearConvFastW n i0 aNum dw
    divCoeffDenIv (addCubic fLo nc) (addCubic fHi nc)
  (mk (j0 - 1) farR.1, mk j0 farR.2.1, mk (j0 + 1) farR.2.2.1, mk (j0 + 2) farR.2.2.2)

private lemma row4IvFromFarFast_valid {j0 i0 aNum : ℤ} {dw mode : Nat} {shNum Dsh : ℤ}
    (hi0 : 0 ≤ i0) (hD : 0 < Dsh) (hm : mode < 3)
    (hL0 : (j0 - 1).natAbs > 132 ∨ i0.toNat < farLen (j0 - 1).natAbs)
    (hL1 : j0.natAbs > 132 ∨ i0.toNat < farLen j0.natAbs)
    (hL2 : (j0 + 1).natAbs > 132 ∨ i0.toNat < farLen (j0 + 1).natAbs)
    (hL3 : (j0 + 2).natAbs > 132 ∨ i0.toNat < farLen (j0 + 2).natAbs)
    (hmap : ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      -1 ≤ ((shNum : ℝ) + s) / Dsh ∧ ((shNum : ℝ) + s) / Dsh ≤ 1 ∧
      (match mode with
        | 0 => (i0 : ℝ) + (1 + ((shNum : ℝ) + s) / Dsh) / 2
        | 1 => (i0 : ℝ) + (1 + ((shNum : ℝ) + s) / Dsh) / 4
        | _ => (i0 : ℝ) + (3 + ((shNum : ℝ) + s) / Dsh) / 4) =
      ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)) :
    Row4Valid j0 aNum dw (row4IvFromFarFast j0 i0 aNum dw shNum Dsh (farRow4Fast j0 i0 mode)) := by
  have hcd : (0 : ℤ) < coeffDen := by norm_num [coeffDen]
  have hcdR : (0 : ℝ) < coeffDen := by norm_num [coeffDen]
  have hrow : ∀ n : ℤ, (n.natAbs > 132 ∨ i0.toNat < farLen n.natAbs) → ∃ q : Fin 4 → ℝ,
      (∀ k : Fin 4,
        let (fLo, fHi) := restrictCubicIv (farConvFast n i0 mode) shNum Dsh
        let nc := nearConvFastW n i0 aNum dw
        let iv := divCoeffDenIv (addCubic fLo nc) (addCubic fHi nc)
        (cubicGet iv.1 k : ℝ) ≤ q k ∧ q k ≤ (cubicGet iv.2 k : ℝ)) ∧
      ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
        let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
        (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) ≤
          (1 / (coeffDen : ℝ)) * ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
    intro n hnL
    set fc := farConvFast n i0 mode
    set nc := nearConvFastW n i0 aNum dw
    have hr0 := restrictCubicIv_sound fc shNum Dsh hD 0
    dsimp only at hr0
    let p0 : ℝ := (fc.1 : ℝ) + (fc.2.1 : ℝ) * ((shNum : ℝ) / Dsh) +
      (fc.2.2.1 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2 + (fc.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 3 + nc.1
    let p1 : ℝ := ((fc.2.1 : ℝ) + 2 * (fc.2.2.1 : ℝ) * ((shNum : ℝ) / Dsh) +
      3 * (fc.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh) ^ 2) / Dsh + nc.2.1
    let p2 : ℝ := ((fc.2.2.1 : ℝ) + 3 * (fc.2.2.2 : ℝ) * ((shNum : ℝ) / Dsh)) / (Dsh : ℝ) ^ 2 + nc.2.2.1
    let p3 : ℝ := (fc.2.2.2 : ℝ) / (Dsh : ℝ) ^ 3 + nc.2.2.2
    let q : Fin 4 → ℝ := fun k => match k.1 with
      | 0 => p0 / coeffDen | 1 => p1 / coeffDen | 2 => p2 / coeffDen | _ => p3 / coeffDen
    refine ⟨q, fun k => ?_, fun {s} hs1 hs2 => ?_⟩
    · fin_cases k <;> dsimp only [q, divCoeffDenIv, cubicGet, addCubic, p0, p1, p2, p3]
      · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.1.1]) hcdR.le),
               le_trans (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.1.2]) hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
      · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.2.1.1]) hcdR.le),
               le_trans (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.2.1.2]) hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
      · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.2.2.1.1]) hcdR.le),
               le_trans (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.2.2.1.2]) hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
      · exact ⟨le_trans (int_ediv_le_real _ _ hcd) (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.2.2.2.1]) hcdR.le),
               le_trans (div_le_div_of_nonneg_right (by push_cast; linarith [hr0.2.2.2.2.2]) hcdR.le) (real_le_neg_int_ediv _ _ hcd)⟩
    · obtain ⟨hst1, hst2, hu_eq⟩ := hmap s hs1 hs2
      have hfar := farConvFast_sound hi0 hnL hm hst1 hst2
      have hnear := nearConv_sound n i0 aNum dw hi0 hs1 hs2
      rw [← nearConvFastW_eq n i0 aNum dw] at hnear
      have hrs := (restrictCubicIv_sound fc shNum Dsh hD s).1
      have hsum_eq : (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) =
          (1 / (coeffDen : ℝ)) * (evalCubicInt fc (((shNum : ℝ) + s) / Dsh) / (4 * opScale) +
            evalCubicInt nc s / (4 * opScale)) := by
        have h0' : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1' : ((1 : Fin 4) : ℕ) = 1 := rfl
        have h2' : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3' : ((3 : Fin 4) : ℕ) = 3 := rfl
        rw [hrs]; simp only [Fin.sum_univ_four, q, evalCubicInt, p0, p1, p2, p3, h0', h1', h2', h3']; ring
      rw [hsum_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hu_eq] at hfar
      have hcomb := add_le_add hfar hnear
      rw [← Finset.sum_add_distrib] at hcomb
      refine le_trans hcomb (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      by_cases hk : isNearKnot i0 k = true <;> simp [hk]
  intro b; fin_cases b
  · simpa [row4IvFromFarFast, farRow4Fast, row4Get] using hrow (j0 - 1) hL0
  · simpa [row4IvFromFarFast, farRow4Fast, row4Get] using hrow j0 hL1
  · dsimp only [row4IvFromFarFast, farRow4Fast, row4Get]
    simpa only [Fin.val_two, Nat.cast_ofNat, show j0 + (2 : ℤ) - 1 = j0 + 1 by omega] using hrow (j0 + 1) hL2
  · dsimp only [row4IvFromFarFast, farRow4Fast, row4Get]
    simpa only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, show j0 + (3 : ℤ) - 1 = j0 + 2 by omega] using hrow (j0 + 2) hL3


def row4IvDirect (j0 i0 : ℤ) (mode : Nat) : Row4Iv :=
  let mk (n : ℤ) := let c := fullConvFast n i0 mode; divCoeffDenIv c c
  (mk (j0 - 1), mk j0, mk (j0 + 1), mk (j0 + 2))

def row4IvDirect2 (j0 i0 : ℤ) (q : Nat) : Row4Iv :=
  let mk (n : ℤ) := let c := fullConvFast2 n i0 q; divCoeffDenIv c c
  (mk (j0 - 1), mk j0, mk (j0 + 1), mk (j0 + 2))

def getRow4Fast2 (j0 i0 aNum : ℤ) (dw : Nat) (far1L far1R : Row4) : Row4Iv :=
  if dw == 0 then
    row4IvDirect j0 i0 0
  else if dw == 1 then
    if aNum == 2 * i0 then row4IvDirect j0 i0 1
    else row4IvDirect j0 i0 2
  else if dw == 2 then
    row4IvDirect2 j0 i0 (aNum - 4 * i0).toNat
  else
    let Dsh : ℤ := ((1 <<< (dw - 1) : Nat) : ℤ)
    if 2 * (aNum + 1) ≤ (2 * i0 + 1) * ((1 <<< dw : Nat) : ℤ) then
      row4IvFromFarFast j0 i0 aNum dw (2 * aNum + 1 - (4 * i0 + 1) * Dsh) Dsh far1L
    else
      row4IvFromFarFast j0 i0 aNum dw (2 * aNum + 1 - (4 * i0 + 3) * Dsh) Dsh far1R

private lemma getRow4Fast2_valid {j0 i0 aNum : ℤ} {dw : Nat} (hi0 : 0 ≤ i0)
    (hL0 : (j0 - 1).natAbs > 132 ∨ i0.toNat < farLen (j0 - 1).natAbs)
    (hL1 : j0.natAbs > 132 ∨ i0.toNat < farLen j0.natAbs)
    (hL2 : (j0 + 1).natAbs > 132 ∨ i0.toNat < farLen (j0 + 1).natAbs)
    (hL3 : (j0 + 2).natAbs > 132 ∨ i0.toNat < farLen (j0 + 2).natAbs)
    (hin : i0 * ((1 <<< dw : Nat) : ℤ) ≤ aNum ∧ aNum + 1 ≤ (i0 + 1) * ((1 <<< dw : Nat) : ℤ))
    {f1L f1R : Row4} (hf1 : dw ≤ 2 ∨ (f1L = farRow4Fast j0 i0 1 ∧ f1R = farRow4Fast j0 i0 2)) :
    Row4Valid j0 aNum dw (getRow4Fast2 j0 i0 aNum dw f1L f1R) := by
  unfold getRow4Fast2
  by_cases hdw0 : dw = 0
  · subst hdw0
    simp only [beq_self_eq_true, ↓reduceIte]
    have haeq : aNum = i0 := by simp only [Nat.shiftLeft_eq, pow_zero, one_mul] at hin; omega
    subst aNum
    have mk0 : ∀ (n : ℤ), (n.natAbs > 132 ∨ i0.toNat < farLen n.natAbs) →
        ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
          let u : ℝ := ((2 * i0 + 1 : ℤ) : ℝ) / ((1 <<< (0 + 1) : Nat) : ℝ) + s / ((1 <<< (0 + 1) : Nat) : ℝ)
          evalCubicInt (fullConvFast n i0 0) s / (4 * opScale) ≤
            ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
      intro n hnL s hs1 hs2
      have h := fullConv_sound_of_eq (fun c => fullConvFast_eq hi0 hnL (by norm_num : 0 < 3) c) hs1 hs2
      simpa only [show (((2 * i0 + 1 : ℤ) : ℝ) / ((1 <<< (0 + 1) : Nat) : ℝ) + s / ((1 <<< (0 + 1) : Nat) : ℝ)) =
        (i0 : ℝ) + (1 + s) / 2 by push_cast; ring] using h
    exact row4IvDirect_valid (mk0 (j0 - 1) hL0) (mk0 j0 hL1) (mk0 (j0 + 1) hL2) (mk0 (j0 + 2) hL3)
  · have hdw0b : (dw == 0) = false := by simp [hdw0]
    simp only [hdw0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hdw1 : dw = 1
    · subst hdw1
      simp only [beq_self_eq_true, ↓reduceIte]
      have ha12 : aNum = 2 * i0 ∨ aNum = 2 * i0 + 1 := by simp only [Nat.shiftLeft_eq, pow_one, one_mul] at hin; omega
      rcases ha12 with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
        have mk1 : ∀ (n : ℤ), (n.natAbs > 132 ∨ i0.toNat < farLen n.natAbs) →
            ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
              let u : ℝ := ((2 * (2 * i0) + 1 : ℤ) : ℝ) / ((1 <<< (1 + 1) : Nat) : ℝ) + s / ((1 <<< (1 + 1) : Nat) : ℝ)
              evalCubicInt (fullConvFast n i0 1) s / (4 * opScale) ≤
                ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
          intro n hnL s hs1 hs2
          have h := fullConv_sound_of_eq (fun c => fullConvFast_eq hi0 hnL (by norm_num : 1 < 3) c) hs1 hs2
          simpa only [show (((2 * (2 * i0) + 1 : ℤ) : ℝ) / ((1 <<< (1 + 1) : Nat) : ℝ) + s / ((1 <<< (1 + 1) : Nat) : ℝ)) =
            (i0 : ℝ) + (1 + s) / 4 by push_cast; ring] using h
        exact row4IvDirect_valid (mk1 (j0 - 1) hL0) (mk1 j0 hL1) (mk1 (j0 + 1) hL2) (mk1 (j0 + 2) hL3)
      · have hne : (2 * i0 + 1 == 2 * i0) = false := by simp
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have mk2 : ∀ (n : ℤ), (n.natAbs > 132 ∨ i0.toNat < farLen n.natAbs) →
            ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
              let u : ℝ := ((2 * (2 * i0 + 1) + 1 : ℤ) : ℝ) / ((1 <<< (1 + 1) : Nat) : ℝ) + s / ((1 <<< (1 + 1) : Nat) : ℝ)
              evalCubicInt (fullConvFast n i0 2) s / (4 * opScale) ≤
                ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
          intro n hnL s hs1 hs2
          have h := fullConv_sound_of_eq (fun c => fullConvFast_eq hi0 hnL (by norm_num : 2 < 3) c) hs1 hs2
          simpa only [show (((2 * (2 * i0 + 1) + 1 : ℤ) : ℝ) / ((1 <<< (1 + 1) : Nat) : ℝ) + s / ((1 <<< (1 + 1) : Nat) : ℝ)) =
            (i0 : ℝ) + (3 + s) / 4 by push_cast; ring] using h
        exact row4IvDirect_valid (mk2 (j0 - 1) hL0) (mk2 j0 hL1) (mk2 (j0 + 1) hL2) (mk2 (j0 + 2) hL3)
    · have hdw1b : (dw == 1) = false := by simp [hdw1]
      simp only [hdw1b, Bool.false_eq_true, ↓reduceIte]
      by_cases hdw2 : dw = 2
      · subst hdw2
        simp only [beq_self_eq_true, ↓reduceIte]
        have hin4 : 4 * i0 ≤ aNum ∧ aNum + 1 ≤ 4 * (i0 + 1) := by
          simp only [Nat.shiftLeft_eq, one_mul] at hin; norm_num at hin; omega
        set q : Nat := (aNum - 4 * i0).toNat
        have hq4 : q < 4 := by dsimp [q]; omega
        have haq : 4 * i0 + (q : ℤ) = aNum := by dsimp [q]; omega
        have mkQ : ∀ (n : ℤ), (n.natAbs > 132 ∨ i0.toNat < farLen n.natAbs) →
            ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
              let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (2 + 1) : Nat) : ℝ) + s / ((1 <<< (2 + 1) : Nat) : ℝ)
              evalCubicInt (fullConvFast2 n i0 q) s / (4 * opScale) ≤
                ∑ k ∈ Finset.Icc (-134 : ℤ) 134, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
          intro n hnL s hs1 hs2
          have h := fullConv2_sound_of_eq (fun c => fullConvFast2_eq hi0 hnL hq4 c) hs1 hs2
          simpa only [haq] using h
        exact row4IvDirect_valid (mkQ (j0 - 1) hL0) (mkQ j0 hL1) (mkQ (j0 + 1) hL2) (mkQ (j0 + 2) hL3)
      · have hdw2b : (dw == 2) = false := by simp [hdw2]
        simp only [hdw2b, Bool.false_eq_true, ↓reduceIte]
        rcases hf1 with hle2 | ⟨rfl, rfl⟩
        · omega
        · set D : ℤ := ((1 <<< (dw - 1) : Nat) : ℤ)
          have hD : (0 : ℤ) < D := by
            dsimp [D]; exact Nat.cast_pos.mpr (by rw [Nat.shiftLeft_eq]; positivity)
          have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
          have hp1 : ((1 <<< dw : Nat) : ℤ) = 2 * D := by
            have h : (1 <<< dw : Nat) = 2 * (1 <<< (dw - 1) : Nat) := by
              simp only [Nat.shiftLeft_eq, one_mul]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [show D = ((1 <<< (dw - 1) : Nat) : ℤ) from rfl, h, Nat.cast_mul]; rfl
          have hp2 : ((1 <<< (dw + 1) : Nat) : ℝ) = 4 * (D : ℝ) := by
            have h : (1 <<< (dw + 1) : Nat) = 4 * (1 <<< (dw - 1) : Nat) := by
              simp only [Nat.shiftLeft_eq, one_mul]
              rw [show dw + 1 = (dw - 1) + 2 by omega, pow_add]; ring
            have h1 : ((1 <<< (dw + 1) : Nat) : ℝ) = ((4 * (1 <<< (dw - 1) : Nat) : Nat) : ℝ) := congrArg Nat.cast h
            rw [show (D : ℝ) = ((1 <<< (dw - 1) : Nat) : ℝ) by dsimp [D]; exact Int.cast_natCast _]
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
          split_ifs with hleft
          · refine row4IvFromFarFast_valid hi0 hD (by norm_num : 1 < 3) hL0 hL1 hL2 hL3 fun s hs1 hs2 => ?_
            have hlo : -D ≤ 2 * aNum + 1 - (4 * i0 + 1) * D - 1 := by
              have h1 := hin.1; rw [hp1, mul_left_comm] at h1
              have h2 : (4 * i0 + 1) * D = 4 * (i0 * D) + D := by ring
              omega
            have hhi : 2 * aNum + 1 - (4 * i0 + 1) * D + 1 ≤ D := by
              have hleft' : 2 * (aNum + 1) ≤ (2 * i0 + 1) * (2 * D) := by simpa [hp1] using hleft
              have h1 : (2 * i0 + 1) * (2 * D) = 4 * (i0 * D) + 2 * D := by ring
              have h2 : (4 * i0 + 1) * D = 4 * (i0 * D) + D := by ring
              omega
            refine ⟨?_, ?_, ?_⟩
            · rw [le_div_iff₀ hDR]
              have h1 : ((-D : ℤ) : ℝ) ≤ ((2 * aNum + 1 - (4 * i0 + 1) * D - 1 : ℤ) : ℝ) := Int.cast_le.mpr hlo
              simp only [Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
              linarith
            · rw [div_le_iff₀ hDR]
              have h1 : ((2 * aNum + 1 - (4 * i0 + 1) * D + 1 : ℤ) : ℝ) ≤ (D : ℝ) := Int.cast_le.mpr hhi
              simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
              linarith
            · rw [hp2]
              simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
              field_simp [hDR.ne']; ring
          · refine row4IvFromFarFast_valid hi0 hD (by norm_num : 2 < 3) hL0 hL1 hL2 hL3 fun s hs1 hs2 => ?_
            have hlo : -D ≤ 2 * aNum + 1 - (4 * i0 + 3) * D - 1 := by
              have hleft' : ¬(2 * (aNum + 1) ≤ (2 * i0 + 1) * (2 * D)) := by simpa [hp1] using hleft
              have h1 : (2 * i0 + 1) * (2 * D) = 4 * (i0 * D) + 2 * D := by ring
              have h2 : (4 * i0 + 3) * D = 4 * (i0 * D) + 3 * D := by ring
              omega
            have hhi : 2 * aNum + 1 - (4 * i0 + 3) * D + 1 ≤ D := by
              have h1 : aNum + 1 ≤ (i0 + 1) * (2 * D) := by simpa [hp1] using hin.2
              have h2 : (i0 + 1) * (2 * D) = 2 * (i0 * D) + 2 * D := by ring
              have h3 : (4 * i0 + 3) * D = 4 * (i0 * D) + 3 * D := by ring
              omega
            refine ⟨?_, ?_, ?_⟩
            · rw [le_div_iff₀ hDR]
              have h1 : ((-D : ℤ) : ℝ) ≤ ((2 * aNum + 1 - (4 * i0 + 3) * D - 1 : ℤ) : ℝ) := Int.cast_le.mpr hlo
              simp only [Int.cast_neg, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
              linarith
            · rw [div_le_iff₀ hDR]
              have h1 : ((2 * aNum + 1 - (4 * i0 + 3) * D + 1 : ℤ) : ℝ) ≤ (D : ℝ) := Int.cast_le.mpr hhi
              simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h1 ⊢
              linarith
            · rw [hp2]
              simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
              field_simp [hDR.ne']; ring


def zeroRow4 : Row4 := ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

def checkOpPlanRec (i j : ℤ) (hasFar : Bool) (fx1L fx1R fy1L fy1R : Row4) :
    Nat → Nat → ℤ → Nat → ℤ → Nat → Bool × Nat
  | 0, p, _, _, _, _ => (false, p)
  | fuel + 1, p, ax, dwx, ay, dwy =>
      let tok := p % 8
      let rem := p / 8
      if tok == 0 then
        (decide ((ax + 1) * ((1 <<< dwy : Nat) : ℤ) < ay * ((1 <<< dwx : Nat) : ℤ)), rem)
      else if tok == 1 then
        if !hasFar && (dwx > 2 || dwy > 2) then (false, rem)
        else
          let vx := getRow4Fast2 j i ax dwx fx1L fx1R
          let vy := getRow4Fast2 i j ay dwy fy1L fy1R
          let splNet := mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vx vy)
          (checkOpInterior ax dwx ay dwy splNet, rem)
      else if tok == 2 then
        if !hasFar && (dwx > 2 || dwy > 2) then (false, rem)
        else
          let vx := getRow4Fast2 j i ax dwx fx1L fx1R
          let vy := getRow4Fast2 i j ay dwy fy1L fy1R
          let splNet := mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vx vy)
          (checkOpNonInterior ax dwx ay dwy splNet, rem)
      else if tok == 3 then
        let vxe := exactRow4Iv j ax dwx
        let vye := exactRow4Iv i ay dwy
        let splExact := mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vxe vye)
        (checkOpInterior ax dwx ay dwy splExact, rem)
      else if tok == 4 then
        let r1 := checkOpPlanRec i j hasFar fx1L fx1R fy1L fy1R fuel rem (2 * ax) (dwx + 1) ay dwy
        if r1.1 then
          checkOpPlanRec i j hasFar fx1L fx1R fy1L fy1R fuel r1.2 (2 * ax + 1) (dwx + 1) ay dwy
        else (false, r1.2)
      else if tok == 5 then
        let r1 := checkOpPlanRec i j hasFar fx1L fx1R fy1L fy1R fuel rem ax dwx (2 * ay) (dwy + 1)
        if r1.1 then
          checkOpPlanRec i j hasFar fx1L fx1R fy1L fy1R fuel r1.2 ax dwx (2 * ay + 1) (dwy + 1)
        else (false, r1.2)
      else (false, rem)

def checkOpCellPlan (i j : Nat) : Bool :=
  let enc := cellPlanEncoded i j
  let need3 := enc % 2 == 1
  let plan := enc / 2
  let iZ : ℤ := (i : ℤ); let jZ : ℤ := (j : ℤ)
  if plan == 6 then
    33 * 64 ≤ 20 * (i + j) && cellLocalZero iZ jZ
  else if need3 then
    let fx1L := farRow4Fast jZ iZ 1
    let fx1R := farRow4Fast jZ iZ 2
    let fy1L := farRow4Fast iZ jZ 1
    let fy1R := farRow4Fast iZ jZ 2
    (checkOpPlanRec iZ jZ true fx1L fx1R fy1L fy1R 16 plan iZ 0 jZ 0).1
  else
    (checkOpPlanRec iZ jZ false zeroRow4 zeroRow4 zeroRow4 zeroRow4 16 plan iZ 0 jZ 0).1

def checkOpFlatPlan (idx : Nat) : Bool :=
  let p := cellOfFlat idx
  checkOpCellPlan p.1 p.2

private lemma farLen_of_cell {i j : Nat} (hsum : i + j < 136) (k : ℤ)
    (hk : k = (j : ℤ) - 1 ∨ k = j ∨ k = (j : ℤ) + 1 ∨ k = (j : ℤ) + 2) :
    k.natAbs > 132 ∨ i < farLen k.natAbs := by
  by_cases h : k.natAbs > 132
  · exact Or.inl h
  · right; dsimp [farLen]; rcases hk with rfl | rfl | rfl | rfl <;> omega

private lemma absurd_diag_fast {ax ay : ℤ} {dwx dwy : Nat}
    (hdiag : (ax + 1) * ((1 <<< dwy : Nat) : ℤ) < ay * ((1 <<< dwx : Nat) : ℤ))
    {x y : ℝ} (hyx : y ≤ x)
    (hx2 : x / hVal ≤ ((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ))
    (hy1 : (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) ≤ y / hVal) : False := by
  have hpX : (0 : ℝ) < ((1 <<< dwx : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpY : (0 : ℝ) < ((1 <<< dwy : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hd : (((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ)) < (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) := by
    rw [div_lt_div_iff₀ hpX hpY]
    have h1 : (((ax + 1) * ((1 <<< dwy : Nat) : ℤ) : ℤ) : ℝ) < ((ay * ((1 <<< dwx : Nat) : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hdiag
    convert h1 using 1 <;> simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, Nat.cast_one]
  have hle : y / hVal ≤ x / hVal := div_le_div_of_nonneg_right hyx hVal_pos.le
  linarith

private lemma leaf_sound_common {i j : Nat} {ax ay : ℤ} {dwx dwy : Nat}
    {vx vy : Row4Iv}
    (hxin : (i : ℤ) * ((1 <<< dwx : Nat) : ℤ) ≤ ax ∧ ax + 1 ≤ ((i : ℤ) + 1) * ((1 <<< dwx : Nat) : ℤ))
    (hyin : (j : ℤ) * ((1 <<< dwy : Nat) : ℤ) ≤ ay ∧ ay + 1 ≤ ((j : ℤ) + 1) * ((1 <<< dwy : Nat) : ℤ))
    (hvx : Row4Valid (j : ℤ) ax dwx vx) (hvy : Row4Valid (i : ℤ) ay dwy vy)
    (hchk : let splNet := mkNet4Iv (buildSplineNetEntry (i : ℤ) (j : ℤ) ax dwx ay dwy vx vy)
            checkOpInterior ax dwx ay dwy splNet = true ∨ checkOpNonInterior ax dwx ay dwy splNet = true)
    {x y : ℝ} (hx0 : 0 < x) (hy0 : 0 < y) (hneR : x + y ≠ rVal)
    (hx1 : (ax : ℝ) / ((1 <<< dwx : Nat) : ℝ) ≤ x / hVal)
    (hx2 : x / hVal ≤ ((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ))
    (hy1 : (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) ≤ y / hVal)
    (hy2 : y / hVal ≤ ((ay + 1 : ℤ) : ℝ) / ((1 <<< dwy : Nat) : ℝ)) :
    0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  have hi0 : (0 : ℤ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
  have hax0 : 0 ≤ ax := le_trans (mul_nonneg hi0 (by positivity)) hxin.1
  have hay0 : 0 ≤ ay := le_trans (mul_nonneg hj0 (by positivity)) hyin.1
  have hpX : (0 : ℝ) < ((1 <<< dwx : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpY : (0 : ℝ) < ((1 <<< dwy : Nat) : ℝ) := by rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpX1 : ((1 <<< (dwx + 1) : Nat) : ℝ) = 2 * ((1 <<< dwx : Nat) : ℝ) := by
    simp only [Nat.shiftLeft_eq, one_mul, pow_succ']; push_cast; ring
  have hpY1 : ((1 <<< (dwy + 1) : Nat) : ℝ) = 2 * ((1 <<< dwy : Nat) : ℝ) := by
    simp only [Nat.shiftLeft_eq, one_mul, pow_succ']; push_cast; ring
  let s : ℝ := ((1 <<< (dwx + 1) : Nat) : ℝ) * (x / hVal) - (2 * ax + 1 : ℤ)
  let t : ℝ := ((1 <<< (dwy + 1) : Nat) : ℝ) * (y / hVal) - (2 * ay + 1 : ℤ)
  have hs1 : -1 ≤ s := by dsimp [s]; rw [hpX1]; push_cast; have := (div_le_iff₀ hpX).mp hx1; linarith
  have hs2 : s ≤ 1 := by dsimp [s]; rw [hpX1]; push_cast; have := (le_div_iff₀ hpX).mp hx2; push_cast at this; linarith
  have ht1 : -1 ≤ t := by dsimp [t]; rw [hpY1]; push_cast; have := (div_le_iff₀ hpY).mp hy1; linarith
  have ht2 : t ≤ 1 := by dsimp [t]; rw [hpY1]; push_cast; have := (le_div_iff₀ hpY).mp hy2; push_cast at this; linarith
  have hxEq : (((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ) + s / ((1 <<< (dwx + 1) : Nat) : ℝ)) * hVal = x := by
    dsimp [s]; field_simp [hVal_pos.ne', (by rw [hpX1]; positivity : ((1 <<< (dwx + 1) : Nat) : ℝ) ≠ 0)]; ring
  have hyEq : (((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ) + t / ((1 <<< (dwy + 1) : Nat) : ℝ)) * hVal = y := by
    dsimp [t]; field_simp [hVal_pos.ne', (by rw [hpY1]; positivity : ((1 <<< (dwy + 1) : Nat) : ℝ) ≠ 0)]; ring
  rw [← hxEq] at hx0 hneR ⊢
  rw [← hyEq] at hy0 hneR ⊢
  obtain ⟨C, hCiv, hCle⟩ := buildSplineNet_sound hxin hyin hvx hvy
  have hCm : ∀ k l : Fin 4, ((net4Get (mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vx vy)) k l).1 : ℝ) / opScale ≤ C k l ∧
      C k l ≤ ((net4Get (mkNet4Iv (buildSplineNetEntry i j ax dwx ay dwy vx vy)) k l).2 : ℝ) / opScale := fun k l => by
    rw [net4Get_mkNet4Iv]; exact hCiv k l
  dsimp only at hchk
  rcases hchk with hint | hnon
  · simpa only [Nat.cast_zero] using checkOpInterior_sound hax0 hay0 hCm hint hs1 hs2 ht1 ht2 hx0 hy0 (hCle hs1 hs2 ht1 ht2)
  · simpa only [Nat.cast_zero] using checkOpNonInterior_sound hax0 hay0 hCm hnon hs1 hs2 ht1 ht2 hx0 hy0 hneR (hCle hs1 hs2 ht1 ht2)

lemma checkOpPlanRec_sound {i j : Nat} (hsum : i + j < 136) {hasFar : Bool}
    {fx1L fx1R fy1L fy1R : Row4}
    (hfarX : hasFar = false ∨ (fx1L = farRow4Fast (j : ℤ) (i : ℤ) 1 ∧ fx1R = farRow4Fast (j : ℤ) (i : ℤ) 2))
    (hfarY : hasFar = false ∨ (fy1L = farRow4Fast (i : ℤ) (j : ℤ) 1 ∧ fy1R = farRow4Fast (i : ℤ) (j : ℤ) 2)) :
    ∀ (fuel plan : Nat) {ax ay : ℤ} {dwx dwy : Nat},
      (i : ℤ) * ((1 <<< dwx : Nat) : ℤ) ≤ ax ∧ ax + 1 ≤ ((i : ℤ) + 1) * ((1 <<< dwx : Nat) : ℤ) →
      (j : ℤ) * ((1 <<< dwy : Nat) : ℤ) ≤ ay ∧ ay + 1 ≤ ((j : ℤ) + 1) * ((1 <<< dwy : Nat) : ℤ) →
      (checkOpPlanRec (i : ℤ) (j : ℤ) hasFar fx1L fx1R fy1L fy1R fuel plan ax dwx ay dwy).1 = true →
      ∀ {x y : ℝ}, 0 < y → y ≤ x → x + y ≠ rVal →
        (ax : ℝ) / ((1 <<< dwx : Nat) : ℝ) ≤ x / hVal →
        x / hVal ≤ ((ax + 1 : ℤ) : ℝ) / ((1 <<< dwx : Nat) : ℝ) →
        (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) ≤ y / hVal →
        y / hVal ≤ ((ay + 1 : ℤ) : ℝ) / ((1 <<< dwy : Nat) : ℝ) →
        0 ≤ aOp (fun a => kCand a.1 a.2) x y
  | 0, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by
      simp [checkOpPlanRec] at hchk
  | fuel + 1, plan, ax, ay, dwx, dwy, hxin, hyin, hchk, x, y, hy0, hyx, hneR, hx1, hx2, hy1, hy2 => by
      unfold checkOpPlanRec at hchk; dsimp only at hchk
      by_cases ht0 : (plan % 8 == 0) = true
      · simp only [ht0, ↓reduceIte] at hchk
        exact False.elim (absurd_diag_fast (of_decide_eq_true hchk) hyx hx2 hy1)
      · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases ht1 : (plan % 8 == 1) = true
        · simp only [ht1, ↓reduceIte] at hchk
          by_cases hguard1 : (!hasFar && (decide (dwx > 2) || decide (dwy > 2))) = true
          · simp only [hguard1, ↓reduceIte] at hchk
            exact False.elim (Bool.false_ne_true hchk)
          · simp only [hguard1, Bool.false_eq_true, ↓reduceIte] at hchk
            have hdwX : dwx ≤ 2 ∨ (fx1L = farRow4Fast (j : ℤ) (i : ℤ) 1 ∧ fx1R = farRow4Fast (j : ℤ) (i : ℤ) 2) := by
              rcases hfarX with rfl | h
              · left; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard1; omega
              · exact Or.inr h
            have hdwY : dwy ≤ 2 ∨ (fy1L = farRow4Fast (i : ℤ) (j : ℤ) 1 ∧ fy1R = farRow4Fast (i : ℤ) (j : ℤ) 2) := by
              rcases hfarY with rfl | h
              · left; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard1; omega
              · exact Or.inr h
            have hvx := getRow4Fast2_valid (Nat.cast_nonneg i)
              (farLen_of_cell hsum _ (Or.inl rfl)) (farLen_of_cell hsum _ (Or.inr (Or.inl rfl)))
              (farLen_of_cell hsum _ (Or.inr (Or.inr (Or.inl rfl)))) (farLen_of_cell hsum _ (Or.inr (Or.inr (Or.inr rfl))))
              hxin hdwX
            have hvy := getRow4Fast2_valid (Nat.cast_nonneg j)
              (farLen_of_cell (by omega : j + i < 136) _ (Or.inl rfl)) (farLen_of_cell (by omega : j + i < 136) _ (Or.inr (Or.inl rfl)))
              (farLen_of_cell (by omega : j + i < 136) _ (Or.inr (Or.inr (Or.inl rfl)))) (farLen_of_cell (by omega : j + i < 136) _ (Or.inr (Or.inr (Or.inr rfl))))
              hyin hdwY
            exact leaf_sound_common hxin hyin hvx hvy (Or.inl hchk) (lt_of_lt_of_le hy0 hyx) hy0 hneR hx1 hx2 hy1 hy2
        · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases ht2 : (plan % 8 == 2) = true
          · simp only [ht2, ↓reduceIte] at hchk
            by_cases hguard2 : (!hasFar && (decide (dwx > 2) || decide (dwy > 2))) = true
            · simp only [hguard2, ↓reduceIte] at hchk
              exact False.elim (Bool.false_ne_true hchk)
            · simp only [hguard2, Bool.false_eq_true, ↓reduceIte] at hchk
              have hdwX : dwx ≤ 2 ∨ (fx1L = farRow4Fast (j : ℤ) (i : ℤ) 1 ∧ fx1R = farRow4Fast (j : ℤ) (i : ℤ) 2) := by
                rcases hfarX with rfl | h
                · left; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard2; omega
                · exact Or.inr h
              have hdwY : dwy ≤ 2 ∨ (fy1L = farRow4Fast (i : ℤ) (j : ℤ) 1 ∧ fy1R = farRow4Fast (i : ℤ) (j : ℤ) 2) := by
                rcases hfarY with rfl | h
                · left; simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard2; omega
                · exact Or.inr h
              have hvx := getRow4Fast2_valid (Nat.cast_nonneg i)
                (farLen_of_cell hsum _ (Or.inl rfl)) (farLen_of_cell hsum _ (Or.inr (Or.inl rfl)))
                (farLen_of_cell hsum _ (Or.inr (Or.inr (Or.inl rfl)))) (farLen_of_cell hsum _ (Or.inr (Or.inr (Or.inr rfl))))
                hxin hdwX
              have hvy := getRow4Fast2_valid (Nat.cast_nonneg j)
                (farLen_of_cell (by omega : j + i < 136) _ (Or.inl rfl)) (farLen_of_cell (by omega : j + i < 136) _ (Or.inr (Or.inl rfl)))
                (farLen_of_cell (by omega : j + i < 136) _ (Or.inr (Or.inr (Or.inl rfl)))) (farLen_of_cell (by omega : j + i < 136) _ (Or.inr (Or.inr (Or.inr rfl))))
                hyin hdwY
              exact leaf_sound_common hxin hyin hvx hvy (Or.inr hchk) (lt_of_lt_of_le hy0 hyx) hy0 hneR hx1 hx2 hy1 hy2
          · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht3 : (plan % 8 == 3) = true
            · simp only [ht3, ↓reduceIte] at hchk
              exact leaf_sound_common hxin hyin (exactRow4Iv_valid j ax dwx) (exactRow4Iv_valid i ay dwy)
                (Or.inl hchk) (lt_of_lt_of_le hy0 hyx) hy0 hneR hx1 hx2 hy1 hy2
            · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases ht4 : (plan % 8 == 4) = true
              · simp only [ht4, ↓reduceIte] at hchk
                set r1 := checkOpPlanRec (i : ℤ) (j : ℤ) hasFar fx1L fx1R fy1L fy1R fuel (plan / 8) (2 * ax) (dwx + 1) ay dwy
                have hr1 : r1.1 = true := by
                  by_contra hf
                  have hfb : r1.1 = false := Bool.eq_false_iff.mpr hf
                  simp [hfb] at hchk
                have hr2 : (checkOpPlanRec (i : ℤ) (j : ℤ) hasFar fx1L fx1R fy1L fy1R fuel r1.2 (2 * ax + 1) (dwx + 1) ay dwy).1 = true := by
                  simpa [hr1] using hchk
                have hpX1 : ((1 <<< (dwx + 1) : Nat) : ℤ) = 2 * ((1 <<< dwx : Nat) : ℤ) := by
                  have h : (1 <<< (dwx + 1) : Nat) = 2 * (1 <<< dwx : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
                  have h' : ((1 <<< (dwx + 1) : Nat) : ℤ) = ((2 * (1 <<< dwx : Nat) : Nat) : ℤ) := congrArg Nat.cast h
                  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
                have hpX1R : ((1 <<< (dwx + 1) : Nat) : ℝ) = 2 * ((1 <<< dwx : Nat) : ℝ) := by
                  have h : (1 <<< (dwx + 1) : Nat) = 2 * (1 <<< dwx : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
                  have h' : ((1 <<< (dwx + 1) : Nat) : ℝ) = ((2 * (1 <<< dwx : Nat) : Nat) : ℝ) := congrArg Nat.cast h
                  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
                let mid : ℝ := ((2 * ax + 1 : ℤ) : ℝ) / ((1 <<< (dwx + 1) : Nat) : ℝ)
                rcases le_total (x / hVal) mid with hm | hm
                · refine checkOpPlanRec_sound hsum hfarX hfarY fuel (plan / 8)
                    ⟨by rw [hpX1, mul_left_comm]; omega, by rw [hpX1, mul_left_comm]; omega⟩ hyin hr1 hy0 hyx hneR ?_ hm hy1 hy2
                  rw [hpX1R]; push_cast; linarith [show (2 * (ax : ℝ)) / (2 * ((1 <<< dwx : Nat) : ℝ)) = (ax : ℝ) / ((1 <<< dwx : Nat) : ℝ) by ring]
                · refine checkOpPlanRec_sound hsum hfarX hfarY fuel r1.2
                    ⟨by rw [hpX1, mul_left_comm]; omega, by rw [hpX1, mul_left_comm]; omega⟩ hyin hr2 hy0 hyx hneR hm ?_ hy1 hy2
                  rw [hpX1R]; push_cast
                  have h2 : (2 * (ax : ℝ) + 1 + 1) / (2 * ((1 <<< dwx : Nat) : ℝ)) = ((ax : ℝ) + 1) / ((1 <<< dwx : Nat) : ℝ) := by ring
                  push_cast at hx2; linarith
              · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases ht5 : (plan % 8 == 5) = true
                · simp only [ht5, ↓reduceIte] at hchk
                  set r1 := checkOpPlanRec (i : ℤ) (j : ℤ) hasFar fx1L fx1R fy1L fy1R fuel (plan / 8) ax dwx (2 * ay) (dwy + 1)
                  have hr1 : r1.1 = true := by
                    by_contra hf
                    have hfb : r1.1 = false := Bool.eq_false_iff.mpr hf
                    simp [hfb] at hchk
                  have hr2 : (checkOpPlanRec (i : ℤ) (j : ℤ) hasFar fx1L fx1R fy1L fy1R fuel r1.2 ax dwx (2 * ay + 1) (dwy + 1)).1 = true := by
                    simpa [hr1] using hchk
                  have hpY1 : ((1 <<< (dwy + 1) : Nat) : ℤ) = 2 * ((1 <<< dwy : Nat) : ℤ) := by
                    have h : (1 <<< (dwy + 1) : Nat) = 2 * (1 <<< dwy : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
                    have h' : ((1 <<< (dwy + 1) : Nat) : ℤ) = ((2 * (1 <<< dwy : Nat) : Nat) : ℤ) := congrArg Nat.cast h
                    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
                  have hpY1R : ((1 <<< (dwy + 1) : Nat) : ℝ) = 2 * ((1 <<< dwy : Nat) : ℝ) := by
                    have h : (1 <<< (dwy + 1) : Nat) = 2 * (1 <<< dwy : Nat) := by simp [Nat.shiftLeft_eq, pow_succ']
                    have h' : ((1 <<< (dwy + 1) : Nat) : ℝ) = ((2 * (1 <<< dwy : Nat) : Nat) : ℝ) := congrArg Nat.cast h
                    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h'
                  let mid : ℝ := ((2 * ay + 1 : ℤ) : ℝ) / ((1 <<< (dwy + 1) : Nat) : ℝ)
                  rcases le_total (y / hVal) mid with hm | hm
                  · refine checkOpPlanRec_sound hsum hfarX hfarY fuel (plan / 8) hxin
                      ⟨by rw [hpY1, mul_left_comm]; omega, by rw [hpY1, mul_left_comm]; omega⟩ hr1 hy0 hyx hneR hx1 hx2 ?_ hm
                    rw [hpY1R]; push_cast; linarith [show (2 * (ay : ℝ)) / (2 * ((1 <<< dwy : Nat) : ℝ)) = (ay : ℝ) / ((1 <<< dwy : Nat) : ℝ) by ring]
                  · refine checkOpPlanRec_sound hsum hfarX hfarY fuel r1.2 hxin
                      ⟨by rw [hpY1, mul_left_comm]; omega, by rw [hpY1, mul_left_comm]; omega⟩ hr2 hy0 hyx hneR hx1 hx2 hm ?_
                    rw [hpY1R]; push_cast
                    have h2 : (2 * (ay : ℝ) + 1 + 1) / (2 * ((1 <<< dwy : Nat) : ℝ)) = ((ay : ℝ) + 1) / ((1 <<< dwy : Nat) : ℝ) := by ring
                    push_cast at hy2; linarith
                · simp only [ht5, Bool.false_eq_true, ↓reduceIte] at hchk

lemma checkOpCellPlan_sound {i j : Nat} (hsum : i + j < 136) (hchk : checkOpCellPlan i j = true)
    {x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hneR : x + y ≠ rVal)
    (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1)
    (hy1 : (j : ℝ) ≤ y / hVal) (hy2 : y / hVal ≤ (j : ℝ) + 1) :
    0 ≤ aOp (fun a => kCand a.1 a.2) x y := by
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  unfold checkOpCellPlan at hchk; dsimp only at hchk
  split_ifs at hchk with hskip hneed3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hsp0 : kSpline x y = 0 := by
      rw [kSpline_local_eq (i := (i : ℤ)) (j := (j : ℤ)) (by exact_mod_cast hx1) (by exact_mod_cast hx2)
        (by exact_mod_cast hy1) (by exact_mod_cast hy2)]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      have h1 := allRange_spec _ 2 0 4 (by norm_num) hchk.2 m.1 (Nat.zero_le _) m.2
      have h0 := of_decide_eq_true (allRange_spec _ 2 0 4 (by norm_num) h1 n.1 (Nat.zero_le _) n.2)
      simp [h0]
    have hrad0 : kRad x y = 0 := by
      have hsumR : rVal ≤ |x| + |y| := by
        rw [abs_of_pos hx0, abs_of_pos hy0]
        have hh : hVal = 1 / 64 := by norm_num [hVal, hInv]
        have h1 : (33 : ℝ) * 64 ≤ 20 * ((i : ℝ) + j) := by exact_mod_cast hchk.1
        dsimp [rVal]; rw [hh] at hx1 hy1; linarith
      dsimp only [kRad]
      by_cases hle : |x| + |y| ≤ rVal
      · have heq : |x| + |y| = rVal := le_antisymm hle hsumR
        have hne0 : ¬(x = 0 ∧ y = 0) := fun h => hx0.ne' h.1
        simp [hne0, heq]
      · simp [hle]
    exact aOp_kCand_nonneg_of_kCand_zero hx0 hy0 (by simp [kCand, hsp0, hrad0])
  · exact checkOpPlanRec_sound hsum (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) 16 (cellPlanEncoded i j / 2)
      ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ hchk hy0 hyx hneR
      (by simpa using hx1) (by simpa using hx2) (by simpa using hy1) (by simpa using hy2)
  · exact checkOpPlanRec_sound hsum (Or.inl rfl) (Or.inl rfl) 16 (cellPlanEncoded i j / 2)
      ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ hchk hy0 hyx hneR
      (by simpa using hx1) (by simpa using hx2) (by simpa using hy1) (by simpa using hy2)

end C47aHardyLittlewoodUB
