module

public import HardyLittlewoodMaximalUB.OperatorWeightPack0
public import HardyLittlewoodMaximalUB.OperatorWeightPack1
public import HardyLittlewoodMaximalUB.OperatorWeightPack2
public import HardyLittlewoodMaximalUB.OperatorWeightPack3
public import HardyLittlewoodMaximalUB.OperatorWeightPack4
public import HardyLittlewoodMaximalUB.OperatorWeightPack5
public import HardyLittlewoodMaximalUB.OperatorWeightPack6
public import HardyLittlewoodMaximalUB.OperatorWeightPack7


@[expose] public section

namespace C47aHardyLittlewoodUB

def packWPos (an : Nat) : Nat :=
  if an < 20 then packWPosS0 an
  else if an < 40 then packWPosS1 an
  else if an < 60 then packWPosS2 an
  else if an < 80 then packWPosS3 an
  else if an < 100 then packWPosS4 an
  else if an < 120 then packWPosS5 an
  else if an < 140 then packWPosS6 an
  else packWPosS7 an

def packWNeg (an : Nat) : Nat :=
  if an < 20 then packWNegS0 an
  else if an < 40 then packWNegS1 an
  else if an < 60 then packWNegS2 an
  else if an < 80 then packWNegS3 an
  else if an < 100 then packWNegS4 an
  else if an < 120 then packWNegS5 an
  else if an < 140 then packWNegS6 an
  else packWNegS7 an

lemma packW_spec {an : Nat} (han : an ≤ 160) :
    packWPos an = packRange farBits (wPosFn an) 10 0 325 ∧
    packWNeg an = packRange farBits (wNegFn an) 10 0 325 ∧
    sumNatRange (wPosFn an) 325 0 < 1 <<< 38 ∧
    sumNatRange (wNegFn an) 325 0 < 1 <<< 38 ∧
    sumNatRange (wPosFn an) 325 0 = sumNatRange (wNegFn an) 325 0 := by
  unfold packWPos packWNeg
  by_cases h0 : an < 20
  · simp only [h0, ↓reduceIte]
    exact of_decide_eq_true (wPackS0_valid an (Nat.zero_le _) h0)
  · simp only [h0, ↓reduceIte]
    by_cases h1 : an < 40
    · simp only [h1, ↓reduceIte]
      exact of_decide_eq_true (wPackS1_valid an (by omega) h1)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : an < 60
      · simp only [h2, ↓reduceIte]
        exact of_decide_eq_true (wPackS2_valid an (by omega) h2)
      · simp only [h2, ↓reduceIte]
        by_cases h3 : an < 80
        · simp only [h3, ↓reduceIte]
          exact of_decide_eq_true (wPackS3_valid an (by omega) h3)
        · simp only [h3, ↓reduceIte]
          by_cases h4 : an < 100
          · simp only [h4, ↓reduceIte]
            exact of_decide_eq_true (wPackS4_valid an (by omega) h4)
          · simp only [h4, ↓reduceIte]
            by_cases h5 : an < 120
            · simp only [h5, ↓reduceIte]
              exact of_decide_eq_true (wPackS5_valid an (by omega) h5)
            · simp only [h5, ↓reduceIte]
              by_cases h6 : an < 140
              · simp only [h6, ↓reduceIte]
                exact of_decide_eq_true (wPackS6_valid an (by omega) h6)
              · simp only [h6, ↓reduceIte]
                exact of_decide_eq_true (wPackS7_valid an (by omega) (by omega))

def wFastFromPack (pwP pwN : Nat) (k : ℤ) : ℤ :=
  if k < -162 || k > 162 then 0
  else
    let u := (k + 162).toNat
    (((pwP >>> (farBits * u)) % farBase : Nat) : ℤ) - (((pwN >>> (farBits * u)) % farBase : Nat) : ℤ)

lemma wFastFromPack_eq {n : ℤ} (hn : n.natAbs ≤ 160) (k : ℤ) :
    wFastFromPack (packWPos n.natAbs) (packWNeg n.natAbs) k = fourthDiffWeight n k := by
  obtain ⟨hpP, hpN, hsP, hsN, _⟩ := packW_spec hn
  unfold wFastFromPack
  by_cases hk : k < -162 ∨ k > 162
  · have hb : (decide (k < -162) || decide (k > 162)) = true := by simp [hk]
    simp only [hb, ↓reduceIte]
    have hgt162 : 162 < |n| + |k| := by
      have : 162 < |k| := by rw [lt_abs]; omega
      linarith [abs_nonneg n]
    exact (fourthDiffWeight_eq_zero_of_sum_gt hgt162).symm
  · have hb : (decide (k < -162) || decide (k > 162)) = false := by simp [Bool.or_eq_false_iff]; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact fourthDiffWeight_from_pack hpP hpN hsP hsN rfl (by omega) (by omega)

end C47aHardyLittlewoodUB
