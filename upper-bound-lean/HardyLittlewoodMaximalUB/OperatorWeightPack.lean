module

public import HardyLittlewoodMaximalUB.OperatorWeightPack0
public import HardyLittlewoodMaximalUB.OperatorWeightPack1
public import HardyLittlewoodMaximalUB.OperatorWeightPack2
public import HardyLittlewoodMaximalUB.OperatorWeightPack3


@[expose] public section

namespace C47aHardyLittlewoodUB

def packWPos (an : Nat) : Nat :=
  if an < 33 then packWPosS0 an
  else if an < 66 then packWPosS1 an
  else if an < 99 then packWPosS2 an
  else packWPosS3 an

def packWNeg (an : Nat) : Nat :=
  if an < 33 then packWNegS0 an
  else if an < 66 then packWNegS1 an
  else if an < 99 then packWNegS2 an
  else packWNegS3 an

lemma packW_spec {an : Nat} (han : an ≤ 132) :
    packWPos an = packRange farBits (wPosFn an) 10 0 269 ∧
    packWNeg an = packRange farBits (wNegFn an) 10 0 269 ∧
    sumNatRange (wPosFn an) 269 0 < 1 <<< 38 ∧
    sumNatRange (wNegFn an) 269 0 < 1 <<< 38 ∧
    sumNatRange (wPosFn an) 269 0 = sumNatRange (wNegFn an) 269 0 := by
  unfold packWPos packWNeg
  by_cases h0 : an < 33
  · simp only [h0, ↓reduceIte]
    exact of_decide_eq_true (allRange_spec checkWPackS0 6 0 33 (by norm_num) wPackS0_valid an (Nat.zero_le _) h0)
  · simp only [h0, ↓reduceIte]
    by_cases h1 : an < 66
    · simp only [h1, ↓reduceIte]
      exact of_decide_eq_true (allRange_spec checkWPackS1 6 33 33 (by norm_num) wPackS1_valid an (by omega) h1)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : an < 99
      · simp only [h2, ↓reduceIte]
        exact of_decide_eq_true (allRange_spec checkWPackS2 6 66 33 (by norm_num) wPackS2_valid an (by omega) h2)
      · simp only [h2, ↓reduceIte]
        exact of_decide_eq_true (allRange_spec checkWPackS3 6 99 34 (by norm_num) wPackS3_valid an (by omega) (by omega))

def wFastFromPack (pwP pwN : Nat) (k : ℤ) : ℤ :=
  if k < -134 || k > 134 then 0
  else
    let u := (k + 134).toNat
    (((pwP >>> (farBits * u)) % farBase : Nat) : ℤ) - (((pwN >>> (farBits * u)) % farBase : Nat) : ℤ)

lemma wFastFromPack_eq {n : ℤ} (hn : n.natAbs ≤ 132) (k : ℤ) :
    wFastFromPack (packWPos n.natAbs) (packWNeg n.natAbs) k = fourthDiffWeight n k := by
  obtain ⟨hpP, hpN, hsP, hsN, _⟩ := packW_spec hn
  unfold wFastFromPack
  by_cases hk : k < -134 ∨ k > 134
  · have hb : (decide (k < -134) || decide (k > 134)) = true := by simp [hk]
    simp only [hb, ↓reduceIte]
    have hgt134 : 134 < |n| + |k| := by
      have : 134 < |k| := by rw [lt_abs]; omega
      linarith [abs_nonneg n]
    exact (fourthDiffWeight_eq_zero_of_sum_gt hgt134).symm
  · have hb : (decide (k < -134) || decide (k > 134)) = false := by simp [Bool.or_eq_false_iff]; omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact fourthDiffWeight_from_pack hpP hpN hsP hsN rfl (by omega) (by omega)

end C47aHardyLittlewoodUB
