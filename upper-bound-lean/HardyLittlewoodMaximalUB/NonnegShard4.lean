module

public import HardyLittlewoodMaximalUB.NonnegCore
import HardyLittlewoodMaximalUB.NonnegShard0


@[expose] public section

namespace C47aHardyLittlewoodUB

private def rowPlan_9 (i : Nat) : List Nat :=
  match i with
  | 92 => [1]
  | 93 => [1]
  | 94 => [2, 208]
  | 95 => [3, 4, 3, 2, 209, 4, 3, 2, 209, 2, 209, 3, 2, 209, 2, 210, 2, 210, 4, 3, 4, 2, 210, 2, 210, 2, 210, 3, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 1, 3, 4, 3, 4, 2, 211, 1, 1, 1, 1, 3, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 4, 3, 4, 2, 211, 1, 1, 1, 3, 4, 3, 4, 2, 211, 1, 1, 1, 1, 3, 4, 3, 2, 211, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 1, 1, 4, 3, 4, 3, 4, 3, 2, 211, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 3, 4, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 1, 1, 3, 4, 3, 4, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 4, 2, 211, 1, 1, 1, 3, 4, 3, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 4, 2, 211, 3, 4, 2, 211, 1, 1, 3, 4, 3, 4, 3, 2, 211, 1, 1, 1, 1, 1, 1, 4, 3, 4, 2, 211, 1, 1, 1, 1, 1]
  | 96 => [3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 4, 3, 4, 3, 4, 3, 4, 2, 211, 1, 1, 1, 1, 1, 1, 1]
  | 97 => [3, 1, 4, 1, 3, 4, 1, 3, 1, 1, 1]
  | 98 => [3, 4, 3, 4, 1, 1, 4, 3, 1, 4, 1, 1, 1, 1, 4, 3, 4, 1, 1, 1, 1]
  | 99 => [1]
  | 100 => [1]
  | _ => []

private theorem c2_r9_c0 : allRange (fun i => checkC2CellPlan i 9 (rowPlan_9 i)) 7 65 36 = true := by decide +kernel

private lemma row_9_valid (i : Nat) (hi1 : 65 ≤ i) (hi2 : i < 101) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((9 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((9 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 9 (rowPlan_9 i) = true := by
    exact allRange_spec _ 6 65 36 (by norm_num) c2_r9_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_10 (i : Nat) : List Nat :=
  match i with
  | 91 => [1]
  | 92 => [1]
  | 93 => [1]
  | 94 => [3, 2, 210, 4, 2, 210, 3, 4, 2, 211, 3, 4, 1, 1, 1, 1]
  | 95 => [3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 1, 1, 1, 4, 3, 4, 3, 4, 3, 4, 2, 211, 1, 4, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 96 => [1]
  | 97 => [3, 4, 3, 1, 4, 1, 1, 1, 4, 3, 4, 3, 4, 1, 1, 1, 1, 1, 1]
  | 98 => [1]
  | 99 => [1]
  | _ => []

private theorem c2_r10_c0 : allRange (fun i => checkC2CellPlan i 10 (rowPlan_10 i)) 7 64 36 = true := by decide +kernel

private lemma row_10_valid (i : Nat) (hi1 : 64 ≤ i) (hi2 : i < 100) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((10 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((10 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 10 (rowPlan_10 i) = true := by
    exact allRange_spec _ 6 64 36 (by norm_num) c2_r10_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_11 (i : Nat) : List Nat :=
  match i with
  | 90 => [1]
  | 91 => [1]
  | 92 => [1]
  | 93 => [1]
  | 94 => [3, 1, 4, 3, 1, 1, 1]
  | 95 => [3, 1, 4, 1, 1]
  | 96 => [3, 4, 3, 1, 4, 1, 1, 1, 4, 1, 1]
  | 97 => [1]
  | 98 => [1]
  | _ => []

private theorem c2_r11_c0 : allRange (fun i => checkC2CellPlan i 11 (rowPlan_11 i)) 7 63 36 = true := by decide +kernel

private lemma row_11_valid (i : Nat) (hi1 : 63 ≤ i) (hi2 : i < 99) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((11 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((11 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 11 (rowPlan_11 i) = true := by
    exact allRange_spec _ 6 63 36 (by norm_num) c2_r11_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_12 (i : Nat) : List Nat :=
  match i with
  | 90 => [1]
  | 91 => [1]
  | 92 => [1]
  | 93 => [3, 4, 1, 1, 4, 3, 4, 1, 3, 1, 1, 1, 3, 4, 3, 1, 1, 1, 1]
  | 94 => [1]
  | 95 => [3, 4, 3, 1, 1, 3, 1, 1, 4, 1, 1]
  | 96 => [1]
  | 97 => [1]
  | _ => []

private theorem c2_r12_c0 : allRange (fun i => checkC2CellPlan i 12 (rowPlan_12 i)) 7 62 36 = true := by decide +kernel

private lemma row_12_valid (i : Nat) (hi1 : 62 ≤ i) (hi2 : i < 98) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((12 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((12 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 12 (rowPlan_12 i) = true := by
    exact allRange_spec _ 6 62 36 (by norm_num) c2_r12_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_13 (i : Nat) : List Nat :=
  match i with
  | 89 => [1]
  | 90 => [1]
  | 91 => [1]
  | 92 => [3, 4, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 3, 4, 3, 4, 1, 3, 1, 1, 1, 3, 1, 1, 1]
  | 93 => [1]
  | 94 => [3, 4, 1, 1, 4, 3, 1, 1, 3, 4, 1, 1, 1]
  | 95 => [1]
  | 96 => [1]
  | _ => []

private theorem c2_r13_c0 : allRange (fun i => checkC2CellPlan i 13 (rowPlan_13 i)) 7 61 36 = true := by decide +kernel

private lemma row_13_valid (i : Nat) (hi1 : 61 ≤ i) (hi2 : i < 97) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((13 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((13 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 13 (rowPlan_13 i) = true := by
    exact allRange_spec _ 6 61 36 (by norm_num) c2_r13_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_14 (i : Nat) : List Nat :=
  match i with
  | 88 => [1]
  | 89 => [1]
  | 90 => [1]
  | 91 => [3, 1, 4, 1, 3, 1, 1]
  | 92 => [3, 1, 1]
  | 93 => [3, 4, 1, 3, 1, 4, 1, 1, 4, 1, 3, 4, 3, 1, 1, 1, 1]
  | 94 => [1]
  | 95 => [1]
  | _ => []

private theorem c2_r14_c0 : allRange (fun i => checkC2CellPlan i 14 (rowPlan_14 i)) 7 60 36 = true := by decide +kernel

private lemma row_14_valid (i : Nat) (hi1 : 60 ≤ i) (hi2 : i < 96) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((14 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((14 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 14 (rowPlan_14 i) = true := by
    exact allRange_spec _ 6 60 36 (by norm_num) c2_r14_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_15 (i : Nat) : List Nat :=
  match i with
  | 87 => [1]
  | 88 => [1]
  | 89 => [1]
  | 90 => [1]
  | 91 => [3, 1, 4, 3, 4, 3, 1, 1, 1, 1, 1]
  | 92 => [1]
  | 93 => [3, 1, 1]
  | 94 => [1]
  | _ => []

private theorem c2_r15_c0 : allRange (fun i => checkC2CellPlan i 15 (rowPlan_15 i)) 7 59 36 = true := by decide +kernel

private lemma row_15_valid (i : Nat) (hi1 : 59 ≤ i) (hi2 : i < 95) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((15 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((15 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 15 (rowPlan_15 i) = true := by
    exact allRange_spec _ 6 59 36 (by norm_num) c2_r15_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_16 (i : Nat) : List Nat :=
  match i with
  | 86 => [1]
  | 87 => [1]
  | 88 => [1]
  | 89 => [1]
  | 90 => [3, 4, 3, 1, 4, 1, 1, 1, 4, 3, 4, 1, 3, 4, 1, 1, 1, 1, 3, 1, 1]
  | 91 => [1]
  | 92 => [1]
  | _ => []

private theorem c2_r16_c0 : allRange (fun i => checkC2CellPlan i 16 (rowPlan_16 i)) 7 58 36 = true := by decide +kernel

private lemma row_16_valid (i : Nat) (hi1 : 58 ≤ i) (hi2 : i < 94) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((16 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((16 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 16 (rowPlan_16 i) = true := by
    exact allRange_spec _ 6 58 36 (by norm_num) c2_r16_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_17 (i : Nat) : List Nat :=
  match i with
  | 85 => [1]
  | 86 => [1]
  | 87 => [1]
  | 88 => [1]
  | 89 => [3, 4, 3, 1, 1, 3, 1, 4, 3, 1, 4, 1, 1, 1, 4, 1, 3, 4, 1, 1, 1]
  | 90 => [1]
  | 91 => [1]
  | _ => []

private theorem c2_r17_c0 : allRange (fun i => checkC2CellPlan i 17 (rowPlan_17 i)) 7 57 36 = true := by decide +kernel

private lemma row_17_valid (i : Nat) (hi1 : 57 ≤ i) (hi2 : i < 93) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((17 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((17 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 17 (rowPlan_17 i) = true := by
    exact allRange_spec _ 6 57 36 (by norm_num) c2_r17_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_18 (i : Nat) : List Nat :=
  match i with
  | 84 => [1]
  | 85 => [1]
  | 86 => [1]
  | 87 => [1]
  | 88 => [3, 4, 1, 3, 1, 4, 3, 1, 4, 1, 1, 1, 4, 3, 4, 1, 3, 1, 1, 1, 3, 4, 3, 4, 1, 1, 1, 1, 1]
  | 89 => [1]
  | 90 => [1]
  | _ => []

private theorem c2_r18_c0 : allRange (fun i => checkC2CellPlan i 18 (rowPlan_18 i)) 7 56 36 = true := by decide +kernel

private lemma row_18_valid (i : Nat) (hi1 : 56 ≤ i) (hi2 : i < 92) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((18 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((18 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 18 (rowPlan_18 i) = true := by
    exact allRange_spec _ 6 56 36 (by norm_num) c2_r18_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_19 (i : Nat) : List Nat :=
  match i with
  | 83 => [1]
  | 84 => [1]
  | 85 => [1]
  | 86 => [1]
  | 87 => [3, 4, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 3, 4, 3, 4, 1, 1, 4, 1, 1, 1, 1]
  | 88 => [1]
  | 89 => [1]
  | _ => []

private theorem c2_r19_c0 : allRange (fun i => checkC2CellPlan i 19 (rowPlan_19 i)) 7 55 36 = true := by decide +kernel

private lemma row_19_valid (i : Nat) (hi1 : 55 ≤ i) (hi2 : i < 91) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((19 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((19 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 19 (rowPlan_19 i) = true := by
    exact allRange_spec _ 6 55 36 (by norm_num) c2_r19_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_20 (i : Nat) : List Nat :=
  match i with
  | 82 => [1]
  | 83 => [1]
  | 84 => [1]
  | 85 => [1]
  | 86 => [3, 4, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 3, 4, 3, 4, 1, 1, 4, 1, 1, 1, 4, 1, 1]
  | 87 => [1]
  | 88 => [1]
  | _ => []

private theorem c2_r20_c0 : allRange (fun i => checkC2CellPlan i 20 (rowPlan_20 i)) 7 54 36 = true := by decide +kernel

private lemma row_20_valid (i : Nat) (hi1 : 54 ≤ i) (hi2 : i < 90) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((20 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((20 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 20 (rowPlan_20 i) = true := by
    exact allRange_spec _ 6 54 36 (by norm_num) c2_r20_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_21 (i : Nat) : List Nat :=
  match i with
  | 81 => [1]
  | 82 => [1]
  | 83 => [1]
  | 84 => [1]
  | 85 => [3, 4, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 3, 4, 3, 4, 1, 1, 4, 1, 3, 1, 1, 1, 4, 1, 1]
  | 86 => [1]
  | 87 => [1]
  | _ => []

private theorem c2_r21_c0 : allRange (fun i => checkC2CellPlan i 21 (rowPlan_21 i)) 7 53 36 = true := by decide +kernel

private lemma row_21_valid (i : Nat) (hi1 : 53 ≤ i) (hi2 : i < 89) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((21 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((21 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 21 (rowPlan_21 i) = true := by
    exact allRange_spec _ 6 53 36 (by norm_num) c2_r21_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_22 (i : Nat) : List Nat :=
  match i with
  | 80 => [1]
  | 81 => [1]
  | 82 => [1]
  | 83 => [1]
  | 84 => [3, 4, 1, 1, 4, 1, 3, 4, 3, 1, 1, 3, 1, 1, 4, 1, 1]
  | 85 => [1]
  | 86 => [1]
  | _ => []

private theorem c2_r22_c0 : allRange (fun i => checkC2CellPlan i 22 (rowPlan_22 i)) 7 52 36 = true := by decide +kernel

private lemma row_22_valid (i : Nat) (hi1 : 52 ≤ i) (hi2 : i < 88) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((22 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((22 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 22 (rowPlan_22 i) = true := by
    exact allRange_spec _ 6 52 36 (by norm_num) c2_r22_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_23 (i : Nat) : List Nat :=
  match i with
  | 80 => [1]
  | 81 => [1]
  | 82 => [1]
  | 83 => [3, 1, 4, 1, 3, 4, 1, 3, 1, 4, 1, 1, 4, 1, 3, 4, 1, 1, 1]
  | 84 => [3, 1, 1]
  | 85 => [1]
  | _ => []

private theorem c2_r23_c0 : allRange (fun i => checkC2CellPlan i 23 (rowPlan_23 i)) 7 51 36 = true := by decide +kernel

private lemma row_23_valid (i : Nat) (hi1 : 51 ≤ i) (hi2 : i < 87) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((23 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((23 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 23 (rowPlan_23 i) = true := by
    exact allRange_spec _ 6 51 36 (by norm_num) c2_r23_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_24 (i : Nat) : List Nat :=
  match i with
  | 79 => [1]
  | 80 => [1]
  | 81 => [1]
  | 82 => [3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 1]
  | 83 => [3, 4, 1, 1, 4, 3, 1, 1, 1]
  | 84 => [1]
  | _ => []

private theorem c2_r24_c0 : allRange (fun i => checkC2CellPlan i 24 (rowPlan_24 i)) 7 50 36 = true := by decide +kernel

private lemma row_24_valid (i : Nat) (hi1 : 50 ≤ i) (hi2 : i < 86) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((24 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((24 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 24 (rowPlan_24 i) = true := by
    exact allRange_spec _ 6 50 36 (by norm_num) c2_r24_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_25 (i : Nat) : List Nat :=
  match i with
  | 78 => [1]
  | 79 => [1]
  | 80 => [1]
  | 81 => [3, 1, 4, 1, 3, 4, 1, 3, 1, 4, 1, 1, 4, 1, 3, 4, 3, 1, 1, 1, 1]
  | 82 => [3, 4, 1, 3, 4, 1, 1, 1, 4, 3, 1, 1, 1]
  | 83 => [1]
  | _ => []

private theorem c2_r25_c0 : allRange (fun i => checkC2CellPlan i 25 (rowPlan_25 i)) 7 49 36 = true := by decide +kernel

private lemma row_25_valid (i : Nat) (hi1 : 49 ≤ i) (hi2 : i < 85) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((25 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((25 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 25 (rowPlan_25 i) = true := by
    exact allRange_spec _ 6 49 36 (by norm_num) c2_r25_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_26 (i : Nat) : List Nat :=
  match i with
  | 77 => [1]
  | 78 => [1]
  | 79 => [1]
  | 80 => [3, 1, 4, 1, 3, 1, 4, 1, 3, 1, 1]
  | 81 => [3, 4, 1, 3, 4, 1, 1, 1, 4, 3, 1, 1, 1]
  | 82 => [1]
  | 83 => [1]
  | _ => []

private theorem c2_r26_c0 : allRange (fun i => checkC2CellPlan i 26 (rowPlan_26 i)) 7 48 36 = true := by decide +kernel

private lemma row_26_valid (i : Nat) (hi1 : 48 ≤ i) (hi2 : i < 84) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((26 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((26 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 26 (rowPlan_26 i) = true := by
    exact allRange_spec _ 6 48 36 (by norm_num) c2_r26_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_27 (i : Nat) : List Nat :=
  match i with
  | 76 => [1]
  | 77 => [1]
  | 78 => [1]
  | 79 => [3, 1, 4, 1, 3, 1, 4, 1, 3, 1, 1]
  | 80 => [3, 4, 3, 1, 4, 1, 1, 3, 4, 1, 1, 1, 4, 3, 4, 3, 1, 1, 1, 1, 1]
  | 81 => [1]
  | 82 => [1]
  | _ => []

private theorem c2_r27_c0 : allRange (fun i => checkC2CellPlan i 27 (rowPlan_27 i)) 7 47 36 = true := by decide +kernel

private lemma row_27_valid (i : Nat) (hi1 : 47 ≤ i) (hi2 : i < 83) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((27 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((27 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 27 (rowPlan_27 i) = true := by
    exact allRange_spec _ 6 47 36 (by norm_num) c2_r27_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_28 (i : Nat) : List Nat :=
  match i with
  | 75 => [1]
  | 76 => [1]
  | 77 => [1]
  | 78 => [3, 1, 4, 1, 3, 1, 1]
  | 79 => [3, 4, 3, 1, 4, 1, 1, 1, 4, 3, 4, 3, 4, 1, 1, 1, 1, 1, 1]
  | 80 => [1]
  | 81 => [1]
  | _ => []

private theorem c2_r28_c0 : allRange (fun i => checkC2CellPlan i 28 (rowPlan_28 i)) 7 46 36 = true := by decide +kernel

private lemma row_28_valid (i : Nat) (hi1 : 46 ≤ i) (hi2 : i < 82) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((28 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((28 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 28 (rowPlan_28 i) = true := by
    exact allRange_spec _ 6 46 36 (by norm_num) c2_r28_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_29 (i : Nat) : List Nat :=
  match i with
  | 74 => [1]
  | 75 => [1]
  | 76 => [1]
  | 77 => [3, 1, 4, 1, 3, 1, 1]
  | 78 => [3, 4, 3, 1, 4, 1, 1, 1, 4, 3, 4, 3, 4, 1, 3, 1, 1, 4, 1, 1, 3, 1, 1, 1, 1]
  | 79 => [1]
  | 80 => [1]
  | _ => []

private theorem c2_r29_c0 : allRange (fun i => checkC2CellPlan i 29 (rowPlan_29 i)) 7 45 36 = true := by decide +kernel

private lemma row_29_valid (i : Nat) (hi1 : 45 ≤ i) (hi2 : i < 81) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((29 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((29 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 29 (rowPlan_29 i) = true := by
    exact allRange_spec _ 6 45 36 (by norm_num) c2_r29_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_30 (i : Nat) : List Nat :=
  match i with
  | 73 => [1]
  | 74 => [1]
  | 75 => [1]
  | 76 => [3, 1, 1]
  | 77 => [3, 4, 3, 1, 4, 1, 3, 1, 4, 1, 1, 1, 4, 3, 4, 3, 1, 1, 3, 4, 3, 1, 1, 1, 1, 1, 1]
  | 78 => [1]
  | 79 => [1]
  | _ => []

private theorem c2_r30_c0 : allRange (fun i => checkC2CellPlan i 30 (rowPlan_30 i)) 7 44 36 = true := by decide +kernel

private lemma row_30_valid (i : Nat) (hi1 : 44 ≤ i) (hi2 : i < 80) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((30 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((30 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 30 (rowPlan_30 i) = true := by
    exact allRange_spec _ 6 44 36 (by norm_num) c2_r30_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_31 (i : Nat) : List Nat :=
  match i with
  | 72 => [1]
  | 73 => [1]
  | 74 => [1]
  | 75 => [3, 1, 1]
  | 76 => [3, 4, 3, 1, 4, 1, 3, 1, 4, 1, 1, 1, 4, 3, 4, 3, 1, 1, 3, 4, 3, 4, 1, 1, 1, 1, 1, 1, 1]
  | 77 => [1]
  | 78 => [1]
  | _ => []

private theorem c2_r31_c0 : allRange (fun i => checkC2CellPlan i 31 (rowPlan_31 i)) 7 43 36 = true := by decide +kernel

private lemma row_31_valid (i : Nat) (hi1 : 43 ≤ i) (hi2 : i < 79) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((31 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((31 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 31 (rowPlan_31 i) = true := by
    exact allRange_spec _ 6 43 36 (by norm_num) c2_r31_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_32 (i : Nat) : List Nat :=
  match i with
  | 71 => [1]
  | 72 => [1]
  | 73 => [1]
  | 74 => [1]
  | 75 => [3, 4, 3, 1, 4, 1, 3, 1, 4, 3, 1, 1, 3, 1, 4, 1, 1, 3, 1, 1, 4, 3, 4, 1, 3, 4, 1, 1, 1, 1, 1]
  | 76 => [1]
  | 77 => [1]
  | _ => []

private theorem c2_r32_c0 : allRange (fun i => checkC2CellPlan i 32 (rowPlan_32 i)) 7 42 36 = true := by decide +kernel

private lemma row_32_valid (i : Nat) (hi1 : 42 ≤ i) (hi2 : i < 78) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((32 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((32 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 32 (rowPlan_32 i) = true := by
    exact allRange_spec _ 6 42 36 (by norm_num) c2_r32_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_33 (i : Nat) : List Nat :=
  match i with
  | 70 => [1]
  | 71 => [1]
  | 72 => [1]
  | 73 => [1]
  | 74 => [3, 4, 3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 3, 1, 1, 3, 1, 1, 4, 3, 4, 1, 3, 4, 1, 1, 1, 1, 1]
  | 75 => [1]
  | 76 => [1]
  | _ => []

private theorem c2_r33_c0 : allRange (fun i => checkC2CellPlan i 33 (rowPlan_33 i)) 7 41 36 = true := by decide +kernel

private lemma row_33_valid (i : Nat) (hi1 : 41 ≤ i) (hi2 : i < 77) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((33 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((33 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 33 (rowPlan_33 i) = true := by
    exact allRange_spec _ 6 41 36 (by norm_num) c2_r33_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_34 (i : Nat) : List Nat :=
  match i with
  | 69 => [1]
  | 70 => [1]
  | 71 => [1]
  | 72 => [1]
  | 73 => [3, 4, 3, 1, 4, 1, 3, 4, 1, 1, 4, 3, 1, 1, 3, 4, 3, 1, 1, 1, 1, 3, 1, 1, 4, 3, 4, 1, 1, 1, 1]
  | 74 => [1]
  | 75 => [1]
  | _ => []

private theorem c2_r34_c0 : allRange (fun i => checkC2CellPlan i 34 (rowPlan_34 i)) 7 40 36 = true := by decide +kernel

private lemma row_34_valid (i : Nat) (hi1 : 40 ≤ i) (hi2 : i < 76) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((34 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((34 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 34 (rowPlan_34 i) = true := by
    exact allRange_spec _ 6 40 36 (by norm_num) c2_r34_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

theorem nonnegShard4_valid (j i : Nat) (hj_lo : 9 ≤ j) (hj_hi : j < 35) (hi1 : max j (74 - j) ≤ i) (hi2 : i < 110 - j) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : (j : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ (j : ℝ) + 1) : 0 ≤ kCand x y := by
  by_cases hr0 : j = 9
  · subst hr0; exact row_9_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
  ·
    by_cases hr1 : j = 10
    · subst hr1; exact row_10_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
    ·
      by_cases hr2 : j = 11
      · subst hr2; exact row_11_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
      ·
        by_cases hr3 : j = 12
        · subst hr3; exact row_12_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
        ·
          by_cases hr4 : j = 13
          · subst hr4; exact row_13_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
          ·
            by_cases hr5 : j = 14
            · subst hr5; exact row_14_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
            ·
              by_cases hr6 : j = 15
              · subst hr6; exact row_15_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
              ·
                by_cases hr7 : j = 16
                · subst hr7; exact row_16_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                ·
                  by_cases hr8 : j = 17
                  · subst hr8; exact row_17_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                  ·
                    by_cases hr9 : j = 18
                    · subst hr9; exact row_18_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                    ·
                      by_cases hr10 : j = 19
                      · subst hr10; exact row_19_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                      ·
                        by_cases hr11 : j = 20
                        · subst hr11; exact row_20_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                        ·
                          by_cases hr12 : j = 21
                          · subst hr12; exact row_21_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                          ·
                            by_cases hr13 : j = 22
                            · subst hr13; exact row_22_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                            ·
                              by_cases hr14 : j = 23
                              · subst hr14; exact row_23_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                              ·
                                by_cases hr15 : j = 24
                                · subst hr15; exact row_24_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                ·
                                  by_cases hr16 : j = 25
                                  · subst hr16; exact row_25_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                  ·
                                    by_cases hr17 : j = 26
                                    · subst hr17; exact row_26_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                    ·
                                      by_cases hr18 : j = 27
                                      · subst hr18; exact row_27_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                      ·
                                        by_cases hr19 : j = 28
                                        · subst hr19; exact row_28_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                        ·
                                          by_cases hr20 : j = 29
                                          · subst hr20; exact row_29_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                          ·
                                            by_cases hr21 : j = 30
                                            · subst hr21; exact row_30_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                            ·
                                              by_cases hr22 : j = 31
                                              · subst hr22; exact row_31_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                              ·
                                                by_cases hr23 : j = 32
                                                · subst hr23; exact row_32_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                                ·
                                                  by_cases hr24 : j = 33
                                                  · subst hr24; exact row_33_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                                                  ·
                                                    have hj_eq : j = 34 := by omega
                                                    subst hj_eq; exact row_34_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2

end C47aHardyLittlewoodUB
