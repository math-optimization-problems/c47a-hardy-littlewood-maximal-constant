module

public import HardyLittlewoodMaximalUB.NonnegCore
import HardyLittlewoodMaximalUB.NonnegShard1


@[expose] public section

namespace C47aHardyLittlewoodUB

private def rowPlan_35 (i : Nat) : List Nat :=
  match i with
  | 68 => [1]
  | 69 => [1]
  | 70 => [1]
  | 71 => [1]
  | 72 => [3, 4, 3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 3, 4, 1, 1, 1, 3, 1, 4, 3, 1, 1, 1, 4, 3, 4, 1, 1, 1, 1]
  | 73 => [1]
  | 74 => [1]
  | _ => []

private theorem c2_r35_c0 : allRange (fun i => checkC2CellPlan i 35 (rowPlan_35 i)) 7 39 36 = true := by decide +kernel

private lemma row_35_valid (i : Nat) (hi1 : 39 ≤ i) (hi2 : i < 75) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((35 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((35 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 35 (rowPlan_35 i) = true := by
    exact allRange_spec _ 6 39 36 (by norm_num) c2_r35_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_36 (i : Nat) : List Nat :=
  match i with
  | 67 => [1]
  | 68 => [1]
  | 69 => [1]
  | 70 => [1]
  | 71 => [3, 4, 3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 3, 4, 1, 1, 4, 1, 1, 3, 1, 1, 4, 3, 4, 1, 1, 1, 1]
  | 72 => [1]
  | 73 => [1]
  | _ => []

private theorem c2_r36_c0 : allRange (fun i => checkC2CellPlan i 36 (rowPlan_36 i)) 7 38 36 = true := by decide +kernel

private lemma row_36_valid (i : Nat) (hi1 : 38 ≤ i) (hi2 : i < 74) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((36 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((36 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 36 (rowPlan_36 i) = true := by
    exact allRange_spec _ 6 38 36 (by norm_num) c2_r36_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_37 (i : Nat) : List Nat :=
  match i with
  | 37 => [1]
  | 38 => [1]
  | 39 => [1]
  | 40 => [1]
  | 41 => [1]
  | 42 => [1]
  | 66 => [1]
  | 67 => [1]
  | 68 => [1]
  | 69 => [1]
  | 70 => [3, 4, 3, 1, 4, 1, 3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 1, 3, 1, 4, 3, 1, 4, 3, 1, 1, 1, 1, 4, 3, 4, 1, 1, 1, 1]
  | 71 => [1]
  | 72 => [1]
  | _ => []

private theorem c2_r37_c0 : allRange (fun i => checkC2CellPlan i 37 (rowPlan_37 i)) 7 37 36 = true := by decide +kernel

private lemma row_37_valid (i : Nat) (hi1 : 37 ≤ i) (hi2 : i < 73) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((37 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((37 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 37 (rowPlan_37 i) = true := by
    exact allRange_spec _ 6 37 36 (by norm_num) c2_r37_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_38 (i : Nat) : List Nat :=
  match i with
  | 38 => [2, 154]
  | 39 => [2, 156]
  | 40 => [2, 158]
  | 41 => [2, 160]
  | 42 => [2, 162]
  | 43 => [1]
  | 44 => [1]
  | 45 => [1]
  | 65 => [1]
  | 66 => [1]
  | 67 => [1]
  | 68 => [1]
  | 69 => [3, 4, 3, 1, 4, 1, 3, 1, 4, 1, 1, 3, 1, 4, 3, 1, 1, 1, 4, 3, 4, 1, 1, 1, 1]
  | 70 => [1]
  | 71 => [1]
  | _ => []

private theorem c2_r38_c0 : allRange (fun i => checkC2CellPlan i 38 (rowPlan_38 i)) 7 38 34 = true := by decide +kernel

private lemma row_38_valid (i : Nat) (hi1 : 38 ≤ i) (hi2 : i < 72) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((38 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((38 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 38 (rowPlan_38 i) = true := by
    exact allRange_spec _ 6 38 34 (by norm_num) c2_r38_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_39 (i : Nat) : List Nat :=
  match i with
  | 39 => [2, 158]
  | 40 => [2, 160]
  | 41 => [2, 162]
  | 42 => [2, 164]
  | 43 => [2, 166]
  | 44 => [2, 168]
  | 45 => [1]
  | 46 => [1]
  | 47 => [1]
  | 64 => [1]
  | 65 => [1]
  | 66 => [1]
  | 67 => [1]
  | 68 => [3, 4, 1, 3, 1, 4, 3, 1, 4, 3, 1, 1, 1, 1, 4, 3, 4, 1, 3, 1, 1, 1, 3, 4, 1, 1, 1]
  | 69 => [1]
  | 70 => [1]
  | _ => []

private theorem c2_r39_c0 : allRange (fun i => checkC2CellPlan i 39 (rowPlan_39 i)) 6 39 32 = true := by decide +kernel

private lemma row_39_valid (i : Nat) (hi1 : 39 ≤ i) (hi2 : i < 71) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((39 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((39 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 39 (rowPlan_39 i) = true := by
    exact allRange_spec _ 5 39 32 (by norm_num) c2_r39_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_40 (i : Nat) : List Nat :=
  match i with
  | 40 => [2, 162]
  | 41 => [2, 164]
  | 42 => [2, 166]
  | 43 => [2, 168]
  | 44 => [2, 170]
  | 45 => [2, 172]
  | 46 => [2, 174]
  | 47 => [1]
  | 48 => [1]
  | 49 => [1]
  | 63 => [1]
  | 64 => [1]
  | 65 => [1]
  | 66 => [1]
  | 67 => [3, 4, 1, 3, 1, 4, 3, 1, 4, 1, 1, 1, 4, 3, 4, 1, 3, 1, 1, 1, 3, 4, 3, 4, 3, 4, 1, 1, 1, 1, 1, 1, 1]
  | 68 => [1]
  | 69 => [1]
  | _ => []

private theorem c2_r40_c0 : allRange (fun i => checkC2CellPlan i 40 (rowPlan_40 i)) 6 40 30 = true := by decide +kernel

private lemma row_40_valid (i : Nat) (hi1 : 40 ≤ i) (hi2 : i < 70) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((40 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((40 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 40 (rowPlan_40 i) = true := by
    exact allRange_spec _ 5 40 30 (by norm_num) c2_r40_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_41 (i : Nat) : List Nat :=
  match i with
  | 41 => [2, 166]
  | 42 => [2, 168]
  | 43 => [2, 170]
  | 44 => [2, 172]
  | 45 => [2, 174]
  | 46 => [2, 176]
  | 47 => [2, 178]
  | 48 => [2, 180]
  | 49 => [1]
  | 50 => [1]
  | 62 => [1]
  | 63 => [1]
  | 64 => [1]
  | 65 => [1]
  | 66 => [3, 4, 1, 3, 1, 4, 1, 1, 4, 3, 1, 1, 3, 4, 3, 4, 1, 3, 1, 1, 1, 1, 1]
  | 67 => [1]
  | 68 => [1]
  | _ => []

private theorem c2_r41_c0 : allRange (fun i => checkC2CellPlan i 41 (rowPlan_41 i)) 6 41 28 = true := by decide +kernel

private lemma row_41_valid (i : Nat) (hi1 : 41 ≤ i) (hi2 : i < 69) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((41 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((41 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 41 (rowPlan_41 i) = true := by
    exact allRange_spec _ 5 41 28 (by norm_num) c2_r41_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_42 (i : Nat) : List Nat :=
  match i with
  | 42 => [3, 4, 2, 169, 3, 0, 4, 3, 0, 4, 2, 170, 0, 0, 4, 3, 4, 2, 170, 3, 2, 170, 2, 170, 2, 170, 3, 4, 3, 4, 2, 170, 2, 171, 2, 171, 2, 171, 2, 171]
  | 43 => [3, 4, 2, 171, 2, 172, 2, 173]
  | 44 => [2, 174]
  | 45 => [2, 176]
  | 46 => [2, 178]
  | 47 => [2, 180]
  | 48 => [2, 182]
  | 49 => [2, 184]
  | 50 => [1]
  | 51 => [1]
  | 61 => [1]
  | 62 => [1]
  | 63 => [1]
  | 64 => [1]
  | 65 => [3, 4, 1, 1, 4, 1, 3, 4, 3, 1, 1, 3, 1, 4, 1, 1, 4, 1, 1]
  | 66 => [3, 1, 1]
  | 67 => [1]
  | _ => []

private theorem c2_r42_c0 : allRange (fun i => checkC2CellPlan i 42 (rowPlan_42 i)) 6 42 26 = true := by decide +kernel

private lemma row_42_valid (i : Nat) (hi1 : 42 ≤ i) (hi2 : i < 68) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((42 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((42 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 42 (rowPlan_42 i) = true := by
    exact allRange_spec _ 5 42 26 (by norm_num) c2_r42_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_43 (i : Nat) : List Nat :=
  match i with
  | 43 => [3, 4, 2, 173, 3, 0, 4, 2, 174, 0, 4, 3, 4, 2, 174, 2, 174, 4, 2, 174, 3, 4, 3, 2, 174, 2, 174, 3, 2, 174, 2, 175, 4, 2, 175, 2, 175, 2, 175]
  | 44 => [3, 4, 3, 4, 2, 175, 2, 175, 2, 175, 2, 176, 2, 177]
  | 45 => [2, 178]
  | 46 => [2, 180]
  | 47 => [2, 182]
  | 48 => [2, 184]
  | 49 => [2, 186]
  | 50 => [2, 188]
  | 51 => [1]
  | 52 => [1]
  | 53 => [1]
  | 60 => [1]
  | 61 => [1]
  | 62 => [1]
  | 63 => [1]
  | 64 => [3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 3, 4, 1, 1, 1]
  | 65 => [3, 1, 1]
  | 66 => [1]
  | _ => []

private theorem c2_r43_c0 : allRange (fun i => checkC2CellPlan i 43 (rowPlan_43 i)) 6 43 24 = true := by decide +kernel

private lemma row_43_valid (i : Nat) (hi1 : 43 ≤ i) (hi2 : i < 67) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((43 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((43 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 43 (rowPlan_43 i) = true := by
    exact allRange_spec _ 5 43 24 (by norm_num) c2_r43_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_44 (i : Nat) : List Nat :=
  match i with
  | 44 => [3, 4, 2, 177, 3, 0, 2, 178, 4, 3, 2, 178, 4, 2, 178, 2, 179, 2, 179]
  | 45 => [3, 4, 3, 4, 3, 2, 178, 2, 179, 3, 2, 179, 4, 3, 2, 179, 4, 2, 179, 2, 179, 2, 179, 4, 2, 179, 3, 4, 3, 4, 2, 179, 2, 179, 2, 179, 2, 180, 4, 2, 180, 2, 180, 2, 180, 4, 2, 180, 2, 181]
  | 46 => [2, 182]
  | 47 => [2, 184]
  | 48 => [2, 186]
  | 49 => [2, 188]
  | 50 => [2, 190]
  | 51 => [2, 192]
  | 52 => [2, 194]
  | 53 => [1]
  | 54 => [1]
  | 59 => [1]
  | 60 => [1]
  | 61 => [1]
  | 62 => [1]
  | 63 => [3, 1, 4, 1, 3, 1, 4, 1, 3, 1, 1]
  | 64 => [3, 4, 1, 1, 4, 3, 1, 1, 1]
  | 65 => [1]
  | _ => []

private theorem c2_r44_c0 : allRange (fun i => checkC2CellPlan i 44 (rowPlan_44 i)) 6 44 22 = true := by decide +kernel

private lemma row_44_valid (i : Nat) (hi1 : 44 ≤ i) (hi2 : i < 66) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((44 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((44 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 44 (rowPlan_44 i) = true := by
    exact allRange_spec _ 5 44 22 (by norm_num) c2_r44_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_45 (i : Nat) : List Nat :=
  match i with
  | 45 => [2, 182]
  | 46 => [3, 4, 3, 4, 2, 183, 2, 183, 4, 2, 183, 3, 4, 2, 183, 2, 184, 4, 2, 184, 2, 184, 2, 184, 4, 3, 4, 2, 184, 2, 184, 2, 184, 2, 185]
  | 47 => [3, 4, 2, 185, 3, 4, 2, 186, 2, 186, 4, 2, 186, 2, 187, 4, 2, 186, 3, 4, 3, 4, 2, 186, 2, 187, 4, 2, 187, 2, 187, 2, 187, 4, 2, 187, 2, 188]
  | 48 => [3, 4, 2, 187, 3, 4, 2, 188, 2, 188, 2, 188, 2, 189]
  | 49 => [2, 190]
  | 50 => [2, 192]
  | 51 => [2, 194]
  | 52 => [2, 196]
  | 53 => [2, 198]
  | 54 => [2, 200]
  | 55 => [1]
  | 56 => [1]
  | 57 => [1]
  | 58 => [1]
  | 59 => [1]
  | 60 => [1]
  | 61 => [1]
  | 62 => [3, 1, 4, 1, 3, 4, 1, 1, 4, 1, 1]
  | 63 => [3, 4, 1, 3, 4, 1, 1, 4, 1, 1, 4, 3, 1, 1, 1]
  | 64 => [1]
  | _ => []

private theorem c2_r45_c0 : allRange (fun i => checkC2CellPlan i 45 (rowPlan_45 i)) 6 45 20 = true := by decide +kernel

private lemma row_45_valid (i : Nat) (hi1 : 45 ≤ i) (hi2 : i < 65) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((45 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((45 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 45 (rowPlan_45 i) = true := by
    exact allRange_spec _ 5 45 20 (by norm_num) c2_r45_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_46 (i : Nat) : List Nat :=
  match i with
  | 46 => [2, 186]
  | 47 => [2, 188]
  | 48 => [3, 4, 2, 189, 2, 190, 4, 3, 4, 2, 190, 2, 190, 4, 2, 190, 2, 191, 2, 191]
  | 49 => [3, 4, 3, 4, 2, 191, 3, 2, 191, 2, 191, 2, 191, 3, 2, 192, 4, 3, 4, 2, 192, 2, 192, 4, 2, 192, 2, 192, 2, 193, 4, 2, 192, 3, 4, 3, 4, 2, 192, 2, 193, 2, 193, 2, 193, 4, 2, 193, 2, 194]
  | 50 => [2, 194]
  | 51 => [2, 196]
  | 52 => [2, 198]
  | 53 => [2, 200]
  | 54 => [2, 202]
  | 55 => [2, 204]
  | 56 => [2, 206]
  | 57 => [1]
  | 58 => [1]
  | 59 => [1]
  | 60 => [3, 1, 4, 1, 1]
  | 61 => [3, 4, 1, 3, 4, 1, 1, 4, 3, 1, 1, 1, 4, 1, 3, 4, 1, 1, 4, 1, 1]
  | 62 => [1]
  | 63 => [1]
  | _ => []

private theorem c2_r46_c0 : allRange (fun i => checkC2CellPlan i 46 (rowPlan_46 i)) 6 46 18 = true := by decide +kernel

private lemma row_46_valid (i : Nat) (hi1 : 46 ≤ i) (hi2 : i < 64) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((46 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((46 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 46 (rowPlan_46 i) = true := by
    exact allRange_spec _ 5 46 18 (by norm_num) c2_r46_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_47 (i : Nat) : List Nat :=
  match i with
  | 47 => [3, 4, 2, 189, 2, 190, 4, 2, 190, 2, 191]
  | 48 => [2, 192]
  | 49 => [2, 194]
  | 50 => [3, 4, 2, 195, 2, 196, 4, 2, 196, 2, 197]
  | 51 => [3, 4, 2, 197, 3, 4, 2, 198, 2, 198, 4, 3, 2, 198, 4, 2, 198, 2, 198, 2, 199, 4, 2, 198, 3, 4, 3, 4, 2, 198, 2, 199, 4, 2, 199, 2, 199, 2, 199, 4, 3, 4, 2, 199, 2, 199, 4, 2, 199, 2, 199, 2, 200]
  | 52 => [3, 4, 2, 199, 3, 4, 3, 4, 2, 199, 2, 200, 4, 2, 200, 2, 200, 2, 200, 4, 3, 4, 2, 200, 2, 200, 4, 2, 200, 2, 200, 2, 201, 4, 2, 200, 3, 4, 3, 4, 2, 200, 2, 201, 2, 201, 2, 201, 4, 2, 201, 2, 202]
  | 53 => [3, 4, 2, 201, 3, 4, 2, 202, 2, 202, 4, 2, 202, 2, 203, 2, 203]
  | 54 => [2, 204]
  | 55 => [2, 206]
  | 56 => [2, 208]
  | 57 => [3, 2, 210, 4, 2, 210, 3, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 1, 4, 3, 2, 211, 1, 1, 3, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 4, 3, 2, 211, 1, 1, 3, 4, 3, 4, 2, 211, 1, 1, 1, 1, 4, 3, 4, 3, 4, 2, 211, 3, 2, 211, 1, 4, 3, 2, 211, 1, 1, 1, 1, 1, 4, 3, 4, 2, 211, 3, 2, 211, 1, 1, 3, 4, 3, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 1, 1, 3, 4, 3, 4, 2, 211, 3, 2, 211, 1, 1, 1, 1, 1, 1, 1]
  | 58 => [3, 4, 1, 1, 4, 1, 1]
  | 59 => [3, 4, 1, 3, 4, 1, 1, 4, 1, 1, 4, 1, 3, 4, 1, 1, 4, 1, 1]
  | 60 => [3, 4, 1, 3, 4, 1, 1, 1, 1]
  | 61 => [1]
  | 62 => [1]
  | _ => []

private theorem c2_r47_c0 : allRange (fun i => checkC2CellPlan i 47 (rowPlan_47 i)) 5 47 16 = true := by decide +kernel

private lemma row_47_valid (i : Nat) (hi1 : 47 ≤ i) (hi2 : i < 63) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((47 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((47 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 47 (rowPlan_47 i) = true := by
    exact allRange_spec _ 4 47 16 (by norm_num) c2_r47_c0 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

private def rowPlan_48 (i : Nat) : List Nat :=
  match i with
  | 48 => [3, 4, 2, 193, 2, 194, 4, 2, 194, 2, 195]
  | 49 => [3, 4, 2, 195, 2, 196, 4, 2, 196, 2, 197]
  | 50 => [2, 198]
  | 51 => [2, 200]
  | 52 => [3, 2, 202, 2, 203]
  | 53 => [3, 2, 204, 4, 2, 204, 2, 205]
  | 54 => [3, 4, 2, 205, 2, 206, 4, 2, 206, 3, 2, 207, 4, 2, 207, 2, 208]
  | 55 => [3, 4, 3, 2, 207, 4, 2, 207, 2, 208, 2, 208, 4, 3, 4, 2, 208, 2, 208, 4, 2, 208, 2, 209, 2, 209]
  | 56 => [3, 4, 2, 209, 2, 210, 4, 2, 210, 3, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 1, 3, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 3, 2, 211, 4, 2, 211, 1, 1, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 4, 3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 1, 1, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 1, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 3, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 2, 211, 1, 1, 1, 4, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 1, 3, 4, 3, 4, 3, 2, 211, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 3, 4, 3, 2, 211, 1, 1, 1, 3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 3, 4, 3, 2, 211, 1, 1, 1, 3, 4, 3, 4, 3, 2, 211, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 3, 2, 211, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 1, 1, 3, 4, 3, 4, 3, 2, 211, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 57 => [3, 4, 3, 4, 2, 211, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 4, 3, 4, 2, 211, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 4, 2, 211, 1, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 3, 4, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 1, 1, 3, 4, 3, 4, 3, 4, 3, 2, 211, 4, 2, 211, 3, 2, 211, 1, 3, 4, 3, 2, 211, 1, 1, 1, 4, 3, 4, 3, 2, 211, 1, 1, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 3, 4, 3, 2, 211, 4, 2, 211, 1, 1, 1, 1, 1, 1, 1, 1]
  | 58 => [3, 1, 1]
  | 59 => [1]
  | 60 => [1]
  | 61 => [1]
  | _ => []

private theorem c2_r48_c0 : allRange (fun i => checkC2CellPlan i 48 (rowPlan_48 i)) 5 48 9 = true := by decide +kernel
private theorem c2_r48_c1 : allRange (fun i => checkC2CellPlan i 48 (rowPlan_48 i)) 4 57 5 = true := by decide +kernel

private lemma row_48_valid (i : Nat) (hi1 : 48 ≤ i) (hi2 : i < 62) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : ((48 : Nat) : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ ((48 : Nat) : ℝ) + 1) : 0 ≤ kCand x y := by
  have hcell : checkC2CellPlan i 48 (rowPlan_48 i) = true := by
    by_cases h0 : i < 57
    · exact allRange_spec _ 4 48 9 (by norm_num) c2_r48_c0 i (by omega) (by omega)
    ·
      exact allRange_spec _ 3 57 5 (by norm_num) c2_r48_c1 i (by omega) (by omega)
  exact checkC2CellPlan_sound hcell hy0 hyx hpos hx1 hx2 hj1 hj2

theorem nonnegShard5_valid (j i : Nat) (hj_lo : 35 ≤ j) (hj_hi : j < 49) (hi1 : max j (74 - j) ≤ i) (hi2 : i < 110 - j) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hpos : 0 < x + y) (hx1 : (i : ℝ) ≤ x / hVal) (hx2 : x / hVal ≤ (i : ℝ) + 1) (hj1 : (j : ℝ) ≤ y / hVal) (hj2 : y / hVal ≤ (j : ℝ) + 1) : 0 ≤ kCand x y := by
  by_cases hr0 : j = 35
  · subst hr0; exact row_35_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
  ·
    by_cases hr1 : j = 36
    · subst hr1; exact row_36_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
    ·
      by_cases hr2 : j = 37
      · subst hr2; exact row_37_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
      ·
        by_cases hr3 : j = 38
        · subst hr3; exact row_38_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
        ·
          by_cases hr4 : j = 39
          · subst hr4; exact row_39_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
          ·
            by_cases hr5 : j = 40
            · subst hr5; exact row_40_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
            ·
              by_cases hr6 : j = 41
              · subst hr6; exact row_41_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
              ·
                by_cases hr7 : j = 42
                · subst hr7; exact row_42_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                ·
                  by_cases hr8 : j = 43
                  · subst hr8; exact row_43_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                  ·
                    by_cases hr9 : j = 44
                    · subst hr9; exact row_44_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                    ·
                      by_cases hr10 : j = 45
                      · subst hr10; exact row_45_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                      ·
                        by_cases hr11 : j = 46
                        · subst hr11; exact row_46_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                        ·
                          by_cases hr12 : j = 47
                          · subst hr12; exact row_47_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2
                          ·
                            have hj_eq : j = 48 := by omega
                            subst hj_eq; exact row_48_valid i (by omega) (by omega) hy0 hyx hpos hx1 hx2 hj1 hj2

end C47aHardyLittlewoodUB
