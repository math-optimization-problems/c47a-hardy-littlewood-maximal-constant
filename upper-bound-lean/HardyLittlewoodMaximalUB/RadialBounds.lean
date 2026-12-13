module

public import HardyLittlewoodMaximalUB.SplineKernel
public import Mathlib.Analysis.Analytic.Binomial


@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace C47aHardyLittlewoodUB

noncomputable def ascBinom (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ascBinom a n * (a + n) / (n + 1)

lemma ascBinom_nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ n : ℕ, 0 ≤ ascBinom a n
  | 0 => zero_le_one
  | n + 1 => div_nonneg (mul_nonneg (ascBinom_nonneg ha n) (by linarith)) (by positivity)

private lemma int_negOnePow_nat (k : ℕ) (x : ℝ) : (k : ℤ).negOnePow • x = (-1 : ℝ) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ]; ring

lemma ring_choose_neg_eq (a : ℝ) : ∀ n : ℕ, Ring.choose (-a) n = (-1 : ℝ) ^ n * ascBinom a n
  | 0 => by simp [ascBinom]
  | n + 1 => by
      have hrec : ∀ m : ℕ, Ring.choose (a + m - 1) m = ascBinom a m := by
        intro m
        induction m with
        | zero => simp [ascBinom]
        | succ m ih =>
            have hc := Ring.choose_smul_choose (a + (m : ℝ)) (k := 1) (n := m + 1) (Nat.succ_pos m)
            simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add,
              Nat.cast_one, Ring.choose_one_right] at hc
            have hne : (m : ℝ) + 1 ≠ 0 := by positivity
            have hstep : Ring.choose (a + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) =
                Ring.choose (a + m - 1) m * (a + m) / ((m : ℝ) + 1) := by
              rw [Nat.cast_add, Nat.cast_one, show a + ((m : ℝ) + 1) - 1 = a + m by ring]
              exact eq_div_of_mul_eq hne (by linarith)
            rw [hstep, ih, ascBinom]
      rw [Ring.choose_neg, int_negOnePow_nat]
      have hstep := hrec (n + 1)
      push_cast at hstep ⊢
      rw [hstep]

lemma binomialSeries_sub_add_hasSum {a s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun n : ℕ => if Even n then 2 * ascBinom a n * s ^ n else 0)
      ((1 + s) ^ (-a) + (1 - s) ^ (-a)) := by
  have hmem1 : s ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one,
      abs_of_nonneg hs0]
    exact hs1
  have hmem2 : -s ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, ENNReal.ofReal_lt_one,
      abs_of_nonneg hs0]
    exact hs1
  have h1 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum_sub hmem1
  have h2 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum_sub hmem2
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ring_choose_neg_eq, ← sub_eq_add_neg (1 : ℝ) s] at h1 h2
  refine (h1.add h2).congr_fun fun n => ?_
  by_cases hn : Even n
  · have hneg : (-s) ^ n = s ^ n := hn.neg_pow s
    have hone : (-1 : ℝ) ^ n = 1 := hn.neg_one_pow
    simp only [hn, ↓reduceIte, hneg, hone, one_mul]; ring
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
    have hneg : (-s) ^ n = -(s ^ n) := hodd.neg_pow s
    simp only [hn, ↓reduceIte, hneg]; ring

lemma inv_one_sub_hasSum {a u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => ascBinom a n * u ^ n) ((1 - u) ^ (-a)) := by
  have hmem : -u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, ENNReal.ofReal_lt_one,
      abs_of_nonneg hu0]
    exact hu1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)).hasSum_sub hmem
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ring_choose_neg_eq, ← sub_eq_add_neg (1 : ℝ) u] at h
  refine h.congr_fun fun n => ?_
  rw [show (-u) ^ n = (-1 : ℝ) ^ n * u ^ n by rw [← mul_pow]; simp,
    show (-1 : ℝ) ^ n * ascBinom a n * ((-1 : ℝ) ^ n * u ^ n) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (ascBinom a n * u ^ n) by ring,
    ← mul_pow, show (-1 : ℝ) * (-1) = 1 by norm_num, one_pow, one_mul]

private lemma ascBinom_ratio_mul {a c : ℝ} (ha : 0 ≤ a) {N : ℕ}
    (hstep : ∀ m : ℕ, (a + (N + m : ℕ)) / ((N + m : ℕ) + 1) ≤ c) (m : ℕ) :
    ascBinom a (N + m) ≤ ascBinom a N * c ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← add_assoc, ascBinom, mul_div_assoc]
      have h1 := hstep m
      have hc0 : 0 ≤ c := le_trans (div_nonneg (by positivity) (by positivity)) h1
      calc ascBinom a (N + m) * ((a + ↑(N + m)) / (↑(N + m) + 1))
          ≤ (ascBinom a N * c ^ m) * c :=
            mul_le_mul ih h1 (div_nonneg (by positivity) (by positivity))
              (mul_nonneg (ascBinom_nonneg ha N) (pow_nonneg hc0 _))
        _ = ascBinom a N * c ^ (m + 1) := by rw [pow_succ]; ring

lemma inv_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu23 : u ≤ 2 / 3) :
    (∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ n) ≤ (1 - u) ^ (-1 - alphaVal) ∧
      (1 - u) ^ (-1 - alphaVal) ≤
        (∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ n) +
          4 * ascBinom (1 + alphaVal) 56 * u ^ 56 := by
  have ha0 : 0 ≤ 1 + alphaVal := by norm_num [alphaVal]
  have hsum := inv_one_sub_hasSum (a := 1 + alphaVal) hu0 (lt_of_le_of_lt hu23 (by norm_num))
  rw [show -(1 + alphaVal : ℝ) = -1 - alphaVal by ring] at hsum
  have hnn : ∀ n : ℕ, 0 ≤ ascBinom (1 + alphaVal) n * u ^ n := fun n =>
    mul_nonneg (ascBinom_nonneg ha0 n) (pow_nonneg hu0 n)
  refine ⟨(hsum.summable.sum_le_tsum (Finset.range 56) fun n _ => hnn n).trans_eq hsum.tsum_eq, ?_⟩
  have htail_bd : ∀ m : ℕ, ascBinom (1 + alphaVal) (56 + m) * u ^ (56 + m) ≤
      (ascBinom (1 + alphaVal) 56 * u ^ 56) * ((3 : ℝ) / 4) ^ m := fun m => by
    have hr := ascBinom_ratio_mul ha0 (N := 56) (c := (9 : ℝ) / 8) (fun j => by
      have : (56 + j : ℝ) ≥ 56 := by linarith [(show (0 : ℝ) ≤ j by positivity)]
      rw [div_le_iff₀ (by positivity)]
      norm_num [alphaVal]; linarith) m
    rw [pow_add]
    have ha56 := ascBinom_nonneg ha0 56
    calc ascBinom (1 + alphaVal) (56 + m) * (u ^ 56 * u ^ m)
        ≤ (ascBinom (1 + alphaVal) 56 * (9 / 8) ^ m) * (u ^ 56 * (2 / 3) ^ m) :=
          mul_le_mul hr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu23 m) (pow_nonneg hu0 56))
            (mul_nonneg (pow_nonneg hu0 56) (pow_nonneg hu0 m)) (mul_nonneg ha56 (by positivity))
      _ = (ascBinom (1 + alphaVal) 56 * u ^ 56) * ((3 : ℝ) / 4) ^ m := by
          rw [mul_assoc, mul_left_comm ((9 / 8 : ℝ) ^ m), ← mul_pow]; norm_num; ring
  have hs_shift : HasSum (fun m : ℕ => ascBinom (1 + alphaVal) (56 + m) * u ^ (56 + m))
      ((1 - u) ^ (-1 - alphaVal) - ∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ n) := by
    have hs0 := (hasSum_nat_add_iff' 56).mpr hsum
    refine hs0.congr_fun fun m => ?_
    rw [Nat.add_comm 56 m]
  have hgeom : HasSum (fun m : ℕ => (ascBinom (1 + alphaVal) 56 * u ^ 56) * ((3 : ℝ) / 4) ^ m)
      ((ascBinom (1 + alphaVal) 56 * u ^ 56) * 4) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (3 : ℝ) / 4 < 1)).mul_left
      (ascBinom (1 + alphaVal) 56 * u ^ 56)
    rwa [show (1 - (3 : ℝ) / 4)⁻¹ = (4 : ℝ) by norm_num] at hg
  have hle : (1 - u) ^ (-1 - alphaVal) -
        ∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ n ≤
      (ascBinom (1 + alphaVal) 56 * u ^ 56) * 4 :=
    hasSum_le htail_bd hs_shift hgeom
  calc (1 - u) ^ (-1 - alphaVal)
      ≤ (ascBinom (1 + alphaVal) 56 * u ^ 56) * 4 +
          ∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ n := sub_le_iff_le_add.mp hle
    _ = (∑ n ∈ Finset.range 56, ascBinom (1 + alphaVal) n * u ^ n) +
          4 * ascBinom (1 + alphaVal) 56 * u ^ 56 := by ring

lemma symm_rpow_bounds {s : ℝ} (hs0 : 0 < s) (hs12 : s ≤ 1 / 2) :
    (∑ k ∈ Finset.Icc 1 12, 2 * ascBinom alphaVal (2 * k) * s ^ (2 * k)) ≤
        (1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2 ∧
      (1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2 ≤
        (∑ k ∈ Finset.Icc 1 12, 2 * ascBinom alphaVal (2 * k) * s ^ (2 * k)) +
          (80 / 19) * ascBinom alphaVal 25 * s ^ 25 := by
  have ha0 : 0 ≤ alphaVal := alphaVal_pos.le
  have hsum := binomialSeries_sub_add_hasSum (a := alphaVal) hs0.le (lt_of_le_of_lt hs12 (by norm_num))
  have hsub1 : HasSum (fun n : ℕ => if Even (n + 1) then 2 * ascBinom alphaVal (n + 1) * s ^ (n + 1) else 0)
      ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [Finset.sum_range_one, ascBinom] using h0
  have hnn : ∀ n : ℕ, 0 ≤ (if Even n then 2 * ascBinom alphaVal n * s ^ n else 0) := fun n => by
    split_ifs <;> positivity [ascBinom_nonneg ha0 n]
  have heq_sum : (∑ k ∈ Finset.Icc 1 12, 2 * ascBinom alphaVal (2 * k) * s ^ (2 * k)) =
      ∑ m ∈ Finset.range 24,
        if Even (m + 1) then 2 * ascBinom alphaVal (m + 1) * s ^ (m + 1) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun k => 2 * k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]; refine ⟨by omega, ?_⟩
      rw [show 2 * k - 1 + 1 = 2 * k by omega]; exact even_two_mul k
    · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
    · intro m hm; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
      rcases hm.2 with ⟨r, hr⟩
      refine ⟨r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [show 2 * k - 1 + 1 = 2 * k by omega]
  refine ⟨?_, ?_⟩
  · rw [heq_sum]
    exact (hsub1.summable.sum_le_tsum (Finset.range 24) fun m _ => hnn (m + 1)).trans_eq hsub1.tsum_eq
  · rw [heq_sum]
    have hs_tail : HasSum (fun m : ℕ =>
          if Even (24 + m + 1) then 2 * ascBinom alphaVal (24 + m + 1) * s ^ (24 + m + 1) else 0)
        ((1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2 -
          ∑ m ∈ Finset.range 24,
            if Even (m + 1) then 2 * ascBinom alphaVal (m + 1) * s ^ (m + 1) else 0) := by
      have hs0 := (hasSum_nat_add_iff' 24).mpr hsub1
      refine hs0.congr_fun fun m => ?_
      rw [Nat.add_comm 24 m]
    have hbd : ∀ m : ℕ,
        (if Even (24 + m + 1) then 2 * ascBinom alphaVal (24 + m + 1) * s ^ (24 + m + 1) else 0) ≤
          (2 * ascBinom alphaVal 25 * s ^ 25) * ((21 : ℝ) / 40) ^ m := fun m => by
      have ha25 := ascBinom_nonneg ha0 25
      have hr := ascBinom_ratio_mul ha0 (N := 25) (c := (21 : ℝ) / 20) (fun j => by
        have : (25 + j : ℝ) ≥ 25 := by linarith [(show (0 : ℝ) ≤ j by positivity)]
        rw [div_le_iff₀ (by positivity)]
        norm_num [alphaVal]; linarith) m
      have hterm_le : 2 * ascBinom alphaVal (25 + m) * s ^ (25 + m) ≤
          (2 * ascBinom alphaVal 25 * s ^ 25) * ((21 : ℝ) / 40) ^ m := by
        rw [pow_add]
        calc 2 * ascBinom alphaVal (25 + m) * (s ^ 25 * s ^ m)
            ≤ 2 * (ascBinom alphaVal 25 * (21 / 20) ^ m) * (s ^ 25 * (1 / 2) ^ m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr zero_le_two)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs12 m) (pow_nonneg hs0.le 25))
                (mul_nonneg (pow_nonneg hs0.le 25) (pow_nonneg hs0.le m))
                (mul_nonneg (by positivity) (mul_nonneg ha25 (by positivity)))
          _ = (2 * ascBinom alphaVal 25 * s ^ 25) * (((21 : ℝ) / 20 * (1 / 2)) ^ m) := by
              rw [mul_pow]; ring
          _ = (2 * ascBinom alphaVal 25 * s ^ 25) * ((21 : ℝ) / 40) ^ m := by norm_num
      split_ifs
      · simpa only [show 24 + m + 1 = 25 + m by omega] using hterm_le
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha25) (pow_nonneg hs0.le 25))
          (pow_nonneg (by norm_num) m)
    have hgeom : HasSum (fun m : ℕ => (2 * ascBinom alphaVal 25 * s ^ 25) * ((21 : ℝ) / 40) ^ m)
        ((2 * ascBinom alphaVal 25 * s ^ 25) * ((40 : ℝ) / 19)) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (21 : ℝ) / 40 < 1)).mul_left
        (2 * ascBinom alphaVal 25 * s ^ 25)
      rwa [show (1 - (21 : ℝ) / 40)⁻¹ = (40 : ℝ) / 19 by norm_num] at hg
    have hle : (1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2 -
          ∑ m ∈ Finset.range 24,
            (if Even (m + 1) then 2 * ascBinom alphaVal (m + 1) * s ^ (m + 1) else 0) ≤
        (2 * ascBinom alphaVal 25 * s ^ 25) * ((40 : ℝ) / 19) :=
      hasSum_le hbd hs_tail hgeom
    calc (1 + s) ^ (-alphaVal) + (1 - s) ^ (-alphaVal) - 2
        ≤ (2 * ascBinom alphaVal 25 * s ^ 25) * ((40 : ℝ) / 19) +
            ∑ m ∈ Finset.range 24,
              (if Even (m + 1) then 2 * ascBinom alphaVal (m + 1) * s ^ (m + 1) else 0) :=
          sub_le_iff_le_add.mp hle
      _ = (∑ m ∈ Finset.range 24,
              (if Even (m + 1) then 2 * ascBinom alphaVal (m + 1) * s ^ (m + 1) else 0)) +
            (80 / 19) * ascBinom alphaVal 25 * s ^ 25 := by ring

lemma nat_div_le_real {a b : ℕ} (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast Nat.div_mul_le_self a b

lemma real_le_nat_cdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast (by
    have h := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h
    omega)

lemma rpow_pow_bounds {q lo hi : ℝ} {e : ℕ} (hq : 0 < q) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (he : 0 < e) (hlo : lo ^ e ≤ q ^ 7) (hhi : q ^ 7 ≤ hi ^ e) :
    lo ≤ q ^ ((7 : ℝ) / e) ∧ q ^ ((7 : ℝ) / e) ≤ hi := by
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hq7 : q ^ (7 : ℝ) = (q : ℝ) ^ (7 : ℕ) := Real.rpow_natCast q 7
  have hrt : q ^ ((7 : ℝ) / e) = (q ^ (7 : ℝ)) ^ ((1 : ℝ) / e) := by
    rw [← Real.rpow_mul hq.le]; congr 1; ring
  rw [hrt, hq7]
  refine ⟨?_, ?_⟩
  · have h := Real.rpow_le_rpow (pow_nonneg hlo0 e) hlo (by positivity : (0 : ℝ) ≤ (1 : ℝ) / e)
    rw [← Real.rpow_natCast lo e, ← Real.rpow_mul hlo0, mul_one_div_cancel he_pos.ne', Real.rpow_one] at h
    exact h
  · have h := Real.rpow_le_rpow (pow_nonneg hq.le 7) hhi (by positivity : (0 : ℝ) ≤ (1 : ℝ) / e)
    rw [← Real.rpow_natCast hi e, ← Real.rpow_mul hhi0, mul_one_div_cancel he_pos.ne', Real.rpow_one] at h
    exact h

def ascNatLo (anum aden S : ℕ) : ℕ → ℕ
  | 0 => S
  | n + 1 => (ascNatLo anum aden S n * (anum + aden * n)) / (aden * (n + 1))

def ascNatHi (anum aden S : ℕ) : ℕ → ℕ
  | 0 => S
  | n + 1 => (ascNatHi anum aden S n * (anum + aden * n) + aden * (n + 1) - 1) / (aden * (n + 1))

lemma ascNatLo_le (anum aden S : ℕ) (had : 0 < aden) (hS : 0 < S) :
    ∀ n : ℕ, ((ascNatLo anum aden S n : ℝ) / S) ≤ ascBinom ((anum : ℝ) / aden) n
  | 0 => by simp [ascNatLo, ascBinom, hS.ne']
  | n + 1 => by
      have ih := ascNatLo_le anum aden S had hS n
      have hden : 0 < aden * (n + 1) := mul_pos had (Nat.succ_pos n)
      have hd1 := nat_div_le_real (a := ascNatLo anum aden S n * (anum + aden * n)) hden
      have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      have had0 : (0 : ℝ) < aden := Nat.cast_pos.mpr had
      have hnum_eq : ((ascNatLo anum aden S n * (anum + aden * n) : ℕ) : ℝ) / ((aden * (n + 1) : ℕ) : ℝ) / S =
          ((ascNatLo anum aden S n : ℝ) / S) * ((anum : ℝ) / aden + n) / (n + 1) := by
        push_cast; field_simp [hS0.ne', had0.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
      calc ((ascNatLo anum aden S (n + 1) : ℝ) / S)
          ≤ (((ascNatLo anum aden S n * (anum + aden * n) : ℕ) : ℝ) / ((aden * (n + 1) : ℕ) : ℝ)) / S :=
            div_le_div_of_nonneg_right hd1 hS0.le
        _ = ((ascNatLo anum aden S n : ℝ) / S) * ((anum : ℝ) / aden + n) / (n + 1) := hnum_eq
        _ ≤ ascBinom ((anum : ℝ) / aden) n * ((anum : ℝ) / aden + n) / (n + 1) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (by positivity)) (by positivity)
        _ = ascBinom ((anum : ℝ) / aden) (n + 1) := rfl

lemma ascBinom_le_ascNatHi (anum aden S : ℕ) (had : 0 < aden) (hS : 0 < S) :
    ∀ n : ℕ, ascBinom ((anum : ℝ) / aden) n ≤ ((ascNatHi anum aden S n : ℝ) / S)
  | 0 => by simp [ascNatHi, ascBinom, hS.ne']
  | n + 1 => by
      have ih := ascBinom_le_ascNatHi anum aden S had hS n
      have hden : 0 < aden * (n + 1) := mul_pos had (Nat.succ_pos n)
      have hd1 := real_le_nat_cdiv (a := ascNatHi anum aden S n * (anum + aden * n)) hden
      have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
      have had0 : (0 : ℝ) < aden := Nat.cast_pos.mpr had
      have hnum_eq : ((ascNatHi anum aden S n * (anum + aden * n) : ℕ) : ℝ) / ((aden * (n + 1) : ℕ) : ℝ) / S =
          ((ascNatHi anum aden S n : ℝ) / S) * ((anum : ℝ) / aden + n) / (n + 1) := by
        push_cast; field_simp [hS0.ne', had0.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
      calc ascBinom ((anum : ℝ) / aden) (n + 1)
          = ascBinom ((anum : ℝ) / aden) n * ((anum : ℝ) / aden + n) / (n + 1) := rfl
        _ ≤ ((ascNatHi anum aden S n : ℝ) / S) * ((anum : ℝ) / aden + n) / (n + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (by positivity)) (by positivity)
        _ = (((ascNatHi anum aden S n * (anum + aden * n) : ℕ) : ℝ) / ((aden * (n + 1) : ℕ) : ℝ)) / S :=
            hnum_eq.symm
        _ ≤ ((ascNatHi anum aden S (n + 1) : ℝ) / S) := div_le_div_of_nonneg_right hd1 hS0.le

def scaleS : ℕ := 10 ^ 12
def aLoN : ℕ := 2822411
def aLoD : ℕ := 2500000
def aHiN : ℕ := 112896441
def aHiD : ℕ := 100000000
def bLoN : ℕ := 63728031
def bLoD : ℕ := 50000000
def bHiN : ℕ := 127456063
def bHiD : ℕ := 100000000
def cLoN : ℕ := 21692423
def cLoD : ℕ := 25000000
def cHiN : ℕ := 86769693
def cHiD : ℕ := 100000000

lemma root_checks_norm :
    aLoN ^ 40 ≤ 2 ^ 7 * aLoD ^ 40 ∧ 2 ^ 7 * aHiD ^ 40 ≤ aHiN ^ 40 ∧
    bLoN ^ 20 ≤ 2 ^ 7 * bLoD ^ 20 ∧ 2 ^ 7 * bHiD ^ 20 ≤ bHiN ^ 20 ∧
    cLoN ^ 20 * 3 ^ 7 ≤ 2 ^ 7 * cLoD ^ 20 ∧ 2 ^ 7 * cHiD ^ 20 ≤ cHiN ^ 20 * 3 ^ 7 := by
  dsimp [aLoN, aLoD, aHiN, aHiD, bLoN, bLoD, bHiN, bHiD, cLoN, cLoD, cHiN, cHiD]
  norm_num

def p1SumLoN : ℕ :=
  ∑ k ∈ Finset.Icc 1 12,
    (ascNatLo 47 40 scaleS (2 * k) * 160 * aLoN) / (2 ^ (2 * k) * (80 * k - 47) * aLoD)

def p1SumHiN : ℕ :=
  (∑ k ∈ Finset.Icc 1 12,
    (ascNatHi 47 40 scaleS (2 * k) * 160 * aHiN + 2 ^ (2 * k) * (80 * k - 47) * aHiD - 1) /
      (2 ^ (2 * k) * (80 * k - 47) * aHiD)) +
  (ascNatHi 47 40 scaleS 25 * 6400 * aHiN + 19 * 2 ^ 25 * 953 * aHiD - 1) / (19 * 2 ^ 25 * 953 * aHiD)

def p2aAddLoN : ℕ := (scaleS * 80 * bLoN) / (47 * bLoD)
def p2aSubHiN : ℕ := (scaleS * 160 * aHiN + 47 * aHiD - 1) / (47 * aHiD)
def p2aAddHiN : ℕ := (scaleS * 80 * bHiN + 47 * bHiD - 1) / (47 * bHiD)
def p2aSubLoN : ℕ := (scaleS * 160 * aLoN) / (47 * aLoD)

def p2bLoN : ℕ :=
  ∑ n ∈ Finset.range 56,
    (ascNatLo 87 40 scaleS n * 80 * cLoN * 2 ^ n) / (9 * 3 ^ n * (47 + 20 * n) * cLoD)

def p2bHiN : ℕ :=
  (∑ n ∈ Finset.range 56,
    (ascNatHi 87 40 scaleS n * 80 * cHiN * 2 ^ n + 9 * 3 ^ n * (47 + 20 * n) * cHiD - 1) /
      (9 * 3 ^ n * (47 + 20 * n) * cHiD)) +
  (ascNatHi 87 40 scaleS 56 * 320 * cHiN * 2 ^ 56 + 9 * 3 ^ 56 * 1167 * cHiD - 1) /
    (9 * 3 ^ 56 * 1167 * cHiD)

lemma cHom_nat_bounds :
    4239185 * 10 ^ 6 + 4 * p2aSubHiN ≤ 4 * (p1SumLoN + p2aAddLoN + p2bLoN) ∧
      4 * (p1SumHiN + p2aAddHiN + p2bHiN) ≤ 4239187 * 10 ^ 6 + 4 * p2aSubLoN := by
  decide

end C47aHardyLittlewoodUB
