module

public import HardyLittlewoodMaximalUB.BernsteinArithmetic
public import HardyLittlewoodMaximalUB.RadialIntegrals


@[expose] public section

namespace C47aHardyLittlewoodUB

def pScale : Nat := 10000000
def rCutHi : Nat := 5552089

def pLoRow_0 : R16 := ⟨0, 2992069756, 1325139102, 822913600, 586882587, 451525164, 364455069, 304075561, 259920766, 226327207, 199973162, 178786741, 161411231, 146922488, 134670127, 124183668⟩
def pLoRow_1 : R16 := ⟨115114686, 107199863, 100236644, 94066770, 88564865, 83630374, 79181744, 75152166, 71486412, 68138442, 65069584, 62247124, 59643212, 57233995, 54998929, 52920230⟩
def pLoRow_2 : R16 := ⟨50982425, 49171995, 47477078, 45887221, 44393182, 42986757, 41660644, 40408320, 39223940, 38102255, 37038534, 36028508, 35068308, 34154427, 33283674, 32453140⟩
def pLoRow_3 : R16 := ⟨31660171, 30902336, 30177409, 29483345, 28818262, 28180426, 27568240, 26980224, 26415010, 25871330, 25348007, 24843947, 24358132, 23889615, 23437510, 23000992⟩
def pLoRow_4 : R16 := ⟨22579288, 22171675, 21777478, 21396060, 21026827, 20669217, 20322705, 19986794, 19661019, 19344938, 19038136, 18740221, 18450823, 18169589, 17896188, 17630307⟩
def pLoRow_5 : R16 := ⟨17371646, 17119923, 16874870, 16636231, 16403765, 16177241, 15956441, 15741154, 15531184, 15326340, 15126441, 14931315, 14740798, 14554733, 14372968, 14195362⟩
def pLoRow_6 : R16 := ⟨14021775, 13852077, 13686143, 13523850, 13365084, 13209734, 13057694, 12908862, 12763140, 12620433, 12480653, 12343711, 12209525, 12078015, 11949103, 11822714⟩
def pLoRow_7 : R16 := ⟨11698779, 11577226, 11457991, 11341010, 11226220, 11113563, 11002980, 10894418, 10787821, 10683139, 10580322, 10479322, 10380092, 10282588, 10186765, 10092583⟩
def pLoRow_8 : R16 := ⟨10000000, 9908976, 9819475, 9731458, 9644891, 9559739, 9475967, 9393545, 9312440, 9232621, 9154060, 9076728, 9000596, 8925637, 8851826, 8779137⟩
def pLoRow_9 : R16 := ⟨8707546, 8637027, 8567559, 8499117, 8431681, 8365229, 8299739, 8235193, 8171569, 8108850, 8047016, 7986048, 7925931, 7866646, 7808176, 7750506⟩
def pLoRow_10 : R16 := ⟨7693620, 7637501, 7582136, 7527508, 7473605, 7420413, 7367916, 7316103, 7264961, 7214476, 7164637, 7115432, 7066848, 7018875, 6971501, 6924716⟩
def pLoRow_11 : R16 := ⟨6878509, 6832869, 6787787, 6743252, 6699255, 6655786, 6612837, 6570398, 6528460, 6487015, 6446054, 6405570, 6365554, 6325998, 6286895, 6248237⟩
def pLoRow_12 : R16 := ⟨6210016, 6172226, 6134860, 6097910, 6061370, 6025233, 5989493, 5954144, 5919178, 5884591, 5850377, 5816528, 5783040, 5749908, 5717125, 5684687⟩
def pLoRow_13 : R16 := ⟨5652587, 5620821, 5589385, 5558272, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def pLoVal (m : Nat) : Nat :=
  let hi := m / 16
  let lo := m % 16
  let row : R16 :=
    if hi < 7 then
      if hi < 3 then (if hi < 1 then pLoRow_0 else if hi < 2 then pLoRow_1 else pLoRow_2)
      else if hi < 5 then (if hi < 4 then pLoRow_3 else pLoRow_4)
      else if hi < 6 then pLoRow_5 else pLoRow_6
    else
      if hi < 10 then (if hi < 8 then pLoRow_7 else if hi < 9 then pLoRow_8 else pLoRow_9)
      else if hi < 12 then (if hi < 11 then pLoRow_10 else pLoRow_11)
      else if hi < 13 then pLoRow_12 else pLoRow_13
  (row.get lo).toNat

def allRange (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, lo, len =>
      if len == 0 then true
      else if len == 1 then p lo
      else
        let half := len / 2
        allRange p fuel lo half && allRange p fuel (lo + half) (len - half)

lemma allRange_spec (p : Nat → Bool) :
    ∀ (fuel lo len : Nat), len ≤ 2 ^ fuel → allRange p (fuel + 1) lo len = true →
      ∀ k, lo ≤ k → k < lo + len → p k = true
  | 0, lo, len, hle, hall, k, hlo, hhi => by
      have hlen : len = 0 ∨ len = 1 := by omega
      rcases hlen with rfl | rfl
      · omega
      · have hk : k = lo := by omega
        subst hk
        simpa [allRange] using hall
  | fuel + 1, lo, len, hle, hall, k, hlo, hhi => by
      by_cases h0 : len = 0
      · omega
      · by_cases h1 : len = 1
        · have hk : k = lo := by omega
          subst hk
          unfold allRange at hall
          simpa [h0, h1] using hall
        · unfold allRange at hall
          simp only [beq_iff_eq, h0, h1, ↓reduceIte, Bool.and_eq_true] at hall
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          have hh1 : len / 2 ≤ 2 ^ fuel := by omega
          have hh2 : len - len / 2 ≤ 2 ^ fuel := by omega
          by_cases hk : k < lo + len / 2
          · exact allRange_spec p fuel lo (len / 2) hh1 hall.1 k hlo hk
          · exact allRange_spec p fuel (lo + len / 2) (len - len / 2) hh2 hall.2 k (by omega) (by omega)

def pLoCheck (m : Nat) : Bool :=
  decide ((pLoVal m) ^ 40 * m ^ 47 ≤ pScale ^ 40 * 128 ^ 47)

theorem rCutHi_valid : 20 ^ 47 * pScale ^ 40 ≤ 33 ^ 47 * rCutHi ^ 40 := by decide +kernel

theorem pLoTable_valid_1 : allRange pLoCheck 7 1 53 = true := by decide +kernel
theorem pLoTable_valid_2 : allRange pLoCheck 7 54 53 = true := by decide +kernel
theorem pLoTable_valid_3 : allRange pLoCheck 7 107 53 = true := by decide +kernel
theorem pLoTable_valid_4 : allRange pLoCheck 7 160 52 = true := by decide +kernel

lemma pLoVal_pow40_le {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 211) :
    (pLoVal m) ^ 40 * m ^ 47 ≤ pScale ^ 40 * 128 ^ 47 := by
  have h : pLoCheck m = true := by
    by_cases h1 : m < 54
    · exact allRange_spec pLoCheck 6 1 53 (by norm_num) pLoTable_valid_1 m hm1 h1
    · by_cases h2 : m < 107
      · exact allRange_spec pLoCheck 6 54 53 (by norm_num) pLoTable_valid_2 m (by omega) h2
      · by_cases h3 : m < 160
        · exact allRange_spec pLoCheck 6 107 53 (by norm_num) pLoTable_valid_3 m (by omega) h3
        · exact allRange_spec pLoCheck 6 160 52 (by norm_num) pLoTable_valid_4 m (by omega) (by omega)
  exact of_decide_eq_true h

lemma rVal_rpow_neg_alpha_le : rVal ^ (-alphaVal) ≤ (rCutHi : ℝ) / pScale := by
  have hpos : (0 : ℝ) < 20 / 33 := by norm_num
  have hpow40 : ((20 : ℝ) / 33) ^ (47 : ℕ) ≤ ((rCutHi : ℝ) / pScale) ^ (40 : ℕ) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by dsimp [pScale]; positivity)]
    exact_mod_cast rCutHi_valid
  have hrt := Real.rpow_le_rpow (pow_nonneg hpos.le 47) hpow40 (by norm_num : (0 : ℝ) ≤ 1 / 40)
  rw [← Real.rpow_natCast ((rCutHi : ℝ) / pScale) 40, ← Real.rpow_mul (by dsimp [rCutHi, pScale]; positivity),
    show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast ((20 : ℝ) / 33) 47, ← Real.rpow_mul hpos.le,
    show ((47 : ℕ) : ℝ) * (1 / 40) = alphaVal by norm_num [alphaVal]] at hrt
  have heq : rVal ^ (-alphaVal) = ((20 : ℝ) / 33) ^ alphaVal := by
    rw [rVal, show (20 : ℝ) / 33 = ((33 : ℝ) / 20)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num)]
  rw [heq]; exact hrt

lemma pLoVal_le_rpow_neg_alpha {m : Nat} (hm1 : 1 ≤ m) (hm2 : m ≤ 211) :
    (pLoVal m : ℝ) / pScale ≤ ((m : ℝ) / 128) ^ (-alphaVal) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 128 / m := by positivity
  have hpow40 : ((pLoVal m : ℝ) / pScale) ^ (40 : ℕ) ≤ (128 / (m : ℝ)) ^ (47 : ℕ) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by dsimp [pScale]; positivity) (pow_pos hm0 47)]
    exact_mod_cast pLoVal_pow40_le hm1 hm2
  have hrt := Real.rpow_le_rpow (pow_nonneg (by dsimp [pScale]; positivity) 40) hpow40
    (by norm_num : (0 : ℝ) ≤ 1 / 40)
  rw [← Real.rpow_natCast ((pLoVal m : ℝ) / pScale) 40, ← Real.rpow_mul (by dsimp [pScale]; positivity),
    show ((40 : ℕ) : ℝ) * (1 / 40) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (128 / (m : ℝ)) 47, ← Real.rpow_mul hpos.le,
    show ((47 : ℕ) : ℝ) * (1 / 40) = alphaVal by norm_num [alphaVal]] at hrt
  have heq : ((m : ℝ) / 128) ^ (-alphaVal) = (128 / (m : ℝ)) ^ alphaVal := by
    rw [show (128 : ℝ) / m = ((m : ℝ) / 128)⁻¹ by field_simp [hm0.ne'],
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  rw [heq]; exact hrt

end C47aHardyLittlewoodUB
