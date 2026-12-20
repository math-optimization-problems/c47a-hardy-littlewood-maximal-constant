module

public import HardyLittlewoodMaximalUB.OperatorFarBase


@[expose] public section

namespace C47aHardyLittlewoodUB

def knotHU2 (q : Nat) (i k : ℤ) : Cubic4 × Cubic4 :=
  knotHU (4 * i + (q : ℤ)) k 2

lemma knotHU2_shift (q : Nat) (i k : ℤ) :
    knotHU2 q i k = knotHU2 q (i - k) 0 := by
  unfold knotHU2 knotHU
  dsimp only
  have h0 : (2 : ℤ) * ((4 : ℤ) * i + (q : ℤ)) - k * ((1 <<< (2 + 1) : Nat) : ℤ) =
      (2 : ℤ) * ((4 : ℤ) * (i - k) + (q : ℤ)) - (0 : ℤ) * ((1 <<< (2 + 1) : Nat) : ℤ) := by
    norm_num [Nat.shiftLeft_eq]; ring
  have h1 : (2 : ℤ) * ((4 : ℤ) * i + (q : ℤ)) + (1 : ℤ) - k * ((1 <<< (2 + 1) : Nat) : ℤ) =
      (2 : ℤ) * ((4 : ℤ) * (i - k) + (q : ℤ)) + (1 : ℤ) - (0 : ℤ) * ((1 <<< (2 + 1) : Nat) : ℤ) := by
    norm_num [Nat.shiftLeft_eq]; ring
  have h2 : (2 : ℤ) * ((4 : ℤ) * i + (q : ℤ)) + (2 : ℤ) - k * ((1 <<< (2 + 1) : Nat) : ℤ) =
      (2 : ℤ) * ((4 : ℤ) * (i - k) + (q : ℤ)) + (2 : ℤ) - (0 : ℤ) * ((1 <<< (2 + 1) : Nat) : ℤ) := by
    norm_num [Nat.shiftLeft_eq]; ring
  rw [h0, h1, h2]

def hShiftedFn2 (q : Nat) (c : Fin 4) (v : Nat) : Nat :=
  let hC := (knotHU2 q ((v : ℤ) - 162) 0).1
  (cubicGet hC c + farOff c).toNat

def uShiftedFn2 (q : Nat) (c : Fin 4) (v : Nat) : Nat :=
  let uC := (knotHU2 q ((v : ℤ) - 162) 0).2
  (cubicGet uC c + farOff c).toNat

private lemma sum_digits_slice2 {B K off L : Nat} (hB : 0 < B) (c : Nat → Nat)
    (hc : ∀ r < K, c r < B) (hoff : off + L ≤ K) :
    ((∑ r ∈ Finset.range K, c r * B ^ r) / B ^ off) % (B ^ L) =
      ∑ i ∈ Finset.range L, c (off + i) * B ^ i := by
  have hsplit : Finset.range K =
      Finset.range off ∪
      (Finset.image (fun i => off + i) (Finset.range L) ∪
       Finset.image (fun j => off + L + j) (Finset.range (K - off - L))) := by
    ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hr
      by_cases h1 : r < off
      · exact Or.inl h1
      · by_cases h2 : r < off + L
        · exact Or.inr (Or.inl ⟨r - off, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨r - off - L, by omega, by omega⟩)
    · rintro (h | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hd1 : Disjoint (Finset.range off)
      (Finset.image (fun i => off + i) (Finset.range L) ∪
       Finset.image (fun j => off + L + j) (Finset.range (K - off - L))) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image] at hr1 hr2
    rcases hr2 with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega
  have hd2 : Disjoint (Finset.image (fun i => off + i) (Finset.range L))
      (Finset.image (fun j => off + L + j) (Finset.range (K - off - L))) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_image, Finset.mem_range] at hr1 hr2
    rcases hr1 with ⟨i, hi, rfl⟩; rcases hr2 with ⟨j, _, h⟩; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2,
    Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega)]
  let low : Nat := ∑ r ∈ Finset.range off, c r * B ^ r
  let mid : Nat := ∑ i ∈ Finset.range L, c (off + i) * B ^ i
  let hi : Nat := ∑ j ∈ Finset.range (K - off - L), c (off + L + j) * B ^ j
  have hsum_lt : ∀ (s : Nat) (f : Nat → Nat), (∀ r < s, f r < B) →
      ∑ r ∈ Finset.range s, f r * B ^ r < B ^ s := by
    intro s; induction s with
    | zero => intro _ _; simp
    | succ s ih =>
        intro f hf
        rw [Finset.sum_range_succ, pow_succ]
        have h1 := ih f (fun r hr => hf r (Nat.lt_succ_of_lt hr))
        have h2 : f s ≤ B - 1 := Nat.le_sub_one_of_lt (hf s (Nat.lt_succ_self s))
        have h3 : f s * B ^ s ≤ (B - 1) * B ^ s := Nat.mul_le_mul_right _ h2
        have h4 : (B - 1) * B ^ s + B ^ s = B ^ s * B := by
          cases B with
          | zero => omega
          | succ k => simp [Nat.mul_succ]; ring
        omega
  have hlow_lt : low < B ^ off := hsum_lt off c (fun r hr => hc r (by omega))
  have hmid_lt : mid < B ^ L := hsum_lt L (fun i => c (off + i)) (fun i hi => hc (off + i) (by omega))
  have hmid_eq : (∑ i ∈ Finset.range L, c (off + i) * B ^ (off + i)) = mid * B ^ off := by
    dsimp [mid]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]; ring
  have hhi_eq : (∑ j ∈ Finset.range (K - off - L), c (off + L + j) * B ^ (off + L + j)) =
      (B ^ L * hi) * B ^ off := by
    dsimp [hi]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add]; ring
  have hBoff : 0 < B ^ off := pow_pos hB off
  change (low + ((∑ i ∈ Finset.range L, c (off + i) * B ^ (off + i)) +
    ∑ j ∈ Finset.range (K - off - L), c (off + L + j) * B ^ (off + L + j))) / B ^ off % B ^ L = mid
  rw [hmid_eq, hhi_eq,
    show low + (mid * B ^ off + B ^ L * hi * B ^ off) = low + (mid + B ^ L * hi) * B ^ off by ring,
    Nat.add_mul_div_right _ _ hBoff, Nat.div_eq_of_lt hlow_lt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid_lt]

theorem kronecker_diff_extract2 {an q L : Nat} {c : Fin 4} {pwP pwN pH pU D : Nat}
    (hL : L ≤ 164)
    (hpwP : pwP = packRange farBits (wPosFn an) 10 0 325)
    (hpwN : pwN = packRange farBits (wNegFn an) 10 0 325)
    (hpH : pH = packRange farBits (hShiftedFn2 q c) 10 0 488)
    (hpU : pU = packRange farBits (uShiftedFn2 q c) 10 0 488)
    (hsumP : sumNatRange (wPosFn an) 325 0 < 1 <<< 38)
    (hsumN : sumNatRange (wNegFn an) 325 0 < 1 <<< 38)
    (hbH : ∀ v < 488, hShiftedFn2 q c v < 1 <<< 61)
    (hbU : ∀ v < 488, uShiftedFn2 q c v < 1 <<< 61)
    (heq : D + slicePack (pwN * pU) L = slicePack (pwP * pH) L + biasPack L) :
    ∀ i < L,
      (((D >>> (farBits * i)) % farBase : Nat) : ℤ) - (farBias : ℤ) =
        ((∑ u ∈ Finset.range 325, wPosFn an u * hShiftedFn2 q c (324 + i - u) : Nat) : ℤ) -
        ((∑ u ∈ Finset.range 325, wNegFn an u * uShiftedFn2 q c (324 + i - u) : Nat) : ℤ) := by
  have hB_eq : farBase = 2 ^ farBits := by norm_num [farBase, farBits]
  have hB_pos : 0 < 2 ^ farBits := pow_pos (by norm_num) farBits
  have hsp : ∑ u ∈ Finset.range 325, wPosFn an u < 2 ^ 38 := by
    have h := sumNatRange_eq_sum (wPosFn an) 325 0
    simp only [Nat.zero_add] at h; rw [← h]
    simpa [Nat.shiftLeft_eq] using hsumP
  have hsn : ∑ u ∈ Finset.range 325, wNegFn an u < 2 ^ 38 := by
    have h := sumNatRange_eq_sum (wNegFn an) 325 0
    simp only [Nat.zero_add] at h; rw [← h]
    simpa [Nat.shiftLeft_eq] using hsumN
  let cp : Nat → Nat := fun s =>
    ∑ u ∈ Finset.range 325, if u ≤ s ∧ s - u < 488 then wPosFn an u * hShiftedFn2 q c (s - u) else 0
  let cq : Nat → Nat := fun s =>
    ∑ u ∈ Finset.range 325, if u ≤ s ∧ s - u < 488 then wNegFn an u * uShiftedFn2 q c (s - u) else 0
  have hcp_lt : ∀ s < 325 + 488, cp s < farBias := by
    intro s _
    have hle1 : cp s ≤ ∑ u ∈ Finset.range 325, wPosFn an u * (2 ^ 61) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with hc
      · exact Nat.mul_le_mul_left _ (le_of_lt (by simpa [Nat.shiftLeft_eq] using hbH (s - u) hc.2))
      · exact Nat.zero_le _
    rw [← Finset.sum_mul] at hle1
    have hle2 : (∑ u ∈ Finset.range 325, wPosFn an u) * 2 ^ 61 < 2 ^ 38 * 2 ^ 61 :=
      Nat.mul_lt_mul_of_pos_right hsp (by positivity)
    have hbias : farBias = 2 ^ 38 * 2 ^ 61 := by norm_num [farBias]
    omega
  have hcq_lt : ∀ s < 325 + 488, cq s < farBias := by
    intro s _
    have hle1 : cq s ≤ ∑ u ∈ Finset.range 325, wNegFn an u * (2 ^ 61) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with hc
      · exact Nat.mul_le_mul_left _ (le_of_lt (by simpa [Nat.shiftLeft_eq] using hbU (s - u) hc.2))
      · exact Nat.zero_le _
    rw [← Finset.sum_mul] at hle1
    have hle2 : (∑ u ∈ Finset.range 325, wNegFn an u) * 2 ^ 61 < 2 ^ 38 * 2 ^ 61 :=
      Nat.mul_lt_mul_of_pos_right hsn (by positivity)
    have hbias : farBias = 2 ^ 38 * 2 ^ 61 := by norm_num [farBias]
    omega
  have hbias_lt : farBias < 2 ^ farBits := by norm_num [farBias, farBits]
  have hP_slice : slicePack (pwP * pH) L = ∑ i ∈ Finset.range L, cp (324 + i) * (2 ^ farBits) ^ i := by
    dsimp only [slicePack]
    rw [hpwP, hpH, packRange_eq_sum farBits (wPosFn an) 9 0 325 (by norm_num),
      packRange_eq_sum farBits (hShiftedFn2 q c) 9 0 488 (by norm_num)]
    simp only [Nat.zero_add]
    rw [nat_poly_mul_eq 325 488 (2 ^ farBits) (wPosFn an) (hShiftedFn2 q c),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, pow_mul, pow_mul]
    exact sum_digits_slice2 hB_pos cp (fun r hr => lt_trans (hcp_lt r hr) hbias_lt) (by omega)
  have hQ_slice : slicePack (pwN * pU) L = ∑ i ∈ Finset.range L, cq (324 + i) * (2 ^ farBits) ^ i := by
    dsimp only [slicePack]
    rw [hpwN, hpU, packRange_eq_sum farBits (wNegFn an) 9 0 325 (by norm_num),
      packRange_eq_sum farBits (uShiftedFn2 q c) 9 0 488 (by norm_num)]
    simp only [Nat.zero_add]
    rw [nat_poly_mul_eq 325 488 (2 ^ farBits) (wNegFn an) (uShiftedFn2 q c),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, pow_mul, pow_mul]
    exact sum_digits_slice2 hB_pos cq (fun r hr => lt_trans (hcq_lt r hr) hbias_lt) (by omega)
  have hBias_eq : biasPack L = ∑ i ∈ Finset.range L, farBias * (2 ^ farBits) ^ i := by
    dsimp only [biasPack]
    exact packRange_eq_sum farBits (fun _ => farBias) 8 0 L (by omega)
  let cd : Nat → Nat := fun i => cp (324 + i) + farBias - cq (324 + i)
  have hD_eq : D = ∑ i ∈ Finset.range L, cd i * (2 ^ farBits) ^ i := by
    apply Nat.add_right_cancel (m := slicePack (pwN * pU) L)
    rw [heq, hP_slice, hQ_slice, hBias_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < L := Finset.mem_range.mp hi
    have hq_le : cq (324 + i) ≤ cp (324 + i) + farBias :=
      le_trans (le_of_lt (hcq_lt (324 + i) (by omega))) (Nat.le_add_left _ _)
    rw [← Nat.add_mul, ← Nat.add_mul]
    dsimp only [cd]; rw [Nat.sub_add_cancel hq_le]
  intro i hi
  have hcd_lt : ∀ r < L, cd r < 2 ^ farBits := fun r hr => by
    have h1 := hcp_lt (324 + r) (by omega)
    have h2 : 2 * farBias = 2 ^ farBits := by rw [farBias, farBits, Nat.shiftLeft_eq, one_mul, ← pow_succ']
    dsimp [cd]; omega
  have hdig : (D >>> (farBits * i)) % farBase = cd i := by
    rw [hD_eq, hB_eq, Nat.shiftRight_eq_div_pow, pow_mul]
    exact digit_extract_sum hB_pos cd hcd_lt hi
  rw [hdig]
  have hq_le : cq (324 + i) ≤ cp (324 + i) + farBias :=
    le_trans (le_of_lt (hcq_lt (324 + i) (by omega))) (Nat.le_add_left _ _)
  have hcp_eq : cp (324 + i) = ∑ u ∈ Finset.range 325, wPosFn an u * hShiftedFn2 q c (324 + i - u) := by
    dsimp only [cp]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu325 : u < 325 := Finset.mem_range.mp hu
    have hc : u ≤ 324 + i ∧ 324 + i - u < 488 := by omega
    simp only [hc, and_self, ↓reduceIte]
  have hcq_eq : cq (324 + i) = ∑ u ∈ Finset.range 325, wNegFn an u * uShiftedFn2 q c (324 + i - u) := by
    dsimp only [cq]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu325 : u < 325 := Finset.mem_range.mp hu
    have hc : u ≤ 324 + i ∧ 324 + i - u < 488 := by omega
    simp only [hc, and_self, ↓reduceIte]
  dsimp only [cd]
  rw [Nat.cast_sub hq_le, Nat.cast_add, hcp_eq, hcq_eq]
  ring

theorem kronecker_signed_fullConv2 {an q i : Nat} {c : Fin 4}
    (hsum_eq : sumNatRange (wPosFn an) 325 0 = sumNatRange (wNegFn an) 325 0)
    (hH_nn : ∀ v : Nat, v < 488 → 0 ≤ cubicGet (knotHU2 q ((v : ℤ) - 162) 0).1 c + farOff c)
    (hU_nn : ∀ v : Nat, v < 488 → 0 ≤ cubicGet (knotHU2 q ((v : ℤ) - 162) 0).2 c + farOff c)
    (hi : i < 164) :
    ((∑ u ∈ Finset.range 325, wPosFn an u * hShiftedFn2 q c (324 + i - u) : Nat) : ℤ) -
    ((∑ u ∈ Finset.range 325, wNegFn an u * uShiftedFn2 q c (324 + i - u) : Nat) : ℤ) =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        let w := fourthDiffWeight (an : ℤ) k
        let hu := knotHU2 q (i : ℤ) k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c := by
  have hsumZ : (∑ u ∈ Finset.range 325, (wPosFn an u : ℤ)) =
      ∑ u ∈ Finset.range 325, (wNegFn an u : ℤ) := by
    have h1 := sumNatRange_eq_sum (wPosFn an) 325 0
    have h2 := sumNatRange_eq_sum (wNegFn an) 325 0
    simp only [Nat.zero_add] at h1 h2
    have h3 : ∑ u ∈ Finset.range 325, wPosFn an u = ∑ u ∈ Finset.range 325, wNegFn an u := by
      rw [← h1, ← h2, hsum_eq]
    exact_mod_cast h3
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hcancel : ∑ u ∈ Finset.range 325, ((wPosFn an u : ℤ) - (wNegFn an u : ℤ)) * farOff c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsumZ, sub_self, zero_mul]
  have hLHS : (∑ u ∈ Finset.range 325,
      ((wPosFn an u : ℤ) * (hShiftedFn2 q c (324 + i - u) : ℤ) -
       (wNegFn an u : ℤ) * (uShiftedFn2 q c (324 + i - u) : ℤ))) =
      ∑ u ∈ Finset.range 325,
        let k : ℤ := (u : ℤ) - 162
        let w := fourthDiffWeight (an : ℤ) k
        let hu := knotHU2 q (i : ℤ) k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c := by
    have hstep : ∀ u ∈ Finset.range 325,
        (wPosFn an u : ℤ) * (hShiftedFn2 q c (324 + i - u) : ℤ) -
        (wNegFn an u : ℤ) * (uShiftedFn2 q c (324 + i - u) : ℤ) =
        (let k : ℤ := (u : ℤ) - 162
         let w := fourthDiffWeight (an : ℤ) k
         let hu := knotHU2 q (i : ℤ) k
         w * cubicGet (if w > 0 then hu.1 else hu.2) c) +
        ((wPosFn an u : ℤ) - (wNegFn an u : ℤ)) * farOff c := by
      intro u hu
      have hu325 : u < 325 := Finset.mem_range.mp hu
      have hv488 : 324 + i - u < 488 := by omega
      have hidx : (((324 + i - u : Nat) : ℤ) - 162) = (i : ℤ) - ((u : ℤ) - 162) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hH_val : (hShiftedFn2 q c (324 + i - u) : ℤ) =
          cubicGet (knotHU2 q (i : ℤ) ((u : ℤ) - 162)).1 c + farOff c := by
        dsimp only [hShiftedFn2]
        rw [Int.toNat_of_nonneg (hH_nn (324 + i - u) hv488), hidx, ← knotHU2_shift]
      have hU_val : (uShiftedFn2 q c (324 + i - u) : ℤ) =
          cubicGet (knotHU2 q (i : ℤ) ((u : ℤ) - 162)).2 c + farOff c := by
        dsimp only [uShiftedFn2]
        rw [Int.toNat_of_nonneg (hU_nn (324 + i - u) hv488), hidx, ← knotHU2_shift]
      rw [hH_val, hU_val]
      dsimp only [wPosFn, wNegFn]
      set w := fourthDiffWeight (an : ℤ) ((u : ℤ) - 162)
      by_cases hwp : w > 0
      · have hwn : ¬(w < 0) := by omega
        simp only [hwp, hwn, ↓reduceIte, Nat.cast_zero, Int.toNat_of_nonneg (le_of_lt hwp)]; ring
      · by_cases hwn : w < 0
        · simp only [hwp, hwn, ↓reduceIte, Nat.cast_zero, Int.toNat_of_nonneg (by omega : 0 ≤ -w)]; ring
        · have hw0 : w = 0 := by omega
          simp only [hw0, lt_irrefl, ↓reduceIte, Nat.cast_zero, zero_mul, sub_self, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hcancel, add_zero]
  rw [hLHS]
  refine Finset.sum_nbij (fun u => (u : ℤ) - 162) ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega
  · intro u1 _ u2 _ h; dsimp at h; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨(k + 162).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
  · intro u _; rfl

lemma fullConv2_sound_of_eq {n i : ℤ} {q : Nat} {fc : Cubic4}
    (heq : ∀ c : Fin 4, cubicGet fc c =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        let w := fourthDiffWeight n k
        let hu := knotHU2 q i k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := ((2 * (4 * i + (q : ℤ)) + 1 : ℤ) : ℝ) / ((1 <<< (2 + 1) : Nat) : ℝ) +
      s / ((1 <<< (2 + 1) : Nat) : ℝ)
    evalCubicInt fc s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
  have heval : evalCubicInt fc s =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        (fourthDiffWeight n k : ℝ) *
          evalCubicInt (if fourthDiffWeight n k > 0 then (knotHU2 q i k).1 else (knotHU2 q i k).2) s := by
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3
    have f0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have f1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have f2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have f3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [cubicGet, f0, f1, f2, f3] at h0 h1 h2 h3
    dsimp only [evalCubicInt]
    rw [h0, h1, h2, h3]
    push_cast
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [heval, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_div_assoc]
  obtain ⟨hH, hU⟩ := knotHU_sound (4 * i + (q : ℤ)) k 2 hs1 hs2
  dsimp only [knotHU2]
  split_ifs with hwp
  · exact mul_le_mul_of_nonneg_left hH (by exact_mod_cast le_of_lt hwp)
  · exact mul_le_mul_of_nonpos_left hU (by exact_mod_cast not_lt.mp hwp)

end C47aHardyLittlewoodUB
