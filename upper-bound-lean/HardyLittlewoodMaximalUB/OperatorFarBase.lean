module

public import HardyLittlewoodMaximalUB.OperatorSplineRows
public import HardyLittlewoodMaximalUB.OperatorKronecker


@[expose] public section

namespace C47aHardyLittlewoodUB

def farBits : Nat := 100
def farBias : Nat := 1 <<< 99
def farBase : Nat := 1 <<< 100
def farMask : Nat := farBase - 1

def farLen (an : Nat) : Nat := min 164 (166 - an)

def farOff (c : Fin 4) : ℤ :=
  match c.1 with
  | 0 => 0
  | 1 => 281474976710656
  | 2 => 0
  | _ => 137438953472

def wPosFn (an u : Nat) : Nat :=
  let w := fourthDiffWeight (an : ℤ) ((u : ℤ) - 162)
  if w > 0 then w.toNat else 0

def wNegFn (an u : Nat) : Nat :=
  let w := fourthDiffWeight (an : ℤ) ((u : ℤ) - 162)
  if w < 0 then (-w).toNat else 0

def hShiftedFn (mode : Nat) (c : Fin 4) (v : Nat) : Nat :=
  let hC := (knotHUMode mode ((v : ℤ) - 162) 0).1
  (cubicGet hC c + farOff c).toNat

def uShiftedFn (mode : Nat) (c : Fin 4) (v : Nat) : Nat :=
  let uC := (knotHUMode mode ((v : ℤ) - 162) 0).2
  (cubicGet uC c + farOff c).toNat

def biasPack (L : Nat) : Nat :=
  packRange farBits (fun _ => farBias) 9 0 L

def slicePack (X L : Nat) : Nat :=
  (X >>> (farBits * 324)) % (1 <<< (farBits * L))

def subCubic (a b : Cubic4) : Cubic4 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

def sumNatRange (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, lo => f lo + sumNatRange f n (lo + 1)

lemma sumNatRange_eq_sum (f : Nat → Nat) :
    ∀ (n lo : Nat), sumNatRange f n lo = ∑ j ∈ Finset.range n, f (lo + j)
  | 0, _ => by simp [sumNatRange]
  | n + 1, lo => by
      rw [sumNatRange, sumNatRange_eq_sum f n (lo + 1), Finset.sum_range_succ']
      simp only [Nat.add_zero, add_comm (f lo)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show lo + 1 + j = lo + (j + 1) by omega]

lemma fourthDiffWeight_natAbs (n k : ℤ) :
    fourthDiffWeight n k = fourthDiffWeight (n.natAbs : ℤ) k := by
  dsimp only [fourthDiffWeight, coeffScaled]
  simp only [Int.natAbs_natCast]

lemma knotHUMode_shift (mode : Nat) (i k : ℤ) :
    knotHUMode mode i k = knotHUMode mode (i - k) 0 := by
  dsimp only [knotHUMode]; simp only [sub_zero]

private lemma sum_digits_slice {B K off L : Nat} (hB : 0 < B) (c : Nat → Nat)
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

theorem kronecker_diff_extract {an mode L : Nat} {c : Fin 4} {pwP pwN pH pU D : Nat}
    (hL : L ≤ 164)
    (hpwP : pwP = packRange farBits (wPosFn an) 10 0 325)
    (hpwN : pwN = packRange farBits (wNegFn an) 10 0 325)
    (hpH : pH = packRange farBits (hShiftedFn mode c) 10 0 488)
    (hpU : pU = packRange farBits (uShiftedFn mode c) 10 0 488)
    (hsumP : sumNatRange (wPosFn an) 325 0 < 1 <<< 38)
    (hsumN : sumNatRange (wNegFn an) 325 0 < 1 <<< 38)
    (hbH : ∀ v < 488, hShiftedFn mode c v < 1 <<< 61)
    (hbU : ∀ v < 488, uShiftedFn mode c v < 1 <<< 61)
    (heq : D + slicePack (pwN * pU) L = slicePack (pwP * pH) L + biasPack L) :
    ∀ i < L,
      (((D >>> (farBits * i)) % farBase : Nat) : ℤ) - (farBias : ℤ) =
        ((∑ u ∈ Finset.range 325, wPosFn an u * hShiftedFn mode c (324 + i - u) : Nat) : ℤ) -
        ((∑ u ∈ Finset.range 325, wNegFn an u * uShiftedFn mode c (324 + i - u) : Nat) : ℤ) := by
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
    ∑ u ∈ Finset.range 325, if u ≤ s ∧ s - u < 488 then wPosFn an u * hShiftedFn mode c (s - u) else 0
  let cq : Nat → Nat := fun s =>
    ∑ u ∈ Finset.range 325, if u ≤ s ∧ s - u < 488 then wNegFn an u * uShiftedFn mode c (s - u) else 0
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
      packRange_eq_sum farBits (hShiftedFn mode c) 9 0 488 (by norm_num)]
    simp only [Nat.zero_add]
    rw [nat_poly_mul_eq 325 488 (2 ^ farBits) (wPosFn an) (hShiftedFn mode c),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, pow_mul, pow_mul]
    exact sum_digits_slice hB_pos cp (fun r hr => lt_trans (hcp_lt r hr) hbias_lt) (by omega)
  have hQ_slice : slicePack (pwN * pU) L = ∑ i ∈ Finset.range L, cq (324 + i) * (2 ^ farBits) ^ i := by
    dsimp only [slicePack]
    rw [hpwN, hpU, packRange_eq_sum farBits (wNegFn an) 9 0 325 (by norm_num),
      packRange_eq_sum farBits (uShiftedFn mode c) 9 0 488 (by norm_num)]
    simp only [Nat.zero_add]
    rw [nat_poly_mul_eq 325 488 (2 ^ farBits) (wNegFn an) (uShiftedFn mode c),
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, pow_mul, pow_mul]
    exact sum_digits_slice hB_pos cq (fun r hr => lt_trans (hcq_lt r hr) hbias_lt) (by omega)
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
  have hcp_eq : cp (324 + i) = ∑ u ∈ Finset.range 325, wPosFn an u * hShiftedFn mode c (324 + i - u) := by
    dsimp only [cp]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu325 : u < 325 := Finset.mem_range.mp hu
    have hc : u ≤ 324 + i ∧ 324 + i - u < 488 := by omega
    simp only [hc, and_self, ↓reduceIte]
  have hcq_eq : cq (324 + i) = ∑ u ∈ Finset.range 325, wNegFn an u * uShiftedFn mode c (324 + i - u) := by
    dsimp only [cq]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu325 : u < 325 := Finset.mem_range.mp hu
    have hc : u ≤ 324 + i ∧ 324 + i - u < 488 := by omega
    simp only [hc, and_self, ↓reduceIte]
  dsimp only [cd]
  rw [Nat.cast_sub hq_le, Nat.cast_add, hcp_eq, hcq_eq]
  ring

theorem kronecker_signed_fullConv {an mode i : Nat} {c : Fin 4}
    (hsum_eq : sumNatRange (wPosFn an) 325 0 = sumNatRange (wNegFn an) 325 0)
    (hH_nn : ∀ v : Nat, v < 488 → 0 ≤ cubicGet (knotHUMode mode ((v : ℤ) - 162) 0).1 c + farOff c)
    (hU_nn : ∀ v : Nat, v < 488 → 0 ≤ cubicGet (knotHUMode mode ((v : ℤ) - 162) 0).2 c + farOff c)
    (hi : i < 164) :
    ((∑ u ∈ Finset.range 325, wPosFn an u * hShiftedFn mode c (324 + i - u) : Nat) : ℤ) -
    ((∑ u ∈ Finset.range 325, wNegFn an u * uShiftedFn mode c (324 + i - u) : Nat) : ℤ) =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        let w := fourthDiffWeight (an : ℤ) k
        let hu := knotHUMode mode (i : ℤ) k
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
      ((wPosFn an u : ℤ) * (hShiftedFn mode c (324 + i - u) : ℤ) -
       (wNegFn an u : ℤ) * (uShiftedFn mode c (324 + i - u) : ℤ))) =
      ∑ u ∈ Finset.range 325,
        let k : ℤ := (u : ℤ) - 162
        let w := fourthDiffWeight (an : ℤ) k
        let hu := knotHUMode mode (i : ℤ) k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c := by
    have hstep : ∀ u ∈ Finset.range 325,
        (wPosFn an u : ℤ) * (hShiftedFn mode c (324 + i - u) : ℤ) -
        (wNegFn an u : ℤ) * (uShiftedFn mode c (324 + i - u) : ℤ) =
        (let k : ℤ := (u : ℤ) - 162
         let w := fourthDiffWeight (an : ℤ) k
         let hu := knotHUMode mode (i : ℤ) k
         w * cubicGet (if w > 0 then hu.1 else hu.2) c) +
        ((wPosFn an u : ℤ) - (wNegFn an u : ℤ)) * farOff c := by
      intro u hu
      have hu325 : u < 325 := Finset.mem_range.mp hu
      have hv488 : 324 + i - u < 488 := by omega
      have hidx : (((324 + i - u : Nat) : ℤ) - 162) = (i : ℤ) - ((u : ℤ) - 162) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hH_val : (hShiftedFn mode c (324 + i - u) : ℤ) =
          cubicGet (knotHUMode mode (i : ℤ) ((u : ℤ) - 162)).1 c + farOff c := by
        dsimp only [hShiftedFn]
        rw [Int.toNat_of_nonneg (hH_nn (324 + i - u) hv488), hidx, ← knotHUMode_shift]
      have hU_val : (uShiftedFn mode c (324 + i - u) : ℤ) =
          cubicGet (knotHUMode mode (i : ℤ) ((u : ℤ) - 162)).2 c + farOff c := by
        dsimp only [uShiftedFn]
        rw [Int.toNat_of_nonneg (hU_nn (324 + i - u) hv488), hidx, ← knotHUMode_shift]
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

theorem fourthDiffWeight_from_pack {an pwP pwN : Nat}
    (hpwP : pwP = packRange farBits (wPosFn an) 10 0 325)
    (hpwN : pwN = packRange farBits (wNegFn an) 10 0 325)
    (hsumP : sumNatRange (wPosFn an) 325 0 < 1 <<< 38)
    (hsumN : sumNatRange (wNegFn an) 325 0 < 1 <<< 38)
    {n k : ℤ} (han : n.natAbs = an) (hk1 : -162 ≤ k) (hk2 : k ≤ 162) :
    let u := (k + 162).toNat
    (((pwP >>> (farBits * u)) % farBase : Nat) : ℤ) -
    (((pwN >>> (farBits * u)) % farBase : Nat) : ℤ) = fourthDiffWeight n k := by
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
  have hltP : ∀ r < 325, wPosFn an r < 2 ^ farBits := fun r hr => by
    have hle : wPosFn an r ≤ ∑ u ∈ Finset.range 325, wPosFn an u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    have h2 : 2 ^ 38 < 2 ^ farBits := by norm_num [farBits]
    omega
  have hltN : ∀ r < 325, wNegFn an r < 2 ^ farBits := fun r hr => by
    have hle : wNegFn an r ≤ ∑ u ∈ Finset.range 325, wNegFn an u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
    have h2 : 2 ^ 38 < 2 ^ farBits := by norm_num [farBits]
    omega
  dsimp only
  set u := (k + 162).toNat
  have hu325 : u < 325 := by omega
  have hdp : (pwP >>> (farBits * u)) % farBase = wPosFn an u := by
    rw [hpwP, packRange_eq_sum farBits (wPosFn an) 9 0 325 (by norm_num)]
    simp only [Nat.zero_add]
    rw [hB_eq, Nat.shiftRight_eq_div_pow, pow_mul]
    exact digit_extract_sum hB_pos (wPosFn an) hltP hu325
  have hdn : (pwN >>> (farBits * u)) % farBase = wNegFn an u := by
    rw [hpwN, packRange_eq_sum farBits (wNegFn an) 9 0 325 (by norm_num)]
    simp only [Nat.zero_add]
    rw [hB_eq, Nat.shiftRight_eq_div_pow, pow_mul]
    exact digit_extract_sum hB_pos (wNegFn an) hltN hu325
  rw [hdp, hdn, fourthDiffWeight_natAbs n k, han]
  have hk_eq : ((u : ℤ) - 162) = k := by dsimp [u]; omega
  dsimp only [wPosFn, wNegFn]; rw [hk_eq]
  set w := fourthDiffWeight (an : ℤ) k
  by_cases hwp : w > 0
  · have hwn : ¬(w < 0) := by omega
    simp only [hwp, hwn, ↓reduceIte, Nat.cast_zero, Int.toNat_of_nonneg (le_of_lt hwp), sub_zero]
  · by_cases hwn : w < 0
    · simp only [hwp, hwn, ↓reduceIte, Nat.cast_zero, Int.toNat_of_nonneg (by omega : 0 ≤ -w)]; ring
    · have hw0 : w = 0 := by omega
      simp only [hw0, lt_irrefl, ↓reduceIte, Nat.cast_zero, sub_self]

lemma fullConv_sound_of_eq {n i : ℤ} {mode : Nat} {fc : Cubic4}
    (heq : ∀ c : Fin 4, cubicGet fc c =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        let w := fourthDiffWeight n k
        let hu := knotHUMode mode i k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := match mode with
      | 0 => (i : ℝ) + (1 + s) / 2
      | 1 => (i : ℝ) + (1 + s) / 4
      | _ => (i : ℝ) + (3 + s) / 4
    evalCubicInt fc s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
  have heval : evalCubicInt fc s =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        (fourthDiffWeight n k : ℝ) *
          evalCubicInt (if fourthDiffWeight n k > 0 then (knotHUMode mode i k).1 else (knotHUMode mode i k).2) s := by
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
  have hku := knotHUMode_sound mode i k hs1 hs2
  rcases mode with _ | _ | mode <;> (
    obtain ⟨hH, hU⟩ := hku
    split_ifs with hwp
    · exact mul_le_mul_of_nonneg_left hH (by exact_mod_cast le_of_lt hwp)
    · exact mul_le_mul_of_nonpos_left hU (by exact_mod_cast not_lt.mp hwp))

lemma farConv_sound_of_sub {n i : ℤ} {mode : Nat} {fc nc : Cubic4}
    (hfc : ∀ c : Fin 4, cubicGet fc c =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        let w := fourthDiffWeight n k
        let hu := knotHUMode mode i k
        w * cubicGet (if w > 0 then hu.1 else hu.2) c)
    (hnc : ∀ c : Fin 4, cubicGet nc c =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        if isNearKnot i k then
          let w := fourthDiffWeight n k
          let hu := knotHUMode mode i k
          w * cubicGet (if w > 0 then hu.1 else hu.2) c
        else 0)
    {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let u : ℝ := match mode with
      | 0 => (i : ℝ) + (1 + s) / 2
      | 1 => (i : ℝ) + (1 + s) / 4
      | _ => (i : ℝ) + (3 + s) / 4
    evalCubicInt (subCubic fc nc) s / (4 * opScale) ≤
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        if isNearKnot i k then 0 else (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
  have heval : evalCubicInt (subCubic fc nc) s =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        if isNearKnot i k then 0
        else (fourthDiffWeight n k : ℝ) *
          evalCubicInt (if fourthDiffWeight n k > 0 then (knotHUMode mode i k).1 else (knotHUMode mode i k).2) s := by
    have hsub : ∀ c : Fin 4, cubicGet (subCubic fc nc) c =
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
          if isNearKnot i k then 0
          else
            let w := fourthDiffWeight n k
            let hu := knotHUMode mode i k
            w * cubicGet (if w > 0 then hu.1 else hu.2) c := fun c => by
      have hsc : cubicGet (subCubic fc nc) c = cubicGet fc c - cubicGet nc c := by
        fin_cases c <;> rfl
      rw [hsc, hfc c, hnc c, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have h0 := hsub 0; have h1 := hsub 1; have h2 := hsub 2; have h3 := hsub 3
    have f0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have f1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have f2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have f3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [cubicGet, f0, f1, f2, f3] at h0 h1 h2 h3
    dsimp only [evalCubicInt]
    rw [h0, h1, h2, h3]
    push_cast
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hnear : isNearKnot i k = true
    · simp [hnear]
    · simp [hnear]; ring
  rw [heval, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hnear : isNearKnot i k = true
  · simp [hnear]
  · have hnf : isNearKnot i k = false := Bool.eq_false_iff.mpr hnear
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    rw [mul_div_assoc]
    have hku := knotHUMode_sound mode i k hs1 hs2
    rcases mode with _ | _ | mode <;> (
      obtain ⟨hH, hU⟩ := hku
      split_ifs with hwp
      · exact mul_le_mul_of_nonneg_left hH (by exact_mod_cast le_of_lt hwp)
      · exact mul_le_mul_of_nonpos_left hU (by exact_mod_cast not_lt.mp hwp))

def nearCoarseRangeFast (wFn : ℤ → ℤ) (i : ℤ) (mode : Nat) (k : ℤ) : Nat → Cubic4 → Cubic4
  | 0, acc => acc
  | cnt + 1, acc =>
      let w := wFn k
      let acc' :=
        if w == 0 then acc
        else
          let (hC, uC) := knotHUMode mode i k
          addScaledCubic acc (if w > 0 then hC else uC) w
      nearCoarseRangeFast wFn i mode (k + 1) cnt acc'

def nearCoarseConvFast (wFn : ℤ → ℤ) (i : ℤ) (mode : Nat) : Cubic4 :=
  let a1 := nearCoarseRangeFast wFn i mode (-6) 13 (0, 0, 0, 0)
  let lo2 := max 7 (i - 3)
  let hi2 := i + 4
  if hi2 < lo2 then a1
  else nearCoarseRangeFast wFn i mode lo2 ((hi2 - lo2 + 1).toNat) a1

private lemma nearCoarseRangeFast_eq (wFn : ℤ → ℤ) (i : ℤ) (mode : Nat) (c : Fin 4) :
    ∀ (cnt : Nat) (k0 : ℤ) (acc : Cubic4),
      cubicGet (nearCoarseRangeFast wFn i mode k0 cnt acc) c =
        cubicGet acc c + ∑ k ∈ Finset.Ico k0 (k0 + cnt),
          let w := wFn k
          let hu := knotHUMode mode i k
          w * cubicGet (if w > 0 then hu.1 else hu.2) c
  | 0, k0, acc => by simp [nearCoarseRangeFast]
  | cnt + 1, k0, acc => by
      dsimp only [nearCoarseRangeFast]
      have hsplit : Finset.Ico k0 (k0 + ((cnt + 1 : Nat) : ℤ)) =
          insert k0 (Finset.Ico (k0 + 1) ((k0 + 1) + (cnt : ℤ))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k0 ∉ Finset.Ico (k0 + 1) ((k0 + 1) + (cnt : ℤ)) := by simp
      rw [hsplit, Finset.sum_insert hnotmem, nearCoarseRangeFast_eq]
      have hacc : cubicGet (if (wFn k0 == 0) then acc else
            addScaledCubic acc (if wFn k0 > 0 then (knotHUMode mode i k0).1 else (knotHUMode mode i k0).2) (wFn k0)) c =
          cubicGet acc c + wFn k0 * cubicGet (if wFn k0 > 0 then (knotHUMode mode i k0).1 else (knotHUMode mode i k0).2) c := by
        by_cases hw0 : wFn k0 = 0
        · simp [hw0]
        · have hwb : (wFn k0 == 0) = false := by simp [hw0]
          simp only [hwb, Bool.false_eq_true, ↓reduceIte]
          fin_cases c <;> simp [cubicGet, addScaledCubic]
      rw [hacc]; ring

lemma nearCoarseConvFast_eq {n i : ℤ} {mode : Nat} {wFn : ℤ → ℤ}
    (hi0 : 0 ≤ i)
    (hw : ∀ k : ℤ, -162 ≤ k → k ≤ 162 → wFn k = fourthDiffWeight n k)
    (hw_out : ∀ k : ℤ, (k < -162 ∨ 162 < k) → wFn k = 0)
    (c : Fin 4) :
    cubicGet (nearCoarseConvFast wFn i mode) c =
      ∑ k ∈ Finset.Icc (-162 : ℤ) 162,
        if isNearKnot i k then
          let w := fourthDiffWeight n k
          let hu := knotHUMode mode i k
          w * cubicGet (if w > 0 then hu.1 else hu.2) c
        else 0 := by
  have hw_all : ∀ k : ℤ, wFn k = fourthDiffWeight n k := fun k => by
    by_cases hk : -162 ≤ k ∧ k ≤ 162
    · exact hw k hk.1 hk.2
    · have hout : k < -162 ∨ 162 < k := by omega
      rw [hw_out k hout]
      have hgt162 : 162 < |n| + |k| := by
        have : 162 < |k| := by rw [lt_abs]; omega
        linarith [abs_nonneg n]
      exact (fourthDiffWeight_eq_zero_of_sum_gt hgt162).symm
  let f : ℤ → ℤ := fun k =>
    let w := fourthDiffWeight n k
    let hu := knotHUMode mode i k
    w * cubicGet (if w > 0 then hu.1 else hu.2) c
  have hf_out : ∀ k : ℤ, k ∉ Finset.Icc (-162 : ℤ) 162 → f k = 0 := fun k hk => by
    rw [Finset.mem_Icc] at hk
    have hgt162 : 162 < |n| + |k| := by
      have : 162 < |k| := by rw [lt_abs]; omega
      linarith [abs_nonneg n]
    dsimp [f]; simp [fourthDiffWeight_eq_zero_of_sum_gt hgt162]
  have h1 := nearCoarseRangeFast_eq wFn i mode c 13 (-6) (0, 0, 0, 0)
  have hzero : cubicGet (0, 0, 0, 0) c = 0 := by fin_cases c <;> rfl
  rw [hzero, zero_add] at h1
  unfold nearCoarseConvFast; dsimp only
  set a1 := nearCoarseRangeFast wFn i mode (-6) 13 (0, 0, 0, 0)
  by_cases hlt : i + 4 < max 7 (i - 3)
  · simp only [hlt, ↓reduceIte]
    rw [h1]
    have hsub : Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)) =
        (Finset.Icc (-162 : ℤ) 162).filter (fun k => isNearKnot i k = true) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc, isNearKnot, decide_eq_true_eq]
      omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : isNearKnot i k = true <;> simp [hk, hw_all]
  · simp only [hlt, ↓reduceIte]
    rw [nearCoarseRangeFast_eq, h1]
    have hdisj : Disjoint (Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)))
        (Finset.Ico (max 7 (i - 3)) (max 7 (i - 3) + ((i + 4 - max 7 (i - 3) + 1).toNat : ℤ))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ico] at hk1 hk2; omega
    have hrw1 : ∀ s : Finset ℤ,
        (∑ k ∈ s, wFn k * cubicGet (if wFn k > 0 then (knotHUMode mode i k).1 else (knotHUMode mode i k).2) c) =
        ∑ k ∈ s, f k := fun s => Finset.sum_congr rfl fun k _ => by dsimp [f]; simp [hw_all]
    rw [hrw1, hrw1, ← Finset.sum_union hdisj]
    let U := Finset.Ico (-6 : ℤ) ((-6 : ℤ) + (13 : Nat)) ∪
      Finset.Ico (max 7 (i - 3)) (max 7 (i - 3) + ((i + 4 - max 7 (i - 3) + 1).toNat : ℤ))
    let V := (Finset.Icc (-162 : ℤ) 162).filter (fun k => isNearKnot i k = true)
    have hV_sub : V ⊆ U := by
      intro k hk
      simp only [V, U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
        isNearKnot, decide_eq_true_eq] at hk ⊢
      omega
    have hunion : ∑ k ∈ U, f k = ∑ k ∈ V, f k := by
      refine (Finset.sum_subset hV_sub fun k hkU hkV => ?_).symm
      refine hf_out k fun hk134 => hkV ?_
      simp only [V, U, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
        isNearKnot, decide_eq_true_eq] at hkU hk134 ⊢
      exact ⟨hk134, by omega⟩
    rw [hunion, Finset.sum_filter]

def nearConvRangeFast (wFn : ℤ → ℤ) (aNum : ℤ) (dw : Nat) (k : ℤ) : Nat → Cubic4 → Cubic4
  | 0, acc => acc
  | cnt + 1, acc =>
      let w := wFn k
      let acc' :=
        if w == 0 then acc
        else
          let (hC, uC) := knotHU aNum k dw
          addScaledCubic acc (if w > 0 then hC else uC) w
      nearConvRangeFast wFn aNum dw (k + 1) cnt acc'

def nearConvFast (wFn : ℤ → ℤ) (i aNum : ℤ) (dw : Nat) : Cubic4 :=
  let a1 := nearConvRangeFast wFn aNum dw (-6) 13 (0, 0, 0, 0)
  let lo2 := max 7 (i - 3)
  let hi2 := i + 4
  if hi2 < lo2 then a1
  else nearConvRangeFast wFn aNum dw lo2 ((hi2 - lo2 + 1).toNat) a1

private lemma nearConvRangeFast_eq_nearConvRange {wFn : ℤ → ℤ} {n aNum : ℤ} {dw : Nat}
    (hw : ∀ k : ℤ, wFn k = fourthDiffWeight n k) :
    ∀ (cnt : Nat) (k0 : ℤ) (acc : Cubic4),
      nearConvRangeFast wFn aNum dw k0 cnt acc = nearConvRange n aNum dw k0 cnt acc
  | 0, _, _ => rfl
  | cnt + 1, k0, acc => by
      dsimp only [nearConvRangeFast, nearConvRange]
      rw [hw k0]
      exact nearConvRangeFast_eq_nearConvRange hw cnt (k0 + 1) _

lemma nearConvFast_eq_nearConv {wFn : ℤ → ℤ} {n i aNum : ℤ} {dw : Nat}
    (hn : n.natAbs ≤ 160)
    (hw : ∀ k : ℤ, wFn k = fourthDiffWeight n k) :
    nearConvFast wFn i aNum dw = nearConv n i aNum dw := by
  unfold nearConvFast nearConv
  have hnotgt : ¬(n.natAbs > 160) := by omega
  simp only [hnotgt, ↓reduceIte]
  rw [nearConvRangeFast_eq_nearConvRange hw]
  split_ifs
  · rfl
  · exact nearConvRangeFast_eq_nearConvRange hw _ _ _

lemma row4IvDirect_valid {j0 aNum : ℤ} {dw : Nat} {c0 c1 c2 c3 : Cubic4}
    (h0 : ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
      let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
      evalCubicInt c0 s / (4 * opScale) ≤
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (j0 - 1) k : ℝ) * |u - k| ^ (3 - alphaVal))
    (h1 : ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
      let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
      evalCubicInt c1 s / (4 * opScale) ≤
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight j0 k : ℝ) * |u - k| ^ (3 - alphaVal))
    (h2 : ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
      let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
      evalCubicInt c2 s / (4 * opScale) ≤
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (j0 + 1) k : ℝ) * |u - k| ^ (3 - alphaVal))
    (h3 : ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
      let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
      evalCubicInt c3 s / (4 * opScale) ≤
        ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight (j0 + 2) k : ℝ) * |u - k| ^ (3 - alphaVal)) :
    Row4Valid j0 aNum dw (divCoeffDenIv c0 c0, divCoeffDenIv c1 c1, divCoeffDenIv c2 c2, divCoeffDenIv c3 c3) := by
  have mkValid : ∀ (n : ℤ) (c : Cubic4),
      (∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
        let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
        evalCubicInt c s / (4 * opScale) ≤
          ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal)) →
      ∃ q : Fin 4 → ℝ,
        (∀ k : Fin 4, (cubicGet (divCoeffDenIv c c).1 k : ℝ) ≤ q k ∧ q k ≤ (cubicGet (divCoeffDenIv c c).2 k : ℝ)) ∧
        ∀ {s : ℝ}, -1 ≤ s → s ≤ 1 →
          let u : ℝ := ((2 * aNum + 1 : ℤ) : ℝ) / ((1 <<< (dw + 1) : Nat) : ℝ) + s / ((1 <<< (dw + 1) : Nat) : ℝ)
          (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) ≤
            (1 / (coeffDen : ℝ)) * ∑ k ∈ Finset.Icc (-162 : ℤ) 162, (fourthDiffWeight n k : ℝ) * |u - k| ^ (3 - alphaVal) := by
    intro n c hc
    have hcd : (0 : ℤ) < coeffDen := by norm_num [coeffDen]
    have hcdR : (0 : ℝ) < coeffDen := by norm_num [coeffDen]
    let q : Fin 4 → ℝ := fun k => match k.1 with
      | 0 => (c.1 : ℝ) / coeffDen | 1 => (c.2.1 : ℝ) / coeffDen
      | 2 => (c.2.2.1 : ℝ) / coeffDen | _ => (c.2.2.2 : ℝ) / coeffDen
    refine ⟨q, fun k => ?_, fun {s} hs1 hs2 => ?_⟩
    · fin_cases k <;> dsimp only [q, divCoeffDenIv, cubicGet] <;>
      exact ⟨int_ediv_le_real _ _ hcd, real_le_neg_int_ediv _ _ hcd⟩
    · have hsum_eq : (∑ k : Fin 4, q k * s ^ (k : ℕ)) / (4 * opScale) =
          (1 / (coeffDen : ℝ)) * (evalCubicInt c s / (4 * opScale)) := by
        have h0' : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1' : ((1 : Fin 4) : ℕ) = 1 := rfl
        have h2' : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3' : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [Fin.sum_univ_four, q, evalCubicInt, h0', h1', h2', h3']; ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (hc hs1 hs2) (by positivity)
  intro b; fin_cases b
  · simpa [row4Get] using mkValid (j0 - 1) c0 h0
  · simpa [row4Get] using mkValid j0 c1 h1
  · dsimp only [row4Get]
    simpa only [Fin.val_two, Nat.cast_ofNat, show j0 + (2 : ℤ) - 1 = j0 + 1 by omega] using mkValid (j0 + 1) c2 h2
  · dsimp only [row4Get]
    simpa only [show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_ofNat, show j0 + (3 : ℤ) - 1 = j0 + 2 by omega] using mkValid (j0 + 2) c3 h3

end C47aHardyLittlewoodUB
