module

public import HardyLittlewoodMaximalUB.OperatorSplineRows
public import HardyLittlewoodMaximalUB.OperatorWeightPack


@[expose] public section

namespace C47aHardyLittlewoodUB

def nearConvFastWRange (pwP pwN : Nat) (aNum : ℤ) (dw : Nat) (k : ℤ) : Nat → Cubic4 → Cubic4
  | 0, acc => acc
  | cnt + 1, acc =>
      let w := wFastFromPack pwP pwN k
      let acc' :=
        if w == 0 then acc
        else
          let (hC, uC) := knotHU aNum k dw
          addScaledCubic acc (if w > 0 then hC else uC) w
      nearConvFastWRange pwP pwN aNum dw (k + 1) cnt acc'

lemma nearConvFastWRange_eq {n aNum : ℤ} (hn : n.natAbs ≤ 160) (dw : Nat) :
    ∀ (cnt : Nat) (k : ℤ) (acc : Cubic4),
      nearConvFastWRange (packWPos n.natAbs) (packWNeg n.natAbs) aNum dw k cnt acc =
        nearConvRange n aNum dw k cnt acc
  | 0, _, _ => rfl
  | cnt + 1, k, acc => by
      dsimp only [nearConvFastWRange, nearConvRange]
      rw [wFastFromPack_eq hn k]
      exact nearConvFastWRange_eq hn dw cnt (k + 1) _

private lemma nearConvRange_append (n aNum : ℤ) (dw : Nat) :
    ∀ (c1 c2 : Nat) (k : ℤ) (acc : Cubic4),
      nearConvRange n aNum dw k (c1 + c2) acc =
        nearConvRange n aNum dw (k + (c1 : ℤ)) c2 (nearConvRange n aNum dw k c1 acc)
  | 0, c2, k, acc => by simp [nearConvRange]
  | c1 + 1, c2, k, acc => by
      rw [Nat.succ_add]
      dsimp only [nearConvRange]
      rw [nearConvRange_append n aNum dw c1 c2 (k + 1) _,
        show (k + 1) + (c1 : ℤ) = k + ((c1 + 1 : Nat) : ℤ) by push_cast; ring]

private lemma nearConvRange_zero_of_all_zero (n aNum : ℤ) (dw : Nat) :
    ∀ (cnt : Nat) (k : ℤ) (acc : Cubic4),
      (∀ j : Nat, j < cnt → fourthDiffWeight n (k + (j : ℤ)) = 0) →
      nearConvRange n aNum dw k cnt acc = acc
  | 0, _, _, _ => rfl
  | cnt + 1, k, acc, hz => by
      dsimp only [nearConvRange]
      have h0 : fourthDiffWeight n k = 0 := by simpa using hz 0 (Nat.zero_lt_succ cnt)
      simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact nearConvRange_zero_of_all_zero n aNum dw cnt (k + 1) acc fun j hj => by
        convert hz (j + 1) (Nat.succ_lt_succ hj) using 2
        push_cast; ring

lemma nearConvRange_eq_exactConv {n aNum : ℤ} {dw kMax : Nat}
    (hn : n.natAbs ≤ 160) (hk : 162 - n.natAbs ≤ kMax) :
    nearConvRange n aNum dw (-(kMax : ℤ)) (2 * kMax + 1) (0, 0, 0, 0) = exactConv n aNum dw := by
  unfold exactConv; dsimp only
  have hnotgt : ¬(n.natAbs > 160) := by omega
  simp only [hnotgt, ↓reduceIte]
  set k0 : Nat := 162 - n.natAbs
  set d : Nat := kMax - k0
  have hsplit : 2 * kMax + 1 = d + ((2 * k0 + 1) + d) := by omega
  have hn_abs : |n| = (n.natAbs : ℤ) := (Int.natCast_natAbs n).symm
  have hsum_k : (162 : ℤ) = (n.natAbs : ℤ) + (k0 : ℤ) := by omega
  rw [hsplit, nearConvRange_append]
  have hleft : nearConvRange n aNum dw (-(kMax : ℤ)) d (0, 0, 0, 0) = (0, 0, 0, 0) := by
    refine nearConvRange_zero_of_all_zero n aNum dw d (-(kMax : ℤ)) (0, 0, 0, 0) fun j hj => ?_
    refine fourthDiffWeight_eq_zero_of_sum_gt ?_
    have hk_abs : (k0 : ℤ) < |-(kMax : ℤ) + (j : ℤ)| := by rw [lt_abs]; right; omega
    linarith
  rw [hleft, nearConvRange_append]
  have hmid : -(kMax : ℤ) + (d : ℤ) = -(k0 : ℤ) := by omega
  rw [hmid]
  refine nearConvRange_zero_of_all_zero n aNum dw d (-(k0 : ℤ) + ((2 * k0 + 1 : Nat) : ℤ)) _ fun j _ => ?_
  refine fourthDiffWeight_eq_zero_of_sum_gt ?_
  have hk_abs : (k0 : ℤ) < |-(k0 : ℤ) + ((2 * k0 + 1 : Nat) : ℤ) + (j : ℤ)| := by rw [lt_abs]; left; omega
  linarith

def exactBatchStep (k : ℤ) (hC uC : Cubic4) (e : ℤ × Nat × Nat × Cubic4) :
    ℤ × Nat × Nat × Cubic4 :=
  let w := wFastFromPack e.2.1 e.2.2.1 k
  if w == 0 then e
  else (e.1, e.2.1, e.2.2.1, addScaledCubic e.2.2.2 (if w > 0 then hC else uC) w)

def exactBatchLoop (aNum : ℤ) (dw : Nat) (k : ℤ) :
    Nat → List (ℤ × Nat × Nat × Cubic4) → List (ℤ × Nat × Nat × Cubic4)
  | 0, st => st
  | cnt + 1, st =>
      let (hC, uC) := knotHU aNum k dw
      exactBatchLoop aNum dw (k + 1) cnt (st.map (exactBatchStep k hC uC))

lemma exactBatchLoop_eq_map (aNum : ℤ) (dw : Nat) :
    ∀ (cnt : Nat) (k : ℤ) (st : List (ℤ × Nat × Nat × Cubic4)),
      exactBatchLoop aNum dw k cnt st =
        st.map fun e => (e.1, e.2.1, e.2.2.1, nearConvFastWRange e.2.1 e.2.2.1 aNum dw k cnt e.2.2.2)
  | 0, _, st => by
      dsimp only [exactBatchLoop, nearConvFastWRange]
      induction st with
      | nil => rfl
      | cons e tl ih => exact congrArg (List.cons e) ih
  | cnt + 1, k, st => by
      dsimp only [exactBatchLoop]
      rw [exactBatchLoop_eq_map aNum dw cnt (k + 1) _, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      dsimp only [Function.comp_def, exactBatchStep, nearConvFastWRange]
      by_cases hw : (wFastFromPack e.2.1 e.2.2.1 k == 0) = true
      · simp only [hw, ↓reduceIte]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]

def checkExactPairs (kMax : Nat) : List (ℤ × Nat × Nat × Cubic4) → List (ℤ × Cubic4) → Bool
  | [], [] => true
  | e :: es, p :: ps =>
      decide (e.2.2.2 = p.2 ∧ p.1.natAbs ≤ 160 ∧ 162 - p.1.natAbs ≤ kMax) && checkExactPairs kMax es ps
  | _, _ => false

private lemma checkExactPairs_map_sound {kMax : Nat} {f : (ℤ × Cubic4) → (ℤ × Nat × Nat × Cubic4)} :
    ∀ (l : List (ℤ × Cubic4)),
      checkExactPairs kMax (l.map f) l = true →
      ∀ p ∈ l, (f p).2.2.2 = p.2 ∧ p.1.natAbs ≤ 160 ∧ 162 - p.1.natAbs ≤ kMax
  | [], _, _, hmem => by cases hmem
  | hd :: tl, hchk, p, hmem => by
      dsimp only [List.map, checkExactPairs] at hchk
      rw [Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact of_decide_eq_true hchk.1
      · exact checkExactPairs_map_sound tl hchk.2 p htl

def checkExactGroup (aNum : ℤ) (dw kMax : Nat) (items : List (ℤ × Cubic4)) : Bool :=
  let init := items.map fun p => (p.1, packWPos p.1.natAbs, packWNeg p.1.natAbs, ((0, 0, 0, 0) : Cubic4))
  let res := exactBatchLoop aNum dw (-(kMax : ℤ)) (2 * kMax + 1) init
  checkExactPairs kMax res items

def lookupExactList (n : ℤ) : List (ℤ × Cubic4) → Option Cubic4
  | [] => none
  | p :: ps => if n == p.1 then some p.2 else lookupExactList n ps

lemma lookupExactList_mem {n : ℤ} {c : Cubic4} :
    ∀ {l : List (ℤ × Cubic4)}, lookupExactList n l = some c → (n, c) ∈ l
  | [], h => by cases h
  | p :: ps, h => by
      dsimp only [lookupExactList] at h
      by_cases hnp : n = p.1
      · have hb : (n == p.1) = true := beq_iff_eq.mpr hnp
        simp only [hb, ↓reduceIte] at h
        cases h; subst hnp
        exact List.mem_cons.mpr (Or.inl rfl)
      · have hb : (n == p.1) = false := beq_eq_false_iff_ne.mpr hnp
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons.mpr (Or.inr (lookupExactList_mem h))

lemma lookupExactGroup_sound {aNum : ℤ} {dw kMax : Nat} {items : List (ℤ × Cubic4)}
    (hchk : checkExactGroup aNum dw kMax items = true)
    {n : ℤ} {c : Cubic4} (hl : lookupExactList n items = some c) :
    exactConv n aNum dw = c := by
  unfold checkExactGroup at hchk
  dsimp only at hchk
  rw [exactBatchLoop_eq_map, List.map_map] at hchk
  obtain ⟨hval, hn, hk⟩ := checkExactPairs_map_sound items hchk (n, c) (lookupExactList_mem hl)
  dsimp only [Function.comp_def] at hval hn hk
  rw [nearConvFastWRange_eq hn dw, nearConvRange_eq_exactConv hn hk] at hval
  exact hval

end C47aHardyLittlewoodUB
