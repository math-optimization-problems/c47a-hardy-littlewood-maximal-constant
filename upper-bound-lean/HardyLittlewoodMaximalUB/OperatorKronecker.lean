module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith


@[expose] public section

namespace C47aHardyLittlewoodUB

def packRange (B : Nat) (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, len =>
      if len == 0 then 0
      else if len == 1 then f lo
      else
        let half := len / 2
        packRange B f fuel lo half +
          (packRange B f fuel (lo + half) (len - half) <<< (B * half))

lemma packRange_eq_sum (B : Nat) (f : Nat → Nat) :
    ∀ (fuel lo len : Nat), len ≤ 2 ^ fuel →
      packRange B f (fuel + 1) lo len = ∑ j ∈ Finset.range len, f (lo + j) * (2 ^ B) ^ j
  | 0, lo, len, hle => by
      have hlen : len = 0 ∨ len = 1 := by omega
      rcases hlen with rfl | rfl
      · simp [packRange]
      · simp [packRange]
  | fuel + 1, lo, len, hle => by
      by_cases h0 : len = 0
      · subst h0; simp [packRange]
      · by_cases h1 : len = 1
        · subst h1; simp [packRange]
        · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          have hh1 : len / 2 ≤ 2 ^ fuel := by omega
          have hh2 : len - len / 2 ≤ 2 ^ fuel := by omega
          unfold packRange
          simp only [beq_iff_eq, h0, h1, ↓reduceIte]
          rw [packRange_eq_sum B f fuel lo (len / 2) hh1,
            packRange_eq_sum B f fuel (lo + len / 2) (len - len / 2) hh2,
            Nat.shiftLeft_eq, pow_mul]
          have hsplit : Finset.range len = Finset.range (len / 2) ∪
              Finset.image (fun j => len / 2 + j) (Finset.range (len - len / 2)) := by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
            constructor
            · intro hk
              by_cases h : k < len / 2
              · exact Or.inl h
              · exact Or.inr ⟨k - len / 2, by omega, by omega⟩
            · rintro (h | ⟨j, hj, rfl⟩) <;> omega
          have hdisj : Disjoint (Finset.range (len / 2))
              (Finset.image (fun j => len / 2 + j) (Finset.range (len - len / 2))) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            simp only [Finset.mem_range, Finset.mem_image] at hk1 hk2
            rcases hk2 with ⟨j, _, rfl⟩; omega
          rw [hsplit, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.add_assoc, pow_add]; ring

private lemma sum_digits_lt_pow {X : Nat} (hX : 0 < X) (c : Nat → Nat) :
    ∀ s : Nat, (∀ r < s, c r < X) → ∑ r ∈ Finset.range s, c r * X ^ r < X ^ s
  | 0, _ => by simp
  | s + 1, hc => by
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := sum_digits_lt_pow hX c s (fun r hr => hc r (Nat.lt_succ_of_lt hr))
      have h2 : c s ≤ X - 1 := Nat.le_sub_one_of_lt (hc s (Nat.lt_succ_self s))
      have h3 : c s * X ^ s ≤ (X - 1) * X ^ s := Nat.mul_le_mul_right _ h2
      have h4 : (X - 1) * X ^ s + X ^ s = X ^ s * X := by
        cases X with
        | zero => omega
        | succ k => simp [Nat.mul_succ]; ring
      omega

lemma digit_extract_sum {X L : Nat} (hX : 0 < X) (c : Nat → Nat)
    (hc : ∀ r < L, c r < X) {s : Nat} (hs : s < L) :
    ((∑ r ∈ Finset.range L, c r * X ^ r) / X ^ s) % X = c s := by
  have hsplit : Finset.range L =
      Finset.range s ∪ insert s (Finset.image (fun j => s + 1 + j) (Finset.range (L - s - 1))) := by
    ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hr
      by_cases h1 : r < s
      · exact Or.inl h1
      · by_cases h2 : r = s
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨r - s - 1, by omega, by omega⟩)
    · rintro (h | rfl | ⟨j, hj, rfl⟩) <;> omega
  have hd1 : Disjoint (Finset.range s)
      (insert s (Finset.image (fun j => s + 1 + j) (Finset.range (L - s - 1)))) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image] at hr1 hr2
    rcases hr2 with rfl | ⟨j, _, rfl⟩ <;> omega
  have hns : s ∉ Finset.image (fun j => s + 1 + j) (Finset.range (L - s - 1)) := by
    simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨j, _, h⟩; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_insert hns,
    Finset.sum_image (fun a _ b _ h => by omega)]
  let low : Nat := ∑ r ∈ Finset.range s, c r * X ^ r
  let hi : Nat := ∑ j ∈ Finset.range (L - s - 1), c (s + 1 + j) * X ^ j
  have hhi_eq : (∑ j ∈ Finset.range (L - s - 1), c (s + 1 + j) * X ^ (s + 1 + j)) =
      (X * hi) * X ^ s := by
    dsimp [hi]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add, pow_one]; ring
  have hlow_lt : low < X ^ s := sum_digits_lt_pow hX c s (fun r hr => hc r (lt_trans hr hs))
  have hXs : 0 < X ^ s := pow_pos hX s
  change (low + (c s * X ^ s + ∑ j ∈ Finset.range (L - s - 1), c (s + 1 + j) * X ^ (s + 1 + j))) / X ^ s % X = c s
  rw [hhi_eq, show low + (c s * X ^ s + X * hi * X ^ s) = low + (c s + X * hi) * X ^ s by ring,
    Nat.add_mul_div_right _ _ hXs, Nat.div_eq_of_lt hlow_lt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc s hs)]

lemma nat_poly_mul_eq (M N X : Nat) (a b : Nat → Nat) :
    (∑ k ∈ Finset.range M, a k * X ^ k) * (∑ d ∈ Finset.range N, b d * X ^ d) =
      ∑ s ∈ Finset.range (M + N),
        (∑ k ∈ Finset.range M, if k ≤ s ∧ s - k < N then a k * b (s - k) else 0) * X ^ s := by
  rw [Finset.sum_mul_sum]
  have hrhs : (∑ s ∈ Finset.range (M + N),
        (∑ k ∈ Finset.range M, if k ≤ s ∧ s - k < N then a k * b (s - k) else 0) * X ^ s) =
      ∑ k ∈ Finset.range M, ∑ s ∈ Finset.range (M + N),
        if k ≤ s ∧ s - k < N then a k * b (s - k) * X ^ s else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkM : k < M := Finset.mem_range.mp hk
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun d => k + d) ?_ ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_range] at hd
    rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro d1 _ d2 _ h; dsimp at h; omega
  · intro s hs; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
    exact ⟨s - k, Finset.mem_coe.mpr (Finset.mem_range.mpr hs.2.2), by dsimp; omega⟩
  · intro d hd; rw [Finset.mem_range] at hd
    rw [Nat.add_sub_cancel_left, pow_add]; ring

theorem kronecker_mul_extract {B fuelM fuelN M N : Nat} (a b : Nat → Nat)
    (hM : M ≤ 2 ^ fuelM) (hN : N ≤ 2 ^ fuelN)
    (hbound : ∀ s < M + N,
      (∑ k ∈ Finset.range M, if k ≤ s ∧ s - k < N then a k * b (s - k) else 0) < 2 ^ B)
    {s : Nat} (hs : s < M + N) :
    (((packRange B a (fuelM + 1) 0 M * packRange B b (fuelN + 1) 0 N) >>> (B * s)) % (2 ^ B)) =
      ∑ k ∈ Finset.range M, if k ≤ s ∧ s - k < N then a k * b (s - k) else 0 := by
  rw [packRange_eq_sum B a fuelM 0 M hM, packRange_eq_sum B b fuelN 0 N hN]
  simp only [Nat.zero_add]
  rw [nat_poly_mul_eq M N (2 ^ B) a b, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_extract_sum (pow_pos (by norm_num) B)
    (fun r => ∑ k ∈ Finset.range M, if k ≤ r ∧ r - k < N then a k * b (r - k) else 0)
    hbound hs

end C47aHardyLittlewoodUB
