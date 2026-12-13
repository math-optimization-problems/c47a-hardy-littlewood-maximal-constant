module


@[expose] public section

namespace C47aHardyLittlewood.Cert

def Px : Nat := 327041080604864
def Py : Nat := 273152870238005
def OFF : Nat := 981123241814592
def SCALE : Nat := 100000000000000
def TOT_MASS : Nat := 522885210488651
def MAX_R : Nat := 300000000000000
def MID_X : Nat := 163520540302432
def MID_Y : Nat := 136576435119002
def TOTAL_AREA : Nat := 89310538663919276271455281232


def sumMass : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, w) :: rest => w + sumMass rest

def sumInBox (a b c e : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (x, y, w) :: rest =>
      (if a <= x && x <= b && c <= y && y <= e then w else 0) + sumInBox a b c e rest

theorem sumMass_append (l1 l2 : List (Nat × Nat × Nat)) :
    sumMass (l1 ++ l2) = sumMass l1 + sumMass l2 := by
  induction l1 with
  | nil => simp [sumMass]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      simp [sumMass, ih, Nat.add_assoc]

theorem sumInBox_append (a b c e : Nat) (l1 l2 : List (Nat × Nat × Nat)) :
    sumInBox a b c e (l1 ++ l2) = sumInBox a b c e l1 + sumInBox a b c e l2 := by
  induction l1 with
  | nil => simp [sumInBox]
  | cons p rest ih =>
      rcases p with ⟨x, y, w⟩
      simp [sumInBox, ih, Nat.add_assoc]

theorem sumInBox_eq_sumMass_of_all_in {a b c e : Nat} :
    ∀ (l : List (Nat × Nat × Nat)),
      (∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2.1 ∧ p.2.1 ≤ e) →
      sumInBox a b c e l = sumMass l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p rest ih =>
      intro hall
      rcases p with ⟨x, y, w⟩
      have hp := hall (x, y, w) (List.mem_cons_self ..)
      have hrest := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      have hcond : (a <= x && x <= b && c <= y && y <= e) = true := by
        simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      simp [sumInBox, sumMass, hcond, hrest]

def atomsValid (x0 x1 y0 y1 : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (x, y, w) :: rest =>
      (0 < x) && (x < Px) && (0 < y) && (y < Py) && (0 < w) &&
      (x0 <= x) && (x <= x1) && (y0 <= y) && (y <= y1) &&
      atomsValid x0 x1 y0 y1 rest

theorem atomsValid_spec {x0 x1 y0 y1 : Nat} :
    ∀ (l : List (Nat × Nat × Nat)), atomsValid x0 x1 y0 y1 l = true →
      ∀ p ∈ l,
        (0 < p.1 ∧ p.1 < Px ∧ 0 < p.2.1 ∧ p.2.1 < Py ∧ 0 < p.2.2) ∧
        (x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1) := by
  intro l
  induction l with
  | nil => intro _ p hp; cases hp
  | cons q rest ih =>
      rcases q with ⟨x, y, w⟩
      intro hok p hp
      simp only [atomsValid, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hrest⟩
      rcases List.mem_cons.1 hp with rfl | hmem
      · exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩⟩
      · exact ih hrest p hmem

structure AtomCell where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  mass : Nat
  atoms : List (Nat × Nat × Nat)

def AtomCell.ok (c : AtomCell) : Bool :=
  atomsValid c.x0 c.x1 c.y0 c.y1 c.atoms && (c.mass == sumMass c.atoms)

def AtomCell.massIn (a b c e : Nat) (cell : AtomCell) : Nat :=
  if b < cell.x0 || cell.x1 < a || e < cell.y0 || cell.y1 < c then 0
  else if a <= cell.x0 && cell.x1 <= b && c <= cell.y0 && cell.y1 <= e then cell.mass
  else sumInBox a b c e cell.atoms

theorem AtomCell.massIn_le_sumInBox (a b c e : Nat) (cell : AtomCell) (hok : cell.ok = true) :
    cell.massIn a b c e ≤ sumInBox a b c e cell.atoms := by
  simp only [AtomCell.ok, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hval, hmass⟩
  unfold AtomCell.massIn
  split
  · exact Nat.zero_le _
  · split
    · rename_i hins
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hins
      rcases hins with ⟨⟨⟨ha, hb⟩, hc⟩, he⟩
      have hall : ∀ p ∈ cell.atoms, a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2.1 ∧ p.2.1 ≤ e := by
        intro p hp
        have ⟨_, hbox⟩ := atomsValid_spec cell.atoms hval p hp
        exact ⟨Nat.le_trans ha hbox.1, Nat.le_trans hbox.2.1 hb,
               Nat.le_trans hc hbox.2.2.1, Nat.le_trans hbox.2.2.2 he⟩
      rw [hmass, ← sumInBox_eq_sumMass_of_all_in cell.atoms hall]
      exact Nat.le_refl _
    · exact Nat.le_refl _

def cellsOk (x0 x1 y0 y1 : Nat) : List AtomCell → Bool
  | [] => true
  | c :: rest =>
      (x0 <= c.x0) && (c.x1 <= x1) && (y0 <= c.y0) && (c.y1 <= y1) &&
      c.ok && cellsOk x0 x1 y0 y1 rest

def cellsMass : List AtomCell → Nat
  | [] => 0
  | c :: rest => c.mass + cellsMass rest

def cellsAtoms : List AtomCell → List (Nat × Nat × Nat)
  | [] => []
  | c :: rest => c.atoms ++ cellsAtoms rest

def cellsMassIn (a b c e : Nat) : List AtomCell → Nat
  | [] => 0
  | cell :: rest => cell.massIn a b c e + cellsMassIn a b c e rest

theorem cellsOk_spec {x0 x1 y0 y1 : Nat} :
    ∀ (cs : List AtomCell), cellsOk x0 x1 y0 y1 cs = true →
      (∀ p ∈ cellsAtoms cs,
        (0 < p.1 ∧ p.1 < Px ∧ 0 < p.2.1 ∧ p.2.1 < Py ∧ 0 < p.2.2) ∧
        (x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1)) ∧
      cellsMass cs = sumMass (cellsAtoms cs) ∧
      (∀ a b c e, cellsMassIn a b c e cs ≤ sumInBox a b c e (cellsAtoms cs)) := by
  intro cs
  induction cs with
  | nil =>
      intro _
      refine ⟨(fun p hp => by cases hp), rfl, fun _ _ _ _ => Nat.le_refl 0⟩
  | cons cell rest ih =>
      intro hok
      simp only [cellsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩, hcok⟩, hrest⟩
      rcases ih hrest with ⟨hspecR, hmassR, hmiR⟩
      have hcok' := hcok
      simp only [AtomCell.ok, Bool.and_eq_true, beq_iff_eq] at hcok'
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [cellsAtoms, List.mem_append] at hp
        rcases hp with hpL | hpR
        · have ⟨hint, hbox⟩ := atomsValid_spec cell.atoms hcok'.1 p hpL
          exact ⟨hint, Nat.le_trans hx0 hbox.1, Nat.le_trans hbox.2.1 hx1,
                 Nat.le_trans hy0 hbox.2.2.1, Nat.le_trans hbox.2.2.2 hy1⟩
        · exact hspecR p hpR
      · simp only [cellsMass, cellsAtoms, sumMass_append, hcok'.2, hmassR]
      · intro a b c e
        simp only [cellsMassIn, cellsAtoms, sumInBox_append]
        exact Nat.add_le_add (AtomCell.massIn_le_sumInBox a b c e cell hcok) (hmiR a b c e)

structure AtomBlock where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  mass : Nat
  cells : List AtomCell

def AtomBlock.ok (blk : AtomBlock) : Bool :=
  cellsOk blk.x0 blk.x1 blk.y0 blk.y1 blk.cells && (blk.mass == cellsMass blk.cells)

def AtomBlock.massIn (a b c e : Nat) (blk : AtomBlock) : Nat :=
  if b < blk.x0 || blk.x1 < a || e < blk.y0 || blk.y1 < c then 0
  else if a <= blk.x0 && blk.x1 <= b && c <= blk.y0 && blk.y1 <= e then blk.mass
  else cellsMassIn a b c e blk.cells

theorem AtomBlock.massIn_le_sumInBox (a b c e : Nat) (blk : AtomBlock) (hok : blk.ok = true) :
    blk.massIn a b c e ≤ sumInBox a b c e (cellsAtoms blk.cells) := by
  simp only [AtomBlock.ok, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hcok, hmass⟩
  rcases cellsOk_spec blk.cells hcok with ⟨hspec, hcmass, hmi⟩
  unfold AtomBlock.massIn
  split
  · exact Nat.zero_le _
  · split
    · rename_i hins
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hins
      rcases hins with ⟨⟨⟨ha, hb⟩, hc⟩, he⟩
      have hall : ∀ p ∈ cellsAtoms blk.cells, a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2.1 ∧ p.2.1 ≤ e := by
        intro p hp
        have ⟨_, hbox⟩ := hspec p hp
        exact ⟨Nat.le_trans ha hbox.1, Nat.le_trans hbox.2.1 hb,
               Nat.le_trans hc hbox.2.2.1, Nat.le_trans hbox.2.2.2 he⟩
      rw [hmass, hcmass, ← sumInBox_eq_sumMass_of_all_in (cellsAtoms blk.cells) hall]
      exact Nat.le_refl _
    · exact hmi a b c e

def blocksOk (x0 x1 y0 y1 : Nat) : List AtomBlock → Bool
  | [] => true
  | blk :: rest =>
      (x0 <= blk.x0) && (blk.x1 <= x1) && (y0 <= blk.y0) && (blk.y1 <= y1) &&
      blk.ok && blocksOk x0 x1 y0 y1 rest

def blocksMass : List AtomBlock → Nat
  | [] => 0
  | blk :: rest => blk.mass + blocksMass rest

def blocksAtoms : List AtomBlock → List (Nat × Nat × Nat)
  | [] => []
  | blk :: rest => cellsAtoms blk.cells ++ blocksAtoms rest

def blocksMassIn (a b c e : Nat) : List AtomBlock → Nat
  | [] => 0
  | blk :: rest => blk.massIn a b c e + blocksMassIn a b c e rest

theorem blocksOk_spec {x0 x1 y0 y1 : Nat} :
    ∀ (bs : List AtomBlock), blocksOk x0 x1 y0 y1 bs = true →
      (∀ p ∈ blocksAtoms bs,
        (0 < p.1 ∧ p.1 < Px ∧ 0 < p.2.1 ∧ p.2.1 < Py ∧ 0 < p.2.2) ∧
        (x0 ≤ p.1 ∧ p.1 ≤ x1 ∧ y0 ≤ p.2.1 ∧ p.2.1 ≤ y1)) ∧
      blocksMass bs = sumMass (blocksAtoms bs) ∧
      (∀ a b c e, blocksMassIn a b c e bs ≤ sumInBox a b c e (blocksAtoms bs)) := by
  intro bs
  induction bs with
  | nil =>
      intro _
      refine ⟨(fun p hp => by cases hp), rfl, fun _ _ _ _ => Nat.le_refl 0⟩
  | cons blk rest ih =>
      intro hok
      simp only [blocksOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩, hbok⟩, hrest⟩
      rcases ih hrest with ⟨hspecR, hmassR, hmiR⟩
      have hbok' := hbok
      simp only [AtomBlock.ok, Bool.and_eq_true, beq_iff_eq] at hbok'
      rcases cellsOk_spec blk.cells hbok'.1 with ⟨hspecL, hcmassL, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [blocksAtoms, List.mem_append] at hp
        rcases hp with hpL | hpR
        · have ⟨hint, hbox⟩ := hspecL p hpL
          exact ⟨hint, Nat.le_trans hx0 hbox.1, Nat.le_trans hbox.2.1 hx1,
                 Nat.le_trans hy0 hbox.2.2.1, Nat.le_trans hbox.2.2.2 hy1⟩
        · exact hspecR p hpR
      · simp only [blocksMass, blocksAtoms, sumMass_append, hbok'.2, hcmassL, hmassR]
      · intro a b c e
        simp only [blocksMassIn, blocksAtoms, sumInBox_append]
        exact Nat.add_le_add (AtomBlock.massIn_le_sumInBox a b c e blk hbok) (hmiR a b c e)

structure AtomBand where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  mass : Nat
  blocks : List AtomBlock

def AtomBand.ok (band : AtomBand) : Bool :=
  blocksOk band.x0 band.x1 band.y0 band.y1 band.blocks && (band.mass == blocksMass band.blocks)

def AtomBand.massIn (a b c e : Nat) (band : AtomBand) : Nat :=
  if b < band.x0 || band.x1 < a || e < band.y0 || band.y1 < c then 0
  else if a <= band.x0 && band.x1 <= b && c <= band.y0 && band.y1 <= e then band.mass
  else blocksMassIn a b c e band.blocks

theorem AtomBand.massIn_le_sumInBox (a b c e : Nat) (band : AtomBand) (hok : band.ok = true) :
    band.massIn a b c e ≤ sumInBox a b c e (blocksAtoms band.blocks) := by
  simp only [AtomBand.ok, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hbok, hmass⟩
  rcases blocksOk_spec band.blocks hbok with ⟨hspec, hbmass, hmi⟩
  unfold AtomBand.massIn
  split
  · exact Nat.zero_le _
  · split
    · rename_i hins
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hins
      rcases hins with ⟨⟨⟨ha, hb⟩, hc⟩, he⟩
      have hall : ∀ p ∈ blocksAtoms band.blocks, a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2.1 ∧ p.2.1 ≤ e := by
        intro p hp
        have ⟨_, hbox⟩ := hspec p hp
        exact ⟨Nat.le_trans ha hbox.1, Nat.le_trans hbox.2.1 hb,
               Nat.le_trans hc hbox.2.2.1, Nat.le_trans hbox.2.2.2 he⟩
      rw [hmass, hbmass, ← sumInBox_eq_sumMass_of_all_in (blocksAtoms band.blocks) hall]
      exact Nat.le_refl _
    · exact hmi a b c e

def bandsOk : List AtomBand → Bool
  | [] => true
  | band :: rest => band.ok && bandsOk rest

def bandsMass : List AtomBand → Nat
  | [] => 0
  | band :: rest => band.mass + bandsMass rest

def bandsAtoms : List AtomBand → List (Nat × Nat × Nat)
  | [] => []
  | band :: rest => blocksAtoms band.blocks ++ bandsAtoms rest

def bandsMassIn (a b c e : Nat) : List AtomBand → Nat
  | [] => 0
  | band :: rest => band.massIn a b c e + bandsMassIn a b c e rest

theorem bandsOk_append (l1 l2 : List AtomBand) (h1 : bandsOk l1 = true) (h2 : bandsOk l2 = true) :
    bandsOk (l1 ++ l2) = true := by
  induction l1 with
  | nil => exact h2
  | cons b rest ih =>
      simp only [List.cons_append, bandsOk, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

theorem bandsMass_append (l1 l2 : List AtomBand) :
    bandsMass (l1 ++ l2) = bandsMass l1 + bandsMass l2 := by
  induction l1 with
  | nil => simp [bandsMass]
  | cons b rest ih => simp [bandsMass, ih, Nat.add_assoc]

theorem bandsOk_spec :
    ∀ (bs : List AtomBand), bandsOk bs = true →
      (∀ p ∈ bandsAtoms bs, 0 < p.1 ∧ p.1 < Px ∧ 0 < p.2.1 ∧ p.2.1 < Py ∧ 0 < p.2.2) ∧
      bandsMass bs = sumMass (bandsAtoms bs) ∧
      (∀ a b c e, bandsMassIn a b c e bs ≤ sumInBox a b c e (bandsAtoms bs)) := by
  intro bs
  induction bs with
  | nil =>
      intro _
      refine ⟨(fun p hp => by cases hp), rfl, fun _ _ _ _ => Nat.le_refl 0⟩
  | cons band rest ih =>
      intro hok
      simp only [bandsOk, Bool.and_eq_true] at hok
      rcases hok with ⟨hbok, hrest⟩
      rcases ih hrest with ⟨hspecR, hmassR, hmiR⟩
      have hbok' := hbok
      simp only [AtomBand.ok, Bool.and_eq_true, beq_iff_eq] at hbok'
      rcases blocksOk_spec band.blocks hbok'.1 with ⟨hspecL, hbmassL, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [bandsAtoms, List.mem_append] at hp
        rcases hp with hpL | hpR
        · exact (hspecL p hpL).1
        · exact hspecR p hpR
      · simp only [bandsMass, bandsAtoms, sumMass_append, hbok'.2, hbmassL, hmassR]
      · intro a b c e
        simp only [bandsMassIn, bandsAtoms, sumInBox_append]
        exact Nat.add_le_add (AtomBand.massIn_le_sumInBox a b c e band hbok) (hmiR a b c e)

structure AtomGrid where
  mass : Nat
  bands : List AtomBand

def AtomGrid.ok (g : AtomGrid) : Bool :=
  bandsOk g.bands && (g.mass == bandsMass g.bands)

def AtomGrid.atoms (g : AtomGrid) : List (Nat × Nat × Nat) :=
  bandsAtoms g.bands

def AtomGrid.massIn (a b c e : Nat) (g : AtomGrid) : Nat :=
  bandsMassIn a b c e g.bands

theorem AtomGrid.atoms_interior (g : AtomGrid) (hok : g.ok = true) :
    ∀ p ∈ g.atoms, 0 < p.1 ∧ p.1 < Px ∧ 0 < p.2.1 ∧ p.2.1 < Py ∧ 0 < p.2.2 := by
  simp only [AtomGrid.ok, Bool.and_eq_true] at hok
  exact (bandsOk_spec g.bands hok.1).1

theorem AtomGrid.mass_eq_sumMass (g : AtomGrid) (hok : g.ok = true) :
    g.mass = sumMass g.atoms := by
  simp only [AtomGrid.ok, Bool.and_eq_true, beq_iff_eq] at hok
  rw [hok.2]
  exact (bandsOk_spec g.bands hok.1).2.1

theorem AtomGrid.massIn_le_sumInBox (a b c e : Nat) (g : AtomGrid) (hok : g.ok = true) :
    g.massIn a b c e ≤ sumInBox a b c e g.atoms := by
  simp only [AtomGrid.ok, Bool.and_eq_true] at hok
  exact (bandsOk_spec g.bands hok.1).2.2 a b c e


def cellQuery (g : AtomGrid) (a b c e : Nat) (kx ky : Nat) : Nat :=
  let ox := OFF + kx * Px
  let oy := OFF + ky * Py
  let a' := a + 2 * Px
  let b' := b + 2 * Px
  let c' := c + 2 * Py
  let e' := e + 2 * Py
  if b' < ox || ox + Px < a' || e' < oy || oy + Py < c' then 0
  else
    let la := if a' <= ox then 0 else a' - ox
    let lb := if ox + Px <= b' then Px else b' - ox
    let lc := if c' <= oy then 0 else c' - oy
    let le := if oy + Py <= e' then Py else e' - oy
    if la == 0 && lb == Px && lc == 0 && le == Py then TOT_MASS
    else g.massIn la lb lc le

def cellSumInBox (a b c e kx ky : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (x, y, w) :: rest =>
      let ox := OFF + kx * Px
      let oy := OFF + ky * Py
      let hit := (a + 2 * Px <= ox + x) && (ox + x <= b + 2 * Px) &&
                 (c + 2 * Py <= oy + y) && (oy + y <= e + 2 * Py)
      (if hit then w else 0) + cellSumInBox a b c e kx ky rest

theorem clamp_iff_aux {A B O P x : Nat} (hOB : O ≤ B) (hx : x ≤ P) :
    ((if A ≤ O then 0 else A - O) ≤ x ∧ x ≤ (if O + P ≤ B then P else B - O)) ↔
      (A ≤ O + x ∧ O + x ≤ B) := by
  by_cases h1 : A ≤ O <;> by_cases h2 : O + P ≤ B <;> simp [h1, h2] <;> omega

theorem cellQuery_le_cellSumInBox {g : AtomGrid} (hok : g.ok = true)
    (hmass : g.mass = TOT_MASS) (a b c e kx ky : Nat) :
    cellQuery g a b c e kx ky ≤ cellSumInBox a b c e kx ky g.atoms := by
  unfold cellQuery
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i hnot
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hnot
    rcases hnot with ⟨⟨⟨hoxb, _⟩, hoye⟩, _⟩
    have hint := AtomGrid.atoms_interior g hok
    let la := if a + 2 * Px <= OFF + kx * Px then 0 else a + 2 * Px - (OFF + kx * Px)
    let lb := if OFF + kx * Px + Px <= b + 2 * Px then Px else b + 2 * Px - (OFF + kx * Px)
    let lc := if c + 2 * Py <= OFF + ky * Py then 0 else c + 2 * Py - (OFF + ky * Py)
    let le := if OFF + ky * Py + Py <= e + 2 * Py then Py else e + 2 * Py - (OFF + ky * Py)
    have hsum_eq : ∀ (l : List (Nat × Nat × Nat)),
        (∀ p ∈ l, 0 < p.1 ∧ p.1 < Px ∧ 0 < p.2.1 ∧ p.2.1 < Py ∧ 0 < p.2.2) →
        sumInBox la lb lc le l = cellSumInBox a b c e kx ky l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p rest ih =>
          intro hall
          rcases p with ⟨x, y, w⟩
          have hp := hall (x, y, w) (List.mem_cons_self ..)
          have hrest := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
          simp only [sumInBox, cellSumInBox, hrest]
          congr 1
          have hx := clamp_iff_aux hoxb (Nat.le_of_lt hp.2.1) (A := a + 2 * Px)
          have hy := clamp_iff_aux hoye (Nat.le_of_lt hp.2.2.2.1) (A := c + 2 * Py)
          have hiff :
              (la <= x && x <= lb && lc <= y && y <= le) =
              ((a + 2 * Px <= OFF + kx * Px + x) && (OFF + kx * Px + x <= b + 2 * Px) &&
               (c + 2 * Py <= OFF + ky * Py + y) && (OFF + ky * Py + y <= e + 2 * Py)) := by
            apply Bool.eq_iff_iff.2
            simp only [Bool.and_eq_true, decide_eq_true_eq, la, lb, lc, le]
            constructor
            · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
              have ⟨hx1, hx2⟩ := hx.1 ⟨h1, h2⟩
              have ⟨hy1, hy2⟩ := hy.1 ⟨h3, h4⟩
              exact ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
            · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
              have ⟨hx1, hx2⟩ := hx.2 ⟨h1, h2⟩
              have ⟨hy1, hy2⟩ := hy.2 ⟨h3, h4⟩
              exact ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
          rw [hiff]
    change (if (la == 0 && lb == Px && lc == 0 && le == Py) = true then TOT_MASS
            else g.massIn la lb lc le) ≤ cellSumInBox a b c e kx ky g.atoms
    rw [← hsum_eq g.atoms hint]
    by_cases hfull : (la == 0 && lb == Px && lc == 0 && le == Py) = true
    · simp only [hfull, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hfull
      rcases hfull with ⟨⟨⟨hla, hlb⟩, hlc⟩, hle⟩
      have hrm := AtomGrid.mass_eq_sumMass g hok
      rw [hmass] at hrm
      rw [hrm, hla, hlb, hlc, hle]
      have hall : ∀ p ∈ g.atoms, 0 ≤ p.1 ∧ p.1 ≤ Px ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ Py := by
        intro p hp
        rcases hint p hp with ⟨_, h2, _, h4, _⟩
        exact ⟨Nat.zero_le _, Nat.le_of_lt h2, Nat.zero_le _, Nat.le_of_lt h4⟩
      rw [sumInBox_eq_sumMass_of_all_in g.atoms hall]
      exact Nat.le_refl _
    · simp only [hfull]
      exact AtomGrid.massIn_le_sumInBox la lb lc le g hok

def periodicMassRow (g : AtomGrid) (a b c e : Nat) (kx : Nat) : Nat :=
  cellQuery g a b c e kx 0 + cellQuery g a b c e kx 1 +
  cellQuery g a b c e kx 2 + cellQuery g a b c e kx 3 +
  cellQuery g a b c e kx 4 + cellQuery g a b c e kx 5 +
  cellQuery g a b c e kx 6

def periodicMass (g : AtomGrid) (a b c e : Nat) : Nat :=
  periodicMassRow g a b c e 0 + periodicMassRow g a b c e 1 +
  periodicMassRow g a b c e 2 + periodicMassRow g a b c e 3 +
  periodicMassRow g a b c e 4 + periodicMassRow g a b c e 5

structure Wit where
  a : Nat
  b : Nat
  c : Nat
  e : Nat
  r : Nat

def Wit.u (w : Wit) : Nat := if w.b <= OFF + w.r then 0 else w.b - (OFF + w.r)
def Wit.v (w : Wit) : Nat := min Px (w.a + w.r - OFF)
def Wit.s (w : Wit) : Nat := if w.e <= OFF + w.r then 0 else w.e - (OFF + w.r)
def Wit.t (w : Wit) : Nat := min Py (w.c + w.r - OFF)

def checkWit (g : AtomGrid) (w : Wit) : Bool :=
  (0 < w.r) && (w.r <= MAX_R) &&
  (w.a <= w.b) && (w.c <= w.e) &&
  (OFF <= w.a + w.r) && (OFF <= w.c + w.r) &&
  (4 * w.r * w.r < SCALE * periodicMass g w.a w.b w.c w.e)


structure WitRow16 where
  w0 : Wit
  w1 : Wit
  w2 : Wit
  w3 : Wit
  w4 : Wit
  w5 : Wit
  w6 : Wit
  w7 : Wit
  w8 : Wit
  w9 : Wit
  w10 : Wit
  w11 : Wit
  w12 : Wit
  w13 : Wit
  w14 : Wit
  w15 : Wit

def WitRow16.get (r : WitRow16) (i : Nat) : Wit :=
  (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then r.w0 else r.w1) else (if i < 3 then r.w2 else r.w3)) else (if i < 6 then (if i < 5 then r.w4 else r.w5) else (if i < 7 then r.w6 else r.w7))) else (if i < 12 then (if i < 10 then (if i < 9 then r.w8 else r.w9) else (if i < 11 then r.w10 else r.w11)) else (if i < 14 then (if i < 13 then r.w12 else r.w13) else (if i < 15 then r.w14 else r.w15))))

def WitRow16.allOk (g : AtomGrid) (r : WitRow16) : Bool :=
  checkWit g r.w0 &&
  checkWit g r.w1 &&
  checkWit g r.w2 &&
  checkWit g r.w3 &&
  checkWit g r.w4 &&
  checkWit g r.w5 &&
  checkWit g r.w6 &&
  checkWit g r.w7 &&
  checkWit g r.w8 &&
  checkWit g r.w9 &&
  checkWit g r.w10 &&
  checkWit g r.w11 &&
  checkWit g r.w12 &&
  checkWit g r.w13 &&
  checkWit g r.w14 &&
  checkWit g r.w15

theorem WitRow16.get_ok {g : AtomGrid} (r : WitRow16) (h : r.allOk g = true) (i : Nat) :
    checkWit g (r.get i) = true := by
  simp only [WitRow16.allOk, Bool.and_eq_true] at h
  unfold WitRow16.get
  split
  ·
    split
    ·
      split
      ·
        split
        ·
          exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
        ·
          exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      ·
        split
        ·
          exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
        ·
          exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
    ·
      split
      ·
        split
        ·
          exact h.1.1.1.1.1.1.1.1.1.1.1.2
        ·
          exact h.1.1.1.1.1.1.1.1.1.1.2
      ·
        split
        ·
          exact h.1.1.1.1.1.1.1.1.1.2
        ·
          exact h.1.1.1.1.1.1.1.1.2
  ·
    split
    ·
      split
      ·
        split
        ·
          exact h.1.1.1.1.1.1.1.2
        ·
          exact h.1.1.1.1.1.1.2
      ·
        split
        ·
          exact h.1.1.1.1.1.2
        ·
          exact h.1.1.1.1.2
    ·
      split
      ·
        split
        ·
          exact h.1.1.1.2
        ·
          exact h.1.1.2
      ·
        split
        ·
          exact h.1.2
        ·
          exact h.2

structure WitPage256 where
  r0 : WitRow16
  r1 : WitRow16
  r2 : WitRow16
  r3 : WitRow16
  r4 : WitRow16
  r5 : WitRow16
  r6 : WitRow16
  r7 : WitRow16
  r8 : WitRow16
  r9 : WitRow16
  r10 : WitRow16
  r11 : WitRow16
  r12 : WitRow16
  r13 : WitRow16
  r14 : WitRow16
  r15 : WitRow16

def WitPage256.get (p : WitPage256) (i : Nat) : Wit :=
  (if (i / 16) < 8 then (if (i / 16) < 4 then (if (i / 16) < 2 then (if (i / 16) < 1 then p.r0.get (i % 16) else p.r1.get (i % 16)) else (if (i / 16) < 3 then p.r2.get (i % 16) else p.r3.get (i % 16))) else (if (i / 16) < 6 then (if (i / 16) < 5 then p.r4.get (i % 16) else p.r5.get (i % 16)) else (if (i / 16) < 7 then p.r6.get (i % 16) else p.r7.get (i % 16)))) else (if (i / 16) < 12 then (if (i / 16) < 10 then (if (i / 16) < 9 then p.r8.get (i % 16) else p.r9.get (i % 16)) else (if (i / 16) < 11 then p.r10.get (i % 16) else p.r11.get (i % 16))) else (if (i / 16) < 14 then (if (i / 16) < 13 then p.r12.get (i % 16) else p.r13.get (i % 16)) else (if (i / 16) < 15 then p.r14.get (i % 16) else p.r15.get (i % 16)))))

def WitPage256.allOk (g : AtomGrid) (p : WitPage256) : Bool :=
  p.r0.allOk g &&
  p.r1.allOk g &&
  p.r2.allOk g &&
  p.r3.allOk g &&
  p.r4.allOk g &&
  p.r5.allOk g &&
  p.r6.allOk g &&
  p.r7.allOk g &&
  p.r8.allOk g &&
  p.r9.allOk g &&
  p.r10.allOk g &&
  p.r11.allOk g &&
  p.r12.allOk g &&
  p.r13.allOk g &&
  p.r14.allOk g &&
  p.r15.allOk g

theorem WitPage256.get_ok {g : AtomGrid} (p : WitPage256) (h : p.allOk g = true) (i : Nat) :
    checkWit g (p.get i) = true := by
  simp only [WitPage256.allOk, Bool.and_eq_true] at h
  unfold WitPage256.get
  split
  ·
    split
    ·
      split
      ·
        split
        ·
          exact WitRow16.get_ok p.r0 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 (i % 16)
        ·
          exact WitRow16.get_ok p.r1 h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (i % 16)
      ·
        split
        ·
          exact WitRow16.get_ok p.r2 h.1.1.1.1.1.1.1.1.1.1.1.1.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r3 h.1.1.1.1.1.1.1.1.1.1.1.1.2 (i % 16)
    ·
      split
      ·
        split
        ·
          exact WitRow16.get_ok p.r4 h.1.1.1.1.1.1.1.1.1.1.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r5 h.1.1.1.1.1.1.1.1.1.1.2 (i % 16)
      ·
        split
        ·
          exact WitRow16.get_ok p.r6 h.1.1.1.1.1.1.1.1.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r7 h.1.1.1.1.1.1.1.1.2 (i % 16)
  ·
    split
    ·
      split
      ·
        split
        ·
          exact WitRow16.get_ok p.r8 h.1.1.1.1.1.1.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r9 h.1.1.1.1.1.1.2 (i % 16)
      ·
        split
        ·
          exact WitRow16.get_ok p.r10 h.1.1.1.1.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r11 h.1.1.1.1.2 (i % 16)
    ·
      split
      ·
        split
        ·
          exact WitRow16.get_ok p.r12 h.1.1.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r13 h.1.1.2 (i % 16)
      ·
        split
        ·
          exact WitRow16.get_ok p.r14 h.1.2 (i % 16)
        ·
          exact WitRow16.get_ok p.r15 h.2 (i % 16)

structure WitSuper8 where
  p0 : WitPage256
  p1 : WitPage256
  p2 : WitPage256
  p3 : WitPage256
  p4 : WitPage256
  p5 : WitPage256
  p6 : WitPage256
  p7 : WitPage256

def WitSuper8.get (s : WitSuper8) (i : Nat) : Wit :=
  (if (i / 256) < 4 then (if (i / 256) < 2 then (if (i / 256) < 1 then s.p0.get (i % 256) else s.p1.get (i % 256)) else (if (i / 256) < 3 then s.p2.get (i % 256) else s.p3.get (i % 256))) else (if (i / 256) < 6 then (if (i / 256) < 5 then s.p4.get (i % 256) else s.p5.get (i % 256)) else (if (i / 256) < 7 then s.p6.get (i % 256) else s.p7.get (i % 256))))

def WitSuper8.allOk (g : AtomGrid) (s : WitSuper8) : Bool :=
  s.p0.allOk g &&
  s.p1.allOk g &&
  s.p2.allOk g &&
  s.p3.allOk g &&
  s.p4.allOk g &&
  s.p5.allOk g &&
  s.p6.allOk g &&
  s.p7.allOk g

theorem WitSuper8.get_ok {g : AtomGrid} (s : WitSuper8) (h : s.allOk g = true) (i : Nat) :
    checkWit g (s.get i) = true := by
  simp only [WitSuper8.allOk, Bool.and_eq_true] at h
  unfold WitSuper8.get
  split
  ·
    split
    ·
      split
      ·
        exact WitPage256.get_ok s.p0 h.1.1.1.1.1.1.1 (i % 256)
      ·
        exact WitPage256.get_ok s.p1 h.1.1.1.1.1.1.2 (i % 256)
    ·
      split
      ·
        exact WitPage256.get_ok s.p2 h.1.1.1.1.1.2 (i % 256)
      ·
        exact WitPage256.get_ok s.p3 h.1.1.1.1.2 (i % 256)
  ·
    split
    ·
      split
      ·
        exact WitPage256.get_ok s.p4 h.1.1.1.2 (i % 256)
      ·
        exact WitPage256.get_ok s.p5 h.1.1.2 (i % 256)
    ·
      split
      ·
        exact WitPage256.get_ok s.p6 h.1.2 (i % 256)
      ·
        exact WitPage256.get_ok s.p7 h.2 (i % 256)

structure WitAtlas where
  s0 : WitSuper8
  s1 : WitSuper8
  s2 : WitSuper8
  s3 : WitSuper8
  s4 : WitSuper8
  s5 : WitSuper8
  s6 : WitSuper8
  s7 : WitSuper8
  s8 : WitSuper8
  s9 : WitSuper8
  s10 : WitSuper8

def WitAtlas.get (a : WitAtlas) (wid : Nat) : Wit :=
  (if (wid / 2048) < 5 then (if (wid / 2048) < 2 then (if (wid / 2048) < 1 then a.s0.get (wid % 2048) else a.s1.get (wid % 2048)) else (if (wid / 2048) < 3 then a.s2.get (wid % 2048) else (if (wid / 2048) < 4 then a.s3.get (wid % 2048) else a.s4.get (wid % 2048)))) else (if (wid / 2048) < 8 then (if (wid / 2048) < 6 then a.s5.get (wid % 2048) else (if (wid / 2048) < 7 then a.s6.get (wid % 2048) else a.s7.get (wid % 2048))) else (if (wid / 2048) < 9 then a.s8.get (wid % 2048) else (if (wid / 2048) < 10 then a.s9.get (wid % 2048) else a.s10.get (wid % 2048)))))

def WitAtlas.allOk (g : AtomGrid) (a : WitAtlas) : Bool :=
  a.s0.allOk g &&
  a.s1.allOk g &&
  a.s2.allOk g &&
  a.s3.allOk g &&
  a.s4.allOk g &&
  a.s5.allOk g &&
  a.s6.allOk g &&
  a.s7.allOk g &&
  a.s8.allOk g &&
  a.s9.allOk g &&
  a.s10.allOk g

theorem WitAtlas.get_ok {g : AtomGrid} (a : WitAtlas) (h : a.allOk g = true) (wid : Nat) :
    checkWit g (a.get wid) = true := by
  simp only [WitAtlas.allOk, Bool.and_eq_true] at h
  unfold WitAtlas.get
  split
  ·
    split
    ·
      split
      ·
        exact WitSuper8.get_ok a.s0 h.1.1.1.1.1.1.1.1.1.1 (wid % 2048)
      ·
        exact WitSuper8.get_ok a.s1 h.1.1.1.1.1.1.1.1.1.2 (wid % 2048)
    ·
      split
      ·
        exact WitSuper8.get_ok a.s2 h.1.1.1.1.1.1.1.1.2 (wid % 2048)
      ·
        split
        ·
          exact WitSuper8.get_ok a.s3 h.1.1.1.1.1.1.1.2 (wid % 2048)
        ·
          exact WitSuper8.get_ok a.s4 h.1.1.1.1.1.1.2 (wid % 2048)
  ·
    split
    ·
      split
      ·
        exact WitSuper8.get_ok a.s5 h.1.1.1.1.1.2 (wid % 2048)
      ·
        split
        ·
          exact WitSuper8.get_ok a.s6 h.1.1.1.1.2 (wid % 2048)
        ·
          exact WitSuper8.get_ok a.s7 h.1.1.1.2 (wid % 2048)
    ·
      split
      ·
        exact WitSuper8.get_ok a.s8 h.1.1.2 (wid % 2048)
      ·
        split
        ·
          exact WitSuper8.get_ok a.s9 h.1.2 (wid % 2048)
        ·
          exact WitSuper8.get_ok a.s10 h.2 (wid % 2048)


structure RectAccum where
  u : Nat
  v : Nat
  s : Nat
  t : Nat
  area : Nat
  deriving DecidableEq

structure RectTile where
  u : Nat
  v : Nat
  s : Nat
  t : Nat
  wid : Nat
  mcode : Nat

def mergeStackCode : Nat → List RectAccum → Nat → Option (List RectAccum)
  | 0, stk, _ => some stk
  | fuel + 1, stk, code =>
      if code <= 1 then some stk
      else
        match stk with
        | r2 :: r1 :: rest =>
            if code % 2 == 0 then
              if r1.v <= r2.u then
                mergeStackCode fuel
                  (⟨r1.u, r2.v, min r1.s r2.s, max r1.t r2.t, r1.area + r2.area⟩ :: rest)
                  (code / 2)
              else none
            else
              if r1.t <= r2.s then
                mergeStackCode fuel
                  (⟨min r1.u r2.u, max r1.v r2.v, r1.s, r2.t, r1.area + r2.area⟩ :: rest)
                  (code / 2)
              else none
        | _ => none

def runTiles (atlas : WitAtlas) : List RectAccum → List RectTile → Option (List RectAccum)
  | stk, [] => some stk
  | stk, tile :: rest =>
      let w := atlas.get tile.wid
      if w.u <= tile.u && tile.v <= w.v && w.s <= tile.s && tile.t <= w.t &&
         tile.u <= tile.v && tile.s <= tile.t then
        match mergeStackCode 64
          (⟨tile.u, tile.v, tile.s, tile.t, (tile.v - tile.u) * (tile.t - tile.s)⟩ :: stk)
          tile.mcode with
        | some stk' => runTiles atlas stk' rest
        | none => none
      else none

def runTileChunks (atlas : WitAtlas) : List RectAccum → List (List RectTile) → Option (List RectAccum)
  | stk, [] => some stk
  | stk, ch :: rest =>
      match runTiles atlas stk ch with
      | some stk' => runTileChunks atlas stk' rest
      | none => none

theorem runTileChunks_nil (atlas : WitAtlas) (stk : List RectAccum) :
    runTileChunks atlas stk [] = some stk := rfl

theorem runTileChunks_cons_some {atlas : WitAtlas}
    {stk stk1 stk2 : List RectAccum} {ch : List RectTile} {rest : List (List RectTile)}
    (h1 : runTiles atlas stk ch = some stk1)
    (h2 : runTileChunks atlas stk1 rest = some stk2) :
    runTileChunks atlas stk (ch :: rest) = some stk2 := by
  simp only [runTileChunks, h1]
  exact h2

end C47aHardyLittlewood.Cert
