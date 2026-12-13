module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard12_c0 :
    allRange checkOpFlatPlan 7 3312 40 = true := by decide +kernel

private theorem opShard12_c1 :
    allRange checkOpFlatPlan 7 3352 40 = true := by decide +kernel

private theorem opShard12_c2 :
    allRange checkOpFlatPlan 7 3392 40 = true := by decide +kernel

private theorem opShard12_c3 :
    allRange checkOpFlatPlan 7 3432 40 = true := by decide +kernel

private theorem opShard12_c4 :
    allRange checkOpFlatPlan 7 3472 39 = true := by decide +kernel

private theorem opShard12_c5 :
    allRange checkOpFlatPlan 7 3511 39 = true := by decide +kernel

private theorem opShard12_c6 :
    allRange checkOpFlatPlan 7 3550 39 = true := by decide +kernel

private theorem opShard12_c7 :
    allRange checkOpFlatPlan 7 3589 39 = true := by decide +kernel

private theorem opShard12_c8 :
    allRange checkOpFlatPlan 7 3628 39 = true := by decide +kernel

private theorem opShard12_c9 :
    allRange checkOpFlatPlan 7 3667 39 = true := by decide +kernel

theorem opShard12_valid (idx : Nat) (hlo : 3312 ≤ idx) (hhi : idx < 3706) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 3352
  · exact allRange_spec checkOpFlatPlan 6 3312 40 (by norm_num) opShard12_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 3392
    · exact allRange_spec checkOpFlatPlan 6 3352 40 (by norm_num) opShard12_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 3432
      · exact allRange_spec checkOpFlatPlan 6 3392 40 (by norm_num) opShard12_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 3472
        · exact allRange_spec checkOpFlatPlan 6 3432 40 (by norm_num) opShard12_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 3511
          · exact allRange_spec checkOpFlatPlan 6 3472 39 (by norm_num) opShard12_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 3550
            · exact allRange_spec checkOpFlatPlan 6 3511 39 (by norm_num) opShard12_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 3589
              · exact allRange_spec checkOpFlatPlan 6 3550 39 (by norm_num) opShard12_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 3628
                · exact allRange_spec checkOpFlatPlan 6 3589 39 (by norm_num) opShard12_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 3667
                  · exact allRange_spec checkOpFlatPlan 6 3628 39 (by norm_num) opShard12_c8 idx (by omega) (by omega)
                  ·
                    exact allRange_spec checkOpFlatPlan 6 3667 39 (by norm_num) opShard12_c9 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
