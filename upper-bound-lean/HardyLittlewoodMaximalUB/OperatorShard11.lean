module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard7


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard11_c0 :
    allRange checkOpFlatPlan 5 3092 16 = true := by decide +kernel
private theorem opShard11_c1 :
    allRange checkOpFlatPlan 5 3108 16 = true := by decide +kernel
private theorem opShard11_c2 :
    allRange checkOpFlatPlan 5 3124 16 = true := by decide +kernel
private theorem opShard11_c3 :
    allRange checkOpFlatPlan 5 3140 9 = true := by decide +kernel
private theorem opShard11_c4 :
    allRange checkOpFlatPlan 3 3149 4 = true := by decide +kernel
private theorem opShard11_c5 :
    allRange checkOpFlatPlan 4 3153 6 = true := by decide +kernel
private theorem opShard11_c6 :
    allRange checkOpFlatPlan 4 3159 6 = true := by decide +kernel
private theorem opShard11_c7 :
    allRange checkOpFlatPlan 5 3165 13 = true := by decide +kernel
private theorem opShard11_c8 :
    allRange checkOpFlatPlan 5 3178 16 = true := by decide +kernel
private theorem opShard11_c9 :
    allRange checkOpFlatPlan 5 3194 9 = true := by decide +kernel
private theorem opShard11_c10 :
    allRange checkOpFlatPlan 2 3203 2 = true := by decide +kernel
private theorem opShard11_c11 :
    allRange checkOpFlatPlan 5 3205 16 = true := by decide +kernel
private theorem opShard11_c12 :
    allRange checkOpFlatPlan 5 3221 16 = true := by decide +kernel
private theorem opShard11_c13 :
    allRange checkOpFlatPlan 5 3237 16 = true := by decide +kernel
private theorem opShard11_c14 :
    allRange checkOpFlatPlan 5 3253 16 = true := by decide +kernel
private theorem opShard11_c15 :
    allRange checkOpFlatPlan 5 3269 16 = true := by decide +kernel
private theorem opShard11_c16 :
    allRange checkOpFlatPlan 5 3285 16 = true := by decide +kernel
private theorem opShard11_c17 :
    allRange checkOpFlatPlan 5 3301 16 = true := by decide +kernel
private theorem opShard11_c18 :
    allRange checkOpFlatPlan 4 3317 6 = true := by decide +kernel
private theorem opShard11_c19 :
    allRange checkOpFlatPlan 5 3323 16 = true := by decide +kernel
private theorem opShard11_c20 :
    allRange checkOpFlatPlan 5 3339 16 = true := by decide +kernel
private theorem opShard11_c21 :
    allRange checkOpFlatPlan 5 3355 16 = true := by decide +kernel
private theorem opShard11_c22 :
    allRange checkOpFlatPlan 5 3371 16 = true := by decide +kernel
private theorem opShard11_c23 :
    allRange checkOpFlatPlan 5 3387 16 = true := by decide +kernel
private theorem opShard11_c24 :
    allRange checkOpFlatPlan 5 3403 16 = true := by decide +kernel
private theorem opShard11_c25 :
    allRange checkOpFlatPlan 5 3419 16 = true := by decide +kernel
private theorem opShard11_c26 :
    allRange checkOpFlatPlan 3 3435 4 = true := by decide +kernel
private theorem opShard11_c27 :
    allRange checkOpFlatPlan 5 3439 16 = true := by decide +kernel
private theorem opShard11_c28 :
    allRange checkOpFlatPlan 5 3455 16 = true := by decide +kernel
private theorem opShard11_c29 :
    allRange checkOpFlatPlan 5 3471 16 = true := by decide +kernel
private theorem opShard11_c30 :
    allRange checkOpFlatPlan 5 3487 16 = true := by decide +kernel
private theorem opShard11_c31 :
    allRange checkOpFlatPlan 5 3503 16 = true := by decide +kernel
private theorem opShard11_c32 :
    allRange checkOpFlatPlan 5 3519 16 = true := by decide +kernel
private theorem opShard11_c33 :
    allRange checkOpFlatPlan 5 3535 16 = true := by decide +kernel
private theorem opShard11_c34 :
    allRange checkOpFlatPlan 3 3551 3 = true := by decide +kernel
private theorem opShard11_c35 :
    allRange checkOpFlatPlan 5 3554 16 = true := by decide +kernel
private theorem opShard11_c36 :
    allRange checkOpFlatPlan 5 3570 16 = true := by decide +kernel
private theorem opShard11_c37 :
    allRange checkOpFlatPlan 5 3586 16 = true := by decide +kernel
private theorem opShard11_c38 :
    allRange checkOpFlatPlan 5 3602 16 = true := by decide +kernel
private theorem opShard11_c39 :
    allRange checkOpFlatPlan 5 3618 16 = true := by decide +kernel
private theorem opShard11_c40 :
    allRange checkOpFlatPlan 5 3634 16 = true := by decide +kernel
private theorem opShard11_c41 :
    allRange checkOpFlatPlan 5 3650 13 = true := by decide +kernel
private theorem opShard11_c42 :
    allRange checkOpFlatPlan 2 3663 2 = true := by decide +kernel
private theorem opShard11_c43 :
    allRange checkOpFlatPlan 5 3665 16 = true := by decide +kernel
private theorem opShard11_c44 :
    allRange checkOpFlatPlan 5 3681 16 = true := by decide +kernel
private theorem opShard11_c45 :
    allRange checkOpFlatPlan 5 3697 16 = true := by decide +kernel
private theorem opShard11_c46 :
    allRange checkOpFlatPlan 5 3713 16 = true := by decide +kernel
private theorem opShard11_c47 :
    allRange checkOpFlatPlan 5 3729 16 = true := by decide +kernel
private theorem opShard11_c48 :
    allRange checkOpFlatPlan 5 3745 16 = true := by decide +kernel
private theorem opShard11_c49 :
    allRange checkOpFlatPlan 5 3761 11 = true := by decide +kernel

theorem opShard11_valid (idx : Nat) (hlo : 3092 ≤ idx) (hhi : idx < 3772) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 3108
  · exact allRange_spec checkOpFlatPlan 4 3092 16 (by norm_num) opShard11_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 3124
    · exact allRange_spec checkOpFlatPlan 4 3108 16 (by norm_num) opShard11_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 3140
      · exact allRange_spec checkOpFlatPlan 4 3124 16 (by norm_num) opShard11_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 3149
        · exact allRange_spec checkOpFlatPlan 4 3140 9 (by norm_num) opShard11_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 3153
          · exact allRange_spec checkOpFlatPlan 2 3149 4 (by norm_num) opShard11_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 3159
            · exact allRange_spec checkOpFlatPlan 3 3153 6 (by norm_num) opShard11_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 3165
              · exact allRange_spec checkOpFlatPlan 3 3159 6 (by norm_num) opShard11_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 3178
                · exact allRange_spec checkOpFlatPlan 4 3165 13 (by norm_num) opShard11_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 3194
                  · exact allRange_spec checkOpFlatPlan 4 3178 16 (by norm_num) opShard11_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 3203
                    · exact allRange_spec checkOpFlatPlan 4 3194 9 (by norm_num) opShard11_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 3205
                      · exact allRange_spec checkOpFlatPlan 1 3203 2 (by norm_num) opShard11_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 3221
                        · exact allRange_spec checkOpFlatPlan 4 3205 16 (by norm_num) opShard11_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 3237
                          · exact allRange_spec checkOpFlatPlan 4 3221 16 (by norm_num) opShard11_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 3253
                            · exact allRange_spec checkOpFlatPlan 4 3237 16 (by norm_num) opShard11_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 3269
                              · exact allRange_spec checkOpFlatPlan 4 3253 16 (by norm_num) opShard11_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 3285
                                · exact allRange_spec checkOpFlatPlan 4 3269 16 (by norm_num) opShard11_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 3301
                                  · exact allRange_spec checkOpFlatPlan 4 3285 16 (by norm_num) opShard11_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 3317
                                    · exact allRange_spec checkOpFlatPlan 4 3301 16 (by norm_num) opShard11_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 3323
                                      · exact allRange_spec checkOpFlatPlan 3 3317 6 (by norm_num) opShard11_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 3339
                                        · exact allRange_spec checkOpFlatPlan 4 3323 16 (by norm_num) opShard11_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 3355
                                          · exact allRange_spec checkOpFlatPlan 4 3339 16 (by norm_num) opShard11_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 3371
                                            · exact allRange_spec checkOpFlatPlan 4 3355 16 (by norm_num) opShard11_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 3387
                                              · exact allRange_spec checkOpFlatPlan 4 3371 16 (by norm_num) opShard11_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 3403
                                                · exact allRange_spec checkOpFlatPlan 4 3387 16 (by norm_num) opShard11_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 3419
                                                  · exact allRange_spec checkOpFlatPlan 4 3403 16 (by norm_num) opShard11_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 3435
                                                    · exact allRange_spec checkOpFlatPlan 4 3419 16 (by norm_num) opShard11_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 3439
                                                      · exact allRange_spec checkOpFlatPlan 2 3435 4 (by norm_num) opShard11_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 3455
                                                        · exact allRange_spec checkOpFlatPlan 4 3439 16 (by norm_num) opShard11_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 3471
                                                          · exact allRange_spec checkOpFlatPlan 4 3455 16 (by norm_num) opShard11_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 3487
                                                            · exact allRange_spec checkOpFlatPlan 4 3471 16 (by norm_num) opShard11_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 3503
                                                              · exact allRange_spec checkOpFlatPlan 4 3487 16 (by norm_num) opShard11_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 3519
                                                                · exact allRange_spec checkOpFlatPlan 4 3503 16 (by norm_num) opShard11_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 3535
                                                                  · exact allRange_spec checkOpFlatPlan 4 3519 16 (by norm_num) opShard11_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 3551
                                                                    · exact allRange_spec checkOpFlatPlan 4 3535 16 (by norm_num) opShard11_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 3554
                                                                      · exact allRange_spec checkOpFlatPlan 2 3551 3 (by norm_num) opShard11_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 3570
                                                                        · exact allRange_spec checkOpFlatPlan 4 3554 16 (by norm_num) opShard11_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 3586
                                                                          · exact allRange_spec checkOpFlatPlan 4 3570 16 (by norm_num) opShard11_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 3602
                                                                            · exact allRange_spec checkOpFlatPlan 4 3586 16 (by norm_num) opShard11_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 3618
                                                                              · exact allRange_spec checkOpFlatPlan 4 3602 16 (by norm_num) opShard11_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 3634
                                                                                · exact allRange_spec checkOpFlatPlan 4 3618 16 (by norm_num) opShard11_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 3650
                                                                                  · exact allRange_spec checkOpFlatPlan 4 3634 16 (by norm_num) opShard11_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 3663
                                                                                    · exact allRange_spec checkOpFlatPlan 4 3650 13 (by norm_num) opShard11_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      by_cases h42 : idx < 3665
                                                                                      · exact allRange_spec checkOpFlatPlan 1 3663 2 (by norm_num) opShard11_c42 idx (by omega) (by omega)
                                                                                      ·
                                                                                        by_cases h43 : idx < 3681
                                                                                        · exact allRange_spec checkOpFlatPlan 4 3665 16 (by norm_num) opShard11_c43 idx (by omega) (by omega)
                                                                                        ·
                                                                                          by_cases h44 : idx < 3697
                                                                                          · exact allRange_spec checkOpFlatPlan 4 3681 16 (by norm_num) opShard11_c44 idx (by omega) (by omega)
                                                                                          ·
                                                                                            by_cases h45 : idx < 3713
                                                                                            · exact allRange_spec checkOpFlatPlan 4 3697 16 (by norm_num) opShard11_c45 idx (by omega) (by omega)
                                                                                            ·
                                                                                              by_cases h46 : idx < 3729
                                                                                              · exact allRange_spec checkOpFlatPlan 4 3713 16 (by norm_num) opShard11_c46 idx (by omega) (by omega)
                                                                                              ·
                                                                                                by_cases h47 : idx < 3745
                                                                                                · exact allRange_spec checkOpFlatPlan 4 3729 16 (by norm_num) opShard11_c47 idx (by omega) (by omega)
                                                                                                ·
                                                                                                  by_cases h48 : idx < 3761
                                                                                                  · exact allRange_spec checkOpFlatPlan 4 3745 16 (by norm_num) opShard11_c48 idx (by omega) (by omega)
                                                                                                  ·
                                                                                                    exact allRange_spec checkOpFlatPlan 4 3761 11 (by norm_num) opShard11_c49 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
