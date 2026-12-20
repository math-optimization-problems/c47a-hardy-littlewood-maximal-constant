module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard8


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard12_c0 :
    allRange checkOpFlatPlan 3 3772 3 = true := by decide +kernel
private theorem opShard12_c1 :
    allRange checkOpFlatPlan 5 3775 16 = true := by decide +kernel
private theorem opShard12_c2 :
    allRange checkOpFlatPlan 5 3791 16 = true := by decide +kernel
private theorem opShard12_c3 :
    allRange checkOpFlatPlan 5 3807 16 = true := by decide +kernel
private theorem opShard12_c4 :
    allRange checkOpFlatPlan 5 3823 16 = true := by decide +kernel
private theorem opShard12_c5 :
    allRange checkOpFlatPlan 5 3839 15 = true := by decide +kernel
private theorem opShard12_c6 :
    allRange checkOpFlatPlan 5 3854 16 = true := by decide +kernel
private theorem opShard12_c7 :
    allRange checkOpFlatPlan 5 3870 11 = true := by decide +kernel
private theorem opShard12_c8 :
    allRange checkOpFlatPlan 3 3881 3 = true := by decide +kernel
private theorem opShard12_c9 :
    allRange checkOpFlatPlan 5 3884 16 = true := by decide +kernel
private theorem opShard12_c10 :
    allRange checkOpFlatPlan 5 3900 16 = true := by decide +kernel
private theorem opShard12_c11 :
    allRange checkOpFlatPlan 5 3916 16 = true := by decide +kernel
private theorem opShard12_c12 :
    allRange checkOpFlatPlan 5 3932 16 = true := by decide +kernel
private theorem opShard12_c13 :
    allRange checkOpFlatPlan 5 3948 13 = true := by decide +kernel
private theorem opShard12_c14 :
    allRange checkOpFlatPlan 5 3961 16 = true := by decide +kernel
private theorem opShard12_c15 :
    allRange checkOpFlatPlan 5 3977 10 = true := by decide +kernel
private theorem opShard12_c16 :
    allRange checkOpFlatPlan 2 3987 2 = true := by decide +kernel
private theorem opShard12_c17 :
    allRange checkOpFlatPlan 5 3989 16 = true := by decide +kernel
private theorem opShard12_c18 :
    allRange checkOpFlatPlan 5 4005 16 = true := by decide +kernel
private theorem opShard12_c19 :
    allRange checkOpFlatPlan 5 4021 16 = true := by decide +kernel
private theorem opShard12_c20 :
    allRange checkOpFlatPlan 5 4037 16 = true := by decide +kernel
private theorem opShard12_c21 :
    allRange checkOpFlatPlan 5 4053 10 = true := by decide +kernel
private theorem opShard12_c22 :
    allRange checkOpFlatPlan 5 4063 16 = true := by decide +kernel
private theorem opShard12_c23 :
    allRange checkOpFlatPlan 5 4079 12 = true := by decide +kernel
private theorem opShard12_c24 :
    allRange checkOpFlatPlan 3 4091 3 = true := by decide +kernel
private theorem opShard12_c25 :
    allRange checkOpFlatPlan 5 4094 16 = true := by decide +kernel
private theorem opShard12_c26 :
    allRange checkOpFlatPlan 5 4110 16 = true := by decide +kernel
private theorem opShard12_c27 :
    allRange checkOpFlatPlan 5 4126 16 = true := by decide +kernel
private theorem opShard12_c28 :
    allRange checkOpFlatPlan 5 4142 16 = true := by decide +kernel
private theorem opShard12_c29 :
    allRange checkOpFlatPlan 4 4158 6 = true := by decide +kernel
private theorem opShard12_c30 :
    allRange checkOpFlatPlan 5 4164 11 = true := by decide +kernel
private theorem opShard12_c31 :
    allRange checkOpFlatPlan 5 4175 16 = true := by decide +kernel
private theorem opShard12_c32 :
    allRange checkOpFlatPlan 5 4191 10 = true := by decide +kernel
private theorem opShard12_c33 :
    allRange checkOpFlatPlan 5 4201 16 = true := by decide +kernel
private theorem opShard12_c34 :
    allRange checkOpFlatPlan 5 4217 16 = true := by decide +kernel
private theorem opShard12_c35 :
    allRange checkOpFlatPlan 5 4233 16 = true := by decide +kernel
private theorem opShard12_c36 :
    allRange checkOpFlatPlan 5 4249 13 = true := by decide +kernel
private theorem opShard12_c37 :
    allRange checkOpFlatPlan 4 4262 7 = true := by decide +kernel
private theorem opShard12_c38 :
    allRange checkOpFlatPlan 5 4269 16 = true := by decide +kernel
private theorem opShard12_c39 :
    allRange checkOpFlatPlan 5 4285 10 = true := by decide +kernel
private theorem opShard12_c40 :
    allRange checkOpFlatPlan 3 4295 4 = true := by decide +kernel
private theorem opShard12_c41 :
    allRange checkOpFlatPlan 5 4299 16 = true := by decide +kernel
private theorem opShard12_c42 :
    allRange checkOpFlatPlan 5 4315 16 = true := by decide +kernel
private theorem opShard12_c43 :
    allRange checkOpFlatPlan 5 4331 16 = true := by decide +kernel
private theorem opShard12_c44 :
    allRange checkOpFlatPlan 5 4347 13 = true := by decide +kernel
private theorem opShard12_c45 :
    allRange checkOpFlatPlan 3 4360 3 = true := by decide +kernel
private theorem opShard12_c46 :
    allRange checkOpFlatPlan 4 4363 6 = true := by decide +kernel
private theorem opShard12_c47 :
    allRange checkOpFlatPlan 4 4369 6 = true := by decide +kernel

theorem opShard12_valid (idx : Nat) (hlo : 3772 ≤ idx) (hhi : idx < 4375) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 3775
  · exact allRange_spec checkOpFlatPlan 2 3772 3 (by norm_num) opShard12_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 3791
    · exact allRange_spec checkOpFlatPlan 4 3775 16 (by norm_num) opShard12_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 3807
      · exact allRange_spec checkOpFlatPlan 4 3791 16 (by norm_num) opShard12_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 3823
        · exact allRange_spec checkOpFlatPlan 4 3807 16 (by norm_num) opShard12_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 3839
          · exact allRange_spec checkOpFlatPlan 4 3823 16 (by norm_num) opShard12_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 3854
            · exact allRange_spec checkOpFlatPlan 4 3839 15 (by norm_num) opShard12_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 3870
              · exact allRange_spec checkOpFlatPlan 4 3854 16 (by norm_num) opShard12_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 3881
                · exact allRange_spec checkOpFlatPlan 4 3870 11 (by norm_num) opShard12_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 3884
                  · exact allRange_spec checkOpFlatPlan 2 3881 3 (by norm_num) opShard12_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 3900
                    · exact allRange_spec checkOpFlatPlan 4 3884 16 (by norm_num) opShard12_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 3916
                      · exact allRange_spec checkOpFlatPlan 4 3900 16 (by norm_num) opShard12_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 3932
                        · exact allRange_spec checkOpFlatPlan 4 3916 16 (by norm_num) opShard12_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 3948
                          · exact allRange_spec checkOpFlatPlan 4 3932 16 (by norm_num) opShard12_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 3961
                            · exact allRange_spec checkOpFlatPlan 4 3948 13 (by norm_num) opShard12_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 3977
                              · exact allRange_spec checkOpFlatPlan 4 3961 16 (by norm_num) opShard12_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 3987
                                · exact allRange_spec checkOpFlatPlan 4 3977 10 (by norm_num) opShard12_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 3989
                                  · exact allRange_spec checkOpFlatPlan 1 3987 2 (by norm_num) opShard12_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 4005
                                    · exact allRange_spec checkOpFlatPlan 4 3989 16 (by norm_num) opShard12_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 4021
                                      · exact allRange_spec checkOpFlatPlan 4 4005 16 (by norm_num) opShard12_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 4037
                                        · exact allRange_spec checkOpFlatPlan 4 4021 16 (by norm_num) opShard12_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 4053
                                          · exact allRange_spec checkOpFlatPlan 4 4037 16 (by norm_num) opShard12_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 4063
                                            · exact allRange_spec checkOpFlatPlan 4 4053 10 (by norm_num) opShard12_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 4079
                                              · exact allRange_spec checkOpFlatPlan 4 4063 16 (by norm_num) opShard12_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 4091
                                                · exact allRange_spec checkOpFlatPlan 4 4079 12 (by norm_num) opShard12_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 4094
                                                  · exact allRange_spec checkOpFlatPlan 2 4091 3 (by norm_num) opShard12_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 4110
                                                    · exact allRange_spec checkOpFlatPlan 4 4094 16 (by norm_num) opShard12_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 4126
                                                      · exact allRange_spec checkOpFlatPlan 4 4110 16 (by norm_num) opShard12_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 4142
                                                        · exact allRange_spec checkOpFlatPlan 4 4126 16 (by norm_num) opShard12_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 4158
                                                          · exact allRange_spec checkOpFlatPlan 4 4142 16 (by norm_num) opShard12_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 4164
                                                            · exact allRange_spec checkOpFlatPlan 3 4158 6 (by norm_num) opShard12_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 4175
                                                              · exact allRange_spec checkOpFlatPlan 4 4164 11 (by norm_num) opShard12_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 4191
                                                                · exact allRange_spec checkOpFlatPlan 4 4175 16 (by norm_num) opShard12_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 4201
                                                                  · exact allRange_spec checkOpFlatPlan 4 4191 10 (by norm_num) opShard12_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 4217
                                                                    · exact allRange_spec checkOpFlatPlan 4 4201 16 (by norm_num) opShard12_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 4233
                                                                      · exact allRange_spec checkOpFlatPlan 4 4217 16 (by norm_num) opShard12_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 4249
                                                                        · exact allRange_spec checkOpFlatPlan 4 4233 16 (by norm_num) opShard12_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 4262
                                                                          · exact allRange_spec checkOpFlatPlan 4 4249 13 (by norm_num) opShard12_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 4269
                                                                            · exact allRange_spec checkOpFlatPlan 3 4262 7 (by norm_num) opShard12_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 4285
                                                                              · exact allRange_spec checkOpFlatPlan 4 4269 16 (by norm_num) opShard12_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 4295
                                                                                · exact allRange_spec checkOpFlatPlan 4 4285 10 (by norm_num) opShard12_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 4299
                                                                                  · exact allRange_spec checkOpFlatPlan 2 4295 4 (by norm_num) opShard12_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 4315
                                                                                    · exact allRange_spec checkOpFlatPlan 4 4299 16 (by norm_num) opShard12_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      by_cases h42 : idx < 4331
                                                                                      · exact allRange_spec checkOpFlatPlan 4 4315 16 (by norm_num) opShard12_c42 idx (by omega) (by omega)
                                                                                      ·
                                                                                        by_cases h43 : idx < 4347
                                                                                        · exact allRange_spec checkOpFlatPlan 4 4331 16 (by norm_num) opShard12_c43 idx (by omega) (by omega)
                                                                                        ·
                                                                                          by_cases h44 : idx < 4360
                                                                                          · exact allRange_spec checkOpFlatPlan 4 4347 13 (by norm_num) opShard12_c44 idx (by omega) (by omega)
                                                                                          ·
                                                                                            by_cases h45 : idx < 4363
                                                                                            · exact allRange_spec checkOpFlatPlan 2 4360 3 (by norm_num) opShard12_c45 idx (by omega) (by omega)
                                                                                            ·
                                                                                              by_cases h46 : idx < 4369
                                                                                              · exact allRange_spec checkOpFlatPlan 3 4363 6 (by norm_num) opShard12_c46 idx (by omega) (by omega)
                                                                                              ·
                                                                                                exact allRange_spec checkOpFlatPlan 3 4369 6 (by norm_num) opShard12_c47 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
