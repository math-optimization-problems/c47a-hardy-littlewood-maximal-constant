module

public import HardyLittlewoodMaximalUB.OperatorFarLookup


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard3_c0 :
    allRange checkOpFlatPlan 2 208 2 = true := by decide +kernel
private theorem opShard3_c1 :
    allRange checkOpFlatPlan 2 210 2 = true := by decide +kernel
private theorem opShard3_c2 :
    allRange checkOpFlatPlan 2 212 2 = true := by decide +kernel
private theorem opShard3_c3 :
    allRange checkOpFlatPlan 2 214 2 = true := by decide +kernel
private theorem opShard3_c4 :
    allRange checkOpFlatPlan 2 216 2 = true := by decide +kernel
private theorem opShard3_c5 :
    allRange checkOpFlatPlan 4 218 5 = true := by decide +kernel
private theorem opShard3_c6 :
    allRange checkOpFlatPlan 4 223 5 = true := by decide +kernel
private theorem opShard3_c7 :
    allRange checkOpFlatPlan 4 228 5 = true := by decide +kernel
private theorem opShard3_c8 :
    allRange checkOpFlatPlan 4 233 5 = true := by decide +kernel
private theorem opShard3_c9 :
    allRange checkOpFlatPlan 4 238 5 = true := by decide +kernel
private theorem opShard3_c10 :
    allRange checkOpFlatPlan 4 243 7 = true := by decide +kernel
private theorem opShard3_c11 :
    allRange checkOpFlatPlan 4 250 7 = true := by decide +kernel
private theorem opShard3_c12 :
    allRange checkOpFlatPlan 5 257 14 = true := by decide +kernel
private theorem opShard3_c13 :
    allRange checkOpFlatPlan 5 271 16 = true := by decide +kernel
private theorem opShard3_c14 :
    allRange checkOpFlatPlan 5 287 16 = true := by decide +kernel
private theorem opShard3_c15 :
    allRange checkOpFlatPlan 5 303 16 = true := by decide +kernel
private theorem opShard3_c16 :
    allRange checkOpFlatPlan 5 319 16 = true := by decide +kernel
private theorem opShard3_c17 :
    allRange checkOpFlatPlan 3 335 4 = true := by decide +kernel
private theorem opShard3_c18 :
    allRange checkOpFlatPlan 2 339 1 = true := by decide +kernel
private theorem opShard3_c19 :
    allRange checkOpFlatPlan 2 340 2 = true := by decide +kernel
private theorem opShard3_c20 :
    allRange checkOpFlatPlan 2 342 1 = true := by decide +kernel
private theorem opShard3_c21 :
    allRange checkOpFlatPlan 2 343 1 = true := by decide +kernel
private theorem opShard3_c22 :
    allRange checkOpFlatPlan 2 344 1 = true := by decide +kernel
private theorem opShard3_c23 :
    allRange checkOpFlatPlan 2 345 1 = true := by decide +kernel
private theorem opShard3_c24 :
    allRange checkOpFlatPlan 2 346 2 = true := by decide +kernel
private theorem opShard3_c25 :
    allRange checkOpFlatPlan 2 348 1 = true := by decide +kernel
private theorem opShard3_c26 :
    allRange checkOpFlatPlan 2 349 1 = true := by decide +kernel
private theorem opShard3_c27 :
    allRange checkOpFlatPlan 2 350 1 = true := by decide +kernel
private theorem opShard3_c28 :
    allRange checkOpFlatPlan 2 351 2 = true := by decide +kernel
private theorem opShard3_c29 :
    allRange checkOpFlatPlan 2 353 2 = true := by decide +kernel
private theorem opShard3_c30 :
    allRange checkOpFlatPlan 2 355 1 = true := by decide +kernel
private theorem opShard3_c31 :
    allRange checkOpFlatPlan 2 356 2 = true := by decide +kernel
private theorem opShard3_c32 :
    allRange checkOpFlatPlan 3 358 3 = true := by decide +kernel
private theorem opShard3_c33 :
    allRange checkOpFlatPlan 4 361 5 = true := by decide +kernel
private theorem opShard3_c34 :
    allRange checkOpFlatPlan 4 366 7 = true := by decide +kernel
private theorem opShard3_c35 :
    allRange checkOpFlatPlan 4 373 7 = true := by decide +kernel
private theorem opShard3_c36 :
    allRange checkOpFlatPlan 3 380 4 = true := by decide +kernel

theorem opShard3_valid (idx : Nat) (hlo : 208 ≤ idx) (hhi : idx < 384) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 210
  · exact allRange_spec checkOpFlatPlan 1 208 2 (by norm_num) opShard3_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 212
    · exact allRange_spec checkOpFlatPlan 1 210 2 (by norm_num) opShard3_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 214
      · exact allRange_spec checkOpFlatPlan 1 212 2 (by norm_num) opShard3_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 216
        · exact allRange_spec checkOpFlatPlan 1 214 2 (by norm_num) opShard3_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 218
          · exact allRange_spec checkOpFlatPlan 1 216 2 (by norm_num) opShard3_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 223
            · exact allRange_spec checkOpFlatPlan 3 218 5 (by norm_num) opShard3_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 228
              · exact allRange_spec checkOpFlatPlan 3 223 5 (by norm_num) opShard3_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 233
                · exact allRange_spec checkOpFlatPlan 3 228 5 (by norm_num) opShard3_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 238
                  · exact allRange_spec checkOpFlatPlan 3 233 5 (by norm_num) opShard3_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 243
                    · exact allRange_spec checkOpFlatPlan 3 238 5 (by norm_num) opShard3_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 250
                      · exact allRange_spec checkOpFlatPlan 3 243 7 (by norm_num) opShard3_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 257
                        · exact allRange_spec checkOpFlatPlan 3 250 7 (by norm_num) opShard3_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 271
                          · exact allRange_spec checkOpFlatPlan 4 257 14 (by norm_num) opShard3_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 287
                            · exact allRange_spec checkOpFlatPlan 4 271 16 (by norm_num) opShard3_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 303
                              · exact allRange_spec checkOpFlatPlan 4 287 16 (by norm_num) opShard3_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 319
                                · exact allRange_spec checkOpFlatPlan 4 303 16 (by norm_num) opShard3_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 335
                                  · exact allRange_spec checkOpFlatPlan 4 319 16 (by norm_num) opShard3_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 339
                                    · exact allRange_spec checkOpFlatPlan 2 335 4 (by norm_num) opShard3_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 340
                                      · exact allRange_spec checkOpFlatPlan 1 339 1 (by norm_num) opShard3_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 342
                                        · exact allRange_spec checkOpFlatPlan 1 340 2 (by norm_num) opShard3_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 343
                                          · exact allRange_spec checkOpFlatPlan 1 342 1 (by norm_num) opShard3_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 344
                                            · exact allRange_spec checkOpFlatPlan 1 343 1 (by norm_num) opShard3_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 345
                                              · exact allRange_spec checkOpFlatPlan 1 344 1 (by norm_num) opShard3_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 346
                                                · exact allRange_spec checkOpFlatPlan 1 345 1 (by norm_num) opShard3_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 348
                                                  · exact allRange_spec checkOpFlatPlan 1 346 2 (by norm_num) opShard3_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 349
                                                    · exact allRange_spec checkOpFlatPlan 1 348 1 (by norm_num) opShard3_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 350
                                                      · exact allRange_spec checkOpFlatPlan 1 349 1 (by norm_num) opShard3_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 351
                                                        · exact allRange_spec checkOpFlatPlan 1 350 1 (by norm_num) opShard3_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 353
                                                          · exact allRange_spec checkOpFlatPlan 1 351 2 (by norm_num) opShard3_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 355
                                                            · exact allRange_spec checkOpFlatPlan 1 353 2 (by norm_num) opShard3_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 356
                                                              · exact allRange_spec checkOpFlatPlan 1 355 1 (by norm_num) opShard3_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 358
                                                                · exact allRange_spec checkOpFlatPlan 1 356 2 (by norm_num) opShard3_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 361
                                                                  · exact allRange_spec checkOpFlatPlan 2 358 3 (by norm_num) opShard3_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 366
                                                                    · exact allRange_spec checkOpFlatPlan 3 361 5 (by norm_num) opShard3_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 373
                                                                      · exact allRange_spec checkOpFlatPlan 3 366 7 (by norm_num) opShard3_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 380
                                                                        · exact allRange_spec checkOpFlatPlan 3 373 7 (by norm_num) opShard3_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          exact allRange_spec checkOpFlatPlan 2 380 4 (by norm_num) opShard3_c36 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
