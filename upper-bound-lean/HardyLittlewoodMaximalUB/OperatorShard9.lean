module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard5


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard9_c0 :
    allRange checkOpFlatPlan 4 2124 5 = true := by decide +kernel
private theorem opShard9_c1 :
    allRange checkOpFlatPlan 5 2129 9 = true := by decide +kernel
private theorem opShard9_c2 :
    allRange checkOpFlatPlan 5 2138 16 = true := by decide +kernel
private theorem opShard9_c3 :
    allRange checkOpFlatPlan 5 2154 16 = true := by decide +kernel
private theorem opShard9_c4 :
    allRange checkOpFlatPlan 5 2170 14 = true := by decide +kernel
private theorem opShard9_c5 :
    allRange checkOpFlatPlan 3 2184 4 = true := by decide +kernel
private theorem opShard9_c6 :
    allRange checkOpFlatPlan 5 2188 16 = true := by decide +kernel
private theorem opShard9_c7 :
    allRange checkOpFlatPlan 5 2204 16 = true := by decide +kernel
private theorem opShard9_c8 :
    allRange checkOpFlatPlan 5 2220 16 = true := by decide +kernel
private theorem opShard9_c9 :
    allRange checkOpFlatPlan 5 2236 16 = true := by decide +kernel
private theorem opShard9_c10 :
    allRange checkOpFlatPlan 2 2252 2 = true := by decide +kernel
private theorem opShard9_c11 :
    allRange checkOpFlatPlan 3 2254 3 = true := by decide +kernel
private theorem opShard9_c12 :
    allRange checkOpFlatPlan 2 2257 1 = true := by decide +kernel
private theorem opShard9_c13 :
    allRange checkOpFlatPlan 2 2258 2 = true := by decide +kernel
private theorem opShard9_c14 :
    allRange checkOpFlatPlan 4 2260 6 = true := by decide +kernel
private theorem opShard9_c15 :
    allRange checkOpFlatPlan 5 2266 9 = true := by decide +kernel
private theorem opShard9_c16 :
    allRange checkOpFlatPlan 5 2275 16 = true := by decide +kernel
private theorem opShard9_c17 :
    allRange checkOpFlatPlan 5 2291 16 = true := by decide +kernel
private theorem opShard9_c18 :
    allRange checkOpFlatPlan 5 2307 14 = true := by decide +kernel
private theorem opShard9_c19 :
    allRange checkOpFlatPlan 4 2321 7 = true := by decide +kernel
private theorem opShard9_c20 :
    allRange checkOpFlatPlan 5 2328 16 = true := by decide +kernel
private theorem opShard9_c21 :
    allRange checkOpFlatPlan 5 2344 16 = true := by decide +kernel
private theorem opShard9_c22 :
    allRange checkOpFlatPlan 5 2360 16 = true := by decide +kernel
private theorem opShard9_c23 :
    allRange checkOpFlatPlan 5 2376 12 = true := by decide +kernel
private theorem opShard9_c24 :
    allRange checkOpFlatPlan 3 2388 4 = true := by decide +kernel
private theorem opShard9_c25 :
    allRange checkOpFlatPlan 5 2392 10 = true := by decide +kernel
private theorem opShard9_c26 :
    allRange checkOpFlatPlan 5 2402 16 = true := by decide +kernel
private theorem opShard9_c27 :
    allRange checkOpFlatPlan 5 2418 16 = true := by decide +kernel
private theorem opShard9_c28 :
    allRange checkOpFlatPlan 5 2434 16 = true := by decide +kernel
private theorem opShard9_c29 :
    allRange checkOpFlatPlan 4 2450 5 = true := by decide +kernel
private theorem opShard9_c30 :
    allRange checkOpFlatPlan 5 2455 16 = true := by decide +kernel
private theorem opShard9_c31 :
    allRange checkOpFlatPlan 5 2471 16 = true := by decide +kernel
private theorem opShard9_c32 :
    allRange checkOpFlatPlan 5 2487 16 = true := by decide +kernel
private theorem opShard9_c33 :
    allRange checkOpFlatPlan 5 2503 16 = true := by decide +kernel
private theorem opShard9_c34 :
    allRange checkOpFlatPlan 3 2519 3 = true := by decide +kernel
private theorem opShard9_c35 :
    allRange checkOpFlatPlan 4 2522 5 = true := by decide +kernel
private theorem opShard9_c36 :
    allRange checkOpFlatPlan 5 2527 12 = true := by decide +kernel
private theorem opShard9_c37 :
    allRange checkOpFlatPlan 5 2539 16 = true := by decide +kernel
private theorem opShard9_c38 :
    allRange checkOpFlatPlan 5 2555 16 = true := by decide +kernel
private theorem opShard9_c39 :
    allRange checkOpFlatPlan 5 2571 11 = true := by decide +kernel

theorem opShard9_valid (idx : Nat) (hlo : 2124 ≤ idx) (hhi : idx < 2582) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 2129
  · exact allRange_spec checkOpFlatPlan 3 2124 5 (by norm_num) opShard9_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 2138
    · exact allRange_spec checkOpFlatPlan 4 2129 9 (by norm_num) opShard9_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 2154
      · exact allRange_spec checkOpFlatPlan 4 2138 16 (by norm_num) opShard9_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 2170
        · exact allRange_spec checkOpFlatPlan 4 2154 16 (by norm_num) opShard9_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 2184
          · exact allRange_spec checkOpFlatPlan 4 2170 14 (by norm_num) opShard9_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 2188
            · exact allRange_spec checkOpFlatPlan 2 2184 4 (by norm_num) opShard9_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 2204
              · exact allRange_spec checkOpFlatPlan 4 2188 16 (by norm_num) opShard9_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 2220
                · exact allRange_spec checkOpFlatPlan 4 2204 16 (by norm_num) opShard9_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 2236
                  · exact allRange_spec checkOpFlatPlan 4 2220 16 (by norm_num) opShard9_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 2252
                    · exact allRange_spec checkOpFlatPlan 4 2236 16 (by norm_num) opShard9_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 2254
                      · exact allRange_spec checkOpFlatPlan 1 2252 2 (by norm_num) opShard9_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 2257
                        · exact allRange_spec checkOpFlatPlan 2 2254 3 (by norm_num) opShard9_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 2258
                          · exact allRange_spec checkOpFlatPlan 1 2257 1 (by norm_num) opShard9_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 2260
                            · exact allRange_spec checkOpFlatPlan 1 2258 2 (by norm_num) opShard9_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 2266
                              · exact allRange_spec checkOpFlatPlan 3 2260 6 (by norm_num) opShard9_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 2275
                                · exact allRange_spec checkOpFlatPlan 4 2266 9 (by norm_num) opShard9_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 2291
                                  · exact allRange_spec checkOpFlatPlan 4 2275 16 (by norm_num) opShard9_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 2307
                                    · exact allRange_spec checkOpFlatPlan 4 2291 16 (by norm_num) opShard9_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 2321
                                      · exact allRange_spec checkOpFlatPlan 4 2307 14 (by norm_num) opShard9_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 2328
                                        · exact allRange_spec checkOpFlatPlan 3 2321 7 (by norm_num) opShard9_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 2344
                                          · exact allRange_spec checkOpFlatPlan 4 2328 16 (by norm_num) opShard9_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 2360
                                            · exact allRange_spec checkOpFlatPlan 4 2344 16 (by norm_num) opShard9_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 2376
                                              · exact allRange_spec checkOpFlatPlan 4 2360 16 (by norm_num) opShard9_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 2388
                                                · exact allRange_spec checkOpFlatPlan 4 2376 12 (by norm_num) opShard9_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 2392
                                                  · exact allRange_spec checkOpFlatPlan 2 2388 4 (by norm_num) opShard9_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 2402
                                                    · exact allRange_spec checkOpFlatPlan 4 2392 10 (by norm_num) opShard9_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 2418
                                                      · exact allRange_spec checkOpFlatPlan 4 2402 16 (by norm_num) opShard9_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 2434
                                                        · exact allRange_spec checkOpFlatPlan 4 2418 16 (by norm_num) opShard9_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 2450
                                                          · exact allRange_spec checkOpFlatPlan 4 2434 16 (by norm_num) opShard9_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 2455
                                                            · exact allRange_spec checkOpFlatPlan 3 2450 5 (by norm_num) opShard9_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 2471
                                                              · exact allRange_spec checkOpFlatPlan 4 2455 16 (by norm_num) opShard9_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 2487
                                                                · exact allRange_spec checkOpFlatPlan 4 2471 16 (by norm_num) opShard9_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 2503
                                                                  · exact allRange_spec checkOpFlatPlan 4 2487 16 (by norm_num) opShard9_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 2519
                                                                    · exact allRange_spec checkOpFlatPlan 4 2503 16 (by norm_num) opShard9_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 2522
                                                                      · exact allRange_spec checkOpFlatPlan 2 2519 3 (by norm_num) opShard9_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 2527
                                                                        · exact allRange_spec checkOpFlatPlan 3 2522 5 (by norm_num) opShard9_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 2539
                                                                          · exact allRange_spec checkOpFlatPlan 4 2527 12 (by norm_num) opShard9_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 2555
                                                                            · exact allRange_spec checkOpFlatPlan 4 2539 16 (by norm_num) opShard9_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 2571
                                                                              · exact allRange_spec checkOpFlatPlan 4 2555 16 (by norm_num) opShard9_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                exact allRange_spec checkOpFlatPlan 4 2571 11 (by norm_num) opShard9_c39 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
