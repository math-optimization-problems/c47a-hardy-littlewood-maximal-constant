module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard0


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard4_c0 :
    allRange checkOpFlatPlan 4 384 7 = true := by decide +kernel
private theorem opShard4_c1 :
    allRange checkOpFlatPlan 4 391 7 = true := by decide +kernel
private theorem opShard4_c2 :
    allRange checkOpFlatPlan 4 398 7 = true := by decide +kernel
private theorem opShard4_c3 :
    allRange checkOpFlatPlan 4 405 7 = true := by decide +kernel
private theorem opShard4_c4 :
    allRange checkOpFlatPlan 4 412 5 = true := by decide +kernel
private theorem opShard4_c5 :
    allRange checkOpFlatPlan 2 417 2 = true := by decide +kernel
private theorem opShard4_c6 :
    allRange checkOpFlatPlan 4 419 7 = true := by decide +kernel
private theorem opShard4_c7 :
    allRange checkOpFlatPlan 5 426 16 = true := by decide +kernel
private theorem opShard4_c8 :
    allRange checkOpFlatPlan 5 442 16 = true := by decide +kernel
private theorem opShard4_c9 :
    allRange checkOpFlatPlan 5 458 16 = true := by decide +kernel
private theorem opShard4_c10 :
    allRange checkOpFlatPlan 5 474 16 = true := by decide +kernel
private theorem opShard4_c11 :
    allRange checkOpFlatPlan 4 490 7 = true := by decide +kernel
private theorem opShard4_c12 :
    allRange checkOpFlatPlan 2 497 1 = true := by decide +kernel
private theorem opShard4_c13 :
    allRange checkOpFlatPlan 2 498 1 = true := by decide +kernel
private theorem opShard4_c14 :
    allRange checkOpFlatPlan 2 499 1 = true := by decide +kernel
private theorem opShard4_c15 :
    allRange checkOpFlatPlan 2 500 1 = true := by decide +kernel
private theorem opShard4_c16 :
    allRange checkOpFlatPlan 2 501 1 = true := by decide +kernel
private theorem opShard4_c17 :
    allRange checkOpFlatPlan 2 502 2 = true := by decide +kernel
private theorem opShard4_c18 :
    allRange checkOpFlatPlan 2 504 1 = true := by decide +kernel
private theorem opShard4_c19 :
    allRange checkOpFlatPlan 2 505 2 = true := by decide +kernel
private theorem opShard4_c20 :
    allRange checkOpFlatPlan 2 507 2 = true := by decide +kernel
private theorem opShard4_c21 :
    allRange checkOpFlatPlan 2 509 2 = true := by decide +kernel
private theorem opShard4_c22 :
    allRange checkOpFlatPlan 2 511 2 = true := by decide +kernel
private theorem opShard4_c23 :
    allRange checkOpFlatPlan 2 513 2 = true := by decide +kernel
private theorem opShard4_c24 :
    allRange checkOpFlatPlan 4 515 5 = true := by decide +kernel
private theorem opShard4_c25 :
    allRange checkOpFlatPlan 4 520 7 = true := by decide +kernel
private theorem opShard4_c26 :
    allRange checkOpFlatPlan 4 527 7 = true := by decide +kernel
private theorem opShard4_c27 :
    allRange checkOpFlatPlan 4 534 7 = true := by decide +kernel
private theorem opShard4_c28 :
    allRange checkOpFlatPlan 4 541 7 = true := by decide +kernel
private theorem opShard4_c29 :
    allRange checkOpFlatPlan 4 548 7 = true := by decide +kernel
private theorem opShard4_c30 :
    allRange checkOpFlatPlan 5 555 10 = true := by decide +kernel
private theorem opShard4_c31 :
    allRange checkOpFlatPlan 5 565 10 = true := by decide +kernel
private theorem opShard4_c32 :
    allRange checkOpFlatPlan 5 575 16 = true := by decide +kernel
private theorem opShard4_c33 :
    allRange checkOpFlatPlan 5 591 16 = true := by decide +kernel
private theorem opShard4_c34 :
    allRange checkOpFlatPlan 5 607 16 = true := by decide +kernel
private theorem opShard4_c35 :
    allRange checkOpFlatPlan 5 623 16 = true := by decide +kernel
private theorem opShard4_c36 :
    allRange checkOpFlatPlan 5 639 13 = true := by decide +kernel
private theorem opShard4_c37 :
    allRange checkOpFlatPlan 2 652 2 = true := by decide +kernel
private theorem opShard4_c38 :
    allRange checkOpFlatPlan 2 654 1 = true := by decide +kernel

theorem opShard4_valid (idx : Nat) (hlo : 384 ≤ idx) (hhi : idx < 655) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 391
  · exact allRange_spec checkOpFlatPlan 3 384 7 (by norm_num) opShard4_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 398
    · exact allRange_spec checkOpFlatPlan 3 391 7 (by norm_num) opShard4_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 405
      · exact allRange_spec checkOpFlatPlan 3 398 7 (by norm_num) opShard4_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 412
        · exact allRange_spec checkOpFlatPlan 3 405 7 (by norm_num) opShard4_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 417
          · exact allRange_spec checkOpFlatPlan 3 412 5 (by norm_num) opShard4_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 419
            · exact allRange_spec checkOpFlatPlan 1 417 2 (by norm_num) opShard4_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 426
              · exact allRange_spec checkOpFlatPlan 3 419 7 (by norm_num) opShard4_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 442
                · exact allRange_spec checkOpFlatPlan 4 426 16 (by norm_num) opShard4_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 458
                  · exact allRange_spec checkOpFlatPlan 4 442 16 (by norm_num) opShard4_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 474
                    · exact allRange_spec checkOpFlatPlan 4 458 16 (by norm_num) opShard4_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 490
                      · exact allRange_spec checkOpFlatPlan 4 474 16 (by norm_num) opShard4_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 497
                        · exact allRange_spec checkOpFlatPlan 3 490 7 (by norm_num) opShard4_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 498
                          · exact allRange_spec checkOpFlatPlan 1 497 1 (by norm_num) opShard4_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 499
                            · exact allRange_spec checkOpFlatPlan 1 498 1 (by norm_num) opShard4_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 500
                              · exact allRange_spec checkOpFlatPlan 1 499 1 (by norm_num) opShard4_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 501
                                · exact allRange_spec checkOpFlatPlan 1 500 1 (by norm_num) opShard4_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 502
                                  · exact allRange_spec checkOpFlatPlan 1 501 1 (by norm_num) opShard4_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 504
                                    · exact allRange_spec checkOpFlatPlan 1 502 2 (by norm_num) opShard4_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 505
                                      · exact allRange_spec checkOpFlatPlan 1 504 1 (by norm_num) opShard4_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 507
                                        · exact allRange_spec checkOpFlatPlan 1 505 2 (by norm_num) opShard4_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 509
                                          · exact allRange_spec checkOpFlatPlan 1 507 2 (by norm_num) opShard4_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 511
                                            · exact allRange_spec checkOpFlatPlan 1 509 2 (by norm_num) opShard4_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 513
                                              · exact allRange_spec checkOpFlatPlan 1 511 2 (by norm_num) opShard4_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 515
                                                · exact allRange_spec checkOpFlatPlan 1 513 2 (by norm_num) opShard4_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 520
                                                  · exact allRange_spec checkOpFlatPlan 3 515 5 (by norm_num) opShard4_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 527
                                                    · exact allRange_spec checkOpFlatPlan 3 520 7 (by norm_num) opShard4_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 534
                                                      · exact allRange_spec checkOpFlatPlan 3 527 7 (by norm_num) opShard4_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 541
                                                        · exact allRange_spec checkOpFlatPlan 3 534 7 (by norm_num) opShard4_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 548
                                                          · exact allRange_spec checkOpFlatPlan 3 541 7 (by norm_num) opShard4_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 555
                                                            · exact allRange_spec checkOpFlatPlan 3 548 7 (by norm_num) opShard4_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 565
                                                              · exact allRange_spec checkOpFlatPlan 4 555 10 (by norm_num) opShard4_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 575
                                                                · exact allRange_spec checkOpFlatPlan 4 565 10 (by norm_num) opShard4_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 591
                                                                  · exact allRange_spec checkOpFlatPlan 4 575 16 (by norm_num) opShard4_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 607
                                                                    · exact allRange_spec checkOpFlatPlan 4 591 16 (by norm_num) opShard4_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 623
                                                                      · exact allRange_spec checkOpFlatPlan 4 607 16 (by norm_num) opShard4_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 639
                                                                        · exact allRange_spec checkOpFlatPlan 4 623 16 (by norm_num) opShard4_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 652
                                                                          · exact allRange_spec checkOpFlatPlan 4 639 13 (by norm_num) opShard4_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 654
                                                                            · exact allRange_spec checkOpFlatPlan 1 652 2 (by norm_num) opShard4_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              exact allRange_spec checkOpFlatPlan 1 654 1 (by norm_num) opShard4_c38 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
