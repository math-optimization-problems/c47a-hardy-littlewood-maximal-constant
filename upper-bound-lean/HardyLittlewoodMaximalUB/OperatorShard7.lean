module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard3


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard7_c0 :
    allRange checkOpFlatPlan 2 1262 2 = true := by decide +kernel
private theorem opShard7_c1 :
    allRange checkOpFlatPlan 2 1264 2 = true := by decide +kernel
private theorem opShard7_c2 :
    allRange checkOpFlatPlan 2 1266 1 = true := by decide +kernel
private theorem opShard7_c3 :
    allRange checkOpFlatPlan 4 1267 5 = true := by decide +kernel
private theorem opShard7_c4 :
    allRange checkOpFlatPlan 4 1272 7 = true := by decide +kernel
private theorem opShard7_c5 :
    allRange checkOpFlatPlan 4 1279 7 = true := by decide +kernel
private theorem opShard7_c6 :
    allRange checkOpFlatPlan 5 1286 12 = true := by decide +kernel
private theorem opShard7_c7 :
    allRange checkOpFlatPlan 5 1298 16 = true := by decide +kernel
private theorem opShard7_c8 :
    allRange checkOpFlatPlan 5 1314 16 = true := by decide +kernel
private theorem opShard7_c9 :
    allRange checkOpFlatPlan 5 1330 9 = true := by decide +kernel
private theorem opShard7_c10 :
    allRange checkOpFlatPlan 4 1339 5 = true := by decide +kernel
private theorem opShard7_c11 :
    allRange checkOpFlatPlan 5 1344 16 = true := by decide +kernel
private theorem opShard7_c12 :
    allRange checkOpFlatPlan 5 1360 16 = true := by decide +kernel
private theorem opShard7_c13 :
    allRange checkOpFlatPlan 5 1376 16 = true := by decide +kernel
private theorem opShard7_c14 :
    allRange checkOpFlatPlan 5 1392 16 = true := by decide +kernel
private theorem opShard7_c15 :
    allRange checkOpFlatPlan 4 1408 5 = true := by decide +kernel
private theorem opShard7_c16 :
    allRange checkOpFlatPlan 4 1413 8 = true := by decide +kernel
private theorem opShard7_c17 :
    allRange checkOpFlatPlan 5 1421 10 = true := by decide +kernel
private theorem opShard7_c18 :
    allRange checkOpFlatPlan 5 1431 16 = true := by decide +kernel
private theorem opShard7_c19 :
    allRange checkOpFlatPlan 5 1447 16 = true := by decide +kernel
private theorem opShard7_c20 :
    allRange checkOpFlatPlan 5 1463 16 = true := by decide +kernel
private theorem opShard7_c21 :
    allRange checkOpFlatPlan 4 1479 6 = true := by decide +kernel
private theorem opShard7_c22 :
    allRange checkOpFlatPlan 2 1485 2 = true := by decide +kernel
private theorem opShard7_c23 :
    allRange checkOpFlatPlan 5 1487 16 = true := by decide +kernel
private theorem opShard7_c24 :
    allRange checkOpFlatPlan 5 1503 16 = true := by decide +kernel
private theorem opShard7_c25 :
    allRange checkOpFlatPlan 5 1519 16 = true := by decide +kernel
private theorem opShard7_c26 :
    allRange checkOpFlatPlan 5 1535 16 = true := by decide +kernel
private theorem opShard7_c27 :
    allRange checkOpFlatPlan 3 1551 4 = true := by decide +kernel
private theorem opShard7_c28 :
    allRange checkOpFlatPlan 2 1555 1 = true := by decide +kernel
private theorem opShard7_c29 :
    allRange checkOpFlatPlan 2 1556 1 = true := by decide +kernel
private theorem opShard7_c30 :
    allRange checkOpFlatPlan 2 1557 1 = true := by decide +kernel
private theorem opShard7_c31 :
    allRange checkOpFlatPlan 2 1558 1 = true := by decide +kernel
private theorem opShard7_c32 :
    allRange checkOpFlatPlan 3 1559 4 = true := by decide +kernel
private theorem opShard7_c33 :
    allRange checkOpFlatPlan 3 1563 4 = true := by decide +kernel
private theorem opShard7_c34 :
    allRange checkOpFlatPlan 4 1567 7 = true := by decide +kernel
private theorem opShard7_c35 :
    allRange checkOpFlatPlan 5 1574 13 = true := by decide +kernel
private theorem opShard7_c36 :
    allRange checkOpFlatPlan 5 1587 16 = true := by decide +kernel
private theorem opShard7_c37 :
    allRange checkOpFlatPlan 5 1603 16 = true := by decide +kernel
private theorem opShard7_c38 :
    allRange checkOpFlatPlan 5 1619 12 = true := by decide +kernel
private theorem opShard7_c39 :
    allRange checkOpFlatPlan 5 1631 16 = true := by decide +kernel
private theorem opShard7_c40 :
    allRange checkOpFlatPlan 5 1647 16 = true := by decide +kernel
private theorem opShard7_c41 :
    allRange checkOpFlatPlan 5 1663 16 = true := by decide +kernel
private theorem opShard7_c42 :
    allRange checkOpFlatPlan 3 1679 4 = true := by decide +kernel

theorem opShard7_valid (idx : Nat) (hlo : 1262 ≤ idx) (hhi : idx < 1683) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 1264
  · exact allRange_spec checkOpFlatPlan 1 1262 2 (by norm_num) opShard7_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 1266
    · exact allRange_spec checkOpFlatPlan 1 1264 2 (by norm_num) opShard7_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 1267
      · exact allRange_spec checkOpFlatPlan 1 1266 1 (by norm_num) opShard7_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 1272
        · exact allRange_spec checkOpFlatPlan 3 1267 5 (by norm_num) opShard7_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 1279
          · exact allRange_spec checkOpFlatPlan 3 1272 7 (by norm_num) opShard7_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 1286
            · exact allRange_spec checkOpFlatPlan 3 1279 7 (by norm_num) opShard7_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 1298
              · exact allRange_spec checkOpFlatPlan 4 1286 12 (by norm_num) opShard7_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 1314
                · exact allRange_spec checkOpFlatPlan 4 1298 16 (by norm_num) opShard7_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 1330
                  · exact allRange_spec checkOpFlatPlan 4 1314 16 (by norm_num) opShard7_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 1339
                    · exact allRange_spec checkOpFlatPlan 4 1330 9 (by norm_num) opShard7_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 1344
                      · exact allRange_spec checkOpFlatPlan 3 1339 5 (by norm_num) opShard7_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 1360
                        · exact allRange_spec checkOpFlatPlan 4 1344 16 (by norm_num) opShard7_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 1376
                          · exact allRange_spec checkOpFlatPlan 4 1360 16 (by norm_num) opShard7_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 1392
                            · exact allRange_spec checkOpFlatPlan 4 1376 16 (by norm_num) opShard7_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 1408
                              · exact allRange_spec checkOpFlatPlan 4 1392 16 (by norm_num) opShard7_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 1413
                                · exact allRange_spec checkOpFlatPlan 3 1408 5 (by norm_num) opShard7_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 1421
                                  · exact allRange_spec checkOpFlatPlan 3 1413 8 (by norm_num) opShard7_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 1431
                                    · exact allRange_spec checkOpFlatPlan 4 1421 10 (by norm_num) opShard7_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 1447
                                      · exact allRange_spec checkOpFlatPlan 4 1431 16 (by norm_num) opShard7_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 1463
                                        · exact allRange_spec checkOpFlatPlan 4 1447 16 (by norm_num) opShard7_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 1479
                                          · exact allRange_spec checkOpFlatPlan 4 1463 16 (by norm_num) opShard7_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 1485
                                            · exact allRange_spec checkOpFlatPlan 3 1479 6 (by norm_num) opShard7_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 1487
                                              · exact allRange_spec checkOpFlatPlan 1 1485 2 (by norm_num) opShard7_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 1503
                                                · exact allRange_spec checkOpFlatPlan 4 1487 16 (by norm_num) opShard7_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 1519
                                                  · exact allRange_spec checkOpFlatPlan 4 1503 16 (by norm_num) opShard7_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 1535
                                                    · exact allRange_spec checkOpFlatPlan 4 1519 16 (by norm_num) opShard7_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 1551
                                                      · exact allRange_spec checkOpFlatPlan 4 1535 16 (by norm_num) opShard7_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 1555
                                                        · exact allRange_spec checkOpFlatPlan 2 1551 4 (by norm_num) opShard7_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 1556
                                                          · exact allRange_spec checkOpFlatPlan 1 1555 1 (by norm_num) opShard7_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 1557
                                                            · exact allRange_spec checkOpFlatPlan 1 1556 1 (by norm_num) opShard7_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 1558
                                                              · exact allRange_spec checkOpFlatPlan 1 1557 1 (by norm_num) opShard7_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 1559
                                                                · exact allRange_spec checkOpFlatPlan 1 1558 1 (by norm_num) opShard7_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 1563
                                                                  · exact allRange_spec checkOpFlatPlan 2 1559 4 (by norm_num) opShard7_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 1567
                                                                    · exact allRange_spec checkOpFlatPlan 2 1563 4 (by norm_num) opShard7_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 1574
                                                                      · exact allRange_spec checkOpFlatPlan 3 1567 7 (by norm_num) opShard7_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 1587
                                                                        · exact allRange_spec checkOpFlatPlan 4 1574 13 (by norm_num) opShard7_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 1603
                                                                          · exact allRange_spec checkOpFlatPlan 4 1587 16 (by norm_num) opShard7_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 1619
                                                                            · exact allRange_spec checkOpFlatPlan 4 1603 16 (by norm_num) opShard7_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 1631
                                                                              · exact allRange_spec checkOpFlatPlan 4 1619 12 (by norm_num) opShard7_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 1647
                                                                                · exact allRange_spec checkOpFlatPlan 4 1631 16 (by norm_num) opShard7_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 1663
                                                                                  · exact allRange_spec checkOpFlatPlan 4 1647 16 (by norm_num) opShard7_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 1679
                                                                                    · exact allRange_spec checkOpFlatPlan 4 1663 16 (by norm_num) opShard7_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      exact allRange_spec checkOpFlatPlan 2 1679 4 (by norm_num) opShard7_c42 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
