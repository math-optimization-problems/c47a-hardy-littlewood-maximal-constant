module

public import HardyLittlewoodMaximalUB.OperatorFarLookup
import HardyLittlewoodMaximalUB.OperatorShard9


@[expose] public section

namespace C47aHardyLittlewoodUB

private theorem opShard13_c0 :
    allRange checkOpFlatPlan 5 4375 16 = true := by decide +kernel
private theorem opShard13_c1 :
    allRange checkOpFlatPlan 2 4391 2 = true := by decide +kernel
private theorem opShard13_c2 :
    allRange checkOpFlatPlan 3 4393 3 = true := by decide +kernel
private theorem opShard13_c3 :
    allRange checkOpFlatPlan 5 4396 16 = true := by decide +kernel
private theorem opShard13_c4 :
    allRange checkOpFlatPlan 5 4412 16 = true := by decide +kernel
private theorem opShard13_c5 :
    allRange checkOpFlatPlan 5 4428 16 = true := by decide +kernel
private theorem opShard13_c6 :
    allRange checkOpFlatPlan 5 4444 14 = true := by decide +kernel
private theorem opShard13_c7 :
    allRange checkOpFlatPlan 3 4458 3 = true := by decide +kernel
private theorem opShard13_c8 :
    allRange checkOpFlatPlan 5 4461 10 = true := by decide +kernel
private theorem opShard13_c9 :
    allRange checkOpFlatPlan 5 4471 15 = true := by decide +kernel
private theorem opShard13_c10 :
    allRange checkOpFlatPlan 3 4486 3 = true := by decide +kernel
private theorem opShard13_c11 :
    allRange checkOpFlatPlan 2 4489 2 = true := by decide +kernel
private theorem opShard13_c12 :
    allRange checkOpFlatPlan 5 4491 16 = true := by decide +kernel
private theorem opShard13_c13 :
    allRange checkOpFlatPlan 5 4507 16 = true := by decide +kernel
private theorem opShard13_c14 :
    allRange checkOpFlatPlan 5 4523 16 = true := by decide +kernel
private theorem opShard13_c15 :
    allRange checkOpFlatPlan 5 4539 15 = true := by decide +kernel
private theorem opShard13_c16 :
    allRange checkOpFlatPlan 2 4554 2 = true := by decide +kernel
private theorem opShard13_c17 :
    allRange checkOpFlatPlan 2 4556 1 = true := by decide +kernel
private theorem opShard13_c18 :
    allRange checkOpFlatPlan 3 4557 3 = true := by decide +kernel
private theorem opShard13_c19 :
    allRange checkOpFlatPlan 4 4560 8 = true := by decide +kernel
private theorem opShard13_c20 :
    allRange checkOpFlatPlan 5 4568 13 = true := by decide +kernel
private theorem opShard13_c21 :
    allRange checkOpFlatPlan 2 4581 2 = true := by decide +kernel
private theorem opShard13_c22 :
    allRange checkOpFlatPlan 3 4583 3 = true := by decide +kernel
private theorem opShard13_c23 :
    allRange checkOpFlatPlan 5 4586 16 = true := by decide +kernel
private theorem opShard13_c24 :
    allRange checkOpFlatPlan 5 4602 16 = true := by decide +kernel
private theorem opShard13_c25 :
    allRange checkOpFlatPlan 5 4618 16 = true := by decide +kernel
private theorem opShard13_c26 :
    allRange checkOpFlatPlan 5 4634 14 = true := by decide +kernel
private theorem opShard13_c27 :
    allRange checkOpFlatPlan 2 4648 2 = true := by decide +kernel
private theorem opShard13_c28 :
    allRange checkOpFlatPlan 3 4650 3 = true := by decide +kernel
private theorem opShard13_c29 :
    allRange checkOpFlatPlan 5 4653 10 = true := by decide +kernel
private theorem opShard13_c30 :
    allRange checkOpFlatPlan 5 4663 11 = true := by decide +kernel
private theorem opShard13_c31 :
    allRange checkOpFlatPlan 2 4674 2 = true := by decide +kernel
private theorem opShard13_c32 :
    allRange checkOpFlatPlan 5 4676 16 = true := by decide +kernel
private theorem opShard13_c33 :
    allRange checkOpFlatPlan 5 4692 16 = true := by decide +kernel
private theorem opShard13_c34 :
    allRange checkOpFlatPlan 5 4708 16 = true := by decide +kernel
private theorem opShard13_c35 :
    allRange checkOpFlatPlan 5 4724 16 = true := by decide +kernel
private theorem opShard13_c36 :
    allRange checkOpFlatPlan 2 4740 2 = true := by decide +kernel
private theorem opShard13_c37 :
    allRange checkOpFlatPlan 2 4742 2 = true := by decide +kernel
private theorem opShard13_c38 :
    allRange checkOpFlatPlan 4 4744 8 = true := by decide +kernel
private theorem opShard13_c39 :
    allRange checkOpFlatPlan 5 4752 12 = true := by decide +kernel
private theorem opShard13_c40 :
    allRange checkOpFlatPlan 5 4764 13 = true := by decide +kernel
private theorem opShard13_c41 :
    allRange checkOpFlatPlan 5 4777 16 = true := by decide +kernel
private theorem opShard13_c42 :
    allRange checkOpFlatPlan 5 4793 16 = true := by decide +kernel
private theorem opShard13_c43 :
    allRange checkOpFlatPlan 5 4809 16 = true := by decide +kernel
private theorem opShard13_c44 :
    allRange checkOpFlatPlan 4 4825 6 = true := by decide +kernel
private theorem opShard13_c45 :
    allRange checkOpFlatPlan 2 4831 2 = true := by decide +kernel

theorem opShard13_valid (idx : Nat) (hlo : 4375 ≤ idx) (hhi : idx < 4833) :
    checkOpFlatPlan idx = true := by
  by_cases h0 : idx < 4391
  · exact allRange_spec checkOpFlatPlan 4 4375 16 (by norm_num) opShard13_c0 idx (by omega) (by omega)
  ·
    by_cases h1 : idx < 4393
    · exact allRange_spec checkOpFlatPlan 1 4391 2 (by norm_num) opShard13_c1 idx (by omega) (by omega)
    ·
      by_cases h2 : idx < 4396
      · exact allRange_spec checkOpFlatPlan 2 4393 3 (by norm_num) opShard13_c2 idx (by omega) (by omega)
      ·
        by_cases h3 : idx < 4412
        · exact allRange_spec checkOpFlatPlan 4 4396 16 (by norm_num) opShard13_c3 idx (by omega) (by omega)
        ·
          by_cases h4 : idx < 4428
          · exact allRange_spec checkOpFlatPlan 4 4412 16 (by norm_num) opShard13_c4 idx (by omega) (by omega)
          ·
            by_cases h5 : idx < 4444
            · exact allRange_spec checkOpFlatPlan 4 4428 16 (by norm_num) opShard13_c5 idx (by omega) (by omega)
            ·
              by_cases h6 : idx < 4458
              · exact allRange_spec checkOpFlatPlan 4 4444 14 (by norm_num) opShard13_c6 idx (by omega) (by omega)
              ·
                by_cases h7 : idx < 4461
                · exact allRange_spec checkOpFlatPlan 2 4458 3 (by norm_num) opShard13_c7 idx (by omega) (by omega)
                ·
                  by_cases h8 : idx < 4471
                  · exact allRange_spec checkOpFlatPlan 4 4461 10 (by norm_num) opShard13_c8 idx (by omega) (by omega)
                  ·
                    by_cases h9 : idx < 4486
                    · exact allRange_spec checkOpFlatPlan 4 4471 15 (by norm_num) opShard13_c9 idx (by omega) (by omega)
                    ·
                      by_cases h10 : idx < 4489
                      · exact allRange_spec checkOpFlatPlan 2 4486 3 (by norm_num) opShard13_c10 idx (by omega) (by omega)
                      ·
                        by_cases h11 : idx < 4491
                        · exact allRange_spec checkOpFlatPlan 1 4489 2 (by norm_num) opShard13_c11 idx (by omega) (by omega)
                        ·
                          by_cases h12 : idx < 4507
                          · exact allRange_spec checkOpFlatPlan 4 4491 16 (by norm_num) opShard13_c12 idx (by omega) (by omega)
                          ·
                            by_cases h13 : idx < 4523
                            · exact allRange_spec checkOpFlatPlan 4 4507 16 (by norm_num) opShard13_c13 idx (by omega) (by omega)
                            ·
                              by_cases h14 : idx < 4539
                              · exact allRange_spec checkOpFlatPlan 4 4523 16 (by norm_num) opShard13_c14 idx (by omega) (by omega)
                              ·
                                by_cases h15 : idx < 4554
                                · exact allRange_spec checkOpFlatPlan 4 4539 15 (by norm_num) opShard13_c15 idx (by omega) (by omega)
                                ·
                                  by_cases h16 : idx < 4556
                                  · exact allRange_spec checkOpFlatPlan 1 4554 2 (by norm_num) opShard13_c16 idx (by omega) (by omega)
                                  ·
                                    by_cases h17 : idx < 4557
                                    · exact allRange_spec checkOpFlatPlan 1 4556 1 (by norm_num) opShard13_c17 idx (by omega) (by omega)
                                    ·
                                      by_cases h18 : idx < 4560
                                      · exact allRange_spec checkOpFlatPlan 2 4557 3 (by norm_num) opShard13_c18 idx (by omega) (by omega)
                                      ·
                                        by_cases h19 : idx < 4568
                                        · exact allRange_spec checkOpFlatPlan 3 4560 8 (by norm_num) opShard13_c19 idx (by omega) (by omega)
                                        ·
                                          by_cases h20 : idx < 4581
                                          · exact allRange_spec checkOpFlatPlan 4 4568 13 (by norm_num) opShard13_c20 idx (by omega) (by omega)
                                          ·
                                            by_cases h21 : idx < 4583
                                            · exact allRange_spec checkOpFlatPlan 1 4581 2 (by norm_num) opShard13_c21 idx (by omega) (by omega)
                                            ·
                                              by_cases h22 : idx < 4586
                                              · exact allRange_spec checkOpFlatPlan 2 4583 3 (by norm_num) opShard13_c22 idx (by omega) (by omega)
                                              ·
                                                by_cases h23 : idx < 4602
                                                · exact allRange_spec checkOpFlatPlan 4 4586 16 (by norm_num) opShard13_c23 idx (by omega) (by omega)
                                                ·
                                                  by_cases h24 : idx < 4618
                                                  · exact allRange_spec checkOpFlatPlan 4 4602 16 (by norm_num) opShard13_c24 idx (by omega) (by omega)
                                                  ·
                                                    by_cases h25 : idx < 4634
                                                    · exact allRange_spec checkOpFlatPlan 4 4618 16 (by norm_num) opShard13_c25 idx (by omega) (by omega)
                                                    ·
                                                      by_cases h26 : idx < 4648
                                                      · exact allRange_spec checkOpFlatPlan 4 4634 14 (by norm_num) opShard13_c26 idx (by omega) (by omega)
                                                      ·
                                                        by_cases h27 : idx < 4650
                                                        · exact allRange_spec checkOpFlatPlan 1 4648 2 (by norm_num) opShard13_c27 idx (by omega) (by omega)
                                                        ·
                                                          by_cases h28 : idx < 4653
                                                          · exact allRange_spec checkOpFlatPlan 2 4650 3 (by norm_num) opShard13_c28 idx (by omega) (by omega)
                                                          ·
                                                            by_cases h29 : idx < 4663
                                                            · exact allRange_spec checkOpFlatPlan 4 4653 10 (by norm_num) opShard13_c29 idx (by omega) (by omega)
                                                            ·
                                                              by_cases h30 : idx < 4674
                                                              · exact allRange_spec checkOpFlatPlan 4 4663 11 (by norm_num) opShard13_c30 idx (by omega) (by omega)
                                                              ·
                                                                by_cases h31 : idx < 4676
                                                                · exact allRange_spec checkOpFlatPlan 1 4674 2 (by norm_num) opShard13_c31 idx (by omega) (by omega)
                                                                ·
                                                                  by_cases h32 : idx < 4692
                                                                  · exact allRange_spec checkOpFlatPlan 4 4676 16 (by norm_num) opShard13_c32 idx (by omega) (by omega)
                                                                  ·
                                                                    by_cases h33 : idx < 4708
                                                                    · exact allRange_spec checkOpFlatPlan 4 4692 16 (by norm_num) opShard13_c33 idx (by omega) (by omega)
                                                                    ·
                                                                      by_cases h34 : idx < 4724
                                                                      · exact allRange_spec checkOpFlatPlan 4 4708 16 (by norm_num) opShard13_c34 idx (by omega) (by omega)
                                                                      ·
                                                                        by_cases h35 : idx < 4740
                                                                        · exact allRange_spec checkOpFlatPlan 4 4724 16 (by norm_num) opShard13_c35 idx (by omega) (by omega)
                                                                        ·
                                                                          by_cases h36 : idx < 4742
                                                                          · exact allRange_spec checkOpFlatPlan 1 4740 2 (by norm_num) opShard13_c36 idx (by omega) (by omega)
                                                                          ·
                                                                            by_cases h37 : idx < 4744
                                                                            · exact allRange_spec checkOpFlatPlan 1 4742 2 (by norm_num) opShard13_c37 idx (by omega) (by omega)
                                                                            ·
                                                                              by_cases h38 : idx < 4752
                                                                              · exact allRange_spec checkOpFlatPlan 3 4744 8 (by norm_num) opShard13_c38 idx (by omega) (by omega)
                                                                              ·
                                                                                by_cases h39 : idx < 4764
                                                                                · exact allRange_spec checkOpFlatPlan 4 4752 12 (by norm_num) opShard13_c39 idx (by omega) (by omega)
                                                                                ·
                                                                                  by_cases h40 : idx < 4777
                                                                                  · exact allRange_spec checkOpFlatPlan 4 4764 13 (by norm_num) opShard13_c40 idx (by omega) (by omega)
                                                                                  ·
                                                                                    by_cases h41 : idx < 4793
                                                                                    · exact allRange_spec checkOpFlatPlan 4 4777 16 (by norm_num) opShard13_c41 idx (by omega) (by omega)
                                                                                    ·
                                                                                      by_cases h42 : idx < 4809
                                                                                      · exact allRange_spec checkOpFlatPlan 4 4793 16 (by norm_num) opShard13_c42 idx (by omega) (by omega)
                                                                                      ·
                                                                                        by_cases h43 : idx < 4825
                                                                                        · exact allRange_spec checkOpFlatPlan 4 4809 16 (by norm_num) opShard13_c43 idx (by omega) (by omega)
                                                                                        ·
                                                                                          by_cases h44 : idx < 4831
                                                                                          · exact allRange_spec checkOpFlatPlan 3 4825 6 (by norm_num) opShard13_c44 idx (by omega) (by omega)
                                                                                          ·
                                                                                            exact allRange_spec checkOpFlatPlan 1 4831 2 (by norm_num) opShard13_c45 idx (by omega) (by omega)

end C47aHardyLittlewoodUB
