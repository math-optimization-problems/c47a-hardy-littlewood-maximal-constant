module

public import HardyLittlewoodMaximalUB.OperatorExactCore
import HardyLittlewoodMaximalUB.OperatorExactTable3


@[expose] public section

namespace C47aHardyLittlewoodUB

def exactGrp_7_0 : List (ℤ × Cubic4) :=
  [(34, (997034221037792960, 8162350476698118, -270983501896090, 1716340575696)), (35, (1484885206741493954, 6710264050102917, -324322672418876, 3198983064933)), (36, (2038057409171176210, 3912844070590373, -376672320907490, 6170574303797)), (37, (2667324150031642636, -522944964402038, -545406296650552, 25965983156924))]

private theorem exactGrp_7_0_ok :
    checkExactGroup 329 3 128 exactGrp_7_0 = true := by decide +kernel

def exactGrp_7_1 : List (ℤ × Cubic4) :=
  [(34, (1012284513202195483, 7089774596869659, -267827387732865, -393181978729)), (35, (1497027888684205942, 5438112234057740, -315175894442718, 253445397054)), (36, (2044416214675024240, 2460300440709272, -354221274595396, 1941502233084)), (37, (2664271566697006236, -2461466504045089, -439528756027310, 11739685575641))]

private theorem exactGrp_7_1_ok :
    checkExactGroup 330 3 128 exactGrp_7_1 = true := by decide +kernel

def exactGrp_7_2 : List (ℤ × Cubic4) :=
  [(12, (25898216533167143831, 166214973067670525, 855988006868287, -55440698421985)), (13, (22318782378866161794, 57448865174515315, 496903519761438, 29643950907345)), (14, (20469401416975915729, 58189034757355214, -193326320928869, 6077779894790)), (15, (19098286773589137033, 57355255390468684, -210908297678491, 3466554010762))]

private theorem exactGrp_7_2_ok :
    checkExactGroup 134 4 150 exactGrp_7_2 = true := by decide +kernel

def exactGrp_7_3 : List (ℤ × Cubic4) :=
  [(12, (26233568899031850957, 168858497614551832, 435648895101155, -86003226454358)), (13, (22435895724060181787, 59775151581880370, 663101449885261, 25882417356398)), (14, (20585049893980090600, 57480008008505482, -162449345903762, 4233429809110)), (15, (19212178373026375507, 56548839480044155, -192140432041563, 2805877336261))]

private theorem exactGrp_7_3_ok :
    checkExactGroup 135 4 150 exactGrp_7_3 = true := by decide +kernel

def exactGrp_7_4 : List (ℤ × Cubic4) :=
  [(7, (-70253253069715365983, 228165891983163050, -104994397458897, -3089097450730)), (8, (-67911401100552681968, 212773756829921436, 161159096317084, -2072244190670)), (9, (-65053655574304024843, 191556992538765548, 1699299485884043, -31838250317736)), (10, (-60913752384543253689, 79504086431925254, 2162269993688895, 70741997372738))]

private theorem exactGrp_7_4_ok :
    checkExactGroup 216 4 155 exactGrp_7_4 = true := by decide +kernel

def exactGrp_7_5 : List (ℤ × Cubic4) :=
  [(7, (-69797379744381907190, 227688006019510893, -134164152504642, -6653338659361)), (8, (-67485241737237002219, 213364825396767334, 130002656407041, -8303154697054)), (9, (-64664018494232190576, 197933770594952896, 1479649101609556, -41495252527532)), (10, (-60745612796711187663, 88830022090682878, 2456188193748573, 28655516569328))]

private theorem exactGrp_7_5_ok :
    checkExactGroup 217 4 155 exactGrp_7_5 = true := by decide +kernel

def exactGrp_7_6 : List (ℤ × Cubic4) :=
  [(9, (-54209118642317250208, 155346784304340988, 163583985159224, -3622651000648)), (10, (-52485888970128312488, 152553680866145439, 490091035259472, -7648518046849)), (11, (-50904095978488305406, 153361543844374531, 1566293436420096, -28493242194749)), (12, (-49097619822394812176, 153967139221061318, 2906554198091698, -18340177705784))]

private theorem exactGrp_7_6_ok :
    checkExactGroup 248 4 153 exactGrp_7_6 = true := by decide +kernel

def exactGrp_7_7 : List (ℤ × Cubic4) :=
  [(9, (-53897805286889472354, 155947079112991094, 134319461340156, -6149811058922)), (10, (-52178892394752318839, 154403400913553895, 430822782837321, -12126163512451)), (11, (-50591353652552873812, 159252415221464028, 1373608146150334, -35825196701366)), (12, (-48778261360980104793, 165262092213656843, 2713551162944417, -45432933293239))]

private theorem exactGrp_7_7_ok :
    checkExactGroup 249 4 153 exactGrp_7_7 = true := by decide +kernel

def lookupExactS7 (n aNum : ℤ) (dw : Nat) : Option Cubic4 :=
  if aNum == 329 && dw == 3 then lookupExactList n exactGrp_7_0
  else if aNum == 330 && dw == 3 then lookupExactList n exactGrp_7_1
  else if aNum == 134 && dw == 4 then lookupExactList n exactGrp_7_2
  else if aNum == 135 && dw == 4 then lookupExactList n exactGrp_7_3
  else if aNum == 216 && dw == 4 then lookupExactList n exactGrp_7_4
  else if aNum == 217 && dw == 4 then lookupExactList n exactGrp_7_5
  else if aNum == 248 && dw == 4 then lookupExactList n exactGrp_7_6
  else if aNum == 249 && dw == 4 then lookupExactList n exactGrp_7_7
  else none

lemma lookupExactS7_sound {n aNum : ℤ} {dw : Nat} {c : Cubic4}
    (h : lookupExactS7 n aNum dw = some c) : exactConv n aNum dw = c := by
  unfold lookupExactS7 at h
  by_cases h0 : (aNum == 329 && dw == 3) = true
  · simp only [h0, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    exact lookupExactGroup_sound exactGrp_7_0_ok h
  · simp only [h0] at h
    by_cases h1 : (aNum == 330 && dw == 3) = true
    · simp only [h1, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact lookupExactGroup_sound exactGrp_7_1_ok h
    · simp only [h1] at h
      by_cases h2 : (aNum == 134 && dw == 4) = true
      · simp only [h2, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact lookupExactGroup_sound exactGrp_7_2_ok h
      · simp only [h2] at h
        by_cases h3 : (aNum == 135 && dw == 4) = true
        · simp only [h3, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          rcases h3 with ⟨rfl, rfl⟩
          exact lookupExactGroup_sound exactGrp_7_3_ok h
        · simp only [h3] at h
          by_cases h4 : (aNum == 216 && dw == 4) = true
          · simp only [h4, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h4
            rcases h4 with ⟨rfl, rfl⟩
            exact lookupExactGroup_sound exactGrp_7_4_ok h
          · simp only [h4] at h
            by_cases h5 : (aNum == 217 && dw == 4) = true
            · simp only [h5, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h5
              rcases h5 with ⟨rfl, rfl⟩
              exact lookupExactGroup_sound exactGrp_7_5_ok h
            · simp only [h5] at h
              by_cases h6 : (aNum == 248 && dw == 4) = true
              · simp only [h6, ↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at h6
                rcases h6 with ⟨rfl, rfl⟩
                exact lookupExactGroup_sound exactGrp_7_6_ok h
              · simp only [h6] at h
                by_cases h7 : (aNum == 249 && dw == 4) = true
                · simp only [h7, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, beq_iff_eq] at h7
                  rcases h7 with ⟨rfl, rfl⟩
                  exact lookupExactGroup_sound exactGrp_7_7_ok h
                · simp only [h7] at h
                  cases h

end C47aHardyLittlewoodUB
