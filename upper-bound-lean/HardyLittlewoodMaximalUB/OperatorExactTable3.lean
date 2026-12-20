module

public import HardyLittlewoodMaximalUB.OperatorExactCore
import HardyLittlewoodMaximalUB.OperatorFarTable2_15


@[expose] public section

namespace C47aHardyLittlewoodUB

def exactGrp_3_0 : List (ℤ × Cubic4) :=
  [(15, (19599362685577348757, 108329692604835952, -614192086453701, 5295945666018)), (16, (17854281686499419338, 88004736845005250, -735575800206286, 11729957446506)), (17, (16291022931579366681, 74643107990749899, -770033431502129, 5897514703335)), (18, (14786910202468339486, 61398702329783451, -710143129744786, 6178962643465)), (19, (13438016341233126536, 51384215305562834, -640835315681586, 4426402857692)), (20, (12259079117735427185, 43050085380473095, -564489517834993, 4146833416613))]

private theorem exactGrp_3_0_ok :
    checkExactGroup 69 3 147 exactGrp_3_0 = true := by decide +kernel

def exactGrp_3_1 : List (ℤ × Cubic4) :=
  [(14, (23702724403675608402, 144124254291013310, 3246884032334824, -33163426528532)), (15, (22079116190758313718, 88217518106074089, 805333167481932, 60190931402685)), (16, (19699644120245850890, 50624090552872510, -569806000143144, 13703086124624)), (17, (17747610941904127878, 36752266469155024, -667191424155830, 3389664214466)), (18, (15940360485799680886, 26289756407577692, -655410009528662, 2645655727672)), (19, (14366664865729356195, 19294487823016314, -590025829560579, 3065468096730)), (20, (13022929871580960138, 15099306102690611, -514030579716120, 2731434985381))]

private theorem exactGrp_3_1_ok :
    checkExactGroup 82 3 148 exactGrp_3_1 = true := by decide +kernel

def exactGrp_3_2 : List (ℤ × Cubic4) :=
  [(14, (24003368502523107617, 156083086351480335, 2577343810037739, -199618614250151)), (15, (22259149455039451665, 92011077725086089, 1099768316566569, 38912656198563)), (16, (19798671703398922110, 48434709500300774, -522491844101224, 2394172115386)), (17, (17818449024733505152, 34088819095115166, -662554578868420, -1755562529160)), (18, (15990325215739847243, 23678986658057747, -649258404654301, -507146586597)), (19, (14402909688156443373, 16958092368219847, -578236660588203, 965897672153)), (20, (13051089216841023045, 13067641059641607, -502497679177477, 1199532479907))]

private theorem exactGrp_3_2_ok :
    checkExactGroup 83 3 148 exactGrp_3_2 = true := by decide +kernel

def exactGrp_3_3 : List (ℤ × Cubic4) :=
  [(15, (23733024596875433755, 119189996186406890, 2444705078133253, 70982173074994)), (16, (20297859687561127833, 18758843450600494, -695770375526013, 12942154255828)), (17, (18118808044038646856, 6456724595705416, -772263937726152, 11876934440540)), (18, (16169555797331909563, 704427257273473, -688880962734217, 7833937234423)), (19, (14517026756963565297, -1155821078202189, -577957302572889, 3715718875079))]

private theorem exactGrp_3_3_ok :
    checkExactGroup 90 3 147 exactGrp_3_3 = true := by decide +kernel

def exactGrp_3_4 : List (ℤ × Cubic4) :=
  [(15, (23981556600658976794, 129539467789546363, 2741483309920608, 28335863727947)), (16, (20332599192459308309, 15970625141561864, -710980648610647, -18116153969936)), (17, (18128683045030564291, 3439427260992151, -740089622361539, -853484075625)), (18, (16168249015791501681, -1993259123359613, -661628530319633, 1468778302803)), (19, (14512421297593024346, -3441503761430362, -565609803124142, 497249641638))]

private theorem exactGrp_3_4_ok :
    checkExactGroup 91 3 147 exactGrp_3_4 = true := by decide +kernel

def exactGrp_3_5 : List (ℤ × Cubic4) :=
  [(16, (20038427275626155753, -70745336542755754, 400636592171699, 238429617744394)), (17, (17926022216430005349, -37030384952800236, -706839193181519, 42677742216292)), (18, (15967566646509358071, -28277025794797874, -522855828836703, 26695436907248)), (19, (14329943744417695757, -23439657538346748, -476818323165143, 15927043659982)), (20, (12970911820071363281, -18334711610910404, -380529394238179, 9036597751852))]

private theorem exactGrp_3_5_ok :
    checkExactGroup 98 3 146 exactGrp_3_5 = true := by decide +kernel

def exactGrp_3_6 : List (ℤ × Cubic4) :=
  [(16, (19900216088562904273, -66684110105088599, 1581316073138279, 160509441990961)), (17, (17849385313074417735, -39502558259076547, -549963107248171, 10238128010815)), (18, (15909098332954736577, -30108157353731440, -397229437613471, 15800518596424)), (19, (14281266765847452430, -25184910908084916, -397600800891352, 10880314440772)), (20, (12932784724131824055, -19761251263176367, -333501869847155, 6857892360565))]

private theorem exactGrp_3_6_ok :
    checkExactGroup 99 3 146 exactGrp_3_6 = true := by decide +kernel

def exactGrp_3_7 : List (ℤ × Cubic4) :=
  [(7, (-69115786766050136529, 453282386932328131, -867480719621671, -104077847869477)), (8, (-66844298775221244547, 427655632172787115, 49717756766175, -149477297701817)), (9, (-64058146704336341945, 411089716583576048, 4113388444373867, -476462618794980)), (10, (-60456655358210329586, 207720336323341548, 9889817612287588, -187946009641154))]

private theorem exactGrp_3_7_ok :
    checkExactGroup 109 3 155 exactGrp_3_7 = true := by decide +kernel

def lookupExactS3 (n aNum : ℤ) (dw : Nat) : Option Cubic4 :=
  if aNum == 69 && dw == 3 then lookupExactList n exactGrp_3_0
  else if aNum == 82 && dw == 3 then lookupExactList n exactGrp_3_1
  else if aNum == 83 && dw == 3 then lookupExactList n exactGrp_3_2
  else if aNum == 90 && dw == 3 then lookupExactList n exactGrp_3_3
  else if aNum == 91 && dw == 3 then lookupExactList n exactGrp_3_4
  else if aNum == 98 && dw == 3 then lookupExactList n exactGrp_3_5
  else if aNum == 99 && dw == 3 then lookupExactList n exactGrp_3_6
  else if aNum == 109 && dw == 3 then lookupExactList n exactGrp_3_7
  else none

lemma lookupExactS3_sound {n aNum : ℤ} {dw : Nat} {c : Cubic4}
    (h : lookupExactS3 n aNum dw = some c) : exactConv n aNum dw = c := by
  unfold lookupExactS3 at h
  by_cases h0 : (aNum == 69 && dw == 3) = true
  · simp only [h0, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    exact lookupExactGroup_sound exactGrp_3_0_ok h
  · simp only [h0] at h
    by_cases h1 : (aNum == 82 && dw == 3) = true
    · simp only [h1, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact lookupExactGroup_sound exactGrp_3_1_ok h
    · simp only [h1] at h
      by_cases h2 : (aNum == 83 && dw == 3) = true
      · simp only [h2, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact lookupExactGroup_sound exactGrp_3_2_ok h
      · simp only [h2] at h
        by_cases h3 : (aNum == 90 && dw == 3) = true
        · simp only [h3, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          rcases h3 with ⟨rfl, rfl⟩
          exact lookupExactGroup_sound exactGrp_3_3_ok h
        · simp only [h3] at h
          by_cases h4 : (aNum == 91 && dw == 3) = true
          · simp only [h4, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h4
            rcases h4 with ⟨rfl, rfl⟩
            exact lookupExactGroup_sound exactGrp_3_4_ok h
          · simp only [h4] at h
            by_cases h5 : (aNum == 98 && dw == 3) = true
            · simp only [h5, ↓reduceIte] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h5
              rcases h5 with ⟨rfl, rfl⟩
              exact lookupExactGroup_sound exactGrp_3_5_ok h
            · simp only [h5] at h
              by_cases h6 : (aNum == 99 && dw == 3) = true
              · simp only [h6, ↓reduceIte] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at h6
                rcases h6 with ⟨rfl, rfl⟩
                exact lookupExactGroup_sound exactGrp_3_6_ok h
              · simp only [h6] at h
                by_cases h7 : (aNum == 109 && dw == 3) = true
                · simp only [h7, ↓reduceIte] at h
                  simp only [Bool.and_eq_true, beq_iff_eq] at h7
                  rcases h7 with ⟨rfl, rfl⟩
                  exact lookupExactGroup_sound exactGrp_3_7_ok h
                · simp only [h7] at h
                  cases h

end C47aHardyLittlewoodUB
