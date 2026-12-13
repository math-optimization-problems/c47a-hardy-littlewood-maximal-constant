module

public import HardyLittlewoodMaximal.AtomGridWest
public import HardyLittlewoodMaximal.AtomGridEast


@[expose] public section

namespace C47aHardyLittlewood.Cert

def atomGrid : AtomGrid := ⟨TOT_MASS, westBands ++ eastBands⟩

theorem atomGrid_ok : atomGrid.ok = true := by
  unfold AtomGrid.ok atomGrid
  dsimp only
  rw [Bool.and_eq_true, beq_iff_eq]
  refine ⟨bandsOk_append westBands eastBands westBands_ok eastBands_ok, ?_⟩
  rw [bandsMass_append]
  decide +kernel

end C47aHardyLittlewood.Cert
