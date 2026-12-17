import SubadditiveProphet.Refined.ThreeDateCertificate

namespace SubadditiveProphet.Refined.ThreeDateCertificate

set_option maxRecDepth 50000
set_option maxHeartbeats 0


private theorem checkedRows0 : (List.range' 0 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows4 : (List.range' 4 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows8 : (List.range' 8 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows12 : (List.range' 12 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows16 : (List.range' 16 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows20 : (List.range' 20 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows24 : (List.range' 24 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows28 : (List.range' 28 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows32 : (List.range' 32 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows36 : (List.range' 36 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows40 : (List.range' 40 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows44 : (List.range' 44 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows48 : (List.range' 48 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows52 : (List.range' 52 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows56 : (List.range' 56 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows60 : (List.range' 60 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows64 : (List.range' 64 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows68 : (List.range' 68 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows72 : (List.range' 72 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows76 : (List.range' 76 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows80 : (List.range' 80 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows84 : (List.range' 84 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows88 : (List.range' 88 4).all sectionCheck = true := by
  decide +kernel

private theorem checkedRows92 : (List.range' 92 4).all sectionCheck = true := by
  decide +kernel

private theorem rowsChecked (i : ℕ) (hi : i < bins) : sectionCheck i = true := by
  have hrange : i < 96 := hi
  by_cases h0 : i < 4
  · exact List.all_eq_true.mp checkedRows0 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : i < 8
  · exact List.all_eq_true.mp checkedRows4 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : i < 12
  · exact List.all_eq_true.mp checkedRows8 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : i < 16
  · exact List.all_eq_true.mp checkedRows12 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h16 : i < 20
  · exact List.all_eq_true.mp checkedRows16 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h20 : i < 24
  · exact List.all_eq_true.mp checkedRows20 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h24 : i < 28
  · exact List.all_eq_true.mp checkedRows24 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h28 : i < 32
  · exact List.all_eq_true.mp checkedRows28 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h32 : i < 36
  · exact List.all_eq_true.mp checkedRows32 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h36 : i < 40
  · exact List.all_eq_true.mp checkedRows36 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h40 : i < 44
  · exact List.all_eq_true.mp checkedRows40 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h44 : i < 48
  · exact List.all_eq_true.mp checkedRows44 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h48 : i < 52
  · exact List.all_eq_true.mp checkedRows48 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h52 : i < 56
  · exact List.all_eq_true.mp checkedRows52 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h56 : i < 60
  · exact List.all_eq_true.mp checkedRows56 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h60 : i < 64
  · exact List.all_eq_true.mp checkedRows60 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h64 : i < 68
  · exact List.all_eq_true.mp checkedRows64 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h68 : i < 72
  · exact List.all_eq_true.mp checkedRows68 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h72 : i < 76
  · exact List.all_eq_true.mp checkedRows72 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h76 : i < 80
  · exact List.all_eq_true.mp checkedRows76 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h80 : i < 84
  · exact List.all_eq_true.mp checkedRows80 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h84 : i < 88
  · exact List.all_eq_true.mp checkedRows84 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h88 : i < 92
  · exact List.all_eq_true.mp checkedRows88 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp checkedRows92 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

theorem sectionStats_eq (i : ℕ) (hi : i < bins) :
    sectionStats (units i) = (rowCount[i]?.getD 0, rowWeight[i]?.getD 0) :=
  of_decide_eq_true (rowsChecked i hi)

end SubadditiveProphet.Refined.ThreeDateCertificate
