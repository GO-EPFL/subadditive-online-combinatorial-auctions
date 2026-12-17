import SubadditiveProphet.Refined.TwoBinGeometry
import SubadditiveProphet.Refined.TwoGridData

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem bins128_correct : bins128 = (List.range 128).map (makeBin 128) := by decide +kernel

theorem bins512_correct : bins512 = (List.range 512).map (makeBin 512) := by decide +kernel

private theorem valid128 : (List.range 128).all (binGeometryValid 128) = true := by decide +kernel

private theorem valid512 : (List.range 512).all (binGeometryValid 512) = true := by decide +kernel

theorem binGeometryValid_128 {i : ℕ} (hi : i < 128) : binGeometryValid 128 i = true :=
  List.all_eq_true.mp valid128 i (List.mem_range.mpr hi)

theorem binGeometryValid_512 {i : ℕ} (hi : i < 512) : binGeometryValid 512 i = true :=
  List.all_eq_true.mp valid512 i (List.mem_range.mpr hi)

end SubadditiveProphet.Refined.TwoBaseline
