import SubadditiveProphet.Refined.ThreeCertificate.GridData16
import SubadditiveProphet.Refined.ThreeCertificate.GridData32
import SubadditiveProphet.Refined.ThreeCertificate.GridData64
import SubadditiveProphet.Refined.ThreeCertificate.GridData128
import SubadditiveProphet.Refined.ThreeCertificate.GridData256
import SubadditiveProphet.Refined.ThreeCertificate.GridData512
import SubadditiveProphet.Refined.ThreeCertificate.GridData1024
import SubadditiveProphet.Refined.ThreeCertificate.GridData2048

namespace SubadditiveProphet.Refined.ThreeScalarReplay.GridCache

/-- Exact cached grids for the aligned meshes. Other arguments retain
ordinary `makeGrid` behavior. -/
def grid (n : ℕ) : Grid :=
  if n=16 then grid16 else if n=32 then grid32 else if n=64 then grid64 else
  if n=128 then grid128 else if n=256 then grid256 else if n=512 then grid512 else
  if n=1024 then grid1024 else if n=2048 then grid2048 else makeGrid n

/-- A single rewrite transfers an entire subdivision to the ordinary checker. -/
theorem grid_eq_makeGrid : grid = makeGrid := by
  funext n
  unfold grid
  split_ifs <;> subst_vars
  · exact grid16_eq
  · exact grid32_eq
  · exact grid64_eq
  · exact grid128_eq
  · exact grid256_eq
  · exact grid512_eq
  · exact grid1024_eq
  · exact grid2048_eq
  · rfl

end SubadditiveProphet.Refined.ThreeScalarReplay.GridCache
