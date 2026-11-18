import SubadditiveProphet.Budgets.FourCertificateBlocksA3
import SubadditiveProphet.Budgets.FourCertificateBlocksB3

namespace SubadditiveProphet.Budgets.FourRecords

/-- All supporting rows in the four-record certificate pass the rational
interval checks in Lean's kernel. -/
theorem fourRowsCertificate_pass : fourRowsCertificate = true := by
  apply fourRowsCertificate_of_blocks
  intro i
  fin_cases i
  · exact fourRowBlock0
  · exact fourRowBlock1
  · exact fourRowBlock2
  · exact fourRowBlock3
  · exact fourRowBlock4
  · exact fourRowBlock5
  · exact fourRowBlock6
  · exact fourRowBlock7
  · exact fourRowBlock8
  · exact fourRowBlock9
  · exact fourRowBlock10
  · exact fourRowBlock11
  · exact fourRowBlock12
  · exact fourRowBlock13
  · exact fourRowBlock14
  · exact fourRowBlock15
  · exact fourRowBlock16
  · exact fourRowBlock17
  · exact fourRowBlock18
  · exact fourRowBlock19
  · exact fourRowBlock20
  · exact fourRowBlock21
  · exact fourRowBlock22
  · exact fourRowBlock23
  · exact fourRowBlock24
  · exact fourRowBlock25
  · exact fourRowBlock26
  · exact fourRowBlock27
  · exact fourRowBlock28
  · exact fourRowBlock29
  · exact fourRowBlock30
  · exact fourRowBlock31
  · exact fourRowBlock32
  · exact fourRowBlock33
  · exact fourRowBlock34
  · exact fourRowBlock35
  · exact fourRowBlock36
  · exact fourRowBlock37
  · exact fourRowBlock38
  · exact fourRowBlock39
  · exact fourRowBlock40
  · exact fourRowBlock41
  · exact fourRowBlock42

end SubadditiveProphet.Budgets.FourRecords
