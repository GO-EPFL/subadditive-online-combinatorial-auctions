import SubadditiveProphet.Budgets.FiveCertificate.Checks1

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf149 : checkFivePlanLeaf 36 [false, true, false, false, false, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf150 : checkFivePlanLeaf 36 [false, true, false, false, false, true, true, false, true] "s2s22" = true := by decide +kernel
theorem leaf151 : checkFivePlanLeaf 36 [false, true, false, false, false, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf152 : checkFivePlanLeaf 36 [false, true, false, false, false, true, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf153 : checkFivePlanLeaf 36 [false, true, false, false, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf154 : checkFivePlanLeaf 36 [false, true, false, false, true, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf155 : checkFivePlanLeaf 36 [false, true, false, false, true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf156 : checkFivePlanLeaf 36 [false, true, false, false, true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf157 : checkFivePlanLeaf 36 [false, true, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf158 : checkFivePlanLeaf 36 [false, true, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf159 : checkFivePlanLeaf 36 [false, true, false, false, true, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf160 : checkFivePlanLeaf 36 [false, true, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf161 : checkFivePlanLeaf 36 [false, true, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf162 : checkFivePlanLeaf 36 [false, true, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf163 : checkFivePlanLeaf 36 [false, true, false, true, false, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf164 : checkFivePlanLeaf 36 [false, true, false, true, false, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf165 : checkFivePlanLeaf 36 [false, true, false, true, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf166 : checkFivePlanLeaf 36 [false, true, false, true, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf167 : checkFivePlanLeaf 36 [false, true, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf168 : checkFivePlanLeaf 36 [false, true, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf169 : checkFivePlanLeaf 36 [false, true, false, true, false, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf170 : checkFivePlanLeaf 36 [false, true, false, true, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf171 : checkFivePlanLeaf 36 [false, true, false, true, false, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf172 : checkFivePlanLeaf 36 [false, true, false, true, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf173 : checkFivePlanLeaf 36 [false, true, false, true, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf174 : checkFivePlanLeaf 36 [false, true, false, true, true, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf175 : checkFivePlanLeaf 36 [false, true, false, true, true, false, true, false] "ss22s2s22" = true := by decide +kernel
theorem leaf176 : checkFivePlanLeaf 36 [false, true, false, true, true, false, true, true] "ss22s2s22" = true := by decide +kernel
theorem leaf177 : checkFivePlanLeaf 36 [false, true, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf178 : checkFivePlanLeaf 36 [false, true, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf179 : checkFivePlanLeaf 36 [false, true, false, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf180 : checkFivePlanLeaf 36 [false, true, false, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf181 : checkFivePlanLeaf 36 [false, true, false, true, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf182 : checkFivePlanLeaf 36 [false, true, false, true, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf183 : checkFivePlanLeaf 36 [false, true, true, false, false] "s2ss222" = true := by decide +kernel
theorem leaf184 : checkFivePlanLeaf 36 [false, true, true, false, true] "s2ss222" = true := by decide +kernel
theorem leaf185 : checkFivePlanLeaf 36 [false, true, true, true, false, false] "2" = true := by decide +kernel
theorem leaf186 : checkFivePlanLeaf 36 [false, true, true, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf187 : checkFivePlanLeaf 36 [false, true, true, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf188 : checkFivePlanLeaf 36 [false, true, true, true, false, true, true] "2" = true := by decide +kernel
theorem leaf189 : checkFivePlanLeaf 36 [false, true, true, true, true, false] "2" = true := by decide +kernel
theorem leaf190 : checkFivePlanLeaf 36 [false, true, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf191 : checkFivePlanLeaf 36 [false, true, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf192 : checkFivePlanLeaf 36 [false, true, true, true, true, true, true] "2" = true := by decide +kernel
theorem leaf193 : checkFivePlanLeaf 36 [true, false, false, false, false, false, false, false, false] "s22" = true := by decide +kernel
theorem leaf194 : checkFivePlanLeaf 36 [true, false, false, false, false, false, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf195 : checkFivePlanLeaf 36 [true, false, false, false, false, false, false, true, false] "s22" = true := by decide +kernel
theorem leaf196 : checkFivePlanLeaf 36 [true, false, false, false, false, false, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf197 : checkFivePlanLeaf 36 [true, false, false, false, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf198 : checkFivePlanLeaf 36 [true, false, false, false, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf199 : checkFivePlanLeaf 36 [true, false, false, false, false, true, false, false, false] "s22" = true := by decide +kernel
theorem leaf200 : checkFivePlanLeaf 36 [true, false, false, false, false, true, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf201 : checkFivePlanLeaf 36 [true, false, false, false, false, true, false, true, false] "s22" = true := by decide +kernel
theorem leaf202 : checkFivePlanLeaf 36 [true, false, false, false, false, true, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf203 : checkFivePlanLeaf 36 [true, false, false, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf204 : checkFivePlanLeaf 36 [true, false, false, false, false, true, true, true] "ss22s2s22" = true := by decide +kernel
theorem leaf205 : checkFivePlanLeaf 36 [true, false, false, false, true, false, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf206 : checkFivePlanLeaf 36 [true, false, false, false, true, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf207 : checkFivePlanLeaf 36 [true, false, false, false, true, false, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf208 : checkFivePlanLeaf 36 [true, false, false, false, true, false, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf209 : checkFivePlanLeaf 36 [true, false, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf210 : checkFivePlanLeaf 36 [true, false, false, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf211 : checkFivePlanLeaf 36 [true, false, false, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf212 : checkFivePlanLeaf 36 [true, false, false, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf213 : checkFivePlanLeaf 36 [true, false, false, false, true, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf214 : checkFivePlanLeaf 36 [true, false, false, false, true, true, false, false, true] "ss02s02" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
