import SubadditiveProphet.Budgets.FiveCertificate.Checks2

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf215 : checkFivePlanLeaf 36 [true, false, false, false, true, true, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf216 : checkFivePlanLeaf 36 [true, false, false, false, true, true, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf217 : checkFivePlanLeaf 36 [true, false, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf218 : checkFivePlanLeaf 36 [true, false, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf219 : checkFivePlanLeaf 36 [true, false, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf220 : checkFivePlanLeaf 36 [true, false, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf221 : checkFivePlanLeaf 36 [true, false, false, true, false, false, false, false, false] "s12" = true := by decide +kernel
theorem leaf222 : checkFivePlanLeaf 36 [true, false, false, true, false, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf223 : checkFivePlanLeaf 36 [true, false, false, true, false, false, false, true, false] "s1s02" = true := by decide +kernel
theorem leaf224 : checkFivePlanLeaf 36 [true, false, false, true, false, false, false, true, true] "s1s02" = true := by decide +kernel
theorem leaf225 : checkFivePlanLeaf 36 [true, false, false, true, false, false, true, false] "ss22s2s22" = true := by decide +kernel
theorem leaf226 : checkFivePlanLeaf 36 [true, false, false, true, false, false, true, true, false] "s22" = true := by decide +kernel
theorem leaf227 : checkFivePlanLeaf 36 [true, false, false, true, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf228 : checkFivePlanLeaf 36 [true, false, false, true, false, true, false, false, false] "s22" = true := by decide +kernel
theorem leaf229 : checkFivePlanLeaf 36 [true, false, false, true, false, true, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf230 : checkFivePlanLeaf 36 [true, false, false, true, false, true, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf231 : checkFivePlanLeaf 36 [true, false, false, true, false, true, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf232 : checkFivePlanLeaf 36 [true, false, false, true, false, true, true, false, false] "s22" = true := by decide +kernel
theorem leaf233 : checkFivePlanLeaf 36 [true, false, false, true, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf234 : checkFivePlanLeaf 36 [true, false, false, true, false, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf235 : checkFivePlanLeaf 36 [true, false, false, true, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf236 : checkFivePlanLeaf 36 [true, false, false, true, true, false, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf237 : checkFivePlanLeaf 36 [true, false, false, true, true, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf238 : checkFivePlanLeaf 36 [true, false, false, true, true, false, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf239 : checkFivePlanLeaf 36 [true, false, false, true, true, false, false, true, true] "ss0s11s02" = true := by decide +kernel
theorem leaf240 : checkFivePlanLeaf 36 [true, false, false, true, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf241 : checkFivePlanLeaf 36 [true, false, false, true, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf242 : checkFivePlanLeaf 36 [true, false, false, true, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf243 : checkFivePlanLeaf 36 [true, false, false, true, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf244 : checkFivePlanLeaf 36 [true, false, false, true, true, true, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf245 : checkFivePlanLeaf 36 [true, false, false, true, true, true, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf246 : checkFivePlanLeaf 36 [true, false, false, true, true, true, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf247 : checkFivePlanLeaf 36 [true, false, false, true, true, true, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf248 : checkFivePlanLeaf 36 [true, false, false, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf249 : checkFivePlanLeaf 36 [true, false, false, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf250 : checkFivePlanLeaf 36 [true, false, false, true, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf251 : checkFivePlanLeaf 36 [true, false, false, true, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf252 : checkFivePlanLeaf 36 [true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf253 : checkFivePlanLeaf 36 [true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf254 : checkFivePlanLeaf 36 [true, true, false, false, false, false, false, false] "ss22ss222" = true := by decide +kernel
theorem leaf255 : checkFivePlanLeaf 36 [true, true, false, false, false, false, false, true, false] "s22" = true := by decide +kernel
theorem leaf256 : checkFivePlanLeaf 36 [true, true, false, false, false, false, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf257 : checkFivePlanLeaf 36 [true, true, false, false, false, false, true, false, false] "s22" = true := by decide +kernel
theorem leaf258 : checkFivePlanLeaf 36 [true, true, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf259 : checkFivePlanLeaf 36 [true, true, false, false, false, false, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf260 : checkFivePlanLeaf 36 [true, true, false, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf261 : checkFivePlanLeaf 36 [true, true, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf262 : checkFivePlanLeaf 36 [true, true, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf263 : checkFivePlanLeaf 36 [true, true, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf264 : checkFivePlanLeaf 36 [true, true, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf265 : checkFivePlanLeaf 36 [true, true, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf266 : checkFivePlanLeaf 36 [true, true, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf267 : checkFivePlanLeaf 36 [true, true, false, false, true, false, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf268 : checkFivePlanLeaf 36 [true, true, false, false, true, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf269 : checkFivePlanLeaf 36 [true, true, false, false, true, false, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf270 : checkFivePlanLeaf 36 [true, true, false, false, true, false, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf271 : checkFivePlanLeaf 36 [true, true, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf272 : checkFivePlanLeaf 36 [true, true, false, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf273 : checkFivePlanLeaf 36 [true, true, false, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf274 : checkFivePlanLeaf 36 [true, true, false, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf275 : checkFivePlanLeaf 36 [true, true, false, false, true, true, false, false] "ss22ss022" = true := by decide +kernel
theorem leaf276 : checkFivePlanLeaf 36 [true, true, false, false, true, true, false, true] "ss22ss022" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
