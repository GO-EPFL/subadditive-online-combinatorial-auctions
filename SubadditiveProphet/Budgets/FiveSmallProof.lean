import SubadditiveProphet.Budgets.FiveCertificate.Checks15

/-! Local checked certificates prove the inequality on the full subdivision. -/
namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem checked0 : FivePlan.Accepted 0 [] (region 0) := by
  exact (FivePlan.Accepted.terminal leaf0)

private theorem checked1 : FivePlan.Accepted 1 [] (region 1) := by
  exact (FivePlan.Accepted.terminal leaf1)

private theorem checked2 : FivePlan.Accepted 2 [] (region 2) := by
  exact (FivePlan.Accepted.terminal leaf2)

private theorem checked3 : FivePlan.Accepted 3 [] (region 3) := by
  exact (FivePlan.Accepted.terminal leaf3)

private theorem checked4 : FivePlan.Accepted 4 [] (region 4) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf4) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf5) (FivePlan.Accepted.terminal leaf6)))

private theorem checked5 : FivePlan.Accepted 5 [] (region 5) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf7) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf8) (FivePlan.Accepted.terminal leaf9)))

private theorem checked6 : FivePlan.Accepted 6 [] (region 6) := by
  exact (FivePlan.Accepted.terminal leaf10)

private theorem checked7 : FivePlan.Accepted 7 [] (region 7) := by
  exact (FivePlan.Accepted.terminal leaf11)

private theorem checked8 : FivePlan.Accepted 8 [] (region 8) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf12) (FivePlan.Accepted.terminal leaf13))

private theorem checked9 : FivePlan.Accepted 9 [] (region 9) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf14) (FivePlan.Accepted.terminal leaf15))

private theorem checked10 : FivePlan.Accepted 10 [] (region 10) := by
  exact (FivePlan.Accepted.terminal leaf16)

private theorem checked11 : FivePlan.Accepted 11 [] (region 11) := by
  exact (FivePlan.Accepted.terminal leaf17)

private theorem checked12 : FivePlan.Accepted 12 [] (region 12) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf18) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf19) (FivePlan.Accepted.terminal leaf20))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf21) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf22) (FivePlan.Accepted.terminal leaf23))))

private theorem checked13 : FivePlan.Accepted 13 [] (region 13) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf24) (FivePlan.Accepted.terminal leaf25)) (FivePlan.Accepted.terminal leaf26))

private theorem checked14 : FivePlan.Accepted 14 [] (region 14) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf27) (FivePlan.Accepted.terminal leaf28))

private theorem checked15 : FivePlan.Accepted 15 [] (region 15) := by
  exact (FivePlan.Accepted.terminal leaf29)

private theorem checked16 : FivePlan.Accepted 16 [] (region 16) := by
  exact (FivePlan.Accepted.terminal leaf30)

private theorem checked17 : FivePlan.Accepted 17 [] (region 17) := by
  exact (FivePlan.Accepted.terminal leaf31)

private theorem checked18 : FivePlan.Accepted 18 [] (region 18) := by
  exact (FivePlan.Accepted.terminal leaf32)

private theorem checked19 : FivePlan.Accepted 19 [] (region 19) := by
  exact (FivePlan.Accepted.terminal leaf33)

private theorem checked20 : FivePlan.Accepted 20 [] (region 20) := by
  exact (FivePlan.Accepted.terminal leaf34)

private theorem checked21 : FivePlan.Accepted 21 [] (region 21) := by
  exact (FivePlan.Accepted.terminal leaf35)

private theorem checked22 : FivePlan.Accepted 22 [] (region 22) := by
  exact (FivePlan.Accepted.terminal leaf36)

private theorem checked23 : FivePlan.Accepted 23 [] (region 23) := by
  exact (FivePlan.Accepted.terminal leaf37)

private theorem checked24 : FivePlan.Accepted 24 [] (region 24) := by
  exact (FivePlan.Accepted.terminal leaf38)

private theorem checked25 : FivePlan.Accepted 25 [] (region 25) := by
  exact (FivePlan.Accepted.terminal leaf39)

private theorem checked26 : FivePlan.Accepted 26 [] (region 26) := by
  exact (FivePlan.Accepted.terminal leaf40)

private theorem checked27 : FivePlan.Accepted 27 [] (region 27) := by
  exact (FivePlan.Accepted.terminal leaf41)

private theorem checked28 : FivePlan.Accepted 28 [] (region 28) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf42) (FivePlan.Accepted.terminal leaf43)) (FivePlan.Accepted.terminal leaf44))

private theorem checked29 : FivePlan.Accepted 29 [] (region 29) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf45) (FivePlan.Accepted.terminal leaf46))

private theorem checked30 : FivePlan.Accepted 30 [] (region 30) := by
  exact (FivePlan.Accepted.terminal leaf47)

private theorem checked31 : FivePlan.Accepted 31 [] (region 31) := by
  exact (FivePlan.Accepted.terminal leaf48)

private theorem checked32 : FivePlan.Accepted 32 [] (region 32) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf49) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf50) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf51) (FivePlan.Accepted.terminal leaf52))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf53) (FivePlan.Accepted.terminal leaf54))) (FivePlan.Accepted.terminal leaf55))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf56) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf57) (FivePlan.Accepted.terminal leaf58))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf59) (FivePlan.Accepted.terminal leaf60))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf61) (FivePlan.Accepted.terminal leaf62))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf63) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf64) (FivePlan.Accepted.terminal leaf65)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf66) (FivePlan.Accepted.terminal leaf67)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf68) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf69) (FivePlan.Accepted.terminal leaf70))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf71) (FivePlan.Accepted.terminal leaf72)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf73) (FivePlan.Accepted.terminal leaf74))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf75) (FivePlan.Accepted.terminal leaf76)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf77) (FivePlan.Accepted.terminal leaf78)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf79) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf80) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf81) (FivePlan.Accepted.terminal leaf82)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf83) (FivePlan.Accepted.terminal leaf84)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf85) (FivePlan.Accepted.terminal leaf86)) (FivePlan.Accepted.terminal leaf87)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf88) (FivePlan.Accepted.terminal leaf89)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf90) (FivePlan.Accepted.terminal leaf91))))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf92) (FivePlan.Accepted.terminal leaf93)))))

private theorem checked33 : FivePlan.Accepted 33 [] (region 33) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf94) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf95) (FivePlan.Accepted.terminal leaf96)) (FivePlan.Accepted.terminal leaf97)) (FivePlan.Accepted.terminal leaf98))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf99) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf100) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf101) (FivePlan.Accepted.terminal leaf102))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf103) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf104) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf105) (FivePlan.Accepted.terminal leaf106)) (FivePlan.Accepted.terminal leaf107))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf108) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf109) (FivePlan.Accepted.terminal leaf110)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf111) (FivePlan.Accepted.terminal leaf112)))))

private theorem checked34 : FivePlan.Accepted 34 [] (region 34) := by
  exact (FivePlan.Accepted.terminal leaf113)

private theorem checked35 : FivePlan.Accepted 35 [] (region 35) := by
  exact (FivePlan.Accepted.terminal leaf114)

private theorem checked36 : FivePlan.Accepted 36 [] (region 36) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf115) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf116) (FivePlan.Accepted.terminal leaf117)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf118) (FivePlan.Accepted.terminal leaf119)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf120) (FivePlan.Accepted.terminal leaf121)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf122) (FivePlan.Accepted.terminal leaf123))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf124) (FivePlan.Accepted.terminal leaf125)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf126) (FivePlan.Accepted.terminal leaf127))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf128) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf129) (FivePlan.Accepted.terminal leaf130)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf131) (FivePlan.Accepted.terminal leaf132)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf133) (FivePlan.Accepted.terminal leaf134)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf135) (FivePlan.Accepted.terminal leaf136))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf137) (FivePlan.Accepted.terminal leaf138)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf139) (FivePlan.Accepted.terminal leaf140)))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf141) (FivePlan.Accepted.terminal leaf142))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf143) (FivePlan.Accepted.terminal leaf144)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf145) (FivePlan.Accepted.terminal leaf146))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf147) (FivePlan.Accepted.terminal leaf148)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf149) (FivePlan.Accepted.terminal leaf150)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf151) (FivePlan.Accepted.terminal leaf152))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf153) (FivePlan.Accepted.terminal leaf154)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf155) (FivePlan.Accepted.terminal leaf156))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf157) (FivePlan.Accepted.terminal leaf158)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf159) (FivePlan.Accepted.terminal leaf160)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf161) (FivePlan.Accepted.terminal leaf162)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf163) (FivePlan.Accepted.terminal leaf164)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf165) (FivePlan.Accepted.terminal leaf166))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf167) (FivePlan.Accepted.terminal leaf168)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf169) (FivePlan.Accepted.terminal leaf170)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf171) (FivePlan.Accepted.terminal leaf172))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf173) (FivePlan.Accepted.terminal leaf174)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf175) (FivePlan.Accepted.terminal leaf176))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf177) (FivePlan.Accepted.terminal leaf178)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf179) (FivePlan.Accepted.terminal leaf180)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf181) (FivePlan.Accepted.terminal leaf182))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf183) (FivePlan.Accepted.terminal leaf184)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf185) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf186) (FivePlan.Accepted.terminal leaf187)) (FivePlan.Accepted.terminal leaf188))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf189) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf190) (FivePlan.Accepted.terminal leaf191)) (FivePlan.Accepted.terminal leaf192))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf193) (FivePlan.Accepted.terminal leaf194)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf195) (FivePlan.Accepted.terminal leaf196))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf197) (FivePlan.Accepted.terminal leaf198))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf199) (FivePlan.Accepted.terminal leaf200)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf201) (FivePlan.Accepted.terminal leaf202))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf203) (FivePlan.Accepted.terminal leaf204)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf205) (FivePlan.Accepted.terminal leaf206)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf207) (FivePlan.Accepted.terminal leaf208))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf209) (FivePlan.Accepted.terminal leaf210)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf211) (FivePlan.Accepted.terminal leaf212)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf213) (FivePlan.Accepted.terminal leaf214)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf215) (FivePlan.Accepted.terminal leaf216))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf217) (FivePlan.Accepted.terminal leaf218)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf219) (FivePlan.Accepted.terminal leaf220)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf221) (FivePlan.Accepted.terminal leaf222)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf223) (FivePlan.Accepted.terminal leaf224))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf225) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf226) (FivePlan.Accepted.terminal leaf227)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf228) (FivePlan.Accepted.terminal leaf229)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf230) (FivePlan.Accepted.terminal leaf231))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf232) (FivePlan.Accepted.terminal leaf233)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf234) (FivePlan.Accepted.terminal leaf235))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf236) (FivePlan.Accepted.terminal leaf237)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf238) (FivePlan.Accepted.terminal leaf239))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf240) (FivePlan.Accepted.terminal leaf241)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf242) (FivePlan.Accepted.terminal leaf243)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf244) (FivePlan.Accepted.terminal leaf245)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf246) (FivePlan.Accepted.terminal leaf247))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf248) (FivePlan.Accepted.terminal leaf249)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf250) (FivePlan.Accepted.terminal leaf251))))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf252) (FivePlan.Accepted.terminal leaf253))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf254) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf255) (FivePlan.Accepted.terminal leaf256))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf257) (FivePlan.Accepted.terminal leaf258)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf259) (FivePlan.Accepted.terminal leaf260)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf261) (FivePlan.Accepted.terminal leaf262)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf263) (FivePlan.Accepted.terminal leaf264)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf265) (FivePlan.Accepted.terminal leaf266))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf267) (FivePlan.Accepted.terminal leaf268)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf269) (FivePlan.Accepted.terminal leaf270))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf271) (FivePlan.Accepted.terminal leaf272)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf273) (FivePlan.Accepted.terminal leaf274)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf275) (FivePlan.Accepted.terminal leaf276)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf277) (FivePlan.Accepted.terminal leaf278)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf279) (FivePlan.Accepted.terminal leaf280)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf281) (FivePlan.Accepted.terminal leaf282)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf283) (FivePlan.Accepted.terminal leaf284))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf285) (FivePlan.Accepted.terminal leaf286)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf287) (FivePlan.Accepted.terminal leaf288)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf289) (FivePlan.Accepted.terminal leaf290)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf291) (FivePlan.Accepted.terminal leaf292)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf293) (FivePlan.Accepted.terminal leaf294))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf295) (FivePlan.Accepted.terminal leaf296)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf297) (FivePlan.Accepted.terminal leaf298))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf299) (FivePlan.Accepted.terminal leaf300)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf301) (FivePlan.Accepted.terminal leaf302)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf303) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf304) (FivePlan.Accepted.terminal leaf305))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf306) (FivePlan.Accepted.terminal leaf307)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf308) (FivePlan.Accepted.terminal leaf309))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf310) (FivePlan.Accepted.terminal leaf311)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf312) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf313) (FivePlan.Accepted.terminal leaf314)) (FivePlan.Accepted.terminal leaf315))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf316) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf317) (FivePlan.Accepted.terminal leaf318)) (FivePlan.Accepted.terminal leaf319))))))))

private theorem checked37 : FivePlan.Accepted 37 [] (region 37) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf320) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf321) (FivePlan.Accepted.terminal leaf322)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf323) (FivePlan.Accepted.terminal leaf324)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf325) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf326) (FivePlan.Accepted.terminal leaf327))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf328) (FivePlan.Accepted.terminal leaf329)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf330) (FivePlan.Accepted.terminal leaf331))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf332) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf333) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf334) (FivePlan.Accepted.terminal leaf335)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf336) (FivePlan.Accepted.terminal leaf337)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf338) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf339) (FivePlan.Accepted.terminal leaf340)))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf341) (FivePlan.Accepted.terminal leaf342))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf343) (FivePlan.Accepted.terminal leaf344)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf345) (FivePlan.Accepted.terminal leaf346))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf347) (FivePlan.Accepted.terminal leaf348)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf349) (FivePlan.Accepted.terminal leaf350)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf351) (FivePlan.Accepted.terminal leaf352))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf353) (FivePlan.Accepted.terminal leaf354)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf355) (FivePlan.Accepted.terminal leaf356))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf357) (FivePlan.Accepted.terminal leaf358)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf359) (FivePlan.Accepted.terminal leaf360)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf361) (FivePlan.Accepted.terminal leaf362)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf363) (FivePlan.Accepted.terminal leaf364)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf365) (FivePlan.Accepted.terminal leaf366))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf367) (FivePlan.Accepted.terminal leaf368)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf369) (FivePlan.Accepted.terminal leaf370)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf371) (FivePlan.Accepted.terminal leaf372))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf373) (FivePlan.Accepted.terminal leaf374)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf375) (FivePlan.Accepted.terminal leaf376))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf377) (FivePlan.Accepted.terminal leaf378)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf379) (FivePlan.Accepted.terminal leaf380)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf381) (FivePlan.Accepted.terminal leaf382))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf383) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf384) (FivePlan.Accepted.terminal leaf385))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf386) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf387) (FivePlan.Accepted.terminal leaf388)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf389) (FivePlan.Accepted.terminal leaf390))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf391) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf392) (FivePlan.Accepted.terminal leaf393)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf394) (FivePlan.Accepted.terminal leaf395)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf396) (FivePlan.Accepted.terminal leaf397)) (FivePlan.Accepted.terminal leaf398)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf399) (FivePlan.Accepted.terminal leaf400)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf401) (FivePlan.Accepted.terminal leaf402))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf403) (FivePlan.Accepted.terminal leaf404)) (FivePlan.Accepted.terminal leaf405)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf406) (FivePlan.Accepted.terminal leaf407)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf408) (FivePlan.Accepted.terminal leaf409)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf410) (FivePlan.Accepted.terminal leaf411)) (FivePlan.Accepted.terminal leaf412)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf413) (FivePlan.Accepted.terminal leaf414)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf415) (FivePlan.Accepted.terminal leaf416)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf417) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf418) (FivePlan.Accepted.terminal leaf419))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf420) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf421) (FivePlan.Accepted.terminal leaf422)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf423) (FivePlan.Accepted.terminal leaf424))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf425) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf426) (FivePlan.Accepted.terminal leaf427)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf428) (FivePlan.Accepted.terminal leaf429)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf430) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf431) (FivePlan.Accepted.terminal leaf432)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf433) (FivePlan.Accepted.terminal leaf434))))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf435) (FivePlan.Accepted.terminal leaf436))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf437) (FivePlan.Accepted.terminal leaf438)) (FivePlan.Accepted.terminal leaf439)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf440) (FivePlan.Accepted.terminal leaf441)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf442) (FivePlan.Accepted.terminal leaf443)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf444) (FivePlan.Accepted.terminal leaf445)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf446) (FivePlan.Accepted.terminal leaf447)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf448) (FivePlan.Accepted.terminal leaf449))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf450) (FivePlan.Accepted.terminal leaf451)) (FivePlan.Accepted.terminal leaf452)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf453) (FivePlan.Accepted.terminal leaf454)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf455) (FivePlan.Accepted.terminal leaf456)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf457) (FivePlan.Accepted.terminal leaf458)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf459) (FivePlan.Accepted.terminal leaf460)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf461) (FivePlan.Accepted.terminal leaf462)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf463) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf464) (FivePlan.Accepted.terminal leaf465)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf466) (FivePlan.Accepted.terminal leaf467)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf468) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf469) (FivePlan.Accepted.terminal leaf470)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf471) (FivePlan.Accepted.terminal leaf472))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf473) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf474) (FivePlan.Accepted.terminal leaf475)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf476) (FivePlan.Accepted.terminal leaf477)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf478) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf479) (FivePlan.Accepted.terminal leaf480)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf481) (FivePlan.Accepted.terminal leaf482))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf483) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf484) (FivePlan.Accepted.terminal leaf485))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf486) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf487) (FivePlan.Accepted.terminal leaf488)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf489) (FivePlan.Accepted.terminal leaf490))))))

private theorem checked38 : FivePlan.Accepted 38 [] (region 38) := by
  exact (FivePlan.Accepted.terminal leaf491)

private theorem checked39 : FivePlan.Accepted 39 [] (region 39) := by
  exact (FivePlan.Accepted.terminal leaf492)

private theorem checked40 : FivePlan.Accepted 40 [] (region 40) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf493) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf494) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf495) (FivePlan.Accepted.terminal leaf496)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf497) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf498) (FivePlan.Accepted.terminal leaf499)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf500) (FivePlan.Accepted.terminal leaf501)) (FivePlan.Accepted.terminal leaf502))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf503) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf504) (FivePlan.Accepted.terminal leaf505))) (FivePlan.Accepted.terminal leaf506))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf507) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf508) (FivePlan.Accepted.terminal leaf509))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf510) (FivePlan.Accepted.terminal leaf511))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf512) (FivePlan.Accepted.terminal leaf513)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf514) (FivePlan.Accepted.terminal leaf515))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf516) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf517) (FivePlan.Accepted.terminal leaf518))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf519) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf520) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf521) (FivePlan.Accepted.terminal leaf522)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf523) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf524) (FivePlan.Accepted.terminal leaf525)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf526) (FivePlan.Accepted.terminal leaf527)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf528) (FivePlan.Accepted.terminal leaf529)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf530) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf531) (FivePlan.Accepted.terminal leaf532)) (FivePlan.Accepted.terminal leaf533)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf534) (FivePlan.Accepted.terminal leaf535)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf536) (FivePlan.Accepted.terminal leaf537)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf538) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf539) (FivePlan.Accepted.terminal leaf540))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf541) (FivePlan.Accepted.terminal leaf542)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf543) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf544) (FivePlan.Accepted.terminal leaf545))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf546) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf547) (FivePlan.Accepted.terminal leaf548)) (FivePlan.Accepted.terminal leaf549))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf550) (FivePlan.Accepted.terminal leaf551)) (FivePlan.Accepted.terminal leaf552)) (FivePlan.Accepted.terminal leaf553)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf554) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf555) (FivePlan.Accepted.terminal leaf556)) (FivePlan.Accepted.terminal leaf557))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf558) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf559) (FivePlan.Accepted.terminal leaf560)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf561) (FivePlan.Accepted.terminal leaf562)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf563) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf564) (FivePlan.Accepted.terminal leaf565))))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf566) (FivePlan.Accepted.terminal leaf567)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf568) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf569) (FivePlan.Accepted.terminal leaf570))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf571) (FivePlan.Accepted.terminal leaf572)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf573) (FivePlan.Accepted.terminal leaf574)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf575) (FivePlan.Accepted.terminal leaf576)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf577) (FivePlan.Accepted.terminal leaf578))))

private theorem checked41 : FivePlan.Accepted 41 [] (region 41) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf579) (FivePlan.Accepted.terminal leaf580)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf581) (FivePlan.Accepted.terminal leaf582))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf583) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf584) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf585) (FivePlan.Accepted.terminal leaf586)) (FivePlan.Accepted.terminal leaf587)))) (FivePlan.Accepted.terminal leaf588)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf589) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf590) (FivePlan.Accepted.terminal leaf591))) (FivePlan.Accepted.terminal leaf592))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf593) (FivePlan.Accepted.terminal leaf594)) (FivePlan.Accepted.terminal leaf595)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf596) (FivePlan.Accepted.terminal leaf597)) (FivePlan.Accepted.terminal leaf598))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf599) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf600) (FivePlan.Accepted.terminal leaf601))))

private theorem checked42 : FivePlan.Accepted 42 [] (region 42) := by
  exact (FivePlan.Accepted.terminal leaf602)

private theorem checked43 : FivePlan.Accepted 43 [] (region 43) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf603) (FivePlan.Accepted.terminal leaf604))

private theorem checked44 : FivePlan.Accepted 44 [] (region 44) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf605) (FivePlan.Accepted.terminal leaf606)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf607) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf608) (FivePlan.Accepted.terminal leaf609))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf610) (FivePlan.Accepted.terminal leaf611)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf612) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf613) (FivePlan.Accepted.terminal leaf614))) (FivePlan.Accepted.terminal leaf615)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf616) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf617) (FivePlan.Accepted.terminal leaf618))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf619) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf620) (FivePlan.Accepted.terminal leaf621)) (FivePlan.Accepted.terminal leaf622))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf623) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf624) (FivePlan.Accepted.terminal leaf625)) (FivePlan.Accepted.terminal leaf626)) (FivePlan.Accepted.terminal leaf627))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf628) (FivePlan.Accepted.terminal leaf629)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf630) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf631) (FivePlan.Accepted.terminal leaf632)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf633) (FivePlan.Accepted.terminal leaf634)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf635) (FivePlan.Accepted.terminal leaf636))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf637) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf638) (FivePlan.Accepted.terminal leaf639)) (FivePlan.Accepted.terminal leaf640)) (FivePlan.Accepted.terminal leaf641)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf642) (FivePlan.Accepted.terminal leaf643)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf644) (FivePlan.Accepted.terminal leaf645)) (FivePlan.Accepted.terminal leaf646)) (FivePlan.Accepted.terminal leaf647)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf648) (FivePlan.Accepted.terminal leaf649)) (FivePlan.Accepted.terminal leaf650)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf651) (FivePlan.Accepted.terminal leaf652)) (FivePlan.Accepted.terminal leaf653)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf654) (FivePlan.Accepted.terminal leaf655)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf656) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf657) (FivePlan.Accepted.terminal leaf658)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf659) (FivePlan.Accepted.terminal leaf660))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf661) (FivePlan.Accepted.terminal leaf662)) (FivePlan.Accepted.terminal leaf663))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf664) (FivePlan.Accepted.terminal leaf665)) (FivePlan.Accepted.terminal leaf666)) (FivePlan.Accepted.terminal leaf667)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf668) (FivePlan.Accepted.terminal leaf669)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf670) (FivePlan.Accepted.terminal leaf671)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf672) (FivePlan.Accepted.terminal leaf673)) (FivePlan.Accepted.terminal leaf674)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf675) (FivePlan.Accepted.terminal leaf676)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf677) (FivePlan.Accepted.terminal leaf678)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf679) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf680) (FivePlan.Accepted.terminal leaf681))) (FivePlan.Accepted.terminal leaf682)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf683) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf684) (FivePlan.Accepted.terminal leaf685))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf686) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf687) (FivePlan.Accepted.terminal leaf688)))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf689) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf690) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf691) (FivePlan.Accepted.terminal leaf692)) (FivePlan.Accepted.terminal leaf693)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf694) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf695) (FivePlan.Accepted.terminal leaf696))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf697) (FivePlan.Accepted.terminal leaf698)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf699) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf700) (FivePlan.Accepted.terminal leaf701)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf702) (FivePlan.Accepted.terminal leaf703)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf704) (FivePlan.Accepted.terminal leaf705))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf706) (FivePlan.Accepted.terminal leaf707)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf708) (FivePlan.Accepted.terminal leaf709)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf710) (FivePlan.Accepted.terminal leaf711)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf712) (FivePlan.Accepted.terminal leaf713))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf714) (FivePlan.Accepted.terminal leaf715)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf716) (FivePlan.Accepted.terminal leaf717))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf718) (FivePlan.Accepted.terminal leaf719)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf720) (FivePlan.Accepted.terminal leaf721)) (FivePlan.Accepted.terminal leaf722))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf723) (FivePlan.Accepted.terminal leaf724)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf725) (FivePlan.Accepted.terminal leaf726)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf727) (FivePlan.Accepted.terminal leaf728)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf729) (FivePlan.Accepted.terminal leaf730)) (FivePlan.Accepted.terminal leaf731)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf732) (FivePlan.Accepted.terminal leaf733)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf734) (FivePlan.Accepted.terminal leaf735)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf736) (FivePlan.Accepted.terminal leaf737)) (FivePlan.Accepted.terminal leaf738)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf739) (FivePlan.Accepted.terminal leaf740)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf741) (FivePlan.Accepted.terminal leaf742))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf743) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf744) (FivePlan.Accepted.terminal leaf745))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf746) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf747) (FivePlan.Accepted.terminal leaf748)) (FivePlan.Accepted.terminal leaf749)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf750) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf751) (FivePlan.Accepted.terminal leaf752))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf753) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf754) (FivePlan.Accepted.terminal leaf755)) (FivePlan.Accepted.terminal leaf756))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf757) (FivePlan.Accepted.terminal leaf758)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf759) (FivePlan.Accepted.terminal leaf760)) (FivePlan.Accepted.terminal leaf761))))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf762) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf763) (FivePlan.Accepted.terminal leaf764))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf765) (FivePlan.Accepted.terminal leaf766)) (FivePlan.Accepted.terminal leaf767)) (FivePlan.Accepted.terminal leaf768)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf769) (FivePlan.Accepted.terminal leaf770)) (FivePlan.Accepted.terminal leaf771)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf772) (FivePlan.Accepted.terminal leaf773)) (FivePlan.Accepted.terminal leaf774))))))

private theorem checked45 : FivePlan.Accepted 45 [] (region 45) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf775) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf776) (FivePlan.Accepted.terminal leaf777)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf778) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf779) (FivePlan.Accepted.terminal leaf780)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf781) (FivePlan.Accepted.terminal leaf782)) (FivePlan.Accepted.terminal leaf783)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf784) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf785) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf786) (FivePlan.Accepted.terminal leaf787)) (FivePlan.Accepted.terminal leaf788))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf789) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf790) (FivePlan.Accepted.terminal leaf791)))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf792) (FivePlan.Accepted.terminal leaf793))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf794) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf795) (FivePlan.Accepted.terminal leaf796)) (FivePlan.Accepted.terminal leaf797)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf798) (FivePlan.Accepted.terminal leaf799)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf800) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf801) (FivePlan.Accepted.terminal leaf802)) (FivePlan.Accepted.terminal leaf803)))) (FivePlan.Accepted.terminal leaf804))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf805) (FivePlan.Accepted.terminal leaf806)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf807) (FivePlan.Accepted.terminal leaf808))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf809) (FivePlan.Accepted.terminal leaf810)) (FivePlan.Accepted.terminal leaf811)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf812) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf813) (FivePlan.Accepted.terminal leaf814)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf815) (FivePlan.Accepted.terminal leaf816)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf817) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf818) (FivePlan.Accepted.terminal leaf819)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf820) (FivePlan.Accepted.terminal leaf821))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf822) (FivePlan.Accepted.terminal leaf823)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf824) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf825) (FivePlan.Accepted.terminal leaf826))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf827) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf828) (FivePlan.Accepted.terminal leaf829)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf830) (FivePlan.Accepted.terminal leaf831)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf832) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf833) (FivePlan.Accepted.terminal leaf834)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf835) (FivePlan.Accepted.terminal leaf836))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf837) (FivePlan.Accepted.terminal leaf838)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf839) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf840) (FivePlan.Accepted.terminal leaf841))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf842) (FivePlan.Accepted.terminal leaf843)) (FivePlan.Accepted.terminal leaf844))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf845) (FivePlan.Accepted.terminal leaf846)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf847) (FivePlan.Accepted.terminal leaf848)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf849) (FivePlan.Accepted.terminal leaf850)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf851) (FivePlan.Accepted.terminal leaf852))))

private theorem checked46 : FivePlan.Accepted 46 [] (region 46) := by
  exact (FivePlan.Accepted.terminal leaf853)

private theorem checked47 : FivePlan.Accepted 47 [] (region 47) := by
  exact (FivePlan.Accepted.terminal leaf854)

private theorem checked48 : FivePlan.Accepted 48 [] (region 48) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf855) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf856) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf857) (FivePlan.Accepted.terminal leaf858)) (FivePlan.Accepted.terminal leaf859))))

private theorem checked49 : FivePlan.Accepted 49 [] (region 49) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf860) (FivePlan.Accepted.terminal leaf861))

private theorem checked50 : FivePlan.Accepted 50 [] (region 50) := by
  exact (FivePlan.Accepted.terminal leaf862)

private theorem checked51 : FivePlan.Accepted 51 [] (region 51) := by
  exact (FivePlan.Accepted.terminal leaf863)

private theorem checked52 : FivePlan.Accepted 52 [] (region 52) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf864) (FivePlan.Accepted.terminal leaf865)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf866) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf867) (FivePlan.Accepted.terminal leaf868)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf869) (FivePlan.Accepted.terminal leaf870))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf871) (FivePlan.Accepted.terminal leaf872))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf873) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf874) (FivePlan.Accepted.terminal leaf875))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf876) (FivePlan.Accepted.terminal leaf877)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf878) (FivePlan.Accepted.terminal leaf879)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf880) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf881) (FivePlan.Accepted.terminal leaf882))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf883) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf884) (FivePlan.Accepted.terminal leaf885))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf886) (FivePlan.Accepted.terminal leaf887)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf888) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf889) (FivePlan.Accepted.terminal leaf890)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf891) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf892) (FivePlan.Accepted.terminal leaf893))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf894) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf895) (FivePlan.Accepted.terminal leaf896)))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf897) (FivePlan.Accepted.terminal leaf898)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf899) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf900) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf901) (FivePlan.Accepted.terminal leaf902)) (FivePlan.Accepted.terminal leaf903)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf904) (FivePlan.Accepted.terminal leaf905)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf906) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf907) (FivePlan.Accepted.terminal leaf908)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf909) (FivePlan.Accepted.terminal leaf910)))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf911) (FivePlan.Accepted.terminal leaf912)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf913) (FivePlan.Accepted.terminal leaf914)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf915) (FivePlan.Accepted.terminal leaf916))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf917) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf918) (FivePlan.Accepted.terminal leaf919)) (FivePlan.Accepted.terminal leaf920))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf921) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf922) (FivePlan.Accepted.terminal leaf923)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf924) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf925) (FivePlan.Accepted.terminal leaf926)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf927) (FivePlan.Accepted.terminal leaf928)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf929) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf930) (FivePlan.Accepted.terminal leaf931)) (FivePlan.Accepted.terminal leaf932))))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf933) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf934) (FivePlan.Accepted.terminal leaf935))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf936) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf937) (FivePlan.Accepted.terminal leaf938)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf939) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf940) (FivePlan.Accepted.terminal leaf941))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf942) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf943) (FivePlan.Accepted.terminal leaf944)))))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf945) (FivePlan.Accepted.terminal leaf946)))))

private theorem checked53 : FivePlan.Accepted 53 [] (region 53) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf947) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf948) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf949) (FivePlan.Accepted.terminal leaf950))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf951) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf952) (FivePlan.Accepted.terminal leaf953)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf954) (FivePlan.Accepted.terminal leaf955))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf956) (FivePlan.Accepted.terminal leaf957)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf958) (FivePlan.Accepted.terminal leaf959)) (FivePlan.Accepted.terminal leaf960)) (FivePlan.Accepted.terminal leaf961)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf962) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf963) (FivePlan.Accepted.terminal leaf964))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf965) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf966) (FivePlan.Accepted.terminal leaf967)))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf968) (FivePlan.Accepted.terminal leaf969))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf970) (FivePlan.Accepted.terminal leaf971)))))

private theorem checked54 : FivePlan.Accepted 54 [] (region 54) := by
  exact (FivePlan.Accepted.terminal leaf972)

private theorem checked55 : FivePlan.Accepted 55 [] (region 55) := by
  exact (FivePlan.Accepted.terminal leaf973)

private theorem checked56 : FivePlan.Accepted 56 [] (region 56) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf974) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf975) (FivePlan.Accepted.terminal leaf976)) (FivePlan.Accepted.terminal leaf977)) (FivePlan.Accepted.terminal leaf978)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf979) (FivePlan.Accepted.terminal leaf980)) (FivePlan.Accepted.terminal leaf981)) (FivePlan.Accepted.terminal leaf982)))) (FivePlan.Accepted.terminal leaf983))

private theorem checked57 : FivePlan.Accepted 57 [] (region 57) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf984) (FivePlan.Accepted.terminal leaf985)) (FivePlan.Accepted.terminal leaf986))

private theorem checked58 : FivePlan.Accepted 58 [] (region 58) := by
  exact (FivePlan.Accepted.terminal leaf987)

private theorem checked59 : FivePlan.Accepted 59 [] (region 59) := by
  exact (FivePlan.Accepted.terminal leaf988)

private theorem checked60 : FivePlan.Accepted 60 [] (region 60) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf989) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf990) (FivePlan.Accepted.terminal leaf991))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf992) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf993) (FivePlan.Accepted.terminal leaf994)))) (FivePlan.Accepted.terminal leaf995)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf996) (FivePlan.Accepted.terminal leaf997)) (FivePlan.Accepted.terminal leaf998))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf999) (FivePlan.Accepted.terminal leaf1000)) (FivePlan.Accepted.terminal leaf1001)) (FivePlan.Accepted.terminal leaf1002))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1003) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1004) (FivePlan.Accepted.terminal leaf1005))) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1006) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1007) (FivePlan.Accepted.terminal leaf1008)))) (FivePlan.Accepted.terminal leaf1009)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1010) (FivePlan.Accepted.terminal leaf1011)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1012) (FivePlan.Accepted.terminal leaf1013))) (FivePlan.Accepted.terminal leaf1014))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1015) (FivePlan.Accepted.terminal leaf1016)) (FivePlan.Accepted.terminal leaf1017)))) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1018) (FivePlan.Accepted.terminal leaf1019)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1020) (FivePlan.Accepted.terminal leaf1021))))

private theorem checked61 : FivePlan.Accepted 61 [] (region 61) := by
  exact (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1022) (FivePlan.Accepted.terminal leaf1023)) (FivePlan.Accepted.terminal leaf1024)) (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1025) (FivePlan.Accepted.terminal leaf1026)) (FivePlan.Accepted.terminal leaf1027)) (FivePlan.Accepted.terminal leaf1028)) (FivePlan.Accepted.split (FivePlan.Accepted.terminal leaf1029) (FivePlan.Accepted.terminal leaf1030)))) (FivePlan.Accepted.terminal leaf1031))

private theorem checked62 : FivePlan.Accepted 62 [] (region 62) := by
  exact (FivePlan.Accepted.terminal leaf1032)

private theorem checked63 : FivePlan.Accepted 63 [] (region 63) := by
  exact (FivePlan.Accepted.terminal leaf1033)

private theorem checked64 : FivePlan.Accepted 64 [] (region 64) := by
  exact (FivePlan.Accepted.terminal leaf1034)

private theorem checked65 : FivePlan.Accepted 65 [] (region 65) := by
  exact (FivePlan.Accepted.terminal leaf1035)

private theorem checked66 : FivePlan.Accepted 66 [] (region 66) := by
  exact (FivePlan.Accepted.terminal leaf1036)

private theorem checked67 : FivePlan.Accepted 67 [] (region 67) := by
  exact (FivePlan.Accepted.terminal leaf1037)

private theorem checked68 : FivePlan.Accepted 68 [] (region 68) := by
  exact (FivePlan.Accepted.terminal leaf1038)

private theorem checked69 : FivePlan.Accepted 69 [] (region 69) := by
  exact (FivePlan.Accepted.terminal leaf1039)

private theorem checked70 : FivePlan.Accepted 70 [] (region 70) := by
  exact (FivePlan.Accepted.terminal leaf1040)

private theorem checked71 : FivePlan.Accepted 71 [] (region 71) := by
  exact (FivePlan.Accepted.terminal leaf1041)

private theorem checked72 : FivePlan.Accepted 72 [] (region 72) := by
  exact (FivePlan.Accepted.terminal leaf1042)

private theorem checked73 : FivePlan.Accepted 73 [] (region 73) := by
  exact (FivePlan.Accepted.terminal leaf1043)

private theorem checked74 : FivePlan.Accepted 74 [] (region 74) := by
  exact (FivePlan.Accepted.terminal leaf1044)

private theorem checked75 : FivePlan.Accepted 75 [] (region 75) := by
  exact (FivePlan.Accepted.terminal leaf1045)

private theorem checked76 : FivePlan.Accepted 76 [] (region 76) := by
  exact (FivePlan.Accepted.terminal leaf1046)

private theorem checked77 : FivePlan.Accepted 77 [] (region 77) := by
  exact (FivePlan.Accepted.terminal leaf1047)

private theorem checked78 : FivePlan.Accepted 78 [] (region 78) := by
  exact (FivePlan.Accepted.terminal leaf1048)

private theorem checked79 : FivePlan.Accepted 79 [] (region 79) := by
  exact (FivePlan.Accepted.terminal leaf1049)

private theorem checked80 : FivePlan.Accepted 80 [] (region 80) := by
  exact (FivePlan.Accepted.terminal leaf1050)

private theorem checked81 : FivePlan.Accepted 81 [] (region 81) := by
  exact (FivePlan.Accepted.terminal leaf1051)

private theorem checked82 : FivePlan.Accepted 82 [] (region 82) := by
  exact (FivePlan.Accepted.terminal leaf1052)

private theorem checked83 : FivePlan.Accepted 83 [] (region 83) := by
  exact (FivePlan.Accepted.terminal leaf1053)

private theorem checked84 : FivePlan.Accepted 84 [] (region 84) := by
  exact (FivePlan.Accepted.terminal leaf1054)

private theorem checked85 : FivePlan.Accepted 85 [] (region 85) := by
  exact (FivePlan.Accepted.terminal leaf1055)

private theorem checked86 : FivePlan.Accepted 86 [] (region 86) := by
  exact (FivePlan.Accepted.terminal leaf1056)

private theorem checked87 : FivePlan.Accepted 87 [] (region 87) := by
  exact (FivePlan.Accepted.terminal leaf1057)

private theorem checked88 : FivePlan.Accepted 88 [] (region 88) := by
  exact (FivePlan.Accepted.terminal leaf1058)

private theorem checked89 : FivePlan.Accepted 89 [] (region 89) := by
  exact (FivePlan.Accepted.terminal leaf1059)

private theorem checked90 : FivePlan.Accepted 90 [] (region 90) := by
  exact (FivePlan.Accepted.terminal leaf1060)

private theorem checked91 : FivePlan.Accepted 91 [] (region 91) := by
  exact (FivePlan.Accepted.terminal leaf1061)

private theorem checked92 : FivePlan.Accepted 92 [] (region 92) := by
  exact (FivePlan.Accepted.terminal leaf1062)

private theorem checked93 : FivePlan.Accepted 93 [] (region 93) := by
  exact (FivePlan.Accepted.terminal leaf1063)

private theorem checked94 : FivePlan.Accepted 94 [] (region 94) := by
  exact (FivePlan.Accepted.terminal leaf1064)

private theorem checked95 : FivePlan.Accepted 95 [] (region 95) := by
  exact (FivePlan.Accepted.terminal leaf1065)

private theorem checked96 : FivePlan.Accepted 96 [] (region 96) := by
  exact (FivePlan.Accepted.terminal leaf1066)

private theorem checked97 : FivePlan.Accepted 97 [] (region 97) := by
  exact (FivePlan.Accepted.terminal leaf1067)

private theorem checked98 : FivePlan.Accepted 98 [] (region 98) := by
  exact (FivePlan.Accepted.terminal leaf1068)

private theorem checked99 : FivePlan.Accepted 99 [] (region 99) := by
  exact (FivePlan.Accepted.terminal leaf1069)

private theorem checked100 : FivePlan.Accepted 100 [] (region 100) := by
  exact (FivePlan.Accepted.terminal leaf1070)

private theorem checked101 : FivePlan.Accepted 101 [] (region 101) := by
  exact (FivePlan.Accepted.terminal leaf1071)

private theorem checked102 : FivePlan.Accepted 102 [] (region 102) := by
  exact (FivePlan.Accepted.terminal leaf1072)

private theorem checked103 : FivePlan.Accepted 103 [] (region 103) := by
  exact (FivePlan.Accepted.terminal leaf1073)

private theorem checked104 : FivePlan.Accepted 104 [] (region 104) := by
  exact (FivePlan.Accepted.terminal leaf1074)

private theorem checked105 : FivePlan.Accepted 105 [] (region 105) := by
  exact (FivePlan.Accepted.terminal leaf1075)

private theorem checked106 : FivePlan.Accepted 106 [] (region 106) := by
  exact (FivePlan.Accepted.terminal leaf1076)

private theorem checked107 : FivePlan.Accepted 107 [] (region 107) := by
  exact (FivePlan.Accepted.terminal leaf1077)

private theorem checked108 : FivePlan.Accepted 108 [] (region 108) := by
  exact (FivePlan.Accepted.terminal leaf1078)

private theorem checked109 : FivePlan.Accepted 109 [] (region 109) := by
  exact (FivePlan.Accepted.terminal leaf1079)

private theorem checked110 : FivePlan.Accepted 110 [] (region 110) := by
  exact (FivePlan.Accepted.terminal leaf1080)

private theorem checked111 : FivePlan.Accepted 111 [] (region 111) := by
  exact (FivePlan.Accepted.terminal leaf1081)

private theorem checked112 : FivePlan.Accepted 112 [] (region 112) := by
  exact (FivePlan.Accepted.terminal leaf1082)

private theorem checked113 : FivePlan.Accepted 113 [] (region 113) := by
  exact (FivePlan.Accepted.terminal leaf1083)

private theorem checked114 : FivePlan.Accepted 114 [] (region 114) := by
  exact (FivePlan.Accepted.terminal leaf1084)

private theorem checked115 : FivePlan.Accepted 115 [] (region 115) := by
  exact (FivePlan.Accepted.terminal leaf1085)

private theorem checked116 : FivePlan.Accepted 116 [] (region 116) := by
  exact (FivePlan.Accepted.terminal leaf1086)

private theorem checked117 : FivePlan.Accepted 117 [] (region 117) := by
  exact (FivePlan.Accepted.terminal leaf1087)

private theorem checked118 : FivePlan.Accepted 118 [] (region 118) := by
  exact (FivePlan.Accepted.terminal leaf1088)

private theorem checked119 : FivePlan.Accepted 119 [] (region 119) := by
  exact (FivePlan.Accepted.terminal leaf1089)

private theorem checked120 : FivePlan.Accepted 120 [] (region 120) := by
  exact (FivePlan.Accepted.terminal leaf1090)

private theorem checked121 : FivePlan.Accepted 121 [] (region 121) := by
  exact (FivePlan.Accepted.terminal leaf1091)

private theorem checked122 : FivePlan.Accepted 122 [] (region 122) := by
  exact (FivePlan.Accepted.terminal leaf1092)

private theorem checked123 : FivePlan.Accepted 123 [] (region 123) := by
  exact (FivePlan.Accepted.terminal leaf1093)

private theorem checked124 : FivePlan.Accepted 124 [] (region 124) := by
  exact (FivePlan.Accepted.terminal leaf1094)

private theorem checked125 : FivePlan.Accepted 125 [] (region 125) := by
  exact (FivePlan.Accepted.terminal leaf1095)

private theorem checked126 : FivePlan.Accepted 126 [] (region 126) := by
  exact (FivePlan.Accepted.terminal leaf1096)

private theorem checked127 : FivePlan.Accepted 127 [] (region 127) := by
  exact (FivePlan.Accepted.terminal leaf1097)

theorem checked (i : Fin (2^7)) : FivePlan.Accepted i [] (region i) := by
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127

end SubadditiveProphet.Budgets.FiveCertificate

namespace SubadditiveProphet.Budgets

/-- The five-record overlap domain below the unanimous frequency `1/5`. -/
theorem harris_budget_five_small {x z s m : ℝ}
    (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1/5) (hz₁ : 0 ≤ z) (hz₂ : x+z ≤ 1)
    (hs : x+3*z/5 ≤ s) (hs₂ : s ≤ 1) (hm : x+z/3 ≤ m) (hms : m ≤ s) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m :=
  fiveSmall_of_plans FiveCertificate.region FiveCertificate.checked hx₁ hx₂ hz₁ hz₂ hs hs₂ hm hms

end SubadditiveProphet.Budgets
