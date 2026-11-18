import SubadditiveProphet.Budgets.Interval
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! A rational certificate for the three-date selector. The table stores lower
enclosures of the 136 grid exponentials, with one unit in the last place for
their upper enclosures. Every table entry is checked against Taylor bounds. -/
namespace SubadditiveProphet.Budgets.ThreeSelector
open Interval
open scoped BigOperators

set_option maxRecDepth 10000

def bins : ℕ := 135
def expScale : ℕ := 10^12
def weightScale : ℕ := 10^7
def rFloor : ℕ := 367879441171
def rCeil : ℕ := 367879441172
def eCeil : ℕ := 1006018036055

def gridUnits (i : ℕ) : ℕ :=
  match i / 8 with
  | 0 => (#[1000000000000, 998001998667, 996007989343, 994017964053, 992031914837, 990049833749, 988071712861, 986097544262] : Array ℕ).getD (i % 8) 0
  | 1 => (#[984127320055, 982161032358, 980198673306, 978240235051, 976285709757, 974335089608, 972388366801, 970445533548] : Array ℕ).getD (i % 8) 0
  | 2 => (#[968506582079, 966571504637, 964640293483, 962712940891, 960789439152, 958869780572, 956953957473, 955041962190] : Array ℕ).getD (i % 8) 0
  | 3 => (#[953133787077, 951229424500, 949328866842, 947432106501, 945539135890, 943649947436, 941764533584, 939882886791] : Array ℕ).getD (i % 8) 0
  | 4 => (#[938004999530, 936130864291, 934260473577, 932393819905, 930530895811, 928671693841, 926816206559, 924964426543] : Array ℕ).getD (i % 8) 0
  | 5 => (#[923116346386, 921271958696, 919431256095, 917594231220, 915760876723, 913931185271, 912105149545, 910282762240] : Array ℕ).getD (i % 8) 0
  | 6 => (#[908464016068, 906648903753, 904837418035, 903029551668, 901225297421, 899424648075, 897627596430, 895834135296] : Array ℕ).getD (i % 8) 0
  | 7 => (#[894044257500, 892257955882, 890475223297, 888696052614, 886920436717, 885148368502, 883379840882, 881614846783] : Array ℕ).getD (i % 8) 0
  | 8 => (#[879853379144, 878095430920, 876340995079, 874590064603, 872842632488, 871098691745, 869358235398, 867621256485] : Array ℕ).getD (i % 8) 0
  | 9 => (#[865887748059, 864157703184, 862431114942, 860707976425, 858988280741, 857272021011, 855559190371, 853849781968] : Array ℕ).getD (i % 8) 0
  | 10 => (#[852143788966, 850441204540, 848742021880, 847046234189, 845353834684, 843664816596, 841979173168, 840296897658] : Array ℕ).getD (i % 8) 0
  | 11 => (#[838617983337, 836942423488, 835270211411, 833601340415, 831935803826, 830273594981, 828614707232, 826959133943] : Array ℕ).getD (i % 8) 0
  | 12 => (#[825306868491, 823657904268, 822012234678, 820369853137, 818730753077, 817094927942, 815462371187, 813833076282] : Array ℕ).getD (i % 8) 0
  | 13 => (#[812207036711, 810584245970, 808964697566, 807348385022, 805735301873, 804125441666, 802518797962, 800915364334] : Array ℕ).getD (i % 8) 0
  | 14 => (#[799315134369, 797718101665, 796124259835, 794533602503, 792946123306, 791361815895, 789780673932, 788202691093] : Array ℕ).getD (i % 8) 0
  | 15 => (#[786627861066, 785056177551, 783487634262, 781922224925, 780359943278, 778800783071, 777244738068, 775691802046] : Array ℕ).getD (i % 8) 0
  | 16 => (#[774141968792, 772595232106, 771051585803, 769511023707, 767973539656, 766439127501, 764907781102, 763379494336] : Array ℕ).getD (i % 8) 0
  | _ => 0

private def gridCheck (i : ℕ) : Bool :=
  let B := Box.expPoint (-(i:ℚ)/500) 16
  decide ((gridUnits i:ℚ)/expScale ≤ B.lo ∧ B.hi ≤ ((gridUnits i:ℚ)+1)/expScale)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem grid_certificate : ((List.range 136).all gridCheck) = true := by decide +kernel

/-- The floor of the selector weight times (10^7). The numerator uses the
upper enclosure for the exponential at the left endpoint of the bin. -/
def weightUnits (i : ℕ) : ℕ :=
  min weightScale
    (weightScale*(rCeil+expScale)*(expScale-(gridUnits i+1))*500^2 /
      (rCeil*eCeil*(bins-i)^2))

/-- A lower bound on the kernel at the right endpoints, times (10^{24}).
Nonpositive bounds are replaced by zero and those cells are omitted. -/
def kernelUnits (i j h : ℕ) : ℕ :=
  rFloor*(gridUnits (i+1)+gridUnits (j+1)+gridUnits (h+1))-eCeil*expScale

private def gridPrefix (i : ℕ) : ℕ :=
  match i / 8 with
  | 0 => (#[0, 998001998667, 1994009988010, 2988027952063, 3980059866900, 4970109700649, 5958181413510, 6944278957772] : Array ℕ).getD (i % 8) 0
  | 1 => (#[7928406277827, 8910567310185, 9890765983491, 10869006218542, 11845291928299, 12819627017907, 13792015384708, 14762460918256] : Array ℕ).getD (i % 8) 0
  | 2 => (#[15730967500335, 16697539004972, 17662179298455, 18624892239346, 19585681678498, 20544551459070, 21501505416543, 22456547378733] : Array ℕ).getD (i % 8) 0
  | 3 => (#[23409681165810, 24360910590310, 25310239457152, 26257671563653, 27203210699543, 28146860646979, 29088625180563, 30028508067354] : Array ℕ).getD (i % 8) 0
  | 4 => (#[30966513066884, 31902643931175, 32836904404752, 33769298224657, 34699829120468, 35628500814309, 36555317020868, 37480281447411] : Array ℕ).getD (i % 8) 0
  | 5 => (#[38403397793797, 39324669752493, 40244101008588, 41161695239808, 42077456116531, 42991387301802, 43903492451347, 44813775213587] : Array ℕ).getD (i % 8) 0
  | 6 => (#[45722239229655, 46628888133408, 47533725551443, 48436755103111, 49337980400532, 50237405048607, 51135032645037, 52030866780333] : Array ℕ).getD (i % 8) 0
  | 7 => (#[52924911037833, 53817168993715, 54707644217012, 55596340269626, 56483260706343, 57368409074845, 58251788915727, 59133403762510] : Array ℕ).getD (i % 8) 0
  | 8 => (#[60013257141654, 60891352572574, 61767693567653, 62642283632256, 63515126264744, 64386224956489, 65255583191887, 66123204448372] : Array ℕ).getD (i % 8) 0
  | 9 => (#[66989092196431, 67853249899615, 68715681014557, 69576388990982, 70435377271723, 71292649292734, 72148208483105, 73002058265073] : Array ℕ).getD (i % 8) 0
  | 10 => (#[73854202054039, 74704643258579, 75553385280459, 76400431514648, 77245785349332, 78089450165928, 78931429339096, 79771726236754] : Array ℕ).getD (i % 8) 0
  | 11 => (#[80610344220091, 81447286643579, 82282556854990, 83116158195405, 83948093999231, 84778367594212, 85606982301444, 86433941435387] : Array ℕ).getD (i % 8) 0
  | 12 => (#[87259248303878, 88082906208146, 88904918442824, 89725288295961, 90544019049038, 91361113976980, 92176576348167, 92990409424449] : Array ℕ).getD (i % 8) 0
  | 13 => (#[93802616461160, 94613200707130, 95422165404696, 96229513789718, 97035249091591, 97839374533257, 98641893331219, 99442808695553] : Array ℕ).getD (i % 8) 0
  | 14 => (#[100242123829922, 101039841931587, 101835966191422, 102630499793925, 103423445917231, 104214807733126, 105004588407058, 105792791098151] : Array ℕ).getD (i % 8) 0
  | 15 => (#[106579418959217, 107364475136768, 108147962771030, 108929884995955, 109710244939233, 110489045722304, 111266290460372, 112041982262418] : Array ℕ).getD (i % 8) 0
  | 16 => (#[112816124231210, 113588719463316, 114359771049119, 115129282072826, 115897255612482, 116663694739983, 117428602521085, 118191982015421] : Array ℕ).getD (i % 8) 0
  | _ => 0

private def gridPrefixCheck (i : ℕ) : Bool :=
  decide (gridPrefix (i+1) = gridPrefix i + gridUnits (i+1))

set_option maxRecDepth 10000 in
private theorem grid_prefix_certificate : ((List.range bins).all gridPrefixCheck) = true := by decide +kernel

private def signedKernelUnits (i j h : ℕ) : ℤ :=
  (rFloor:ℤ)*(gridUnits (i+1)+gridUnits (j+1)+gridUnits (h+1)) - (eCeil:ℤ)*expScale

/-- Sum over the ordered upper triangle by using the linearity of the kernel
in the final grid exponential. Here j is the smaller of the two other bins. -/
private def upperStrip (i j : ℕ) : ℤ :=
  let ub := 133-i-j
  let count := ub-j
  (count:ℤ)*((rFloor:ℤ)*(gridUnits (i+1)+gridUnits (j+1))-(eCeil:ℤ)*expScale) +
    (rFloor:ℤ)*((gridPrefix ub:ℤ)-gridPrefix j)

private def compactSection (i : ℕ) : ℤ :=
  ((List.range ((134-i)/2)).map fun j =>
    (weightUnits (min i j):ℤ)*(2*upperStrip i j-signedKernelUnits i j j)).sum

/-- Reflect the upper triangle, subtracting the duplicate diagonal. -/
def sectionUnits (i : ℕ) : ℕ := (compactSection i).toNat

private def sectionTable : List ℕ := (List.range bins).map sectionUnits

def totalUnits : ℕ := sectionTable.sum

def sectionCapUnits : ℕ := sectionTable.foldl max 0

def weightedTotal : ℚ := (totalUnits:ℚ)/(weightScale*expScale^2*500^3 : ℕ)
def weightedSectionCap : ℚ := (sectionCapUnits:ℚ)/(weightScale*expScale^2*500^2 : ℕ)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem selector_certificate :
    (222026/10^11 : ℚ) < ((rFloor:ℚ)/expScale)^3 *
      (weightedTotal - 3*(2/500)*weightedSectionCap) := by
  decide +kernel

open Finset

private theorem listSum_range {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, ih]; simp

private theorem gridPrefix_eq (n : ℕ) (hn : n ≤ bins) :
    gridPrefix n = ∑ j ∈ range n, gridUnits (j+1) := by
  induction n with
  | zero => change gridPrefix 0 = 0; decide +kernel
  | succ n ih =>
      have h := List.all_eq_true.mp grid_prefix_certificate n (List.mem_range.mpr hn)
      have h' : gridPrefix (n+1) = gridPrefix n + gridUnits (n+1) := of_decide_eq_true h
      rw [h', ih (by omega), sum_range_succ]

private theorem upperStrip_eq (i j : ℕ) (hj : j < (134-i)/2) :
    upperStrip i j = ∑ h ∈ Ico j (133-i-j), signedKernelUnits i j h := by
  let ub := 133-i-j
  let bias := (rFloor:ℤ)*(gridUnits (i+1)+gridUnits (j+1)) - (eCeil:ℤ)*expScale
  have hjub : j ≤ ub := by dsimp [ub]; omega
  have hu : ub ≤ bins := by dsimp [ub,bins]; omega
  have hsum : (∑ h ∈ Ico j ub, (gridUnits (h+1):ℤ)) = (gridPrefix ub:ℤ)-gridPrefix j := by
    rw [sum_Ico_eq_sub _ hjub, gridPrefix_eq ub hu, gridPrefix_eq j (hjub.trans hu)]
    push_cast
    rfl
  have he (h : ℕ) : signedKernelUnits i j h = bias + (rFloor:ℤ)*gridUnits (h+1) := by
    unfold signedKernelUnits bias
    ring
  change ((ub-j:ℕ):ℤ)*bias + (rFloor:ℤ)*((gridPrefix ub:ℤ)-gridPrefix j) = _
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul, Nat.card_Ico]

private def cells (u : ℕ) : Finset (ℕ × ℕ) :=
  ((range u) ×ˢ (range u)).filter fun p => p.1+p.2 < u

private theorem mem_cells_iff {u : ℕ} {p : ℕ × ℕ} : p ∈ cells u ↔ p.1+p.2 < u := by
  simp only [cells,mem_filter,mem_product,mem_range]
  omega

private theorem upper_sum (u : ℕ) (f : ℕ × ℕ → ℤ) :
    (∑ p ∈ (cells u).filter (fun p => p.1 ≤ p.2), f p) =
      ∑ j ∈ range ((u+1)/2), ∑ h ∈ Ico j (u-j), f (j,h) := by
  have he : (cells u).filter (fun p => p.1 ≤ p.2) =
      ((range u) ×ˢ (range u)).filter (fun p => p.1+p.2<u ∧ p.1≤p.2) := by
    ext p
    simp [cells,and_assoc]
  rw [he,sum_filter,sum_product]
  simp_rw [← sum_filter]
  have hf (j : ℕ) : ((range u).filter (fun h => j+h<u ∧ j≤h)) = Ico j (u-j) := by
    ext h
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp_rw [hf]
  symm
  apply sum_subset (range_subset_range.mpr (by omega))
  intro j _ hj
  have hj' : (u+1)/2 ≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
  have h : u-j ≤ j := by omega
  simp [Ico_eq_empty_of_le h]

private theorem diagonal_sum (u : ℕ) (f : ℕ × ℕ → ℤ) :
    (∑ p ∈ (cells u).filter (fun p => p.1 = p.2), f p) =
      ∑ j ∈ range ((u+1)/2), f (j,j) := by
  let e : ℕ ↪ ℕ × ℕ := ⟨fun j => (j,j), fun _ _ h => congrArg Prod.fst h⟩
  have he : (cells u).filter (fun p => p.1 = p.2) = (range ((u+1)/2)).map e := by
    ext ⟨j,h⟩
    simp only [mem_filter,mem_cells_iff,mem_map,mem_range,e]
    constructor
    · rintro ⟨hj,rfl⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨d,hd,he⟩
      cases he
      exact ⟨by omega,rfl⟩
  rw [he,sum_map]
  rfl

private theorem symmetric_cells_sum (u : ℕ) (f : ℕ × ℕ → ℤ) (hf : ∀ j h, f (j,h) = f (h,j)) :
    (∑ p ∈ cells u, f p) =
      2*(∑ j ∈ range ((u+1)/2), ∑ h ∈ Ico j (u-j), f (j,h)) - ∑ j ∈ range ((u+1)/2), f (j,j) := by
  let U := (cells u).filter (fun p => p.1 ≤ p.2)
  let L := (cells u).filter (fun p => p.2 < p.1)
  let S := (cells u).filter (fun p => p.1 < p.2)
  let V := (cells u).filter (fun p => p.1 = p.2)
  have hsplit : (∑ p ∈ U, f p)+(∑ p ∈ L, f p) = ∑ p ∈ cells u, f p := by
    simpa [U,L,not_le] using sum_filter_add_sum_filter_not (cells u) (fun p => p.1 ≤ p.2) f
  have hc : (U.filter (fun p => p.1 < p.2)) = S := by
    ext p
    simp only [U,S,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  have hd : (U.filter (fun p => ¬p.1 < p.2)) = V := by
    ext p
    simp only [U,V,mem_filter]
    exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 (le_of_not_gt h.2)⟩,
      fun h => ⟨⟨h.1,h.2.le⟩,by rw [h.2]; exact lt_irrefl _⟩⟩
  have hsplit' : (∑ p ∈ S, f p)+(∑ p ∈ V, f p) = ∑ p ∈ U, f p := by
    simpa only [hc,hd] using sum_filter_add_sum_filter_not U (fun p => p.1 < p.2) f
  have hswap : L.map (Equiv.prodComm ℕ ℕ).toEmbedding = S := by
    ext ⟨j,h⟩
    constructor
    · intro hmem
      obtain ⟨⟨a,b⟩,hab,he⟩ := mem_map.mp hmem
      change (b,a) = (j,h) at he
      cases he
      simpa only [L,S,mem_filter,mem_cells_iff,add_comm] using hab
    · intro hmem
      exact mem_map.mpr ⟨(h,j),by simpa only [L,S,mem_filter,mem_cells_iff,add_comm] using hmem,rfl⟩
  have hsum : (∑ p ∈ S, f p) = ∑ p ∈ L, f p := by
    rw [← hswap,sum_map]
    apply sum_congr rfl
    rintro ⟨j,h⟩ _
    exact hf h j
  have hU := upper_sum u f
  have hV := diagonal_sum u f
  change (∑ p ∈ U, f p) = _ at hU
  change (∑ p ∈ V, f p) = _ at hV
  linarith only [hsplit,hsplit',hsum,hU,hV]

private theorem compactSection_eq (i : ℕ) : compactSection i =
    ∑ p ∈ cells (133-i), (weightUnits (min i (min p.1 p.2)):ℤ)*signedKernelUnits i p.1 p.2 := by
  let f (p : ℕ × ℕ) : ℤ := (weightUnits (min i (min p.1 p.2)):ℤ)*signedKernelUnits i p.1 p.2
  have hf j h : f (j,h) = f (h,j) := by
    dsimp [f]
    rw [min_comm j h]
    simp only [signedKernelUnits]
    ring
  have hsum := symmetric_cells_sum (133-i) f hf
  change compactSection i = ∑ p ∈ cells (133-i), f p
  rw [hsum,compactSection,listSum_range,show (133-i+1)/2 = (134-i)/2 by omega]
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  apply congrArg₂ (·-·)
  · rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [upperStrip_eq i j (mem_range.mp hj),mul_left_comm]
    apply congrArg (fun z : ℤ => 2*z)
    rw [mul_sum]
    apply sum_congr rfl
    intro h hh
    have hjh := (mem_Ico.mp hh).1
    simp [f,min_eq_left hjh]
  · apply sum_congr rfl
    intro j _
    simp [f]

private def affineCheck (i : ℕ) : Bool := decide (996184991944 ≤ gridUnits i + 1827862371*i)

set_option maxRecDepth 10000 in
theorem grid_affine_certificate : ((List.range 136).all affineCheck) = true := by decide +kernel

private theorem kernel_nonneg {i j h : ℕ} (hcell : i+j+h+3 ≤ bins) :
    eCeil*expScale ≤ rFloor*(gridUnits (i+1)+gridUnits (j+1)+gridUnits (h+1)) := by
  have hbin : i+j+h+3 ≤ 135 := hcell
  have bound_at (n : ℕ) (hn : n < 136) : 996184991944 ≤ gridUnits n + 1827862371*n :=
    of_decide_eq_true (List.all_eq_true.mp grid_affine_certificate n (List.mem_range.mpr hn))
  have ha := bound_at (i+1) (by omega)
  have hb := bound_at (j+1) (by omega)
  have hc := bound_at (h+1) (by omega)
  have hsum : 2741793555747 ≤ gridUnits (i+1)+gridUnits (j+1)+gridUnits (h+1) := by omega
  exact (by decide +kernel : eCeil*expScale ≤ rFloor*2741793555747).trans (Nat.mul_le_mul_left _ hsum)

private theorem exact_cast_kernel {i j h : ℕ} (hc : i+j+h+3 ≤ bins) :
    (kernelUnits i j h:ℤ) = signedKernelUnits i j h := by
  unfold kernelUnits signedKernelUnits
  rw [Nat.cast_sub (kernel_nonneg hc)]
  push_cast
  rfl

/-- The prefix computation exactly sums the lower kernel weights of all
ordered cells, counting the equal-bin cases once. -/
theorem sectionUnits_eq (i : ℕ) : sectionUnits i =
    ∑ j ∈ range (133-i), ∑ h ∈ range (133-i-j), weightUnits (min i (min j h))*kernelUnits i j h := by
  let f (p : ℕ × ℕ) : ℕ := weightUnits (min i (min p.1 p.2))*kernelUnits i p.1 p.2
  have hi : compactSection i = ((∑ p ∈ cells (133-i), f p : ℕ) : ℤ) := by
    rw [compactSection_eq]
    push_cast
    apply sum_congr rfl
    intro p hp
    have hc : i+p.1+p.2+3 ≤ bins := by
      have h := mem_cells_iff.mp hp
      dsimp [bins]
      omega
    simp only [f, Nat.cast_mul, exact_cast_kernel hc]
  unfold sectionUnits
  rw [hi, Int.toNat_natCast]
  unfold cells
  rw [sum_filter,sum_product]
  simp_rw [← sum_filter]
  apply sum_congr rfl
  intro j hj
  have h : (range (133-i)).filter (fun h => j+h<133-i) = range (133-i-j) := by
    ext h
    simp only [mem_filter,mem_range]
    omega
  rw [h]

attribute [irreducible] gridUnits gridPrefix sectionUnits

noncomputable section
open Real

/-- Exponential correction for at most three fifths of one percent duplicated tests. -/
def correction : ℝ := exp (3/500)

def kernel (s t u : ℝ) : ℝ := r*(exp (-s)+exp (-t)+exp (-u))-correction

def horizon : ℝ := 27/100

/-- Upper bound on the chosen fraction in cells whose first fixed date is s. -/
def quota (s : ℝ) : ℝ :=
  2*(1+c/(2*r))*(1-exp (-s))/(correction*(horizon-s)^2)

private theorem scale_pos : 0 < (expScale : ℝ) := by norm_num [expScale]

private theorem r_enclosure : (rFloor:ℝ)/expScale ≤ r ∧ r ≤ (rCeil:ℝ)/expScale := by
  have h := Box.contains_expPoint (-1) 24 (by decide) (by norm_num)
  have hw := h.weaken (J := ⟨(rFloor:ℚ)/expScale,(rCeil:ℚ)/expScale⟩)
    (by decide +kernel) (by decide +kernel)
  simp only [Box.Contains] at hw
  push_cast at hw
  simpa [r] using hw

private theorem correction_enclosure : correction ≤ (eCeil:ℝ)/expScale := by
  have h := Box.contains_expPoint (3/500) 15 (by decide) (by norm_num)
  have hw := h.weaken (J := ⟨1,(eCeil:ℚ)/expScale⟩) (by decide +kernel) (by decide +kernel)
  have hb := hw.2
  change exp (((3/500 : ℚ):ℝ)) ≤ (((eCeil:ℚ)/expScale:ℚ):ℝ) at hb
  push_cast at hb
  simpa only [correction] using hb

theorem grid_enclosure (i : ℕ) (hi : i ≤ bins) :
    (gridUnits i : ℝ)/expScale ≤ exp (-(i:ℝ)/500) ∧
      exp (-(i:ℝ)/500) ≤ ((gridUnits i : ℝ)+1)/expScale := by
  have hb : i < 136 := by simpa [bins, Nat.lt_succ_iff] using hi
  have hcheck := List.all_eq_true.mp grid_certificate i (List.mem_range.mpr hb)
  have hc : (gridUnits i : ℚ)/expScale ≤ (Box.expPoint (-(i:ℚ)/500) 16).lo ∧
      (Box.expPoint (-(i:ℚ)/500) 16).hi ≤ ((gridUnits i : ℚ)+1)/expScale := of_decide_eq_true hcheck
  have hiQ : (i:ℚ) ≤ 135 := by exact_mod_cast (show i ≤ 135 from hi)
  have hz : |-(i:ℚ)/500| ≤ 1 := by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg i)) (by norm_num))]
    linarith only [hiQ]
  have h := (Box.contains_expPoint (-(i:ℚ)/500) 16 (by decide) hz).weaken
    (J := ⟨(gridUnits i:ℚ)/expScale, ((gridUnits i:ℚ)+1)/expScale⟩) hc.1 hc.2
  simp only [Box.Contains] at h
  push_cast at h
  exact h

theorem cell_kernel_lower {i j h : ℕ} {s t u : ℝ} (hbin : i+j+h+3 ≤ bins)
    (hs : s ≤ ((i:ℝ)+1)/500) (ht : t ≤ ((j:ℝ)+1)/500) (hu : u ≤ ((h:ℝ)+1)/500)
    (hpos : 0 < kernelUnits i j h) : (kernelUnits i j h : ℝ)/(expScale:ℝ)^2 ≤ kernel s t u := by
  have hle : eCeil*expScale ≤ rFloor*(gridUnits (i+1)+gridUnits (j+1)+gridUnits (h+1)) := by
    unfold kernelUnits at hpos
    omega
  have hbound (a : ℕ) (ha : a+1 ≤ bins) (v : ℝ) (hv : v ≤ ((a:ℝ)+1)/500) :
      (gridUnits (a+1) : ℝ)/expScale ≤ exp (-v) := by
    apply (grid_enclosure (a+1) ha).1.trans
    apply exp_le_exp.mpr
    push_cast
    linarith only [hv]
  have hi := hbound i (by omega) s hs
  have hj := hbound j (by omega) t ht
  have hh := hbound h (by omega) u hu
  unfold kernel
  calc
    _ = ((rFloor:ℝ)/expScale)*((gridUnits (i+1):ℝ)/expScale +
        (gridUnits (j+1):ℝ)/expScale + (gridUnits (h+1):ℝ)/expScale) - (eCeil:ℝ)/expScale := by
      unfold kernelUnits
      rw [Nat.cast_sub hle]
      push_cast
      field_simp [scale_pos.ne']
    _ ≤ _ := by
      have hn (n : ℕ) : 0 ≤ (gridUnits n : ℝ)/expScale := div_nonneg (Nat.cast_nonneg _) scale_pos.le
      exact sub_le_sub (mul_le_mul r_enclosure.1 (add_le_add (add_le_add hi hj) hh)
        (add_nonneg (add_nonneg (hn _) (hn _)) (hn _)) (exp_pos (-1)).le) correction_enclosure

private theorem foldl_max_ge (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem le_foldl_max_of_mem {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) (z : ℕ) : a ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (le_max_right z a).trans (foldl_max_ge xs _)
      · exact ih ha _

theorem section_le_cap {i : ℕ} (hi : i < bins) : sectionUnits i ≤ sectionCapUnits :=
  le_foldl_max_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) 0

/-- Lower kernel integral over a section through the specified bin. -/
def weightedSection (i : ℕ) : ℚ := (sectionUnits i:ℚ)/(weightScale*expScale^2*500^2:ℕ)

theorem weighted_total_eq_section_sum : weightedTotal = (∑ i ∈ range bins, weightedSection i)/500 := by
  unfold weightedTotal totalUnits sectionTable weightedSection
  rw [listSum_range]
  push_cast
  rw [← sum_div]
  ring

/-- The within-cell selector has the stated number of pairs on every
section of a uniform residue grid. Each addition permutes the residues. -/
theorem residue_selected_pairs_card {m w : ℕ} (hm : 0 < m) (hw : w ≤ m) (a : Fin m) :
    Fintype.card {p : Fin m × Fin m // (a+p.1+p.2).val < w} = m*w := by
  letI : NeZero m := ⟨hm.ne'⟩
  let e : {p : Fin m × Fin m // (a+p.1+p.2).val < w} ≃ Fin m × Fin w :=
    { toFun := fun p => (p.val.1, ⟨(a+p.val.1+p.val.2).val,p.property⟩)
      invFun := fun p => ⟨(p.1, Fin.castLE hw p.2-(a+p.1)), by
        change (a+p.1+(Fin.castLE hw p.2-(a+p.1))).val < w
        rw [show a+p.1+(Fin.castLE hw p.2-(a+p.1)) = Fin.castLE hw p.2 by abel]
        exact p.2.isLt⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have he : Fin.castLE hw (⟨(a+p.val.1+p.val.2).val,p.property⟩ : Fin w) = a+p.val.1+p.val.2 :=
            Fin.ext rfl
          change Fin.castLE hw (⟨(a+p.val.1+p.val.2).val,p.property⟩ : Fin w)-(a+p.val.1) = p.val.2
          rw [he]
          abel
      right_inv := fun p => by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          change (a+p.1+(Fin.castLE hw p.2-(a+p.1))).val = p.2.val
          rw [show a+p.1+(Fin.castLE hw p.2-(a+p.1)) = Fin.castLE hw p.2 by abel]
          rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem deleted_bin_sections_le {x : ℝ} (μ : Fin bins → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hx : (∑ i, μ i) ≤ x) :
    (∑ i, μ i * (weightedSection i.val:ℝ)) ≤ x*(weightedSectionCap:ℝ) := by
  have hcap : 0 ≤ (weightedSectionCap : ℝ) := by
    apply (Rat.cast_nonneg (K := ℝ)).mpr
    unfold weightedSectionCap
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbound (i : Fin bins) : (weightedSection i.val:ℝ) ≤ (weightedSectionCap:ℝ) := by
    apply (Rat.cast_le (K := ℝ)).mpr
    unfold weightedSection weightedSectionCap
    exact div_le_div_of_nonneg_right (by exact_mod_cast section_le_cap i.isLt) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, μ i * (weightedSectionCap:ℝ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hμ i)
    _ = (∑ i, μ i) * (weightedSectionCap:ℝ) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hx hcap

/-- The erasure loss is at most three times the largest section times the
size of the deleted dates. This composes that bound with the certificate. -/
theorem selector_gain_after_erasure {x whole erased : ℝ}
    (hx : x ≤ 2/500) (hwhole : (weightedTotal:ℝ) ≤ whole)
    (herased : erased ≤ 3*x*(weightedSectionCap:ℝ)) :
    beta < r^3*(whole-erased) := by
  have hcap : 0 ≤ (weightedSectionCap : ℝ) := by
    unfold weightedSectionCap
    positivity
  have hdel : erased ≤ 3*(2/500)*(weightedSectionCap:ℝ) :=
    herased.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) hcap)
  have hgap := sub_le_sub hwhole hdel
  have hcert := (Rat.cast_lt (K := ℝ)).2 selector_certificate
  push_cast at hcert
  have hr : 0 ≤ (rFloor:ℝ)/expScale := by positivity
  have hpositive : 0 ≤ (weightedTotal:ℝ) - 3*(2/500)*(weightedSectionCap:ℝ) := by
    apply nonneg_of_mul_nonneg_right
      (le_of_lt ((show (0:ℝ) < 222026/10^11 by norm_num).trans hcert))
    exact pow_pos (div_pos (by norm_num [rFloor]) scale_pos) _
  calc
    beta < (222026/10^11 : ℝ) := by norm_num [beta]
    _ < _ := hcert
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hr r_enclosure.1 _) hgap hpositive (by unfold r; positivity)

theorem selector_gain_after_binned_erasure {x : ℝ} (hx : x ≤ 2/500) (μ : Fin 3 → Fin bins → ℝ)
    (hμ : ∀ t i, 0 ≤ μ t i) (hmass : ∀ t, (∑ i, μ t i) ≤ x) :
    beta < r^3*((weightedTotal:ℝ) - ∑ t : Fin 3, ∑ i, μ t i * (weightedSection i.val:ℝ)) := by
  apply selector_gain_after_erasure hx le_rfl
  calc
    _ ≤ ∑ _t : Fin 3, x*(weightedSectionCap:ℝ) :=
      sum_le_sum fun t _ => deleted_bin_sections_le (μ t) (hμ t) (hmass t)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The recovered selector gain pays for a shortfall of at most β in the
ordinary budget for the small-overlap square. -/
theorem small_overlap_selector_recovery {x whole erased oldBudget newBudget target : ℝ}
    (hx : x ≤ 2/500) (hwhole : (weightedTotal:ℝ) ≤ whole)
    (herased : erased ≤ 3*x*(weightedSectionCap:ℝ))
    (hold : target ≤ oldBudget+beta)
    (hnew : oldBudget+r^3*(whole-erased) ≤ newBudget) : target < newBudget := by
  have hg := selector_gain_after_erasure hx hwhole herased
  linarith only [hold,hnew,hg]

end

end SubadditiveProphet.Budgets.ThreeSelector
