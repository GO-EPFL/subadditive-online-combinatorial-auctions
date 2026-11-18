import Mathlib.Tactic

/-! Rational prices for a finite date grid. The boost uses a binomial
approximation to exp(-T), on the same grid as the buyers' survival factors. -/
namespace SubadditiveProphet.Schedule

def w (k : ℕ) : ℚ := 1-1/(k : ℚ)
def r (k : ℕ) : ℚ := (w k)^k
def c (k : ℕ) : ℚ := 1-r k

theorem c_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ c k := by
  unfold c r
  have hw : 0 ≤ w k := sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hk))
  have hw' : w k ≤ 1 := by
    unfold w
    exact sub_le_self _ (by positivity)
  exact sub_nonneg.mpr (pow_le_one₀ hw hw')

def u {k : ℕ} (i : Fin k) : ℚ := (w k)^i.val
def lam {k : ℕ} (i : Fin k) : ℚ := (w k)^(k-(i.val+1))
def a {k : ℕ} (i : Fin k) : ℚ := r k * u i
def A {k : ℕ} (i : Fin k) : ℚ := (1+c k)*a i
def z {k : ℕ} (i : Fin k) : ℚ := lam i*(a i)^2*(2-a i)
def premium {k : ℕ} (i : Fin k) : ℚ := lam i*(a i)^2*c k
def early {k : ℕ} (i : Fin k) : Bool := 500*(i.val+1) ≤ 91*k
def tripleDate {k : ℕ} (i : Fin k) : Bool := 100*(i.val+1) ≤ 27*k
def expT (k : ℕ) : ℚ := (w k)^(91*k/500)
def boost (k : ℕ) : ℚ := 7/25*(r k)^3*c k*expT k*(1-expT k)
def j {k : ℕ} (i : Fin k) : ℚ :=
  (r k)^3*c k*u i*(1-u i)/2 + if early i then boost k else 0

def normalizedBump {k : ℕ} (i : Fin k) : ℚ := j i / premium i

def vertexFraction {k : ℕ} (i : Fin k) : ℚ :=
  if early i then
    let y := normalizedBump i
    y/2+y^2/(8*c k)+y^3/(16*(c k)^2)+5*y^4/(128*(c k)^3)
  else 0

/-- Upper bound on the rebate savings per unit of a full slice. -/
def sliceLoss {k : ℕ} (i : Fin k) : ℚ := 2*z i-lam i*(a i)^2+3*j i

def opening (k : ℕ) : ℚ :=
  let h := (r k)^3*(c k)^3/4 + boost k*(91/500)
  let integralZ := 2*(r k)^3*c k-(r k)^4*(1-(r k)^2)/2
  c k + r k*(c k)^2 - integralZ - 3*(r k)^3*(c k)^2 - 4*h - 22/10^7 + 8703/10^8

def rebate {k : ℕ} (i : Fin k) (mass : ℚ) : ℚ :=
  let v := a i*(1+vertexFraction i)
  let small := z i+j i
  let middle := small+lam i*A i*(v-a i)
  let large := z i+premium i+2*j i
  if mass ≤ a i then mass*small/a i
  else if mass ≤ v then small+lam i*A i*(mass-a i)
  else if mass ≤ A i then middle+(large-middle)*(mass-v)/(A i-v)
  else min (sliceLoss i) (large+lam i*a i*(mass-A i))

theorem w_pos {k : ℕ} (hk : 1 < k) : 0 < w k := by
  have h : (1 : ℚ) < k := by exact_mod_cast hk
  unfold w
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)

theorem w_lt_one {k : ℕ} (hk : 0 < k) : w k < 1 := by
  have h : (0 : ℚ) < k := by exact_mod_cast hk
  unfold w
  exact sub_lt_self _ (by positivity)

theorem c_pos {k : ℕ} (hk : 1 < k) : 0 < c k := by
  unfold c r
  exact sub_pos.mpr (pow_lt_one₀ (w_pos hk).le (w_lt_one (by omega)) (by omega))

theorem r_le_u {k : ℕ} (hk : 1 < k) (i : Fin k) : r k ≤ u i :=
  pow_le_pow_of_le_one (w_pos hk).le (w_lt_one (by omega)).le i.isLt.le

theorem u_le_one {k : ℕ} (hk : 1 < k) (i : Fin k) : u i ≤ 1 :=
  pow_le_one₀ (w_pos hk).le (w_lt_one (by omega)).le

theorem expT_le_u_of_early {k : ℕ} (hk : 1 < k) (i : Fin k) (hi : early i) : expT k ≤ u i := by
  apply pow_le_pow_of_le_one (w_pos hk).le (w_lt_one (by omega)).le
  have h : 500*(i.val+1) ≤ 91*k := by simpa [early] using hi
  omega

theorem lam_pos {k : ℕ} (hk : 1 < k) (i : Fin k) : 0 < lam i :=
  pow_pos (w_pos hk) _

theorem lam_mul_u_mul_w {k : ℕ} (i : Fin k) : lam i * u i * w k = r k := by
  unfold lam u r
  rw [← pow_add, ← pow_succ]
  congr 1
  have hi := i.isLt
  omega

theorem lam_mem {k : ℕ} (i : Fin k) : 0 ≤ lam i ∧ lam i ≤ 1 := by
  have hk : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := i.isLt; omega)
  have h : 0 ≤ w k := by
    unfold w
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) hk
    linarith
  have h' : w k ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨pow_nonneg h _, pow_le_one₀ h h'⟩

end SubadditiveProphet.Schedule
