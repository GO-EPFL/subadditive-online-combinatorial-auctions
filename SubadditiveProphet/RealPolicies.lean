import SubadditiveProphet.Market

namespace SubadditiveProphet
open Finset
noncomputable section

structure RealLaw (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def RealLaw.expect {α : Type} [Fintype α] (p : RealLaw α) (f : α → ℝ) : ℝ :=
  ∑ a, p.mass a*f a

theorem RealLaw.expect_mono {α : Type} [Fintype α] (p : RealLaw α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : p.expect f ≤ p.expect g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

@[simp] theorem RealLaw.expect_const {α : Type} [Fintype α] (p : RealLaw α) (c : ℝ) :
    p.expect (fun _ => c) = c := by simp [RealLaw.expect,←sum_mul,p.total]

def Law.toReal {α : Type} [Fintype α] (p : Law α) : RealLaw α where
  mass a := p.mass a
  nonneg a := by exact_mod_cast p.nonneg a
  total := by exact_mod_cast p.total

theorem Law.expect_toReal {α : Type} [Fintype α] (p : Law α) (f : α → ℚ) :
    p.toReal.expect (fun a => (f a:ℝ)) = (p.expect f : ℝ) := by
  simp [Law.toReal,RealLaw.expect,Law.expect]

variable {α : Type} [DecidableEq α]

/-- Real-valued randomization over the finite actions. The type laws and
valuation support of the constructed markets remain rational. -/
def RealPolicy : List (Buyer α) → Finset α → Type
  | [], _ => Unit
  | b :: bs, S => Fin b.typeCount →
      RealLaw (Action S) × ((X : Action S) → RealPolicy bs (S \ X.val))

def realPolicyWelfare : (bs : List (Buyer α)) → (S : Finset α) → RealPolicy bs S → ℝ
  | [], _, _ => 0
  | b :: bs, S, π => b.law.toReal.expect fun i =>
      (π i).1.expect fun X => ((b.valuation i).value X.val:ℝ) +
        realPolicyWelfare bs (S \ X.val) ((π i).2 X)

theorem realPolicyWelfare_le_online (bs : List (Buyer α)) (S : Finset α) (π : RealPolicy bs S) :
    realPolicyWelfare bs S π ≤ (online bs S:ℝ) := by
  induction bs generalizing S with
  | nil => simp [realPolicyWelfare,online]
  | cons b bs ih =>
    simp only [realPolicyWelfare,online,← Law.expect_toReal]
    apply b.law.toReal.expect_mono
    intro i
    rw [← (π i).1.expect_const ((best S _ : ℚ) : ℝ)]
    apply (π i).1.expect_mono
    intro X
    have h := (Rat.cast_le (K := ℝ)).mpr (le_best S
      (fun X => (b.valuation i).value X.val+online bs (S \ X.val)) X)
    push_cast at h
    exact (add_le_add le_rfl (ih _ _)).trans h

def Policy.toReal : (bs : List (Buyer α)) → (S : Finset α) → Policy bs S → RealPolicy bs S
  | [], _, _ => ()
  | _ :: bs, S, π => fun i => ((π i).1.toReal,fun X => Policy.toReal bs (S \ X.val) ((π i).2 X))

theorem Policy.toReal_welfare (bs : List (Buyer α)) (S : Finset α) (π : Policy bs S) :
    realPolicyWelfare bs S (Policy.toReal bs S π) = (policyWelfare bs S π:ℝ) := by
  induction bs generalizing S with
  | nil => simp [realPolicyWelfare,policyWelfare]
  | cons b bs ih =>
    simp only [realPolicyWelfare, Policy.toReal,policyWelfare,← Law.expect_toReal, Rat.cast_add,ih]

theorem online_isGreatest_realPolicyWelfare (bs : List (Buyer α)) (S : Finset α) :
    IsGreatest (Set.range (realPolicyWelfare bs S)) (online bs S:ℝ) := by
  obtain ⟨π,hπ⟩ := exists_optimal_policy bs S
  refine ⟨⟨Policy.toReal bs S π,by rw [Policy.toReal_welfare,hπ]⟩,?_⟩
  rintro _ ⟨π,rfl⟩
  exact realPolicyWelfare_le_online bs S π

end
end SubadditiveProphet
