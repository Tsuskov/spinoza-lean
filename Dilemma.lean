-- A symmetric, simultaneous, one-shot game with pure strategies.
namespace Dilemma
inductive Move where
  | cooperate
  | defect
  deriving DecidableEq
open Move

-- Own move first. Higher payoffs are better.
def payoff : Move → Move → Nat
  | cooperate, cooperate => 3
  | cooperate, defect => 0
  | defect, cooperate => 5
  | defect, defect => 1

def Nash (x y : Move) : Prop :=
  (∀ a, payoff a y ≤ payoff x y) ∧ (∀ b, payoff b x ≤ payoff y x)

theorem dominant (other : Move) :
    payoff cooperate other < payoff defect other := by
  cases other <;> decide

theorem uniqueNash (x y : Move) : Nash x y ↔ x = defect ∧ y = defect := by
  constructor
  · rintro ⟨bestX,bestY⟩
    constructor
    · cases x with
      | cooperate => exact False.elim (Nat.not_le_of_lt (dominant y) (bestX defect))
      | defect => rfl
    · cases y with
      | cooperate => exact False.elim (Nat.not_le_of_lt (dominant x) (bestY defect))
      | defect => rfl
  · rintro ⟨rfl,rfl⟩
    constructor <;> intro a <;> cases a <;> decide

theorem bothCouldDoBetter (x y : Move) (h : Nash x y) :
    payoff x y < payoff cooperate cooperate ∧
    payoff y x < payoff cooperate cooperate := by
  obtain ⟨rfl,rfl⟩ := (uniqueNash x y).mp h
  decide

-- A fixed fine for each defector, even when both defect.
def net (fine : Nat) (own other : Move) : Int :=
  (payoff own other : Int) - if own = defect then (fine : Int) else 0

theorem cooperationNash (fine : Nat) :
    (∀ a, net fine a cooperate ≤ net fine cooperate cooperate) ↔ 2 ≤ fine := by
  constructor
  · intro h
    specialize h defect
    simp [net, payoff] at h
    omega
  · intro h a
    cases a <;> simp [net, payoff] <;> omega

theorem cooperationDominates (fine : Nat) :
    (∀ b, net fine defect b < net fine cooperate b) ↔ 3 ≤ fine := by
  constructor
  · intro h
    specialize h cooperate
    simp [net, payoff] at h
    omega
  · intro h b
    cases b <;> simp [net, payoff] <;> omega

end Dilemma
