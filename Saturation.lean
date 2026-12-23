-- A perfect being? Run with Lean 4.36.0, no imports required.
-- T is a nonempty domain of candidates. A indexes properties we call positive.
-- P x a means x has property a. Perfection means having every property in A.
-- We assume each property has a bearer and any two profiles can be combined.
-- Under those assumptions, perfect and converse give an equivalence.
namespace Profiles
variable {T A : Type} (P : T → A → Prop)

def Realizes (s : A → Prop) : Prop :=
  ∃ x, ∀ a, s a → P x a

-- Restricted saturation: every finitely realizable set of positive atoms has a bearer.
def Saturated : Prop :=
  ∀ s : A → Prop, (∀ l : List A, ∃ x, ∀ a ∈ l, s a → P x a) → Realizes P s

theorem perfect [Nonempty T]
    (single : ∀ a, ∃ x, P x a)
    (join : ∀ x y, ∃ z, ∀ a, P x a ∨ P y a → P z a)
    (sat : Saturated P) : ∃ x, ∀ a, P x a := by
  have finite : ∀ l : List A, ∃ x, ∀ a ∈ l, P x a := by
    intro l
    induction l with
    | nil => exact ⟨Classical.choice ‹Nonempty T›, by simp⟩
    | cons a l ih =>
      obtain ⟨x, hx⟩ := single a
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := join x y
      refine ⟨z, fun b hb => hz b ?_⟩
      rcases List.mem_cons.mp hb with rfl | h
      · exact .inl hx
      · exact .inr (hy b h)
  obtain ⟨x, hx⟩ := sat (fun _ => True) (by
    intro l
    obtain ⟨y, hy⟩ := finite l
    exact ⟨y, fun a h _ => hy a h⟩)
  exact ⟨x, fun a => hx a trivial⟩

theorem converse (h : ∃ x, ∀ a, P x a) : Saturated P := by
  obtain ⟨x, hx⟩ := h
  exact fun _ _ => ⟨x, fun a _ => hx a⟩

-- Every finite list of natural numbers has an upper bound. No number bounds them all.
theorem counterexample : ¬ Saturated (fun x a : Nat => a ≤ x) := by
  intro sat
  obtain ⟨x, hx⟩ := perfect (fun x a : Nat => a ≤ x)
    (fun a => ⟨a, Nat.le_refl a⟩)
    (fun x y => ⟨max x y, fun _ h => h.elim
      (fun l => Nat.le_trans l (Nat.le_max_left x y))
      (fun l => Nat.le_trans l (Nat.le_max_right x y))⟩) sat
  exact Nat.not_succ_le_self x (hx (x + 1))

end Profiles
