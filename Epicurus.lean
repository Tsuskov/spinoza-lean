-- A reconstruction of the problem of evil. E indexes potential harms.
namespace Epicurus

structure World (E : Type) where
  occurs : E → Prop
  knows : E → Prop
  canPrevent : E → Prop
  prevents : E → Prop
  hasSufficientReasonToAllow : E → Prop

namespace World
variable {E : Type} (w : World E)

-- Local consequences of the divine attributes, restricted to these harms.
def informed := ∀ e, w.occurs e → w.knows e
def powerful := ∀ e, w.canPrevent e
def good := ∀ e, w.knows e → w.canPrevent e →
  ¬ w.hasSufficientReasonToAllow e → w.prevents e
def effective := ∀ e, w.prevents e → ¬ w.occurs e

theorem requiresReason (k : w.informed) (p : w.powerful)
    (g : w.good) (eff : w.effective) (e : E) (h : w.occurs e) :
    w.hasSufficientReasonToAllow e := by
  apply Classical.byContradiction
  intro noReason
  exact eff e (g e (k e h) (p e) noReason) h

theorem contradictionOfGratuitousHarm (k : w.informed) (p : w.powerful)
    (g : w.good) (eff : w.effective)
    (harm : ∃ e, w.occurs e ∧ ¬ w.hasSufficientReasonToAllow e) : False := by
  obtain ⟨e, h, noReason⟩ := harm
  exact noReason (w.requiresReason k p g eff e h)

-- Stronger reading of goodness: no exceptions for sufficient reasons.
theorem contradictionOfAnyHarm (k : w.informed) (p : w.powerful)
    (strict : ∀ e, w.knows e → w.canPrevent e → w.prevents e)
    (eff : w.effective) (harm : ∃ e, w.occurs e) : False := by
  obtain ⟨e,h⟩ := harm
  exact eff e (strict e (k e h) (p e)) h

end World

-- One harm occurs, the other is prevented. The reason is stipulated.
def exampleWorld : World Bool where
  occurs e := e = true
  knows _ := True
  canPrevent _ := True
  prevents e := e = false
  hasSufficientReasonToAllow e := e = true

theorem compatible :
    exampleWorld.informed ∧ exampleWorld.powerful ∧ exampleWorld.good ∧
    exampleWorld.effective ∧ (∃ e, exampleWorld.occurs e) ∧
    (∃ e, exampleWorld.prevents e) := by
  refine ⟨fun _ _ => trivial, fun _ => trivial, ?_, ?_, ⟨true,rfl⟩, ⟨false,rfl⟩⟩
  · intro e _ _ h
    cases e with
    | false => rfl
    | true => exact False.elim (h rfl)
  · intro e prevented occurred
    exact Bool.false_ne_true (Eq.trans (Eq.symm prevented) occurred)

end Epicurus
