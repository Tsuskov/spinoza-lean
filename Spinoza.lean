import Saturation

namespace Ethica

structure World (Thing Attribute : Type) where
  inheres : Thing → Thing → Prop
  needs : Thing → Thing → Prop  -- Der Begriff von x setzt den von y voraus.
  has : Thing → Attribute → Prop
  common : Thing → Thing → Prop
  causes : Thing → Thing → Prop

namespace World
variable {T A : Type} (w : World T A)

/-- I, D3. Nur der eigene Begriff darf vorausgesetzt werden. -/
def substance (s : T) : Prop :=
  w.inheres s s ∧ ∀ x, w.needs s x → x = s

/-- I, D5. m ist eine Affektion von s. -/
def modeOf (m s : T) : Prop :=
  m ≠ s ∧ w.inheres m s ∧ w.needs m s

/-- Natürlicher Vorrang als einseitige begriffliche Abhängigkeit. -/
def prior (s m : T) : Prop := w.needs m s ∧ ¬ w.needs s m

theorem p1 {s m : T} (hs : w.substance s) (hm : w.modeOf m s) :
    w.prior s m :=
  ⟨hm.2.2, fun h => hm.1 (hs.2 m h)⟩

def disjointAttrs (s t : T) : Prop := ¬ ∃ a, w.has s a ∧ w.has t a

/-- Zusatzannahme zu I, P2. Jede Gemeinsamkeit zweier Substanzen
zeigt sich in mindestens einem gemeinsamen Attribut. -/
def attributeBridge : Prop :=
  ∀ s t, w.substance s → w.substance t → w.common s t →
    ∃ a, w.has s a ∧ w.has t a

theorem p2 (bridge : w.attributeBridge) {s t : T}
    (hs : w.substance s) (ht : w.substance t) (hd : w.disjointAttrs s t) :
    ¬ w.common s t :=
  fun h => hd (bridge s t hs ht h)

/-- I, A4. Relevante Richtung für den Beweis von P3. -/
def ax4 : Prop := ∀ x y, w.causes x y → w.needs y x

/-- I, A5. Ohne Gemeinsamkeit keine begriffliche Abhängigkeit. -/
def ax5 : Prop := ∀ x y, ¬ w.common x y → ¬ w.needs y x ∧ ¬ w.needs x y

theorem p3 (a4 : w.ax4) (a5 : w.ax5) {x y : T} (h : ¬ w.common x y) :
    ¬ w.causes x y ∧ ¬ w.causes y x :=
  ⟨fun c => (a5 x y h).1 (a4 x y c), fun c => (a5 x y h).2 (a4 y x c)⟩

end World

/-- Zwei Substanzen mit je eigenem Attribut und einer anderen Gemeinsamkeit. -/
def pair : World Bool Bool where
  inheres := Eq
  needs := Eq
  has := Eq
  common := fun _ _ => True
  causes := fun _ _ => False

theorem counterexample :
    pair.ax4 ∧ pair.ax5 ∧ pair.substance false ∧ pair.substance true ∧
    pair.disjointAttrs false true ∧ pair.common false true := by
  refine ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim (h trivial),
    ⟨rfl, fun _ h => Eq.symm h⟩, ⟨rfl, fun _ h => Eq.symm h⟩, ?_, trivial⟩
  rintro ⟨a, h, k⟩
  exact Bool.false_ne_true (Eq.trans h (Eq.symm k))

end Ethica

namespace Ethica.World
variable {T A : Type} (w : World T A)

/-- D2. Gleichartige Dinge teilen hier ein Attribut. -/
def finiteInKind (limits : T → T → Prop) (x : T) : Prop :=
  ∃ y, y ≠ x ∧ limits y x ∧ ∃ a, w.has x a ∧ w.has y a

/-- D4. 'has' bezeichnet vom Intellekt als wesensbildend erfasste Merkmale. -/
def attrOf (s : T) (a : A) : Prop := w.substance s ∧ w.has s a

def ax1 : Prop := ∀ x, w.inheres x x ∨ ∃ y, y ≠ x ∧ w.inheres x y
def ax2 : Prop := ∀ x, (¬ ∃ y, y ≠ x ∧ w.needs x y) → w.needs x x

/-- A3, auf bestimmte Ursachen und das notwendige Folgen beschränkt. -/
def ax3 (follows : T → Prop) : Prop :=
  ∀ y, follows y ↔ ∃ x, w.causes x y

def sameAttrs (x y : T) : Prop := ∀ a, w.has x a ↔ w.has y a
def sameModes (x y : T) : Prop := ∀ m, w.modeOf m x ↔ w.modeOf m y

/-- A1 allein liefert kein Identitätskriterium. -/
def extensionality : Prop :=
  ∀ x y, w.sameAttrs x y → w.sameModes x y → x = y

theorem p4 (ext : w.extensionality) {x y : T} (hne : x ≠ y) :
    ¬ w.sameAttrs x y ∨ ¬ w.sameModes x y := by
  by_cases h : w.sameAttrs x y
  · exact .inr fun k => hne (ext x y h k)
  · exact .inl h

/-- Zwei Lesarten des Absehens von Affektionen in P5 als explizite Prämissen. -/
structure Individuation : Prop where
  essence : ∀ x y a, w.attrOf x a → w.attrOf y a → w.sameAttrs x y
  modes : ∀ x y, w.substance x → w.substance y → w.sameAttrs x y → w.sameModes x y

theorem p5 (ext : w.extensionality) (ind : w.Individuation)
    {x y : T} {a : A} (hx : w.attrOf x a) (hy : w.attrOf y a) : x = y := by
  have h := ind.essence x y a hx hy
  exact Classical.byContradiction fun ne =>
    (w.p4 ext ne).elim (fun f => f h) (fun f => f (ind.modes x y hx.1 hy.1 h))

theorem p6 (ext : w.extensionality) (ind : w.Individuation)
    (bridge : w.attributeBridge) (a4 : w.ax4) (a5 : w.ax5)
    {x y : T} (hx : w.substance x) (hy : w.substance y) (ne : x ≠ y) :
    ¬ w.causes x y := by
  apply (w.p3 a4 a5 (w.p2 bridge hx hy ?_)).1
  rintro ⟨a, ha, hb⟩
  exact ne (w.p5 ext ind ⟨hx, ha⟩ ⟨hy, hb⟩)

/-- Alternativer Beweis des Korollars zu VI aus D3 und A4. -/
theorem p6cor (a4 : w.ax4) {s : T} (hs : w.substance s) :
    ¬ ∃ x, x ≠ s ∧ w.causes x s := by
  rintro ⟨x, ne, c⟩
  exact ne (hs.2 x (a4 x s c))

theorem p8 (ext : w.extensionality) (ind : w.Individuation)
    (limits : T → T → Prop)
    (like : ∀ x y, w.substance x → limits y x → w.substance y)
    {s : T} (hs : w.substance s) : ¬ w.finiteInKind limits s := by
  rintro ⟨y, ne, l, a, ha, hb⟩
  exact ne (w.p5 ext ind ⟨like s y hs l, hb⟩ ⟨hs, ha⟩)

/-- IX. Mehr Realität als echte Inklusion der Wesensmerkmale gelesen. -/
def richer (x y : T) : Prop :=
  (∀ a, w.attrOf y a → w.attrOf x a) ∧
  ∃ a, w.attrOf x a ∧ ¬ w.attrOf y a

theorem p9 {x y : T} (hy : w.substance y) (h : w.richer x y) :
    (∀ a, w.has y a → w.has x a) ∧ ∃ a, w.has x a ∧ ¬ w.has y a := by
  obtain ⟨all, a, ha, hn⟩ := h
  exact ⟨fun b hb => (all b ⟨hy, hb⟩).2, a, ha.2, fun hb => hn ⟨hy, hb⟩⟩

theorem p10 (requires : A → T → Prop)
    (transfer : ∀ s a x, w.attrOf s a → requires a x → w.needs s x)
    {s : T} {a : A} (ha : w.attrOf s a) :
    ∀ x, requires a x → x = s :=
  fun x h => ha.1.2 x (transfer s a x ha h)

end Ethica.World

namespace Ethica
variable {T A : Type}

/-- D7. Frei heißt aus eigener Natur notwendig und allein selbstbestimmt. -/
def free (necessary : T → Prop) (determines : T → T → Prop) (x : T) : Prop :=
  necessary x ∧ determines x x ∧ ∀ y, determines y x → y = x

def ax6 {I : Type} (trueIdea agreesWithObject : I → Prop) : Prop :=
  ∀ i, trueIdea i → agreesWithObject i

structure Interpretation (T A : Type) extends World T A where
  entailsExistence : T → Prop
  conceivableAbsence : T → Prop
  expressesInfinite : A → Prop
  existenceFromDefinition : A → Prop

namespace Interpretation
variable (i : Interpretation T A)

/-- D1, erste Formulierung. -/
def causaSui (x : T) : Prop := i.entailsExistence x

/-- D8, auf die durch Attribute ausgedrückten Wesen angewandt. -/
def eternal (a : A) : Prop := i.existenceFromDefinition a

/-- D6. A umfasst genau die positiven Wesensattribute, mit unendlicher Teilfolge. -/
def god (x : T) : Prop :=
  i.substance x ∧ (∀ a, i.has x a ∧ i.eternal a ∧ i.expressesInfinite a) ∧
    ∃ f : Nat → A, ∀ m n, f m = f n → m = n

def ax7 : Prop := ∀ x, i.conceivableAbsence x → ¬ i.entailsExistence x

/-- Zusätzlicher Erklärungsgrundsatz für VII. -/
def explanation : Prop :=
  ∀ s, i.substance s → i.causaSui s ∨ ∃ x, x ≠ s ∧ i.causes x s

theorem p7 (a4 : i.ax4) (reason : i.explanation) {s : T} (hs : i.substance s) :
    i.entailsExistence s :=
  (reason s hs).resolve_right (i.toWorld.p6cor a4 hs)

/-- XI, erster Beweis. Notwendigkeit als Undenkbarkeit der Nichtexistenz. -/
theorem p11 (a4 : i.ax4) (reason : i.explanation) (a7 : i.ax7)
    {g : T} (hg : i.god g) : ¬ i.conceivableAbsence g :=
  fun absent => a7 g absent (i.p7 a4 reason hg.1)

theorem p11Exists (a4 : i.ax4) (reason : i.explanation) (a7 : i.ax7)
    (witness : ∃ g, i.god g) : ∃ g, i.god g ∧ ¬ i.conceivableAbsence g := by
  obtain ⟨g, hg⟩ := witness
  exact ⟨g, hg, i.p11 a4 reason a7 hg⟩

end Interpretation
end Ethica

namespace Ethica

/-- Ein Gegenstand, abzählbar viele mögliche Attribute. -/
def one (attrs : Nat → Prop) : Interpretation Unit Nat where
  inheres := Eq
  needs := Eq
  has := fun _ => attrs
  common := fun _ _ => True
  causes := fun _ _ => False
  entailsExistence := fun _ => True
  conceivableAbsence := fun _ => False
  expressesInfinite := fun _ => True
  existenceFromDefinition := fun _ => True

theorem premises (attrs : Nat → Prop) :
    (one attrs).ax4 ∧ (one attrs).explanation ∧ (one attrs).ax7 ∧
    (one attrs).substance () :=
  ⟨fun _ _ h => False.elim h, fun _ _ => .inl trivial,
   fun _ h => False.elim h, rfl, fun _ h => Eq.symm h⟩

theorem withoutGod : ¬ ∃ g, (one (· = 0)).god g := by
  rintro ⟨g, hg⟩
  have h : (1 : Nat) = 0 := (hg.2.1 1).1
  contradiction

theorem withGod :
    ∃ g, (one (fun _ => True)).god g ∧
      ¬ (one (fun _ => True)).conceivableAbsence g := by
  obtain ⟨a4, reason, a7, hs⟩ := premises (fun _ => True)
  exact (one (fun _ => True)).p11Exists a4 reason a7
    ⟨(), hs, fun _ => ⟨trivial, trivial, trivial⟩, id, fun _ _ h => h⟩

end Ethica

namespace Ethica.Interpretation
variable {T A : Type} (i : Interpretation T A)

/-- XI, zweiter Beweis. Der für Nichtexistenz benötigte Teil des
Grundsatzes vom zureichenden Grund, auf Substanzen eingeschränkt. -/
def negativeReason (contradictory : T → Prop) (prevents : T → T → Prop) : Prop :=
  ∀ s, i.substance s → i.conceivableAbsence s →
    contradictory s ∨ ∃ x, i.substance x ∧ i.disjointAttrs x s ∧ prevents x s

theorem p11Second (contradictory : T → Prop) (prevents : T → T → Prop)
    (reason : i.negativeReason contradictory prevents)
    (bridge : i.attributeBridge)
    (contact : ∀ x y, prevents x y → i.common x y)
    (consistent : ∀ g, i.god g → ¬ contradictory g)
    {g : T} (hg : i.god g) : ¬ i.conceivableAbsence g := by
  intro absent
  rcases reason g hg.1 absent with internal | ⟨x, hx, different, blocks⟩
  · exact consistent g hg internal
  · exact i.toWorld.p2 bridge hx hg.1 different (contact x g blocks)

/-- XI, dritter Beweis. A1 nennt einen Träger, identifiziert ihn aber
nicht von sich aus als Substanz. -/
theorem p11Third (actual : T → Prop) (stronger : T → T → Prop)
    (observed : ∃ x, actual x)
    (a1 : i.ax1) (carrier : ∀ x s, actual x → i.inheres x s → i.substance s)
    (a4 : i.ax4) (reason : i.explanation) (a7 : i.ax7)
    (power : ∀ x y, (¬ i.conceivableAbsence x) → i.conceivableAbsence y → stronger x y)
    (maximal : ∀ g, i.god g → ∀ x, ¬ stronger x g)
    {g : T} (hg : i.god g) : ¬ i.conceivableAbsence g := by
  obtain ⟨x, existsNow⟩ := observed
  have support : ∃ s, i.substance s := by
    rcases a1 x with self | ⟨s, _, h⟩
    · exact ⟨x, carrier x x existsNow self⟩
    · exact ⟨s, carrier x s existsNow h⟩
  obtain ⟨s, hs⟩ := support
  have necessary : ¬ i.conceivableAbsence s :=
    fun absent => a7 s absent (i.p7 a4 reason hs)
  intro absent
  exact maximal g hg s (power s g necessary absent)

end Ethica.Interpretation

namespace Ethica

/-- Beide Beweiswege sind auch im Modell ohne D6-Kandidaten anwendbar.
Dort ist ihre gemeinsame Wenn-dann-Aussage leer erfüllt. -/
theorem secondInOne (attrs : Nat → Prop) (zero : attrs 0) {g : Unit} (hg : (one attrs).god g) :
    ¬ (one attrs).conceivableAbsence g := by
  exact (one attrs).p11Second (fun _ => False) (fun _ _ => False)
    (fun _ _ h => False.elim h) (fun _ _ _ _ _ => ⟨0, zero, zero⟩)
    (fun _ _ _ => trivial) (fun _ _ h => h) hg

theorem thirdInOne (attrs : Nat → Prop) {g : Unit} (hg : (one attrs).god g) :
    ¬ (one attrs).conceivableAbsence g := by
  obtain ⟨a4, reason, a7, _⟩ := premises attrs
  exact (one attrs).p11Third (fun _ => True) (fun _ _ => False)
    ⟨(), trivial⟩ (fun _ => .inl rfl) (fun _ _ _ _ => ⟨rfl, fun _ h => Eq.symm h⟩)
    a4 reason a7 (fun _ _ _ h => h) (fun _ _ _ h => h) hg

end Ethica

namespace Ethica.Interpretation
variable {T A W : Type} (i : Interpretation T A)

/-- Konstante Begriffe und Attribute, variable Existenz. Alle Welten
sind voneinander erreichbar (ein S5-Cluster). -/
def compatibleWith (actual : W → T → Prop) (a : A) : Prop :=
  ∀ b, ∃ w s, actual w s ∧ i.substance s ∧ i.has s a ∧ i.has s b

/-- Nur die Eindeutigkeitsaussage von V wird benötigt. -/
def uniqueBearer : Prop :=
  ∀ x y a, i.attrOf x a → i.attrOf y a → x = y

theorem uniqueFromP5 (ext : i.extensionality) (ind : i.Individuation) :
    i.uniqueBearer :=
  fun _ _ _ hx hy => i.toWorld.p5 ext ind hx hy

/-- Aus paarweiser Realisierung mit einem festen Attribut folgt ein
gemeinsamer möglicher Träger, auch bei unendlich vielen Attributen. -/
theorem possibleBearer (actual : W → T → Prop) (a : A)
    (compatible : i.compatibleWith actual a) (unique : i.uniqueBearer) :
    ∃ w s, actual w s ∧ i.substance s ∧ ∀ b, i.has s b := by
  obtain ⟨w, s, hw, hs, ha, _⟩ := compatible a
  refine ⟨w, s, hw, hs, ?_⟩
  intro b
  obtain ⟨_, t, _, ht, hta, htb⟩ := compatible b
  have eq := unique t s a ⟨ht, hta⟩ ⟨hs, ha⟩
  exact eq ▸ htb

/-- Wie viel die Verträglichkeitsannahme unter V bereits aussagt. -/
theorem compatibilityIff (actual : W → T → Prop) (a : A) (unique : i.uniqueBearer) :
    i.compatibleWith actual a ↔ ∃ w s, actual w s ∧ i.substance s ∧ ∀ b, i.has s b := by
  refine ⟨fun h => i.possibleBearer actual a h unique, ?_⟩
  rintro ⟨w, s, hw, hs, all⟩ b
  exact ⟨w, s, hw, hs, all a, all b⟩

/-- XI mit konstruiertem Zeugen. 'semantics' interpretiert die bisher
primitive Denkbarkeit der Abwesenheit durch ein mögliches Fehlen. -/
theorem p11Modal (actual : W → T → Prop)
    (semantics : ∀ s, i.conceivableAbsence s ↔ ∃ w, ¬ actual w s)
    (ext : i.extensionality) (ind : i.Individuation)
    (a4 : i.ax4) (reason : i.explanation) (a7 : i.ax7)
    (f : Nat → A) (inj : ∀ m n, f m = f n → m = n)
    (positive : ∀ a, i.eternal a ∧ i.expressesInfinite a)
    (compatible : i.compatibleWith actual (f 0)) :
    ∃ g, i.god g ∧ ∀ w, actual w g := by
  obtain ⟨_, g, _, hs, all⟩ :=
    i.possibleBearer actual (f 0) compatible (i.uniqueFromP5 ext ind)
  have hg : i.god g := ⟨hs, fun a => ⟨all a, positive a⟩, f, inj⟩
  refine ⟨g, hg, fun w => Classical.byContradiction fun missing => ?_⟩
  exact i.p11 a4 reason a7 hg ((semantics g).mpr ⟨w, missing⟩)

end Ethica.Interpretation

namespace Ethica

/-- Jede natürliche Zahl trägt genau ihr eigenes Attribut. -/
def separate : Interpretation Nat Nat where
  inheres := Eq
  needs := Eq
  has := Eq
  common := Eq
  causes := fun _ _ => False
  entailsExistence := fun _ => True
  conceivableAbsence := fun _ => False
  expressesInfinite := fun _ => True
  existenceFromDefinition := fun _ => True

def presentEverywhere {T W : Type} (_ : W) (_ : T) : Prop := True

theorem individuallyPossible :
    separate.extensionality ∧ separate.Individuation ∧
    separate.ax4 ∧ separate.explanation ∧ separate.ax7 ∧
    (∀ a, separate.eternal a ∧ separate.expressesInfinite a) ∧
    (∀ s, separate.conceivableAbsence s ↔ ∃ w : Unit, ¬ presentEverywhere w s) ∧
    (∀ a, ∃ (w : Unit) (s : Nat), presentEverywhere w s ∧ separate.attrOf s a) ∧ ¬ ∃ g, separate.god g := by
  have eq : ∀ x y, separate.sameAttrs x y → x = y :=
    fun x y h => (h y).mpr rfl
  refine ⟨fun x y h _ => eq x y h, ⟨?_, ?_⟩, fun _ _ h => False.elim h,
    fun _ _ => .inl trivial, fun _ h => False.elim h, fun _ => ⟨trivial, trivial⟩,
    fun _ => ⟨fun h => False.elim h, fun ⟨_, h⟩ => h trivial⟩,
    fun a => ⟨(), a, trivial, ⟨rfl, fun _ h => Eq.symm h⟩, rfl⟩, ?_⟩
  · intro x y a hx hy
    have e : x = y := Eq.trans hx.2 (Eq.symm hy.2)
    subst y
    exact fun _ => Iff.rfl
  · intro x y _ _ h
    obtain rfl := eq x y h
    exact fun _ => Iff.rfl
  · rintro ⟨g, hg⟩
    exact Nat.zero_ne_one (Eq.trans (Eq.symm (hg.2.1 0).1) (hg.2.1 1).1)

end Ethica

namespace Ethica

theorem modalExample :
    ∃ g, (one (fun _ => True)).god g ∧ ∀ w : Bool, presentEverywhere w g := by
  obtain ⟨a4, reason, a7, hs⟩ := premises (fun _ => True)
  exact (one (fun _ => True)).p11Modal (presentEverywhere (W := Bool))
    (fun _ => ⟨fun h => False.elim h, fun ⟨_, h⟩ => h trivial⟩)
    (fun _ _ _ _ => rfl)
    ⟨fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩
    a4 reason a7 id (fun _ _ h => h) (fun _ => ⟨trivial, trivial⟩)
    (fun _ => ⟨false, (), trivial, hs, trivial, trivial⟩)

end Ethica

namespace Ethica.Leibniz

/-- Eigene kleine Begriffssprache für die Analyse von 1676. -/
inductive Concept (P : Type) where
  | atom (p : P)
  | neg (c : Concept P)
  | both (c d : Concept P)

variable {P A T W : Type}

def positive : Concept P → Prop
  | .atom _ => True
  | .neg _ => False
  | .both c d => positive c ∧ positive d

def simple : Concept P → Prop
  | .both _ _ => False
  | _ => True

def perfection (unlimited : P → Prop) (c : Concept P) : Prop :=
  simple c ∧ positive c ∧ ∀ p, c = .atom p → unlimited p

/-- Direkter Widerspruch oder Zerlegung eines der beiden Begriffe. -/
inductive Clash : Concept P → Concept P → Prop where
  | leftNeg (c) : Clash (.neg c) c
  | rightNeg (c) : Clash c (.neg c)
  | left0 {c d e} : Clash c e → Clash (.both c d) e
  | left1 {c d e} : Clash d e → Clash (.both c d) e
  | right0 {c d e} : Clash c d → Clash c (.both d e)
  | right1 {c d e} : Clash c e → Clash c (.both d e)

theorem noClash {u : P → Prop} {c d : Concept P}
    (hc : perfection u c) (hd : perfection u d) : ¬ Clash c d := by
  cases c <;> cases d <;> simp_all [perfection, simple, positive]
  intro h
  cases h

variable (i : Interpretation T A) (actual : W → T → Prop)
  (meaning : A → Concept P)

/-- Semantische Unvereinbarkeit muss durch Begriffsanalyse erkennbar sein. -/
def completeAnalysis : Prop :=
  ∀ a b, (¬ ∃ w s, actual w s ∧ i.substance s ∧ i.has s a ∧ i.has s b) →
    Clash (meaning a) (meaning b)

theorem compatible (u : P → Prop) (perfect : ∀ a, perfection u (meaning a))
    (complete : completeAnalysis i actual meaning) (a : A) :
    i.compatibleWith actual a := by
  intro b
  exact Classical.byContradiction fun h =>
    noClash (perfect a) (perfect b) (complete a b h)

/-- Unter V ist die Vollständigkeitsforderung für Vollkommenheiten
genau so stark wie ein möglicher Träger aller Attribute. -/
theorem analysisIff (u : P → Prop) (perfect : ∀ a, perfection u (meaning a))
    (unique : i.uniqueBearer) (anchor : A) :
    completeAnalysis i actual meaning ↔
      ∃ w s, actual w s ∧ i.substance s ∧ ∀ b, i.has s b := by
  constructor
  · intro complete
    exact i.possibleBearer actual anchor
      (compatible i actual meaning u perfect complete anchor) unique
  · rintro ⟨w, s, hw, hs, all⟩ a b impossible
    exact False.elim (impossible ⟨w, s, hw, hs, all a, all b⟩)

theorem p11Leibniz (u : P → Prop) (perfect : ∀ a, perfection u (meaning a))
    (complete : completeAnalysis i actual meaning)
    (semantics : ∀ s, i.conceivableAbsence s ↔ ∃ w, ¬ actual w s)
    (ext : i.extensionality) (ind : i.Individuation)
    (a4 : i.ax4) (reason : i.explanation) (a7 : i.ax7)
    (f : Nat → A) (inj : ∀ m n, f m = f n → m = n)
    (eternal : ∀ a, i.eternal a ∧ i.expressesInfinite a) :
    ∃ g, i.god g ∧ ∀ w, actual w g :=
  i.p11Modal actual semantics ext ind a4 reason a7 f inj eternal
    (compatible i actual meaning u perfect complete (f 0))

/-- Getrennte Träger liefern einen semantischen Ausschluss ohne begrifflichen
Widerspruch, obwohl jedes Attribut einzeln realisiert ist. -/
theorem countermodel :
    (∀ a : Nat, perfection (fun _ => True) (.atom a)) ∧
    (∀ a, ∃ s, separate.attrOf s a) ∧
    ¬ completeAnalysis separate (presentEverywhere (W := Unit)) Concept.atom ∧
    ¬ ∃ g, separate.god g := by
  have perfect : ∀ a : Nat, perfection (fun _ => True) (.atom a) :=
    fun _ => ⟨trivial, trivial, fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, _, _, _, each, none⟩ := individuallyPossible
  refine ⟨perfect, ?_, ?_, none⟩
  · intro a
    obtain ⟨_, s, _, h⟩ := each a
    exact ⟨s, h⟩
  · intro complete
    apply noClash (perfect 0) (perfect 1)
    apply complete 0 1
    rintro ⟨_, s, _, _, h0, h1⟩
    exact Nat.zero_ne_one (Eq.trans (Eq.symm h0) h1)

end Ethica.Leibniz

namespace Ethica

def Collapse (W : Type) : Prop := ∀ p : W → Prop, ∀ w, p w → ∀ v, p v

namespace Scott
variable {W T : Type}
abbrev Property (W T : Type) := W → T → Prop

def godlike (pos : W → Property W T → Prop) : Property W T :=
  fun w x => ∀ p, pos w p → p w x

def essence (p : Property W T) (w : W) (x : T) : Prop :=
  p w x ∧ ∀ q : Property W T, q w x → ∀ v y, p v y → q v y

def necessaryExistence : Property W T :=
  fun w x => ∀ p, essence p w x → ∀ v, ∃ y, p v y

structure FirstFour (pos : W → Property W T → Prop) : Prop where
  a1 : ∀ w p, pos w (fun v x => ¬ p v x) ↔ ¬ pos w p
  a2 : ∀ w p q, pos w p → (∀ v x, p v x → q v x) → pos w q
  a3 : ∀ w, pos w (godlike pos)
  a4 : ∀ w p, pos w p → ∀ v, pos v p

structure Axioms (pos : W → Property W T → Prop) : Prop extends FirstFour pos where
  a5 : ∀ w, pos w necessaryExistence

namespace FirstFour
variable {pos : W → Property W T → Prop} (h : FirstFour pos)
include h

theorem possible (w : W) (p : Property W T) (hp : pos w p) :
    ∃ v x, p v x := by
  apply Classical.byContradiction
  intro none
  exact (h.a1 w p).mp (h.a2 w p _ hp (fun v x hv _ => none ⟨v, x, hv⟩)) hp

theorem divineEssence {w : W} {x : T} (g : godlike pos w x) :
    essence (godlike pos) w x := by
  refine ⟨g, ?_⟩
  intro q hq v y gy
  have pq : pos w q := Classical.byContradiction fun hn =>
    g _ ((h.a1 w q).mpr hn) hq
  exact gy q (h.a4 w q pq v)

end FirstFour

namespace Axioms
variable {pos : W → Property W T → Prop} (h : Axioms pos)
include h

theorem necessary (w : W) : ∃ x, godlike pos w x := by
  obtain ⟨v, x, g⟩ := h.possible w _ (h.a3 w)
  exact g _ (h.a5 v) _ (h.divineEssence g) w

theorem collapse : Collapse W := by
  intro p w hp v
  obtain ⟨x, gx⟩ := h.necessary w
  obtain ⟨y, gy⟩ := h.necessary v
  exact (h.divineEssence gx).2 (fun u _ => p u) hp v y gy

end Axioms

/-- Ein nichtleeres Modell aller fünf Axiome. -/
theorem singleton : Axioms (fun _ : Unit => fun p : Property Unit Unit => p () ()) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w p; exact Iff.rfl
  · intro w p q hp entails; exact entails () () hp
  · intro w p hp; exact hp
  · intro w p hp v; exact hp
  · intro w p he v; exact ⟨(), he.1⟩

end Scott

/-- Derselbe Zweiweltenfall erfüllt die Leibniz-Erweiterung und damit
auch die Voraussetzungen des modalen Spinoza-Beweises. -/
theorem comparison :
    (∃ g, (one (fun _ => True)).god g ∧ ∀ w : Bool, presentEverywhere w g) ∧
    ¬ Collapse Bool := by
  constructor
  · obtain ⟨a4, reason, a7, hs⟩ := premises (fun _ => True)
    exact Leibniz.p11Leibniz (one (fun _ => True)) (presentEverywhere (W := Bool))
      Leibniz.Concept.atom (fun _ => True) (fun _ => ⟨trivial, trivial, fun _ _ => trivial⟩)
      (fun a b none => False.elim (none ⟨false, (), trivial, hs, trivial, trivial⟩))
      (fun _ => ⟨fun h => False.elim h, fun ⟨_, h⟩ => h trivial⟩)
      (fun _ _ _ _ => rfl)
      ⟨fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => Iff.rfl⟩
      a4 reason a7 id (fun _ _ h => h) (fun _ => ⟨trivial, trivial⟩)
  · intro collapse
    exact Bool.false_ne_true (collapse (fun w => w = true) true rfl false)

end Ethica

namespace Ethica.Scott

def atTrue (_ : Bool) (p : Property Bool Unit) : Prop := p true ()

theorem withoutA5 : FirstFour atTrue ∧ ¬ Collapse Bool ∧
    (∃ x, godlike atTrue true x) ∧ (¬ ∃ x, godlike atTrue false x) ∧
    ¬ atTrue true necessaryExistence := by
  have four : FirstFour atTrue :=
    ⟨fun _ _ => Iff.rfl, fun _ _ _ hp entails => entails true () hp,
      fun _ _ hp => hp, fun _ _ hp _ => hp⟩
  have g : godlike atTrue true () := fun _ hp => hp
  have none : ¬ ∃ x, godlike atTrue false x := by
    rintro ⟨x, gx⟩
    exact Bool.false_ne_true (gx (fun w _ => w = true) rfl)
  exact ⟨four, comparison.2, ⟨(), g⟩, none,
    fun ne => none (ne _ (four.divineEssence g) false)⟩

end Ethica.Scott

namespace Ethica
open Scott
variable {W T : Type}

/-- Eine Aussage ist in einer Welt wahr und in einer anderen falsch. -/
def Contingent (W : Type) := ∃ p : W → Prop, (∃ w, p w) ∧ (∃ v, ¬ p v)

theorem twoWorlds : Contingent Bool :=
  ⟨fun w => w = true, ⟨true, rfl⟩, false, Bool.false_ne_true⟩

namespace Anderson
variable {P : W → Property W T → Prop}

def divine (P : W → Property W T → Prop) : Property W T :=
  fun w x => ∀ p, P w p ↔ ∀ v, p v x

def essential (p : Property W T) (x : T) : Prop :=
  ∀ q : Property W T, (∀ v, q v x) ↔ ∀ v y, p v y → q v y

def ne : Property W T :=
  fun _ x => ∀ p : Property W T, essential p x → ∀ v, ∃ y, p v y

structure Laws (P : W → Property W T → Prop) : Prop where
  a1 : ∀ w p, P w (fun v x => ¬ p v x) → ¬ P w p
  a2 : ∀ w p q, P w p → (∀ v x, p v x → q v x) → P w q
  a3 : ∀ w, P w (divine P)
  a4 : ∀ w p, P w p → ∀ v, P v p
  a5 : ∀ w, P w ne

theorem necessary (h : Laws P) (w : W) : ∃ x, divine P w x := by
  have possible : ∃ v x, divine P v x := by
    apply Classical.byContradiction
    intro none
    exact h.a1 w _ (h.a2 w _ _ (h.a3 w) (fun v x g _ => none ⟨v,x,g⟩)) (h.a3 w)
  obtain ⟨v,x,g⟩ := possible
  exact ⟨x, (g _).mp (h.a3 v) w⟩

theorem model : Laws (fun _ : Bool => fun p : Property Bool Unit => ∀ v, p v ()) ∧
    Contingent Bool := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, twoWorlds⟩
  · exact fun _ _ hn hp => hn true (hp true)
  · exact fun _ _ _ hp sub v => sub v () (hp v)
  · exact fun _ _ _ => Iff.rfl
  · exact fun _ _ hp _ => hp
  · intro _ _ p e v
    exact ⟨(), (e p).mpr (fun _ _ hp => hp) v⟩

end Anderson

namespace Fitting
/-- Reduktion auf Extensionen bei konstantem Bereich. -/
def divine (P : W → (T → Prop) → Prop) (w : W) (x : T) :=
  ∀ p, P w p → p x

structure Laws (P : W → (T → Prop) → Prop) : Prop where
  a1 : ∀ w p, P w (fun x => ¬ p x) ↔ ¬ P w p
  a2 : ∀ w p q, P w p → (∀ x, p x → q x) → P w q
  a3 : ∀ w, P w (divine P w)
  a4 : ∀ w p, P w p → ∀ v, P v p

theorem necessary {P : W → (T → Prop) → Prop} (h : Laws P) (w : W) :
    ∃ x, divine P w x := by
  apply Classical.byContradiction
  intro none
  exact (h.a1 w _).mp (h.a2 w _ _ (h.a3 w) (fun x g _ => none ⟨x,g⟩)) (h.a3 w)

theorem model : Laws (fun _ : Bool => fun p : Unit → Prop => p ()) ∧ Contingent Bool :=
  ⟨⟨fun _ _ => Iff.rfl, fun _ _ _ hp sub => sub () hp,
    fun _ _ hp => hp, fun _ _ hp _ => hp⟩, twoWorlds⟩

end Fitting

namespace Profiles
variable {A : Type}

/-- A indiziert nur die als positiv ausgewählten Eigenschaften. -/
def includes (has : W → T → A → Prop) (w : W) (x y : T) :=
  ∀ a, has w x a → has w y a

structure Laws (has : W → T → A → Prop) : Prop where
  attainable : ∀ a, ∃ w x, has w x a
  stable : ∀ w v x a, has w x a → has v x a
  combine : ∀ w x y, ∃ z, includes has w x z ∧ includes has w y z
  maximal : ∃ w x, ∀ y, includes has w x y → includes has w y x

theorem necessary {has : W → T → A → Prop} (h : Laws has) :
    ∃ x, ∀ w a, has w x a := by
  obtain ⟨w,x,maximal⟩ := h.maximal
  refine ⟨x, ?_⟩
  intro v a
  obtain ⟨u,y,hy⟩ := h.attainable a
  obtain ⟨z,hx,hz⟩ := h.combine w x y
  exact h.stable w v x a (maximal z hx a (hz a (h.stable u w y a hy)))

/-- Ohne Maximalität gibt es beliebig große endliche Anfangsstücke. -/
theorem unbounded :
    let has := fun (_ : Bool) (x a : Nat) => a ≤ x
    (∀ a, ∃ w x, has w x a) ∧
    (∀ w v x a, has w x a → has v x a) ∧
    (∀ w x y, ∃ z, includes has w x z ∧ includes has w y z) ∧
    ¬ ∃ x, ∀ w a, has w x a := by
  refine ⟨fun a => ⟨true,a,Nat.le_refl a⟩, fun _ _ _ _ h => h, ?_, ?_⟩
  · exact fun _ x y => ⟨max x y, fun _ h => Nat.le_trans h (Nat.le_max_left x y),
      fun _ h => Nat.le_trans h (Nat.le_max_right x y)⟩
  · rintro ⟨x,h⟩
    exact Nat.not_succ_le_self x (h true (x+1))

theorem model : Laws (fun (_ : Bool) (x a : Bool) => x = true ∨ a = false) ∧
    Contingent Bool := by
  refine ⟨⟨fun _ => ⟨true,true,.inl rfl⟩, fun _ _ _ _ h => h,
    fun _ _ _ => ⟨true, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩,
    ⟨true,true,fun _ _ _ _ => .inl rfl⟩⟩, twoWorlds⟩

end Profiles
end Ethica

namespace Ethica.Profiles
variable {W T A : Type}

/-- Für stabile Profile in einem nichtleeren Weltenraum sind die vier
Bedingungen zusammen auch notwendig für einen universellen Träger. -/
theorem characterize (has : W → T → A → Prop) (w : W)
    (stable : ∀ u v x a, has u x a → has v x a) :
    Laws has ↔ ∃ x, ∀ v a, has v x a := by
  refine ⟨necessary, ?_⟩
  rintro ⟨x,all⟩
  exact ⟨fun a => ⟨w,x,all w a⟩, stable,
    fun v _ _ => ⟨x,fun a _ => all v a,fun a _ => all v a⟩,
    ⟨w,x,fun _ _ a _ => all w a⟩⟩

end Ethica.Profiles

namespace Ethica.Profiles
variable {T W A : Type}

def boundedChains (r : T → T → Prop) : Prop :=
  ∀ c : T → Prop, (∀ x, c x → ∀ y, c y → r x y ∨ r y x) →
    ∃ z, ∀ x, c x → r x z

namespace Zorn

def below (lt : T → T → Prop) (c : T → Prop) (x : T) := fun y => c y ∧ lt y x

/-- Jeder Eintrag wird aus genau seinen Vorgängern ausgewählt. -/
structure Good (lt : T → T → Prop) (f : (T → Prop) → T) (c : T → Prop) : Prop where
  total : ∀ x, c x → ∀ y, c y → x = y ∨ lt x y ∨ lt y x
  first : ∀ p : T → Prop, (∃ x, c x ∧ p x) →
    ∃ x, c x ∧ p x ∧ ∀ y, c y → lt y x → ¬ p y
  step : ∀ x, c x → x = f (below lt c x)

variable {lt : T → T → Prop} {f : (T → Prop) → T} {c d : T → Prop}

/-- Zwei solche Ketten stimmen bis zum Ende der kürzeren überein. -/
theorem compare (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    (hc : Good lt f c) (hd : Good lt f d) :
    (∀ x, c x → d x ∧ below lt c x = below lt d x) ∨
    (∀ x, d x → c x ∧ below lt d x = below lt c x) := by
  classical
  let common := fun x => c x ∧ d x ∧ below lt c x = below lt d x
  have earlier : ∀ x, common x → ∀ y, lt y x → c y → common y := by
    rintro x ⟨_,_,eq⟩ y hy cy
    have same : ∀ z, lt z x → (c z ↔ d z) := by
      intro z hz
      have e := congrFun eq z
      simp only [below, hz, and_true] at e
      exact iff_of_eq e
    refine ⟨cy, (same y hy).mp cy, funext fun z => propext ?_⟩
    exact ⟨fun ⟨h,l⟩ => ⟨(same z (tr l hy)).mp h,l⟩,
      fun ⟨h,l⟩ => ⟨(same z (tr l hy)).mpr h,l⟩⟩
  by_cases a : ∃ x, c x ∧ ¬ common x
  · by_cases b : ∃ x, d x ∧ ¬ common x
    · obtain ⟨x,cx,nx,mx⟩ := hc.first _ a
      obtain ⟨y,dy,ny,my⟩ := hd.first _ b
      have left : below lt c x = common := by
        funext z; apply propext
        refine ⟨fun ⟨cz,l⟩ => Classical.byContradiction (mx z cz l), fun hz => ⟨hz.1, ?_⟩⟩
        rcases hc.total z hz.1 x cx with e|l|l
        · exact False.elim (nx (e ▸ hz))
        · exact l
        · exact False.elim (nx (earlier z hz x l cx))
      have right : below lt d y = common := by
        funext z; apply propext
        refine ⟨fun ⟨dz,l⟩ => Classical.byContradiction (my z dz l), fun hz => ⟨hz.2.1, ?_⟩⟩
        rcases hd.total z hz.2.1 y dy with e|l|l
        · exact False.elim (ny (e ▸ hz))
        · exact l
        · have cy : c y := (show below lt c z y from hz.2.2.symm ▸
            (show below lt d z y from ⟨dy,l⟩)).1
          exact False.elim (ny (earlier z hz y l cy))
      have eq : x = y := (hc.step x cx).trans
        ((congrArg f (left.trans right.symm)).trans (hd.step y dy).symm)
      subst y
      exact False.elim (nx ⟨cx,dy,left.trans right.symm⟩)
    · right
      intro x dx
      have h : common x := Classical.byContradiction fun n => b ⟨x,dx,n⟩
      exact ⟨h.1,h.2.2.symm⟩
  · left
    intro x cx
    exact (show common x from Classical.byContradiction fun n => a ⟨x,cx,n⟩).2

def unionGood (lt : T → T → Prop) (f : (T → Prop) → T) :=
  fun x => ∃ c, Good lt f c ∧ c x

theorem union_spec (tr : ∀ {x y z}, lt x y → lt y z → lt x z) :
    Good lt f (unionGood lt f) := by
  have past : ∀ c, Good lt f c → ∀ x, c x →
      below lt (unionGood lt f) x = below lt c x := by
    intro c hc x cx
    funext y; apply propext
    refine ⟨?_, fun ⟨cy,l⟩ => ⟨⟨c,hc,cy⟩,l⟩⟩
    rintro ⟨⟨d,hd,dy⟩,l⟩
    rcases compare (lt := lt) tr hc hd with h|h
    · rw [(h x cx).2]; exact ⟨dy,l⟩
    · exact ⟨(h y dy).1,l⟩
  constructor
  · rintro x ⟨c,hc,cx⟩ y ⟨d,hd,dy⟩
    rcases compare (lt := lt) tr hc hd with h|h
    · exact hd.total x (h x cx).1 y dy
    · exact hc.total x cx y (h y dy).1
  · rintro p ⟨x,⟨c,hc,cx⟩,px⟩
    obtain ⟨z,cz,pz,m⟩ := hc.first p ⟨x,cx,px⟩
    refine ⟨z,⟨c,hc,cz⟩,pz,fun y uy l => m y ?_ l⟩
    have h : below lt (unionGood lt f) z y := ⟨uy,l⟩
    rw [past c hc z cz] at h
    exact h.1
  · rintro x ⟨c,hc,cx⟩
    rw [past c hc x cx]; exact hc.step x cx

theorem extend (hc : Good lt f c) (top : ∀ x, c x → lt x (f c))
    (asym : ∀ {x y}, lt x y → ¬ lt y x) :
    Good lt f (fun x => c x ∨ x = f c) := by
  constructor
  · rintro x (cx|rfl) y (cy|rfl)
    · exact hc.total x cx y cy
    · exact .inr (.inl (top x cx))
    · exact .inr (.inr (top y cy))
    · exact .inl rfl
  · intro p witness
    by_cases h : ∃ x, c x ∧ p x
    · obtain ⟨x,cx,px,m⟩ := hc.first p h
      refine ⟨x,.inl cx,px,?_⟩
      rintro y (cy|rfl) l
      · exact m y cy l
      · exact False.elim (asym (top x cx) l)
    · obtain ⟨x,hx,px⟩ := witness
      refine ⟨x,hx,px,?_⟩
      rintro y (cy|rfl) l py
      · exact h ⟨y,cy,py⟩
      · rcases hx with cx|rfl
        · exact h ⟨x,cx,px⟩
        · exact asym l l
  · rintro x (cx|rfl)
    · refine (hc.step x cx).trans (congrArg f (funext fun y => propext ?_))
      refine ⟨fun ⟨cy,l⟩ => ⟨.inl cy,l⟩, ?_⟩
      rintro ⟨cy|rfl,l⟩
      · exact ⟨cy,l⟩
      · exact False.elim (asym (top x cx) l)
    · apply congrArg f
      funext y; apply propext
      refine ⟨fun cy => ⟨.inl cy,top y cy⟩, ?_⟩
      rintro ⟨cy|rfl,l⟩
      · exact cy
      · exact False.elim (asym l l)

end Zorn

/-- Zorns Lemma für Präordnungen. Ohne maximales Element könnte man
jede Kette strikt verlängern, auch die Vereinigung aller guten Ketten. -/
theorem zorn (r : T → T → Prop) (refl : ∀ x, r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) (bounds : boundedChains r) :
    ∃ x, ∀ y, r x y → r y x := by
  classical
  apply Classical.byContradiction
  intro none
  let lt := fun x y => r x y ∧ ¬ r y x
  have trans : ∀ {x y z}, lt x y → lt y z → lt x z :=
    fun {x y z} h k => ⟨tr x y z h.1 k.1,fun rev => h.2 (tr y z x k.1 rev)⟩
  have asym : ∀ {x y}, lt x y → ¬ lt y x := fun h k => h.2 k.1
  obtain ⟨defaultT,_⟩ := bounds (fun _ => False) (fun _ h => False.elim h)
  let chain := fun c : T → Prop => ∀ x, c x → ∀ y, c y → r x y ∨ r y x
  have choose : ∀ c, ∃ z, chain c → ∀ x, c x → lt x z := by
    intro c
    by_cases h : chain c
    · obtain ⟨u,ub⟩ := bounds c h
      have better : ∃ z, lt u z := by
        apply Classical.byContradiction
        intro no
        exact none ⟨u,fun y l => Classical.byContradiction fun n => no ⟨y,l,n⟩⟩
      obtain ⟨z,l,n⟩ := better
      exact ⟨z,fun _ x cx => ⟨tr x u z (ub x cx) l,fun rev => n (tr z x u rev (ub x cx))⟩⟩
    · exact ⟨defaultT,fun hc => False.elim (h hc)⟩
  let f := fun c => Classical.choose (choose c)
  let u := Zorn.unionGood lt f
  have good : Zorn.Good lt f u := Zorn.union_spec (lt := lt) trans
  have hc : chain u := by
    intro x hx y hy
    rcases good.total x hx y hy with e|l|l
    · subst y; exact .inl (refl x)
    · exact .inl l.1
    · exact .inr l.1
  have top : ∀ x, u x → lt x (f u) := Classical.choose_spec (choose u) hc
  have mem : u (f u) := ⟨_,Zorn.extend good top asym,.inr rfl⟩
  exact asym (top _ mem) (top _ mem)

theorem maximalFromChains (has : W → T → A → Prop) (w : W)
    (h : boundedChains (includes has w)) :
    ∃ x, ∀ y, includes has w x y → includes has w y x :=
  zorn _ (fun _ _ h => h) (fun _ _ _ l k a h => k a (l a h)) h

theorem chainsIff (has : W → T → A → Prop) (w : W)
    (att : ∀ a, ∃ v x, has v x a)
    (stable : ∀ u v x a, has u x a → has v x a)
    (combine : ∀ v x y, ∃ z, includes has v x z ∧ includes has v y z) :
    boundedChains (includes has w) ↔ ∃ x, ∀ v a, has v x a := by
  constructor
  · intro h
    exact necessary ⟨att,stable,combine,w,maximalFromChains has w h⟩
  · rintro ⟨x,all⟩ c _
    exact ⟨x,fun _ _ a _ => all w a⟩

theorem noChainBound :
    ¬ boundedChains (includes (fun (_ : Bool) (x a : Nat) => a ≤ x) true) := by
  intro bounds
  obtain ⟨z,ub⟩ := bounds (fun _ => True) (fun x _ y _ =>
    (Nat.le_total x y).imp (fun l _ k => Nat.le_trans k l) (fun l _ k => Nat.le_trans k l))
  exact Nat.not_succ_le_self z (ub (z+1) trivial (z+1) (Nat.le_refl _))

end Ethica.Profiles

namespace Ethica.Profiles.Compact
variable {W T A : Type}

/-- Ein Träger für jede endliche Liste von Anforderungen. -/
def finite (has : W → T → A → Prop) :=
  ∀ l : List (W × A), ∃ x, ∀ b ∈ l, has b.1 x b.2

theorem fromProfiles [Nonempty T] (has : W → T → A → Prop)
    (att : ∀ a, ∃ v x, has v x a)
    (stable : ∀ u v x a, has u x a → has v x a)
    (combine : ∀ v x y, ∃ z, includes has v x z ∧ includes has v y z) :
    finite has := by
  intro l
  induction l with
  | nil => exact ⟨Classical.choice (inferInstance : Nonempty T), by simp⟩
  | cons b l ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨u,y,hy⟩ := att b.2
    obtain ⟨z,left,right⟩ := combine b.1 x y
    refine ⟨z,fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | h
    · exact right _ (stable u _ y _ hy)
    · exact stable _ _ z _ (left _ (stable _ _ x _ (hx c h)))

/-- Die Einbettung ist some. Der zusätzliche Punkt none erfüllt alle Atome. -/
def extend (has : W → T → A → Prop) (w : W) (x : Option T) (a : A) :=
  match x with
  | some t => has w t a
  | none => True

/-- Einstellige Prädikatenlogik ohne Gleichheit, mit de-Bruijn-Indizes. -/
inductive Formula (W A : Type) where
  | atom (b : W × A) (n : Nat)
  | neg (p : Formula W A)
  | both (p q : Formula W A)
  | ex (p : Formula W A)

def push (x : T) (env : Nat → T) : Nat → T
  | 0 => x
  | n+1 => env n

def holds (has : W → T → A → Prop) (env : Nat → T) : Formula W A → Prop
  | .atom b n => has b.1 (env n) b.2
  | .neg p => ¬ holds has env p
  | .both p q => holds has env p ∧ holds has env q
  | .ex p => ∃ x, holds has (push x env) p

def symbols : Formula W A → List (W × A)
  | .atom b _ => [b]
  | .neg p | .ex p => symbols p
  | .both p q => symbols p ++ symbols q

theorem transfer {has : W → T → A → Prop} (fin : finite has)
    (p : Formula W A) (e : Nat → T) (d : Nat → Option T)
    (agree : ∀ n, ∀ b ∈ symbols p, has b.1 (e n) b.2 ↔ extend has b.1 (d n) b.2) :
    holds has e p ↔ holds (extend has) d p := by
  induction p generalizing e d with
  | atom b n => exact agree n b (by simp [symbols])
  | neg p ih => exact not_congr (ih e d agree)
  | both p q ip iq =>
    exact and_congr (ip e d (fun n b h => agree n b (List.mem_append_left _ h)))
      (iq e d (fun n b h => agree n b (List.mem_append_right _ h)))
  | ex p ih =>
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨some x, (ih (push x e) (push (some x) d) ?_).mp hx⟩
      intro n b h
      cases n with
      | zero => exact Iff.rfl
      | succ n => exact agree n b h
    · rintro ⟨y,hy⟩
      have matchY : ∃ x, ∀ b ∈ symbols p, has b.1 x b.2 ↔ extend has b.1 y b.2 := by
        cases y with
        | some x => exact ⟨x,fun _ _ => Iff.rfl⟩
        | none =>
          obtain ⟨x,hx⟩ := fin (symbols p)
          exact ⟨x,fun b h => ⟨fun _ => trivial,fun _ => hx b h⟩⟩
      obtain ⟨x,hx⟩ := matchY
      refine ⟨x, (ih (push x e) (push y d) ?_).mpr hy⟩
      intro n b h
      cases n with
      | zero => exact hx b h
      | succ n => exact agree n b h

theorem compactness {has : W → T → A → Prop} (fin : finite has) :
    (∃ x, ∀ w a, extend has w x a) ∧
    ∀ p e, holds has e p ↔ holds (extend has) (fun n => some (e n)) p :=
  ⟨⟨none, fun _ _ => trivial⟩, fun p e => transfer fin p e _ (fun _ _ _ => Iff.rfl)⟩

theorem strictExtension :
    let has := fun (_ : Bool) (x a : Nat) => a ≤ x
    (¬ ∃ x, ∀ w a, has w x a) ∧ (∃ x, ∀ w a, extend has w x a) ∧
    ∀ p e, holds has e p ↔ holds (extend has) (fun n => some (e n)) p := by
  obtain ⟨att,stable,combine,noneAll⟩ := unbounded
  exact ⟨noneAll,compactness (fromProfiles _ att stable combine)⟩

end Ethica.Profiles.Compact

namespace Ethica.Profiles.Compact
variable {W T A : Type}

/-- Parameterfreie partielle 1-Typen. Alle freien Variablen bezeichnen x. -/
def oneTypeSaturated (has : W → T → A → Prop) : Prop :=
  ∀ (I : Type) (p : I → Formula W A),
    (∀ l : List I, ∃ x, ∀ i ∈ l, holds has (fun _ => x) (p i)) →
    ∃ x, ∀ i, holds has (fun _ => x) (p i)

theorem inOriginal {has : W → T → A → Prop} (fin : finite has)
    (sat : oneTypeSaturated has) : ∃ x, ∀ w a, has w x a := by
  obtain ⟨x,hx⟩ := sat (W × A) (fun b => .atom b 0) fin
  exact ⟨x,fun w a => hx (w,a)⟩

theorem weakerIff {has : W → T → A → Prop} (fin : finite has) :
    _root_.Profiles.Saturated (fun x b => has (Prod.fst b) x (Prod.snd b)) ↔
      ∃ x, ∀ w a, has w x a := by
  constructor
  · intro sat
    obtain ⟨x,hx⟩ := sat (fun _ => True) (by
      intro l
      obtain ⟨y,hy⟩ := fin l
      exact ⟨y,fun b hb _ => hy b hb⟩)
    exact ⟨x,fun w a => hx (w,a) trivial⟩
  · rintro ⟨x,hx⟩
    exact _root_.Profiles.converse _ ⟨x,fun b => hx b.1 b.2⟩

theorem notSaturated :
    ¬ oneTypeSaturated (fun (_ : Bool) (x a : Nat) => a ≤ x) := by
  obtain ⟨att,stable,combine,noneAll⟩ := unbounded
  exact fun sat => noneAll (inOriginal (fromProfiles _ att stable combine) sat)

end Ethica.Profiles.Compact
