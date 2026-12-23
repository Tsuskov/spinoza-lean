# Spinoza in Lean 4

**Start with [Saturation.lean](Saturation.lean)** for the short proof, its converse and a counterexample. Run `lean Saturation.lean` with Lean 4.36.0. No imports required.

A “perfect being” here means a bearer of every property we designate as positive. Suppose each property has a bearer and any two profiles can be combined. Then our restricted saturation assumption is equivalent to the existence of a perfect being. The choice of positive properties remains open.

[Spinoza.lean](Spinoza.lean) contains the longer experiment, from Spinoza through Leibniz and Gödel to model theory. Run `lake build` to check everything. Detailed notes below are in German.

[Lateinischer Text der Ethik, Teil I](https://homepages.uc.edu/~martinj/Spinoza_&_Hobbes/Latin/Ethica.pdf#page=4) · [Lean-Quelltext](Spinoza.lean)

Mit `lake build` alle Beweise prüfen. Lean 4.36.0 genügt.

| Satz | Rekonstruktion | Voraussetzungen |
| --- | --- | --- |
| I, P1 | Die Substanz geht ihren Affektionen von Natur aus voraus. | D3, D5 und die Deutung von Vorrang als asymmetrische begriffliche Abhängigkeit |
| I, P2 | Substanzen ohne gemeinsames Attribut haben nichts gemeinsam. | Zusatzannahme `attributeBridge` |
| I, P3 | Dinge ohne Gemeinsamkeit können einander nicht verursachen. | A4 und A5 in der für P3 benötigten Form |

## Was das Gegenmodell zeigt

In `pair` hat jede der beiden Substanzen genau ein eigenes Attribut. Ihr Begriff setzt jeweils nur sich selbst voraus. Die Relation „etwas gemeinsam haben“ gilt dennoch für beide. Lean prüft in `counterexample`, dass diese Belegung D3 sowie die modellierten Fassungen von A4 und A5 erfüllt und den Schluss von P2 verletzt.

Die Brückenannahme ist konstruktiv hinreichend und klassisch im Wesentlichen eine Umformulierung von P2. Der eigentliche Begründungsschritt bleibt offen. Dafür wäre zu klären, welche Gemeinsamkeiten Spinoza meint und wie sie mit dem Wesen einer Substanz gemäß D4 zusammenhängen. Das Modell behandelt Attribute bislang als einfache Zuordnungen. Es bildet weder D4 noch das gesamte Axiomensystem ab.

## Fortsetzung bis XI

| Satz | Ergebnis im Modell | Entscheidende Lesart oder Zusatzannahme |
| --- | --- | --- |
| IV | Verschiedenheit in Attributen oder Affektionen | Beide Merkmalslisten zusammen bestimmen die Identität. A1 allein genügt dafür nicht. |
| V | Ein gemeinsames Attribut identifiziert zwei Substanzen | Ein Attribut bestimmt das gesamte Attributprofil. Dieses bestimmt bei Substanzen auch die Affektionen. Das ist stärker als das bloße Absehen von Affektionen. |
| VI | Keine Substanz verursacht eine andere | II, III und V. Das Korollar folgt unabhängig davon unmittelbar aus D3 und A4. |
| VII | Die Essenz jeder Substanz schließt Existenz ein | Jede Substanz ist Ursache ihrer selbst oder hat eine fremde Ursache. Das Korollar schließt die zweite Möglichkeit aus. |
| VIII | Keine Substanz ist in ihrer Art endlich | Ein Begrenzer einer Substanz ist selbst Substanz. Gleichartigkeit heißt hier gemeinsames Attribut. V genügt dann. |
| IX | Reichere Substanzen haben mehr Attribute | Definitionsnahe Lesart für Substanzen mit echter Mengeninklusion. Keine unabhängige Messung von Realität oder Kardinalität. |
| X | Ein Attribut setzt kein fremdes Ding voraus | Begriffliche Abhängigkeiten des Attributs übertragen sich auf seine Substanz. Beziehungen zwischen Attributen selbst sind nicht modelliert. |
| XI | Für jeden Gegenstand gemäß D6 ist Nichtexistenz undenkbar | Drei Beweiswege, jeweils unter der Voraussetzung eines D6-Kandidaten. |

### Reichweite

D1–D8 und A1–A7 sind in ausgewählten Lesarten erfasst. D4 behandelt die Wahrnehmung des Intellekts als gegeben. D6 verlangt alle positiven Attribute und eine injektive Folge davon. D7 erfasst nur Freiheit, D8 abstrahiert von der Zeit. A3 fasst die Notwendigkeit im Prädikat `follows` zusammen. A6 lässt die Übereinstimmung mit dem Gegenstand uninterpretiert. Die Sätze nehmen jeweils nur ihre eigenen Voraussetzungen entgegen.

### Zwei Modelle für XI

Der Gegenstandsbereich enthält Begriffskandidaten. Notwendigkeit wird als Undenkbarkeit der Abwesenheit gelesen. Nur der dritte Beweis führt tatsächliche Existenz als eigene Voraussetzung ein.

In beiden Modellen erfüllt die einzige Substanz die Voraussetzungen von VII. Im ersten Modell besitzt sie nur Attribut 0, im zweiten alle natürlichen Zahlen als Attribute. Lean prüft die gemeinsamen Voraussetzungen von XI mit `premises`, den fehlenden D6-Kandidaten mit `withoutGod` und den positiven Fall mit `withGod`. Das sind Modelle der für diesen Schluss verwendeten Voraussetzungen, keine Konsistenzprüfung der gesamten Ethik.

`p11Exists` benötigt ausdrücklich einen D6-Kandidaten. Ob eine solche Essenz überhaupt möglich ist, bleibt philosophisch offen.

### XI, die beiden Alternativbeweise

[Lateinischer Text, beide Abschnitte „Aliter“](https://homepages.uc.edu/~martinj/Spinoza_%26_Hobbes/Latin/Ethica.pdf#page=8)

**Zweiter Beweis** (`p11Second`). Denkbare Nichtexistenz einer Substanz verlangt im Modell entweder einen inneren Widerspruch oder ein äußeres Hindernis durch eine Substanz anderer Natur. „Andere Natur“ wird als disjunkte Attributmenge gelesen. Der Ausschluss eines gleichartigen Hindernisses steckt bereits in dieser Fallaufteilung. Widerspruchsfreiheit Gottes ist eine eigene Prämisse. Ein äußeres Hindernis verlangt eine Gemeinsamkeit, die II ausschließt. Dieser Weg verwendet weder VII noch A7, übernimmt aber die Zusatzannahme von II.

**Dritter Beweis** (`p11Third`). Von etwas tatsächlich Existierendem führt A1 zu einem Träger. Dass dieser eine Substanz ist, wird zusätzlich verlangt. VII und A7 liefern dessen Notwendigkeit. Könnte Gott fehlen, wäre der Träger mächtiger als Gott. Das widerspricht der vorausgesetzten maximalen Macht Gottes. Die Machtregel verallgemeinert Spinozas Vergleich auf beliebige notwendige und möglicherweise fehlende Dinge. Eine eigene Unterscheidung zwischen endlichen und unendlichen Trägern entfällt dadurch.

Das Prädikat `actual` dient nur als Ausgangspunkt des dritten Wegs. In dieser Lesart folgt aus notwendiger Existenz keine separate Aussage über `actual`. Da D6 bereits Substanzsein fordert, wäre der erste Beweis mit den Voraussetzungen des dritten ebenfalls möglich. Der Code führt den Machtvergleich dennoch explizit aus.

`secondInOne` und `thirdInOne` prüfen beide Wege für die Ein-Gegenstand-Modelle. Im Modell mit nur Attribut 0 gibt es eine tatsächlich existierende Substanz, aber keinen D6-Kandidaten. Im Modell mit allen Attributen ist die Voraussetzung erfüllt.

## Der fehlende Zeuge für XI

`p11Modal` konstruiert einen D6-Kandidaten, ohne ihn als Parameter zu verlangen. Das ist eine eigene Erweiterung der Rekonstruktion. Alle Welten sind gegenseitig erreichbar. Der Gegenstandsbereich, Substanzsein und Attribute bleiben fest. Nur die Existenz eines Gegenstands darf je nach Welt variieren. Denkbare Abwesenheit bedeutet Fehlen in mindestens einer Welt.

1. Wähle ein Bezugsattribut a aus der vorausgesetzten unendlichen Folge positiver Attribute. Für jedes b soll es eine Welt geben, in der eine Substanz a und b zusammen trägt. Welt und Träger dürfen zunächst von b abhängen.
2. Für b = a erhält man einen Träger s. Nach V ist jeder weitere Träger von a mit s identisch, auch über Weltgrenzen hinweg. Also trägt s sämtliche Attribute.
3. Unter der zusätzlichen Voraussetzung, dass alle Attribute ewige und unendliche Wesen ausdrücken, erfüllt s D6. Der erste Beweis von XI schließt nun jede Welt aus, in der s fehlt.

**Grenze des Arguments.** `compatibilityIff` beweist beide Richtungen. Unter der weltübergreifenden Eindeutigkeit aus V ist die neue Annahme äquivalent zur möglichen Existenz einer Substanz mit allen Attributen. Die modale Semantik allein liefert sie nicht. Die Notwendigkeit stammt aus VII und A7 über den ersten Beweis von XI.

**Gegenprobe.** In `individuallyPossible` trägt die Substanz n genau das Attribut n. Alle Substanzen existieren in der einzigen Welt. Jedes Attribut ist realisiert und V gilt, doch kein Träger vereint 0 und 1. `modalExample` prüft den positiven Fall in zwei Welten mit einer einzigen, überall existierenden Substanz und allen natürlichen Zahlen als Attributen.

## Leibniz und die Verträglichkeit der Vollkommenheiten

Ausgangspunkt ist [Leibniz, *Quod ens perfectissimum existit* (1676), englische Übersetzung](https://www.leibniz-translations.com/perfectbeing). Die Verbindung mit Spinozas V und XI ist ein eigener Rekonstruktionsversuch.

Die Sprache kennt Grundbegriffe, Negation und Konjunktion. Einfachheit schließt Zusammensetzung durch Konjunktion aus, Positivität jede Negation. Unbegrenztheit wird Grundbegriffen separat zugeschrieben. Die Zuordnung von Spinozas Attributen zu solchen Vollkommenheiten ist eine Annahme.

* `noClash` schließt einen direkten oder durch Zerlegung erkennbaren Widerspruch aus. Unbegrenztheit wird dafür nicht gebraucht.
* `completeAnalysis` verlangt, dass jedes Paar ohne möglichen gemeinsamen Substanzträger einen solchen Widerspruch aufweist. Das ist eine starke Zusatzannahme über die zulässigen Welten und Träger.
* `p11Leibniz` leitet damit die Verträglichkeit her und wendet den modalen Beweis an.
* `countermodel` ordnet jeder Zahl einen positiven, einfachen, als unbegrenzt gesetzten Grundbegriff zu. Jeder hat einen eigenen Träger. Die Begriffe 0 und 1 widersprechen sich syntaktisch nicht, besitzen aber keinen gemeinsamen Träger.
* `analysisIff` zeigt für mindestens ein Attribut, ausschließlich Vollkommenheiten und weltübergreifende Eindeutigkeit gemäß V die Äquivalenz der Vollständigkeitsannahme mit einem möglichen Gesamtträger. Das betrifft diese eingeschränkte Sprache und Semantik. Es ist kein allgemeines Urteil über Leibniz’ Metaphysik.

## Gödel in Scotts Fassung

Vorlage ist [Abbildung 1 bei Benzmüller und Woltzenlogel Paleo](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Ontological-Model-Collapse/B15.pdf#page=2). Wie zuvor sind alle Welten gegenseitig erreichbar. Der Bereich der Individuen bleibt konstant. Eigenschaften sind beliebige Prädikate über Welt und Individuum.

A1 ordnet von einer Eigenschaft und ihrem Gegenteil genau eine als positiv ein. A2 schließt Positivität unter notwendiger Implikation ab. A3 erklärt Gottähnlichkeit für positiv, A4 macht Positivität weltunabhängig. A5 erklärt notwendige Existenz für positiv. Diese bedeutet hier, dass jedes Wesen eines Individuums in jeder Welt einen Träger hat.

| Rekonstruktion | Wie kommt der Zeuge zustande? | Modaler Kollaps |
| --- | --- | --- |
| Spinoza mit modaler Erweiterung | Verträglichkeit mit einem Bezugsattribut und weltübergreifende Eindeutigkeit | Gegenmodell |
| Leibniz mit Spinoza V und XI | Vollständige Begriffsanalyse liefert Verträglichkeit | Dasselbe Gegenmodell |
| Gödel–Scott | A1–A3 liefern einen möglichen Gottähnlichen. A4 und A5 ermöglichen den Übergang zur Notwendigkeit. | Beweis für alle Weltprädikate |

Das Ergebnis bei Scott ist „in jeder Welt gibt es einen Gottähnlichen“. Die anderen beiden Beweise liefern einen festen, überall existierenden Träger. Die Gottesbegriffe sind verschieden. Der gemeinsame Test ist allein `Collapse`. Im Zweiweltenmodell variiert eine frei gewählte Aussage über die Welt, keine Eigenschaft der Spinoza-Substanz. Das entscheidet nicht die historische Frage nach Spinozas Notwendigkeitslehre.

`singleton` realisiert alle fünf Axiome in einer Welt. In `withoutA5` ist eine Eigenschaft genau dann positiv, wenn sie in der ausgezeichneten Welt auf das einzige Individuum zutrifft. A1–A4 gelten. A5 scheitert, Gottähnlichkeit kommt nur in dieser Welt vor und der Kollaps bleibt aus. Damit reichen A1–A4 allein für keines der beiden Ergebnisse.

## Anderson, Fitting und eine eigene Variante

Orientierung geben [Benzmüller und Fuenmayor](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Ontological-Arguments/C74.pdf) und [Benzmüllers Vorlesung zu Fitting](https://christoph-benzmueller.de/papers/2019-Edinburgh.pdf#page=126). Die Rekonstruktionen verwenden weiterhin einen konstanten Individuenbereich und universelle Erreichbarkeit. Quantifikation über Individuen ist hier kein separates Prädikat tatsächlicher Existenz.

* Anderson schwächt A1 ab. Ein Gottähnlicher hat genau die positiven Eigenschaften notwendig. A1–A3 liefern einen möglichen Gottähnlichen. Da Gottähnlichkeit selbst positiv ist, besitzt er sie überall. A4 und A5 gehören zum getesteten Modell, werden in diesem Beweis aber nicht benutzt.
* Fitting wird auf den extensionalen Kern reduziert. Positivität bewertet Mengen von Individuen. A3 verlangt die Positivität der jeweiligen Extension der Gottähnlichkeit in jeder Welt. Schon A1–A3 verhindern eine leere Extension. Eine separate Rekonstruktion von Fittings Essenzlehre und A5 entfällt in dieser vereinfachten Variante.
* Profiles vergleicht Individuen nach Inklusion ihrer positiven Eigenschaften. Jedes ausgewählte Merkmal kommt irgendwo vor und bleibt beim selben Träger weltübergreifend erhalten. Zwei Profile haben eine gemeinsame obere Schranke. Mindestens ein Profil ist maximal, also nicht echt erweiterbar. Kombiniert man es mit einem beliebigen anderen Profil, muss es bereits dessen Merkmale enthalten.

Alle drei Modellbeweise zeigen die Verträglichkeit mit einer kontingenten Aussage über die Welt. Die Kontingenz wird nicht erzwungen. Bei Profiles bleiben die ausgewählten positiven Eigenschaften selbst starr. Das System definiert weder die Auswahl der positiven Eigenschaften noch Eindeutigkeit oder Schöpfung.

Ohne Maximalität liefern die Profile {0,…,n} ein Gegenmodell. Umgekehrt beweist `characterize` bei stabilen Profilen und mindestens einer Welt die Äquivalenz zwischen den vier Bedingungen zusammen und einem universellen Träger. Die Maximalitätsannahme ist also bei Geltung der übrigen Bedingungen genau so stark wie das Ziel. Der Vergleich beansprucht keine historische Neuheit oder axiomatische Minimalität.

## Zorns Lemma statt direkter Maximalitätsannahme

`zorn` beweist das Lemma für reflexive, transitive Relationen direkt mit klassischer Auswahl. Verschiedene Träger dürfen dasselbe Profil haben. Im Widerspruchsbeweis erhält jede Kette eine strikt größere Fortsetzung. Die mit derselben Auswahlfunktion wohlgeordnet aufgebauten Ketten sind Anfangsstücke voneinander. Ihre Vereinigung wäre selbst noch verlängerbar, obwohl sie jede solche Fortsetzung bereits enthält.

`maximalFromChains` benötigt die Kettenbedingung in nur einer Bezugswelt. Jede nach Profilinklusion geordnete Kette muss dort einen Träger als obere Schranke besitzen. Die leere Kette ist eingeschlossen, also muss es überhaupt einen Träger geben. Die bloße Vereinigung von Merkmalsmengen liefert noch keinen Träger.

`chainsIff` zeigt unter A1–A3 beide Richtungen. Zorn liefert ein maximales Profil, das wegen der paarweisen Vereinbarkeit alle realisierbaren Merkmale enthält. Umgekehrt begrenzt ein universeller Träger jede Kette. Die Kettenbedingung ist damit unter A1–A3 gleich stark wie A4. `noChainBound` zeigt die Verletzung für die endlichen Anfangsstücke. Das frühere Zweiweltenmodell erfüllt die Kettenbedingung über die Rückrichtung.

## Kompaktheit für Eigenschaftsprofile

`Compact.fromProfiles` leitet aus A1–A3 bei nichtleerem Trägerbereich die gemeinsame Erfüllbarkeit jeder endlichen Liste von Anforderungen her. Weder Zorn noch eine obere Schranke für unendliche Ketten werden benötigt.

`Compact.compactness` ist ein direkter Spezialbeweis für einstellige Prädikatenlogik ohne Gleichheit. Für jedes Paar aus Welt und Eigenschaft gibt es ein eigenes Prädikat. Variablen laufen nur über Träger. Die Sprache enthält Negation, Konjunktion und Existenzquantoren. Sie kann weder über Eigenschaftsnamen quantifizieren noch unendliche Konjunktionen bilden.

Die Erweiterung bettet alte Träger mit `some` ein und fügt mit `none` einen Träger aller Eigenschaften hinzu. Die Arbeit steckt in `transfer`. Jede Formel erwähnt nur endlich viele Prädikate. Wenn ein Existenzquantor im erweiterten Modell den neuen Träger als Zeugen nutzt, findet sich im alten Modell ein Träger, der bei diesen Prädikaten übereinstimmt. Die Induktion über die Formel erhält so auch Negationen und verschachtelte Quantoren, einschließlich Formeln mit alten Parametern.

`strictExtension` prüft das Beispiel der natürlichen Zahlen mit der Eigenschaft a ≤ x. Für jedes endliche Bündel genügt dessen Maximum. Kein x erfüllt aber x + 1 ≤ x. Erst die Erweiterung hat einen universellen Träger. Die Aussage über alle Eigenschaften wird in Lean außerhalb der modellierten Sprache formuliert. Der Beweis zeigt weder Existenz im ursprünglichen Bereich noch den allgemeinen Kompaktheitssatz für beliebige Sprachen.

## Saturiertheit und der ursprüngliche Trägerbereich

`Compact.inOriginal` verwendet eine Realisierungsbedingung für endlich erfüllbare parameterfreie partielle 1-Typen der hier definierten Sprache. Für den Beweis genügt der Typ aus allen positiven Atomen. `weakerIff` zeigt nur für diese eingeschränkte positive atomare Saturiertheit die Umkehrung unter endlicher Erfüllbarkeit. Daraus folgt keine Äquivalenz mit allgemeiner modelltheoretischer Saturiertheit.

Der eigenständige Kurzbeweis in [Saturation.lean](Saturation.lean) fasst Anforderungen als Merkmale auf. Im Hauptprojekt ist ein Merkmal das Paar aus Welt und Eigenschaft. Mit `lean Saturation.lean` lässt sich der Anhang separat prüfen. Das Gegenbeispiel verwendet P(x,a) genau dann, wenn a ≤ x.
