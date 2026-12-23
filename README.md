# Spinoza in Lean 4

**Start with [Saturation.lean](Saturation.lean)** for the short proof, its converse and a counterexample. Run `lean Saturation.lean` with Lean 4.36.0. No imports required.

A “perfect being” here means a bearer of every property we designate as positive. Suppose each property has a bearer and any two profiles can be combined. Then our restricted saturation assumption is equivalent to the existence of a perfect being. The choice of positive properties remains open.

[Spinoza.lean](Spinoza.lean) contains the longer experiment, from Spinoza through Leibniz and Gödel to model theory. Run `lake build` to check everything.

## Spinoza’s Ethics, Part I

[Latin text](https://homepages.uc.edu/~martinj/Spinoza_&_Hobbes/Latin/Ethica.pdf#page=4) · [Lean source](Spinoza.lean)

D refers to a definition, A to an axiom and P to a proposition. The last column identifies the premises and interpretive choices behind each proof.

| Proposition | Reconstruction | Assumptions |
| --- | --- | --- |
| I | A substance is prior in nature to its affections. | D3 and D5, with priority understood as asymmetric conceptual dependence. |
| II | Substances with disjoint attributes have nothing in common. | An additional premise called `attributeBridge`. |
| III | Things with nothing in common cannot cause one another. | The relevant parts of A4 and A5. |

### What the countermodel shows

In `pair`, each of two substances has exactly one attribute of its own. Each concept presupposes only itself. Yet the relation “has something in common with” holds between them. The theorem `counterexample` verifies that this interpretation satisfies D3 and the modeled versions of A4 and A5 while violating the conclusion of P2.

The bridge premise says that any commonality between two substances must appear as a shared attribute. It suffices constructively. In classical logic it essentially restates P2. The open question is which commonalities Spinoza has in mind and how they relate to essence under D4. The countermodel treats attributes as simple assignments and covers only part of the axiom system.

### Propositions IV–XI

| Proposition | Result in the model | Key interpretation or extra premise |
| --- | --- | --- |
| IV | Distinct things differ in attributes or affections. | The two profiles together determine identity. A1 alone does not supply this criterion. |
| V | Two substances sharing an attribute are identical. | One attribute determines the entire attribute profile, which in turn determines the affections of a substance. This goes beyond disregarding affections. |
| VI | One substance cannot produce another. | P2, P3 and P5. The corollary also follows directly from D3 and A4. |
| VII | The essence of a substance entails existence. | A substance either causes itself or has an external cause. The corollary to P6 rules out the latter. |
| VIII | No substance is finite in its kind. | Whatever limits a substance is itself a substance. Things of the same kind share an attribute, so P5 applies. |
| IX | A substance with more reality has more attributes. | Richness means strict inclusion of essential features. This gives no independent measure of reality or cardinality. |
| X | An attribute presupposes no other thing. | Conceptual dependencies of an attribute transfer to its substance. Dependencies between attributes are outside this model. |
| XI | For anything satisfying D6, nonexistence is inconceivable. | Each of the three proofs starts with a candidate satisfying D6. |

### Scope

The model uses selected readings of D1–D8 and A1–A7. D4 takes intellectual perception as given. D6 requires all positive attributes and an injective sequence of them indexed by the natural numbers. D7 covers only freedom. D8 abstracts from time. A3 encodes necessity in `follows`. A6 leaves agreement with the object uninterpreted. Each theorem takes its own premises explicitly.

### Two models for XI

The domain contains conceptual candidates. Necessity means that absence is inconceivable. Only the third proof introduces actual existence as a separate premise.

Both models contain one substance satisfying the premises of P7. In one model it has only attribute 0. In the other it has every natural number as an attribute. Lean checks the common premises in `premises`, the absence of a D6 candidate in `withoutGod` and the positive case in `withGod`. These examples test the premises used in the inference. They do not establish the consistency of the entire *Ethics*.

The first proof uses P7 and A7. The existential version, `p11Exists`, explicitly requires a D6 candidate. Whether such an essence is possible remains open.

### The two alternative proofs of XI

See the [two passages headed “Aliter”](https://homepages.uc.edu/~martinj/Spinoza_%26_Hobbes/Latin/Ethica.pdf#page=8).

**Second proof.** In `p11Second`, conceivable absence requires an internal contradiction or an external obstacle from a substance of a different nature. Different natures have disjoint attributes in this reading. The case split already excludes obstacles of the same nature. Divine consistency is a separate premise. An external obstacle would require something in common, which P2 rules out. This proof inherits the bridge premise of P2 and uses neither P7 nor A7.

**Third proof.** In `p11Third`, A1 leads from something actually existing to a bearer. An extra premise makes that bearer a substance. P7 and A7 establish its necessity. If God could be absent, the bearer would be more powerful than God, contradicting divine maximal power. The power rule generalizes Spinoza’s comparison to any necessary being and any being that could be absent. It therefore bypasses a separate distinction between finite and infinite bearers.

The predicate `actual` supplies the starting point. Necessary existence alone yields no separate claim about `actual`. Since D6 already requires substancehood, the first proof would also work under the third proof’s premises. The code follows the power argument explicitly.

The theorems `secondInOne` and `thirdInOne` check both arguments in the single-object models. The model with only attribute 0 has an actual substance but no D6 candidate. The model with every attribute supplies one.

## The missing witness for XI

The theorem `p11Modal` constructs a D6 candidate. This extension of the reconstruction uses mutually accessible worlds, a fixed domain and rigid substancehood and attributes. Only existence may vary across worlds. Conceivable absence means absence in at least one world.

1. Choose an anchor attribute *a* from the assumed infinite sequence of positive attributes. For each *b*, some world must contain a substance bearing both *a* and *b*. The world and substance may initially depend on *b*.
2. Taking *b = a* gives a bearer *s*. By P5 every bearer of *a* is identical to *s*, even across worlds. Thus *s* bears every attribute.
3. Assuming all attributes express eternal and infinite essences, *s* satisfies D6. The first proof of XI now rules out any world in which *s* is absent.

**Limit of the argument.** The theorem `compatibilityIff` proves both directions. Given cross-world uniqueness under P5, compatibility with the anchor is equivalent to the possible existence of a substance bearing every attribute. Modal semantics alone does not provide that compatibility. Necessity comes from P7 and A7 through the first proof of XI.

**Countermodel.** In `individuallyPossible`, substance *n* bears exactly attribute *n*. All substances exist in the only world. Every attribute has a bearer and P5 holds, yet no bearer combines 0 and 1. The positive example `modalExample` uses two worlds and one substance that exists everywhere and bears every natural number as an attribute.

## Leibniz and the compatibility of perfections

The starting point is [Leibniz’s *Quod ens perfectissimum existit* (1676), in English](https://www.leibniz-translations.com/perfectbeing). Combining it with Spinoza’s P5 and P11 is an experiment in this project.

The language has primitive concepts, negation and conjunction. Simplicity rules out composition by conjunction. Positivity excludes negation. Being unlimited is a separate predicate on primitive concepts. Treating Spinoza’s attributes as perfections in this sense is an assumption.

- `noClash` rules out contradictions detectable directly or by decomposing concepts. It does not need unlimitedness.
- `completeAnalysis` requires every pair without a possible common substance to exhibit such a contradiction. This strongly constrains the admissible worlds and bearers.
- `p11Leibniz` derives compatibility and applies the modal proof.
- `countermodel` assigns each natural number a simple, positive primitive concept stipulated to be unlimited. Each has its own bearer. Concepts 0 and 1 have no syntactic conflict and no common bearer.
- `analysisIff` assumes at least one attribute, that every attribute is a perfection, and cross-world uniqueness under P5. Under these conditions, completeness of analysis is equivalent to the possibility of a universal bearer. This conclusion is specific to the language and semantics used here.

## Gödel’s argument in Scott’s version

The formalization follows [Figure 1 in Benzmüller and Woltzenlogel Paleo](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Ontological-Model-Collapse/B15.pdf#page=2). Worlds remain mutually accessible and the domain is constant. Properties may be arbitrary predicates on worlds and individuals.

A1 makes exactly one of a property and its negation positive. A2 closes positivity under necessary implication. A3 makes Godlikeness positive. A4 makes positivity independent of the world. A5 makes necessary existence positive. Here an individual has necessary existence if every essence of that individual has a bearer in every world.

| Reconstruction | How the proof obtains a witness | Modal collapse |
| --- | --- | --- |
| Modal extension of Spinoza | Compatibility with an anchor and cross-world uniqueness | Countermodel |
| Leibniz with Spinoza V and XI | Complete conceptual analysis supplies compatibility | Same countermodel |
| Gödel–Scott | A1–A3 give a possible Godlike individual. A4 and A5 yield necessity. | Proven for every predicate on worlds |

Scott’s result says that every world contains a Godlike individual. The other proofs give a fixed bearer existing everywhere. The definitions of God differ. The shared test is `Collapse`, the claim that every truth is necessary. In the two-world countermodel, an arbitrary proposition about the world varies while the substance’s attributes remain fixed. This leaves the historical question of Spinoza’s necessitarianism open.

The model `singleton` satisfies all five axioms in one world. In `withoutA5`, a property is positive exactly when it holds of the sole individual in a designated world. A1–A4 hold, A5 fails, Godlikeness occurs only in that world and collapse fails. A1–A4 alone therefore force neither result.

## Anderson, Fitting and an alternative based on profiles

These reconstructions draw on [Benzmüller and Fuenmayor](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Ontological-Arguments/C74.pdf) and [Benzmüller’s lecture on Fitting](https://christoph-benzmueller.de/papers/2019-Edinburgh.pdf#page=126). They retain a constant domain and universal accessibility. Quantifying over individuals introduces no separate predicate of actual existence.

- **Anderson** weakens A1. A Godlike individual necessarily possesses exactly the positive properties. A1–A3 give a possible Godlike individual. Since Godlikeness is positive, that individual possesses it everywhere. The model satisfies A4 and A5 as well, though this proof does not use them.
- **Fitting** is reduced here to the extensional core. Positivity applies to sets of individuals. A3 requires the extension of Godlikeness to be positive in every world. A1–A3 already rule out an empty extension. This simplified variant omits a separate treatment of Fitting’s account of essence and A5.
- **Profiles** orders individuals by inclusion of their positive properties. Each selected property occurs somewhere and stays with its bearer across worlds. Any two profiles have a common upper bound. At least one profile is maximal, meaning no profile strictly extends it. Combining it with any other profile shows that it already contains every property of the other.

All three models allow a contingent proposition about the world. None forces contingency. In `Profiles`, the selected positive properties remain rigid. The system leaves their selection open and says nothing about uniqueness or creation.

Without maximality, the profiles {0,…,n} form a countermodel. Conversely, `characterize` proves that for stable profiles in a nonempty space of worlds, the four conditions together are equivalent to a universal bearer. Given the other conditions, maximality is exactly as strong as the goal. The project makes no claim to historical novelty or minimality of the axioms.

## Deriving maximality with Zorn’s lemma

The theorem `zorn` proves Zorn’s lemma for reflexive, transitive relations using classical choice. Distinct bearers may have identical profiles. The proof assumes there is no maximal element and chooses a strict extension for every chain. Well-ordered chains built with the same choice function agree up to the end of the shorter chain. Their union would itself admit an extension even though it already contains every such extension.

The theorem `maximalFromChains` requires the chain condition in just one reference world. Every chain ordered by profile inclusion must have a bearer there as an upper bound. This includes the empty chain, so at least one bearer must exist. Simply taking the union of sets of properties does not supply a bearer.

Under A1–A3, `chainsIff` proves both directions. Zorn gives a maximal profile. Pairwise compatibility then ensures it contains all attainable properties. Conversely, a universal bearer bounds every chain. The chain condition is therefore as strong as A4 under A1–A3. The theorem `noChainBound` shows how finite initial segments violate it. The earlier two-world model satisfies it by the reverse implication.

## Compactness for property profiles

Given a nonempty domain, `Compact.fromProfiles` derives joint realizability of every finite list of requirements from A1–A3. This needs neither Zorn’s lemma nor an upper bound for infinite chains.

The theorem `Compact.compactness` gives a direct proof for a fragment of first-order logic with unary predicates and no equality. Each world–property pair has its own predicate. Variables range only over bearers. The language includes negation, conjunction and existential quantification. It cannot quantify over property names or form infinite conjunctions.

The extension embeds old bearers using `some` and adds a bearer of every property using `none`. The key step is `transfer`. Each formula mentions only finitely many predicates. When an existential quantifier uses the new bearer as a witness, an old bearer agrees on those predicates. Induction on formulas preserves truth even under negation and nested quantifiers, including formulas with parameters from the old domain.

The example `strictExtension` uses natural numbers with the property *a ≤ x*. Every nonempty finite collection of requirements has a maximum, yet no *x* satisfies *x + 1 ≤ x*. Only the extension has a universal bearer. Lean expresses the claim about all properties outside the modeled language. This proves neither existence in the original domain nor the general compactness theorem for arbitrary languages.

## Saturation and the original domain

The theorem `Compact.inOriginal` assumes that every finitely satisfiable partial one-variable type without parameters in this language is realized. The proof needs only the type consisting of all positive atoms. Given finite satisfiability, `weakerIff` proves the converse for this restricted positive atomic saturation condition. The equivalence does not extend to general model-theoretic saturation on the strength of this argument.

The standalone proof in [Saturation.lean](Saturation.lean) treats requirements as properties. In the main project, each property corresponds to a world–attribute pair. Run `lean Saturation.lean` to check the short proof independently. The counterexample takes *P(x,a)* to mean *a ≤ x*.

## The problem of evil

[Epicurus.lean](Epicurus.lean) compares two readings of goodness in a modern reconstruction. The predicates describe knowledge and power only with respect to the harms under consideration. Prevention is effective by assumption.

If a good agent prevents every known preventable harm, any actual harm contradicts the joint premises. If goodness allows an exception for a sufficient reason, the premises imply that every actual harm has such a reason. A single gratuitous harm would refute their conjunction. The two-harm countermodel stipulates a reason for allowing one harm and prevents the other. It makes no claim that real suffering is justified.

## Game theory

[Dilemma.lean](Dilemma.lean) proves that mutual defection is the unique pure Nash equilibrium of a one-shot prisoner's dilemma. Against cooperation, defection pays 5 instead of 3. Against defection, it pays 1 instead of 0. Both players would prefer mutual cooperation to mutual defection.

A second experiment subtracts the same nonnegative integer fine from each defector's payoff, including when both defect. By symmetry, checking one player's deviations suffices for mutual cooperation. At a fine of 2 it becomes a Nash equilibrium. At 3 or more cooperation strictly dominates defection. Net payoffs can be negative.
