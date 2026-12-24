# A map of the inquiry "points"

> **Replaced on 24 December 2026.** The plan of the readings is now [docs/proposals/levels](../../proposals/levels/README.md). This map is kept for its reasoning and is no longer updated; the site does not read it.

**Status: proposed by Opus 5.6 on 22 December 2026; read twice by GPT-6.3 Astra and revised after each reading; the last, short revision has not been read again; not accepted by the owner.** It is one of the four maps gathered in [ring-theory.md](ring-theory.md), which gives the order of work and the decisions asked of the owner. The form is that of [the map of the first inquiry](../level-2-map.md), and the capability words are those of [the gluing trial](../gluing-trial.md#the-capabilities-defined).

No atom, development or ticket was written for this map. Handles in bold are for these maps only. An atom numbered P01 to P17 does not exist yet and is specified in section 5; the numbers P05 and P06 were withdrawn. A unit such as `R.t2.41` is an entry of [the index of the source](../../../library/index/R/README.md), followed by the ticket that will supply it. All rings here are commutative with identity.

## 1. What the inquiry is about

**The question.** A polynomial with real coefficients has a value at each real number, and much can be read from its values. An integer has a remainder modulo each prime. In both cases an element of a ring is sent to a field by a ring map. What do field values lose, and what does local information recover?

**The answer the inquiry teaches.** The maps to fields are sorted by their kernels, which are the prime ideals. So an element $a$ has a value at every prime ideal $P$, namely its class in the field of fractions of $R/P$, and the value is zero exactly when $a \in P$.

**What values lose.** The values decide two things. The element is a unit exactly when no value is zero, and it is enough to look at maximal ideals. All its values are zero exactly when it is nilpotent. So the values determine the element up to a nilpotent, and no better: in $F[x]/(x^2)$ the class of $x$ has value zero at the only prime and is not zero.

**What local information recovers.** What the values lose is kept by a larger object. Make everything outside $P$ invertible, and keep the ring that results, $R_P$, without passing to a field. An element that is zero in $R_M$ for every maximal ideal $M$ is zero. More generally, whether an element belongs to an ideal can be tested in the rings $R_M$ one at a time. Not every property can be tested in this way: an ideal may have one generator in each $R_M$ and need two in $R$.

**The test for membership.** A development belongs if it says what the values of an element at the prime ideals determine, or what the rings near the primes determine beyond the values, or shows that one of the two determines too little.

By that test the following are outside:

- which ideals of a given ring are prime, when the answer is only a list. Lists enter as examples;
- topology on the set of prime ideals, sheaves and schemes. A tangent says where the topology begins;
- Hilbert's Nullstellensatz, which says that for polynomial rings over an algebraically closed field the maximal ideals are the points in the ordinary sense. It is a theorem about those rings, and a tangent;
- factorisation of elements, even when written with primes. There an element is written as a product, and here it is evaluated;
- noncommutative rings, where maps to fields can be entirely absent.

**Is this the inquiry "coset actions" again?** That inquiry looks at a group through its action on $G/H$, and asks what the action loses: the largest normal subgroup inside $H$. The form of the question is the same, since each looks at an object through its images in simpler objects and computes what every image misses. The intersection of the conjugates of $H$ and the intersection of the prime ideals play the same part. The proofs have nothing in common. The first is a computation with one subgroup. Both proofs planned for the second invoke Zorn's lemma to obtain an ideal. So this is a new inquiry, and the resemblance is told once, in **nilpotents**.

## 2. The developments

Nine: five on the spine, four tangents.

### Spine

**value. What is the value of a ring element at a prime ideal?** Proposed id `dev.ring.spectrum.value.maps-to-fields`.

- *The idea it turns on.* In a field a product is zero only if a factor is. So the elements that a map to a field sends to zero form a prime ideal. Conversely, dividing by a prime ideal gives a domain, and a domain sits in a field.
- *Purpose.* Send $12$ to $\mathbb{Z}/5$, to $\mathbb{Z}/3$ and to $\mathbb{Q}$: the values are $2$, $0$ and $12$. Send $x^2 - 2$ to $\mathbb{Q}$ by $x \mapsto 3$, and to $\mathbb{R}$ by $x \mapsto \sqrt2$. The reader sees that values lie in different fields, finds that the kernel of each map is prime, and proves that each prime is such a kernel. The value of $a$ at $P$ is then defined once for all maps with kernel $P$, since each of them factors through the same field.
- *Carried by.* The primes of $\mathbb{Z}$, including the zero ideal, where the value of an integer is the integer itself in $\mathbb{Q}$. Against them stands the map $\mathbb{Z} \to \mathbb{Z}/6$, whose kernel is not prime and whose target is not a field.
- *Proofs compared.* None. The two halves of the statement use the two constructions of **forcing**: divide, then invert.
- *Checks would test.* The value of $x^3 + 1$ at the kernel of $\mathbb{Q}[x] \to \mathbb{Q}$, $x \mapsto 2$ (a number, $9$). Matching ideals of $\mathbb{Z}[x]$ with the field in which values lie (match: $(x)$ with $\mathbb{Q}$, $(5, x)$ with $\mathbb{Z}/5$, $(x^2 + 1)$ with $\mathbb{Q}(i)$). Which of four ideals is not the kernel of a map to a field (choice). The prime ideals of $\mathbb{Z}/12$ (typed set).
- *Assumes.* `apply` on `ring.forced.descent` and `ring.quotient.ring`; `state` on the construction of the field of fractions (`R.t4.36.field`, #453) and on `ring.forced.extension`. The atom `ring.forced.arithmetic` takes that field as given.
- *Leaves the reader able to.* `state` P02 and `reconstruct` its proof; compute values; `explain` why maximal ideals are the case in which $R/P$ is already a field.
- *Why it belongs.* The question speaks of maps to fields and the answer of prime ideals.

**units. Which elements vanish nowhere?** Proposed id `dev.ring.spectrum.units.no-zeros`.

- *The idea it turns on.* If $a$ has no inverse, the multiples of $a$ form a proper ideal, and a proper ideal can be enlarged until it is maximal. There $a$ has the value zero.
- *Purpose.* In $\mathbb{Z}/12$ the elements that are nonzero modulo $2$ and modulo $3$ are $1, 5, 7, 11$, and they are the units. The reader proves that this holds in every ring: units are the elements with no zero. The proof needs a maximal ideal containing a given proper ideal, and this is where Zorn's lemma enters. The development says what the lemma is used for and shows that the identity element is what keeps the union of a chain proper.
- *Carried by.* $\mathbb{Z}/12$. Against it stands a ring without identity that has proper ideals and no maximal ones (`ring.ideals.no-maximal`).
- *Proofs compared.* For a ring in which every ideal is finitely generated, a maximal ideal is reached by enlarging finitely often; in general Zorn's lemma is used. The first covers the Noetherian examples of the text. It says nothing about the ring without identity, which has no maximal ideal.
- *Checks would test.* The number of maximal ideals of $\mathbb{Z}/360$ (a number, $3$). The step of the proof that uses the identity (locate). Ordering the steps from "$a$ is not a unit" to "$a$ lies in a maximal ideal" (order). Whether $1 + x$ is a unit in $\mathbb{Q}[x]$ and at which maximal ideal it is zero (choice).
- *Assumes.* `state` on P01 and P02; `state` on `ring.ideals.unit` and `ring.ideals.principal` (from **kill**); `read` on `grp.order.zorn-for-set-families`.
- *Leaves the reader able to.* `state` `ring.maximal.above` and `ring.maximal.nonunits`; `reconstruct` their proofs; test invertibility by values.
- *Why it belongs.* It is the first thing that values decide.

**nilpotents. Which elements vanish everywhere?** Proposed id `dev.ring.spectrum.nilpotents.zero-at-every-prime`.

- *The idea it turns on.* If no power of $a$ is zero, then $a$ can be made invertible without killing the ring. The ring that results has a map to a field, and an invertible element cannot go to zero.
- *Purpose.* In $\mathbb{Z}/12$ the class of $6$ is zero modulo $2$ and modulo $3$ and is not zero; its square is. A nilpotent element is sent to zero by every map to a field, because a field has no nilpotent except $0$. The converse is the theorem of the development: an element that is zero at every prime is nilpotent.
- *Carried by.* The class of $6$ in $\mathbb{Z}/12$. Against it stand $x$ in $F[x]/(x^2)$, a nonzero element whose value at the only prime is zero, and the ring $\mathbb{Q}[[x]]$, where $x$ is zero at the only maximal ideal and is not nilpotent, so that maximal ideals do not suffice here though they did in **units**.
- *Proofs compared.* By separation: among the ideals that contain no power of $a$ take a maximal one, and show that it is prime. By inverting: $R[x]/(ax - 1)$ is zero only when $a$ is nilpotent (F15 of **forcing**), and otherwise it has a maximal ideal, whose preimage in $R$ is a prime without $a$. Both use Zorn's lemma. The second uses it only through the existence of a maximal ideal, and the first proves more, since it works for any multiplicative set and any ideal that misses it.
- *Checks would test.* The nilpotent elements of $\mathbb{Z}/72$ (a number, $12$ of them). The step of the separation proof where two ideals are enlarged at once (locate). Which statement fails when "prime" is replaced by "maximal" (choice). The steps of the inverting proof in order (order).
- *Assumes.* `state` on P02 and on `ring.maximal.above`; `state` on F15; `apply` on `ring.spec.powers`; `read` on `ring.spec.multiplicative`.
- *Leaves the reader able to.* `state` `ring.spec.radical` and `reconstruct` one of its proofs; `explain` why two elements with the same values differ by a nilpotent; find an element that values do not see.
- *Why it belongs.* It says exactly what values lose.

**near. What remains of a ring near one prime?** Proposed id `dev.ring.local.near.everything-else-invertible`.

- *The idea it turns on.* An element that is not zero at $P$ should be allowed as a denominator. After that, the only elements without an inverse are those that are zero at $P$.
- *Purpose.* Fractions with odd denominator form a ring whose only maximal ideal is generated by $2$, and an integer can be read there up to an odd factor. Its prime ideals are that one and $(0)$. For any ring $R$ and prime $P$ the same construction gives $R_P$. It has one maximal ideal, and dividing by that ideal gives the field in which values at $P$ lie. So $R_P$ stands between the element and its value.
- *Carried by.* $\mathbb{Z}$ at $2$. Against the expectation that passing to $R_P$ loses nothing stands $\mathbb{Z}/12$ at $([2])$, where $3$ becomes invertible, $4$ becomes zero, and the ring $\mathbb{Z}/4$ is left.
- *Proofs compared.* None. The proof that $R_P$ has one maximal ideal is set beside the proof that the germs of continuous functions at a point have one (`ring.local.germs`): in both, an element with nonzero value is invertible after shrinking.
- *Checks would test.* Which integers become units in the ring of fractions with odd denominator (choice). What $\mathbb{Z}/12$ becomes at $([3])$ (choice, $\mathbb{Z}/3$). The elements of $\mathbb{Z}/12$ that become zero at $([2])$ (typed set, $0, 4, 8$). The step that uses that $P$ is prime (locate).
- *Assumes.* `state` on F13 and `R.x4.18.b` (from **invert**); `state` on P02; `apply` on `ring.maximal.nonunits`; `state` on `ring.local`.
- *Leaves the reader able to.* `state` P11 and `reconstruct` its proof; compute $R_P$ for a quotient of $\mathbb{Z}$; `explain` the difference between $R/P$ and $R_P$.
- *Why it belongs.* It makes the object that recovers what values lose, and **everywhere** says what is recovered.

**everywhere. What can be checked one prime at a time?** Proposed id `dev.ring.local.everywhere.collecting-denominators`.

- *The idea it turns on.* Suppose $a$ belongs to $J$ after multiplication by some $s$ outside $M$, and that such an $s$ exists for each maximal ideal $M$. All such multipliers together form an ideal that lies in no maximal ideal, so they include $1$.
- *Purpose.* To see that $b$ divides $a$ in $\mathbb{Z}$ it is enough to look at one prime at a time. The reader proves the same for membership in any ideal of any ring, and concludes that an element which is zero in every $R_M$ is zero. Then the limit: in $\mathbb{Z}[\sqrt{-5}]$ the ideal $(2, 1 + \sqrt{-5})$ is generated by one element in each $R_M$, and in the ring by two and by no single one.
- *Carried by.* Divisibility of integers, and the ideal $(2, 1 + \sqrt{-5})$.
- *Proofs compared.* For a reader who has met the connection **interpolate** of "splitting", this argument beside the one there; the development does not depend on it. There, elements $e_k$ with sum $1$ join prescribed values. Here, multipliers $s_k$ with $\sum r_k s_k = 1$ join prescribed memberships. Finitely many suffice in both cases, for the reason that $1$ is a finite sum.
- *Checks would test.* For $a = 6$ and $J = (4)$ in $\mathbb{Z}$, the set of multipliers $s$ with $sa \in J$ (choice, $(2)$) and the maximal ideal where membership fails (a number, $2$). The step where maximality is used (locate). For $P = (2, 1 + \sqrt{-5})$, the element outside $P$ that lets $1 + \sqrt{-5}$ generate $2$ (choice, $3$). Which of three properties pass from all $R_M$ to $R$ (choice, with two correct answers: "is zero" and "lies in $J$", and not "has a single generator").
- *Assumes.* `state` on P11; `apply` on `ring.maximal.above`; `state` on `ring.ideals.linear`; `read` on norms (`ring.residues.gaussian-norm`), for the last part, where P16 has the whole argument.
- *Leaves the reader able to.* `state` P13 and `reconstruct` its proof; reduce a statement of membership to one prime at a time; `recognise` a property that cannot be reduced in this way.
- *Why it belongs.* It answers the second question: values miss nilpotents, and the rings $R_M$ together miss no element.

### Tangents (not planned in detail)

- **jacobson. Which elements vanish at every maximal ideal?** *From **nilpotents**.* Those $a$ for which every $1 - ra$ is a unit (#446).
- **functions. When are the points of a space the maximal ideals of its functions?** *From **value**.* For real continuous functions on $[0, 1]$ every maximal ideal is the functions vanishing at one point. The proof is by compactness.
- **zeros. Why do polynomials over $\mathbb{C}$ have enough points?** *From **nilpotents**.* The Nullstellensatz, stated and not proved.
- **topology. When are the primes divided into two open parts?** *From **nilpotents**; meets **idempotent** of "splitting".* Exactly when the ring is a product of two nonzero rings. The atoms `ring.spec.open` and `ring.spec.partition` hold part of it.

## 3. The partial order

| From | To | Reason |
|---|---|---|
| kill (of "forcing") | value | A map to a field factors through $R/P$. |
| invert (of "forcing") | value | $R/P$ sits in its field of fractions. |
| value | units | "Vanishes" means "has value zero". |
| units | nilpotents | The inverting proof needs a maximal ideal in a nonzero ring. |
| value | nilpotents | The statement is about all values. |
| invert (of "forcing") | nilpotents | The second proof uses $R[x]/(ax - 1)$. |
| units | near | $R_P$ is shown to be local through its nonunits. |
| value | near | The field in which values lie is a quotient of $R_P$. |
| invert (of "forcing") | near | $R_P$ is a ring of fractions. |
| near | everywhere | The conclusion is about the rings $R_M$. |

**nilpotents** and **near** may be read in either order. **nilpotents** is the reason for asking the second question, and it is better read before **everywhere**, but nothing in **everywhere** is proved from it. The edges of all four maps together were checked by a script and contain no cycle. This inquiry comes last because three of its developments assume **invert**. It does not assume "factorisation".

```mermaid
flowchart TD
    classDef spine fill:#1f3a5f,stroke:#1f3a5f,color:#ffffff;
    classDef tangent fill:#ffffff,stroke:#6b7280,color:#111827,stroke-dasharray: 4 3;
    classDef ext fill:#e5e7eb,stroke:#6b7280,color:#111827;
    K["kill (forcing)"]:::ext
    I["invert (forcing)"]:::ext
    V["value<br/>What is a value?"]:::spine
    U["units<br/>What vanishes nowhere?"]:::spine
    N["nilpotents<br/>What vanishes everywhere?"]:::spine
    L["near<br/>What remains near a prime?"]:::spine
    E["everywhere<br/>One prime at a time?"]:::spine
    J("jacobson"):::tangent
    C("functions"):::tangent
    Z("zeros"):::tangent
    T("topology"):::tangent
    K ==> V
    I ==> V
    V ==> U
    U ==> N
    V ==> N
    I ==> N
    U ==> L
    V ==> L
    I ==> L
    L ==> E
    N -.->|motive| E
    N -.-> J
    V -.-> C
    N -.-> Z
    N -.-> T
```

## 4. What is to be told at level 2

1. **Two constructions, two kinds of map.** Dividing keeps what happens on $P$, and inverting keeps what happens near it. $\mathbb{Z}/12$ shows both. Told in **near**.
2. **Three degrees of information.** The value at $P$, the element of $R_P$, the element itself; with what each misses. Told in **everywhere**, from P17.
3. **What every view misses.** The kernel of an action on cosets and the nilradical, told in **nilpotents** for a reader who knows **core** of the inquiry "coset actions".
4. **A finite sum equal to $1$.** Told in **everywhere**, for a reader who has met **pair**, **interpolate** or **principal**.

## 5. The level-0 commission

"In form" means that the atom has the title and gist of [the contract](../../../library/CONTRACT.md). A number after an atom on a pull request is the number of that pull request. A number after an atom that is not in form is the ticket of #408 that names it and will therefore bring it into form. Group theory atoms carry no number, because those tickets do not edit them.

### Held

| Development | In form on the base branch | In form on a pull request | Not in form |
|---|---|---|---|
| value | none | `ring.spec.prime` (652), `ring.spec.field-kernel` (652), `ring.spec.quotient-domain` (652), `ring.spec.zero` (652), `ring.spec.integers` (652), `ring.spec.indeterminate` (652), `x.ring.spec.preimage` (652), `ring.maximal.field` (649) | `ring.spec.readers`, `ring.forced.arithmetic` (#453) |
| units | none | `ring.maximal.definition` (649), `ring.maximal.above` (649), `ring.maximal.nonunits` (649), `ring.maximal.residues` (649), `ring.maximal.separation` (649), `ring.ideals.chain` (650), `ring.ideals.no-maximal` (654), `ring.maximal.false-partition` (649) | `grp.order.zorn-for-set-families`, `tech.maximal-with-respect-to-avoiding` (#429) |
| nilpotents | `ring.spec.nil` | `ring.spec.powers` (652), `ring.spec.multiplicative` (657), `ring.spec.separation` (657), `ring.spec.radical` (657), `ring.nilradical` (657), `ring.nilradical.quotient` (657), `ring.jacobson` (657), `ring.jacobson.units` (658), `ring.jacobson.nilpotent` (658), `ring.jacobson.strict` (658), `ring.maximal.false-separator` (649) | none |
| near | none | `ring.local` (651), `ring.local.nonunits` (651), `ring.local.germs` (651), `x.ring.local.odd-denominators` (651) | none |
| everywhere | `ring.residues.gaussian-norm` | `ring.ideals.linear` (650), `ring.maximal.above` (649) | none |

No ticket names these atoms that are not in form: `ring.spec.readers`.

### Promised by tickets of issue 408

| Development | Units and tickets |
|---|---|
| value | `R.t2.36.maximal` and `R.x2.31` (#434, on its pull request); `R.t4.36.field` and `R.t4.36.embedding` (#453) |
| nilpotents | `R.t2.41` (#445, on its pull request) |
| near | `R.x4.11` (#454), the case of a domain; `R.x4.18.b`, `R.x4.18.e` and `R.x4.18.g` (#454) |

### Missing from both

Fifteen atoms. All rings are commutative with identity, and $R_P$ is the ring of fractions of $R$ with denominators outside the prime ideal $P$.

- **P01** `ring.spec.value` (definition). For a prime ideal $P$ of $R$, the residue field at $P$ is the field of fractions of $R/P$, and the value of $a \in R$ at $P$ is the image of $a$ in it. It is zero exactly when $a \in P$. *For* **value**, and for **units**, where it turns `ring.maximal.nonunits` into a statement about values.
- **P02** `ring.spec.primes-are-kernels` (statement). An ideal $P$ of $R$ is prime if and only if it is the kernel of a ring map from $R$ to a field. Every such map with kernel $P$ factors in exactly one way through the residue field at $P$. *For* **value**. `ring.spec.field-kernel` has one direction of the first sentence.
- **P03** `ring.spec.primes-are-kernels.proof` (proof). If $P$ is prime then $R/P$ is a domain and embeds in its field of fractions. The factorisation is `ring.forced.descent` followed by `ring.forced.extension`.
- **P04** `ring.spec.eg-values-of-integers-and-polynomials` (example). The values of $12$ at the primes $(0)$, $(2)$, $(3)$, $(5)$ of $\mathbb{Z}$, and of $x^2 - 2$ at the primes $(0)$, $(x - 3)$ and $(x^2 - 2)$ of $\mathbb{Q}[x]$. *For* **value**.
- **P07** `ring.spec.radical.proof-by-inverting` (proof). If $a$ is not nilpotent then $R[x]/(ax - 1)$ is not zero by F15, so it has a maximal ideal; the preimage of that ideal in $R$ is prime and does not contain $a$, whose image is a unit. *For* **nilpotents**.
- **P08** `ring.spec.radical.proof-by-inverting.comparison` (comparison). P07 beside the proof by separation of #445: where each uses Zorn's lemma and what each gives in addition.
- **P09** `ring.spec.false-values-determine` (false claim). "Two elements of a commutative ring with the same value at every prime ideal are equal." *For* **nilpotents**. True exactly when $0$ is the only nilpotent.
- **P10** `ring.spec.false-values-determine.witness` (witness). In $F[x]/(x^2)$ over a field $F$ the only prime ideal is generated by the class of $x$, and that class and $0$ both have value $0$ there.
- **P11** `ring.local.at-a-prime` (statement). For a prime ideal $P$ of $R$, the ring $R_P$ is local; its maximal ideal consists of the fractions $r/s$ with $r \in P$ and $s \notin P$, and the quotient by it is isomorphic to the residue field at $P$. *For* **near**. Ticket #454 has the first claim for a domain.
- **P12** `ring.local.at-a-prime.proof` (proof). The fractions with numerator in $P$ form a proper ideal, because $r/s = 1/1$ would give $t(r - s) = 0$ with $t \notin P$, hence $ts \in P$. Every other fraction has its reciprocal in $R_P$. For the last claim, send $r/s$ to $\bar r / \bar s$ in the field of fractions of $R/P$. This is a ring map by F13; it is onto, because numerator and denominator can be lifted; and its kernel is the set of fractions with $r \in P$.
- **P13** `ring.local.membership` (statement). Let $J$ be an ideal of $R$ and $a \in R$. Then $a \in J$ if and only if for every maximal ideal $M$ there is an $s \in R$ outside $M$ with $sa \in J$. This condition at $M$ says that $a/1$ lies in the ideal $JR_M$ generated by $J$ in $R_M$. In particular $a = 0$ if the image of $a$ in $R_M$ is zero for every maximal ideal $M$. *For* **everywhere**.
- **P14** `ring.local.membership.proof` (proof). If $a \in J$ take $s = 1$, which lies outside every $M$. Conversely, the set $\lbrace s \in R : sa \in J \rbrace$ is an ideal contained in no maximal ideal, so it contains $1$. For the condition at $M$: if $sa = j \in J$ then $a/1 = j/s$. If $a/1 \in JR_M$, a common denominator gives $a/1 = j/s$ with $j \in J$ and $s \notin M$, so $t(sa - j) = 0$ for some $t \notin M$, and $(ts)a = tj \in J$ with $ts \notin M$.
- **P15** `ring.local.false-locally-principal` (false claim). "If $J$ is an ideal of a commutative ring $R$ and the ideal generated by $J$ in $R_M$ is principal for every maximal ideal $M$, then $J$ is principal." *For* **everywhere**.
- **P16** `ring.local.false-locally-principal.witness` (witness). In $\mathbb{Z}[\sqrt{-5}]$ let $P = (2, 1 + \sqrt{-5})$, a maximal ideal with quotient $\mathbb{Z}/2$. In $R_P$ it is generated by $1 + \sqrt{-5}$, because $3 \cdot 2 = (1 + \sqrt{-5})(1 - \sqrt{-5})$ and $3 \notin P$. For $M \ne P$ some element of $P$ is outside $M$, so $P$ generates $R_M$. A generator of $P$ in $R$ would have a norm dividing $4$ and $6$, and $a^2 + 5b^2$ is never $2$, while norm $1$ would make $P$ the whole ring.
- **P17** `ring.local.three-degrees` (comparison). The value, the image in $R_P$ and the element, in two cases. In $\mathbb{Z}/12$ at $P = ([2])$ the class of $6$ has value $0$ and image $2 \ne 0$ in $R_P = \mathbb{Z}/4$. In $\mathbb{Z}$ at $P = (2)$ the number $2$ has value $0$ and nonzero image. At the prime $(0)$ of $\mathbb{Z}$ the value and the image are the same, and there is no such element. *For* **everywhere**.

P05 and P06 restated `ring.maximal.nonunits` in the language of values. They were withdrawn, since P01 now says when a value is zero.

`ring.spec.radical` and its proof by separation are on pull request 657, so they are not counted.

## 6. Where the inquiry meets the others

- **forcing**: assumed throughout. **near** is **invert** with a larger set of denominators.
- **splitting**: `ring.local` is used by both. **finite** there assumes only `ring.local.criteria` and does not assume **near**.
- **factorisation**: the ideal $(2, 1 + \sqrt{-5})$ in **everywhere** is of the kind studied in **ideals**. Neither development assumes the other.
- **coset actions** (issue 583): the resemblance told in **nilpotents**. No reader is asked to know that inquiry.
- **uniform fibres** and **orbit sums**: no connection was found.

## 7. What I am unsure of

1. Whether the two questions of section 1 make one inquiry. The first is answered at **nilpotents** and the second by **near** and **everywhere**. GPT-6.3 Astra advised enlarging the question in this way so that the last two earn their place.
2. The word "value". It is standard for functions and unusual for integers. It is used here because it lets the reader use what is known of functions.
3. Whether P13 should be stated with the elements $s$ or with the ideals $JR_M$. It now has both, joined in P14.
4. **nilpotents** assumes F15. If the first proof alone were shown, the inquiry would need only the field of fractions from **invert** until **near**.
