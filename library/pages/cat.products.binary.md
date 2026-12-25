---
id: cat.products.binary
status: draft
reading:
  - id: dev.cat.products.comparison.known-by-arrows
    says: How one finds the definition, beginning with remainders, and why it leaves nothing to choose.
  - id: dev.grp.products.product-universal-property.in-and-out
    says: The case of groups, and why maps out of a product ask for more than maps into it.
says: |-
  Let $X$ and $Y$ be objects of a category. A *product* of $X$ and $Y$ is an object $P$ with two arrows $p : P \to X$ and
  $q : P \to Y$, the *projections*, such that for every object $S$ and all arrows $a : S \to X$ and $b : S \to Y$ there is
  **exactly one** arrow $u : S \to P$ with
  $$p \circ u = a \qquad\text{and}\qquad q \circ u = b .$$
  This arrow is written $\langle a, b \rangle$.
needs: 'A *category* has objects, and arrows between them that can be composed: $p \circ u$ is first $u$, then $p$. Each
  object $S$ has an arrow $1_S$ that changes nothing, and in a longer composition brackets do not matter. If this is new, read “set” for object and “map” for arrow.'
techniques:
  - atom: tech.map-into-a-product-by-components
    name: Map into a product by components
    says: 'To build an arrow into a product, build its two parts. To show that two arrows into it are equal, compare their
      parts. In both cases one never looks inside $P$.'
  - atom: tech.universal-property-uniqueness
    name: Let two candidates map to each other
    says: 'To show that an object you have found is the product, show that it has the property. Then it agrees with every
      other product, by one isomorphism only that respects the projections.'
neighbours:
  same:
    items:
      - name: For every $S$, the map $u \mapsto (p \circ u,\ q \circ u)$ is a bijection
        says: 'From the arrows $S \to P$ to the pairs of an arrow $S \to X$ and an arrow $S \to Y$. This is the definition
          again: “onto” says at least one $u$, “one to one” says at most one.'
      - atom: cat.products.comparison.proof-terminal
        name: The last object among all competitors
        says: Take as new objects all $S$ with an arrow to $X$ and an arrow to $Y$, and as arrows those that respect these
          two. A product is one that receives exactly one arrow from each object.
  stronger:
    items:
      - atom: cat.families.product
        name: The product of a family
        says: Any number of factors in place of two. With no factors at all it is an object that receives exactly one arrow
          from every object.
      - atom: cat.limits.limit
        name: A limit
        says: The factors may be tied together by arrows, and $a$ and $b$ have to respect them. Without such arrows it is the
          product.
  weaker:
    items:
      - atom: cat.pairing.product-of-sets
        name: A product of sets
        says: For sets it is enough to ask about single elements. Each pair $(x, y)$ is answered by exactly one element of $P$.
      - atom: grp.products.product-universal-property
        name: The direct product of groups
        says: The pairs $(g, h)$, multiplied entry by entry. That one multiplies so is forced by the projections.
      - atom: cat.product-examples.entailment
        name: “$A$ and $B$”
        says: An arrow says that one statement implies another. $S$ implies “$A$ and $B$” exactly when it implies $A$ and
          implies $B$.
  elsewhere:
    note: |-
      ![turned]
      *Turn the arrows round.* A set with three elements and one with two. The product has an arrow down to each, the sum
      has an arrow up from each. Only the arrows for the larger set are drawn.
    items:
      - atom: cat.families.coproduct
        name: The sum, or coproduct
        how: the same definition in the category with all arrows reversed
        says: 'The arrows go from $X$ and $Y$ into it, and to give a map *out of* it is to give two maps. For sets it is
          [the two sets side by side](/atom/cat.product-examples.disjoint-union), and for divisibility the least common multiple.'
  confused:
    items:
      - atom: cat.products.size-test
        name: A set with the right number of elements
        says: 'False. A set with six elements is a product of sets with $2$ and $3$ elements for some pairs of maps, and for others it
          is not. The projections belong to the product.'
      - atom: grp.products.homs-out-of-product
        name: A rule for maps out of a product
        says: 'The definition speaks only of maps *into* $P$. A homomorphism out of $G \times H$ is also given by two others, but
          only by two whose values commute with each other.'
  next:
    items:
      - atom: cat.products.comparison
        name: Any two products agree
        says: There is exactly one isomorphism between them that respects the projections. That is why one says *the* product.
      - atom: cat.products.order
        name: The order of the factors
        says: $X \times Y$ and $Y \times X$ are isomorphic, by the arrow $\langle q, p \rangle$.
---

## One film, two tracks

:::note
![film]
*Read it from the middle.* The film $u$ gives at each moment a picture and a sound. Followed by $p$ it is a silent film $a$, and followed by $q$ a sound track $b$.
:::

Turn off the sound of a film, and a silent film is left. Close your eyes, and you have the sound track. In the other direction, take any silent film and any sound track of the same length. There is one film that has these two tracks, and only one.

So *to give a film is to give its two tracks*. And what is a film made of? On a reel the sound was once a thin stripe beside the pictures. Today it may be a file of its own. Nobody would say that these are different films. The question of what it is made of has many answers, and none of them matters, as long as one can say at each moment which picture and which sound it gives.

The definition says just this. $S$ is the time, $X$ the pictures, $Y$ the sounds, and $P$ whatever holds one of each. The film is an arrow $u : S \to P$, and its tracks are $p \circ u$ and $q \circ u$. Nothing is said about the inside of $P$.

Since only arrows are mentioned, the sentence can be read wherever there are arrows.

| Objects, and what an arrow $A \to B$ is | The product | What the sentence says there |
| --- | --- | --- |
| sets, and maps | the pairs $(x, y)$ | a map into the pairs is two maps |
| groups, and homomorphisms | the pairs, multiplied entry by entry | a homomorphism into $G \times H$ is two homomorphisms |
| spaces, and continuous maps | the pairs; a set of them is open if it is a union of boxes $U \times V$ of open sets | a motion is continuous exactly when both its shadows are |
| positive whole numbers; $A$ divides $B$ | the greatest common divisor | $s$ divides $x$ and $y$ exactly when it divides $\gcd(x, y)$ |
| real numbers; $A \le B$ | the smaller one | $s \le x$ and $s \le y$ exactly when $s \le \min(x, y)$ |
| the subsets of a set; $A \subseteq B$ | the intersection | $S$ lies in $X$ and in $Y$ exactly when it lies in $X \cap Y$ |
| statements; $A$ implies $B$ | “$X$ and $Y$” | to deduce “$X$ and $Y$” is to deduce $X$ and to deduce $Y$ |

In the last four rows there is just one arrow when the relation holds, and none when it does not. So “exactly one” only asks that there is one.

::drills recognise

## How one uses it

:::note
*Never look inside.* A proof that uses only the two moves below holds in every row of the table at once.
:::

There are two moves. To *make* an arrow into $P$, give its two parts. To *compare* two arrows into $P$, compare their parts: if $p \circ u = p \circ v$ and $q \circ u = q \circ v$, then $u = v$. For both have the same two tracks, and only one arrow has them.

Here is the second move at work. What happens to $\langle a, b \rangle$ if one does something else first, an arrow $t : R \to S$? One would guess that

$$\langle a, b \rangle \circ t = \langle a \circ t,\ b \circ t \rangle .$$

Compare the parts. After $p$ the left side is $a \circ t$, and so is the right side. After $q$ both are $b \circ t$. So they are equal. Applied to a film: to cut a scene out of it, cut the scene out of both tracks.

:::pause
What is $\langle p, q \rangle$?
+++
It is the arrow $u : P \to P$ with $p \circ u = p$ and $q \circ u = q$. But $1_P$ has these two parts. So $\langle p, q \rangle = 1_P$.
:::

::drills use

## Why this is the right definition

:::write find-it line
In your words: what should an object $P$ be able to do, to deserve the name “$X$ and $Y$ together”?
:::

One wants that to give an arrow into $P$ is to give an arrow into $X$ and an arrow into $Y$. This wish does not mention any projections. It does not even say how the two arrows are to be found from the one. It asks only that the correspondence be sensible: if one does something else first, the same happens to both parts. It turns out that nothing more is needed.

:::claim projections-come-free | The projections come by themselves
Let $X$, $Y$ and $P$ be objects of a category. Suppose that for each object $S$ there is a bijection $\Phi_S$ from the arrows $S \to P$ to the pairs of arrows $(S \to X,\ S \to Y)$, and that for all $u : S \to P$ and $t : R \to S$

$$\begin{aligned} \text{from}\quad \Phi_S(u) &= (a, b) \\ \text{follows}\quad \Phi_R(u \circ t) &= (a \circ t,\ b \circ t) . \end{aligned}$$

Then there are arrows $p : P \to X$ and $q : P \to Y$ with $\Phi_S(u) = (p \circ u,\ q \circ u)$ for all $S$ and $u$, and $P$ with $p$ and $q$ is a product of $X$ and $Y$.
+++
There is one arrow into $P$ that is always there, $1_P$. Let $(p, q) = \Phi_P(1_P)$. Every arrow $u : S \to P$ is $1_P \circ u$. So $\Phi_S(u) = (p \circ u,\ q \circ u)$, by the assumption with $1_P$ in place of $u$ and $u$ in place of $t$. Since $\Phi_S$ is a bijection, each pair $(a, b)$ is $(p \circ u, q \circ u)$ for exactly one $u$.
:::

So whoever asks for this correspondence is asking for a product. Now take away its words one at a time. In the first two lines $X$ and $Y$ are non-empty sets.

| What if one had said … | What one gets |
| --- | --- |
| “at least one” in place of “exactly one” | also the triples $(x, y, c)$ with $c$ red or blue: a film with a colour that no one can see |
| “at most one” | also the empty set, or some of the pairs but not all: tracks for which there is no film |
| single elements of $X$, $Y$ and $P$ in place of all arrows from all $S$ | the same for sets and for groups. For spaces it is too little: the plane with *every* subset called open passes the test, and in it a point that moves along the diagonal does not move continuously |
| nothing about $p$ and $q$, only that $P$ is as large as the set of pairs | a set that *can* be made a product, but not by which maps. Even the whole numbers can be a product of the whole numbers with themselves, since there are as many of them as pairs |
| all arrows the other way round | the sum |

::drills rivals

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write no-factors short | A product of nothing
Write down the definition for *no* factors in place of two. What is such a product among sets? What is it among the positive whole numbers, with an arrow from $a$ to $b$ when $a$ divides $b$?
+++ hint
With no factors there are no projections, and no equations.
+++
It is an object $P$ such that every object $S$ has exactly one arrow $S \to P$. Among sets these are the sets with one element. Among the positive whole numbers it would be a number that every number divides. There is none, since $P + 1$ does not divide $P$. (If one admits $0$, then $0$ is such a number.)
:::

:::write three-factors proof | Two at a time
Let $P$ with $p, q$ be a product of $X$ and $Y$, and let $Q$ with $r : Q \to P$ and $s : Q \to Z$ be a product of $P$ and $Z$. Show that $Q$, with the arrows $p \circ r$, $q \circ r$ and $s$, is a product of the three objects $X$, $Y$, $Z$.
+++ hint
Say first what a product of three objects is.
+++ hint
Three arrows $a, b, c$ from $S$ are given. Which arrow $S \to P$ do you get first?
+++
We have to show: for $a : S \to X$, $b : S \to Y$, $c : S \to Z$ there is exactly one $u : S \to Q$ with $p \circ r \circ u = a$, $q \circ r \circ u = b$ and $s \circ u = c$.

*One exists.* Let $v = \langle a, b \rangle : S \to P$, and let $u : S \to Q$ be the arrow with $r \circ u = v$ and $s \circ u = c$. Then $p \circ r \circ u = p \circ v = a$ and $q \circ r \circ u = q \circ v = b$.

*There is no other.* If $u'$ does the same, then $r \circ u'$ has the parts $a$ and $b$, so $r \circ u' = v$. And $s \circ u' = c$. So $u' = u$.
:::

::problem cat.products.swap
