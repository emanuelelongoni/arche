---
id: cat.bidual.transformation
status: draft
reading:
  - id: dev.cat.natural.power-maps.a-rule-for-everyone
    says: Which rules work for all groups alike, and why one question to the rule is enough to know it.
  - id: dev.cat.natural.preserves.through-and-back
    says: What a functor is, and what every functor keeps.
  - id: dev.cat.adjunction.equivalence.what-a-computer-misses
    says: When two categories are the same up to natural isomorphism.
says: |-
  Let $F$ and $G$ be functors from a category $\mathcal C$ to a category $\mathcal D$. A *natural transformation* $\alpha$ from
  $F$ to $G$ gives for each object $X$ of $\mathcal C$ an arrow $\alpha_X : F(X) \to G(X)$, such that for **every** arrow
  $f : X \to Y$ of $\mathcal C$
  $$G(f) \circ \alpha_X = \alpha_Y \circ F(f) .$$
needs: 'A *category* has objects, and arrows that can be composed; $g \circ f$ is first $f$, then $g$. A *functor* sends objects to
  objects and arrows to arrows, and keeps identities and composites. If this is new, think of sets and maps, and of one
  functor: it sends a set $X$ to the set $L(X)$ of all finite lists of elements of $X$, and a map $f$ to the map $L(f)$
  that applies $f$ to each item of a list.'
techniques:
  - name: Ask the rule one question
    says: 'For functors to sets, look for an object $X$ and an element of $F(X)$ from which every element of every $F(Y)$ is
      reached by some arrow $X \to Y$. If there is one, the answer there decides all the others. For lists of three items this is the list $(1, 2, 3)$.'
  - name: Look for an arrow that gives it away
    says: 'To show that a rule is not natural, take an arrow that changes what the rule has looked at. It may send two
      elements to one, go from a small object into a large one, or exchange two elements.'
  - name: Define without choosing
    says: 'A map that is defined for all objects by one formula, with no choice, is often natural, and then the
      proof is usually to put $f$ into the formula. But this is a hint and not a theorem. Test the square.'
neighbours:
  weaker:
    items:
      - atom: cat.bidual.iso
        name: A natural isomorphism
        says: 'Every $\alpha_X$ can be undone. The inverses then form a natural transformation by themselves.'
      - atom: cat.natural.power-maps
        name: The power maps
        says: 'The rules $x \mapsto x^n$, for $n$ any integer, also negative, are exactly the natural rules from the elements of a
          group to its elements, when the arrows are the homomorphisms.'
  elsewhere:
    items:
      - atom: cat.natural.equivariant
        name: A map that respects the action of a group
        how: a case of this
        says: 'Read a group as a category with one object, whose arrows are its elements. An action is a functor to sets, and
          the square says $\varphi(g \cdot x) = g \cdot \varphi(x)$.'
      - atom: cat.bidual.square
        name: A vector space and its second dual
        how: a case of this
        says: 'The vector $v$ becomes the rule “evaluate at $v$”. That fits every linear map. If $V$ has finite
          dimension, one can match it with its first dual by a basis, and another basis may give another matching.'
  confused:
    items:
      - atom: cat.natural.false-pointwise
        name: '$F(X) \cong G(X)$ for every $X$'
        says: 'This says that some isomorphism exists for each object. They need not fit together. A set of $n$ elements has as
          many orders as permutations, but on all finite sets together no matching of the two is natural.'
      - atom: cat.natural.false-centre
        name: A construction that is no functor
        says: 'Before one can ask whether a rule is natural, both sides must be functors. The centre of a group is not one: a
          homomorphism need not send the centre into the centre, and the linked page shows that no other way of sending
          homomorphisms along helps.'
  next:
    items:
      - atom: cat.yoneda.core
        name: One element knows the whole rule
        says: 'Let $F(Y)$ be the set of all arrows from one fixed object $A$ to $Y$, and let $F(f)$ put $f$ behind each of them. What is shown here for lists holds for this functor and for natural rules from it to any functor $G$ to sets: the rule is known from its answer for the identity of $A$, and each element of $G(A)$ occurs as this answer.'
      - atom: cat.bidual.equivalence
        name: Equivalence of categories
        says: 'Two functors, there and back, whose composites are naturally isomorphic to doing nothing.'
      - atom: cat.adjoint.unit-counit
        name: An adjunction
        says: 'Two functors in opposite directions, with two natural transformations that fit together.'
      - atom: cat.natural.abelianisation
        name: Making groups commutative
        says: The projection from a group to its largest commutative quotient is natural.
---

## A shopping list, translated

:::note
![twoways]
*Two ways to the same list.* Down: turn the list round. Across: translate it. It does not matter what comes first.
:::

On a shopping list stands: *milk, bread, apples*. You turn it round: *apples, bread, milk*. Your friend from Rome needs it in Italian. You may translate the list first and then turn it round, or turn it round first and then translate. Both times you get *mele, pane, latte*.

Now sort the list by the alphabet instead (each language has its own words, and sorts them by its own order). Sorted and then translated it is *mele, pane, latte*. Translated and then sorted it is *latte, mele, pane*. These are different.

One would like to say: turning round looks only at the places, and sorting looks at the words. But what does that mean, that a rule *does not look at the words*? One cannot see it in the result. The sorted list is a list like any other, and here it is even the same as the list turned round.

The definition says what it means, and the picture is its square: on the left the lists in English, on the right in Italian; the rule goes down, the translation across. Let $L(X)$ be the set of finite lists of elements of $X$, and let $\alpha_X : L(X) \to L(X)$ be the rule. *Whoever replaces the words, by any map $f$ whatever, may do so before or after the rule.* If the result depends on the words, and not only on the places, some $f$ finds it out. (A rule may also look at the words without any effect: “exchange the first two items if they are equal” gives back the same list each time. There is nothing to find out, and the rule is natural.)

And “any map” includes those that give two words one name. Take the rule *strike out repetitions*. It seems to look at nothing but whether two items are equal. For *sofa, couch* it has nothing to do. But in Italian both are *divano*, and *divano, divano* loses an item. So this rule is not natural either.

| The objects, and the arrows $f$ | The rule | What the square says |
| --- | --- | --- |
| sets, and maps | turn a list round | see above |
| sets, and maps | count the items of a list | a translated list is as long as before |
| groups, and homomorphisms | $x \mapsto x^2$ | $f(x^2) = f(x)^2$ |
| commutative rings, and ring maps | the determinant of an $n \times n$ matrix | to reduce a determinant modulo $5$, reduce the entries first |
| vector spaces over $K$, and linear maps | $v \mapsto$ “evaluate at $v$”, from $V$ to its second dual | the second dual of $f$ sends “evaluate at $v$” to “evaluate at $f(v)$” |
| ordered sets, and maps with $f(x) \le f(y)$ whenever $x \le y$ | the larger of two comparable elements | $f$ of the larger one is the larger one of the values |

In the lines on groups and on rings both functors go to sets: the rule is a map between sets, and need not be a homomorphism. In the second line $G$ sends every set to the set of numbers $0, 1, 2, \dots$ and every map to the identity. In the last line the rule may look at the order again, because only maps that respect the order count as translations. *Natural* always means natural for certain arrows.

::drills rules

## What one can do with it

:::note
![places]
*One question.* The rule was asked for $(1, 2, 3)$ and has answered $(3, 3, 1, 2)$. Now it has no secrets left.
:::

Somebody has a natural rule that makes a list of four items from each list of three, whatever the items are. How can you find out what it does? Ask for the list $(1, 2, 3)$. Suppose that the answer is $(3, 3, 1, 2)$.

Then you know the answer for *milk, bread, apples* without asking. For this list is a translation of $(1, 2, 3)$: let $f$ send $1$ to milk, $2$ to bread and $3$ to apples. So the answer is the translation of $(3, 3, 1, 2)$: *apples, apples, milk, bread*.

:::claim places | A natural rule for lists is a rule for places
Let $n, m \ge 0$. Consider the rules that make from each list of $n$ elements of a set $X$ a list of $m$ elements of $X$, for all sets $X$, and that are natural for all maps. They are exactly the rules
$$(x_1, \dots, x_n) \mapsto (x_{\sigma(1)}, \dots, x_{\sigma(m)}) ,$$
one for each map $\sigma$ from $\lbrace 1, \dots, m \rbrace$ to $\lbrace 1, \dots, n \rbrace$. So there are $n^m$ of them (with $0^0 = 1$).
+++
*Each $\sigma$ gives a natural rule.* Place $j$ of the new list holds $x_{\sigma(j)}$, and after translation $f(x_{\sigma(j)})$, whichever is done first.

*There are no others.* Let $\alpha$ be a natural rule. For $X = \lbrace 1, \dots, n \rbrace$ and the list $(1, \dots, n)$ it answers with some list of $m$ numbers from $1$ to $n$. Write it as $(\sigma(1), \dots, \sigma(m))$. Now let $(x_1, \dots, x_n)$ be any list in any set, and let $f(i) = x_i$. Applied to each item, $f$ makes $(x_1, \dots, x_n)$ out of $(1, \dots, n)$. By the square it makes the answer for the one out of the answer for the other. So the answer is $(x_{\sigma(1)}, \dots, x_{\sigma(m)})$.

*Different $\sigma$ give different rules*, since the answers for $(1, \dots, n)$ are different.
:::

At first there seemed to be a rule to choose for each of infinitely many sets. In truth there was one choice, for one list. This is what the condition gives: an unmanageable family becomes a single element. The same holds if $F(Y)$ is the set of all arrows $h$ from one fixed object $A$ to $Y$, and $F(f)$ sends $h$ to $f \circ h$. Then each $h$ comes from the identity of $A$, as $h = F(h)(1_A)$. If a natural rule from $F$ to a functor $G$ to sets answers $1_A$ with $a$, it answers $h$ with $G(h)(a)$. This is [Yoneda’s lemma](/atom/cat.yoneda.core).

:::pause
Let $\alpha$ from $F$ to $G$ and $\beta$ from $G$ to $H$ be natural. Is the rule “first $\alpha$, then $\beta$” natural?
+++
Yes. Move $f$ past one of them and then past the other:
$$\begin{aligned} H(f) \circ \beta_X \circ \alpha_X &= \beta_Y \circ G(f) \circ \alpha_X \\ &= \beta_Y \circ \alpha_Y \circ F(f) . \end{aligned}$$
Two squares, one below the other, make one long one. For lists: if $\alpha$ belongs to $\sigma$ and $\beta$ to $\tau$, then “first $\alpha$, then $\beta$” belongs to $\sigma \circ \tau$.
:::

::drills square

## Why this is the right definition

:::write what-natural line
What do people mean when they call a map between two constructions “natural”, “canonical” or “obvious”? Try to say it in one line.
:::

Often they say: *it is defined without a choice.* That is a good hint and a bad definition. Whether a choice was made is a question about the author. The square is a question about the maps. For a given rule it has one answer, yes or no, and one can try to prove it or to find an $f$ that refutes it. (There is no general method that always succeeds.)

The two do not even agree.

- *No choice, and not natural.* Let the objects be the finite sets. “If $X$ has an even number of elements, turn the list round; otherwise leave it.” Nothing was chosen. But take $f$ from $\lbrace 1, 2 \rbrace$ to $\lbrace 1, 2, 3 \rbrace$ with $f(1) = 1$, $f(2) = 2$. In the first set $(1, 2)$ becomes $(2, 1)$, in the second it stays.
- *Natural, and found by a choice.* Let $V$ be a vector space of finite dimension. Choose a basis, take the [dual basis](/atom/cat.bidual.matching) of the dual space $V^*$, and the dual basis of that in $V^{**}$. Sending basis to basis twice gives a map $V \to V^{**}$. Whatever basis was chosen, [this map is $v \mapsto$ “evaluate at $v$”](/atom/cat.bidual.invertible), and it is natural. So the map itself can be defined without a choice, and only this way to it made one. After the first of the two steps the choice can in general still be seen: another basis may give another map $V \to V^*$.

| What if … | What one gets |
| --- | --- |
| one asks for the arrows $\alpha_X$ and for no equation | any arrow for any object. The rule for one set says nothing about the next. |
| one asks only that $F(X)$ and $G(X)$ are isomorphic for each $X$ | too much is called the same. For a set $X$ of $n$ elements there are $n!$ orders and $n!$ permutations. But two orders are always renamings of each other. A permutation that moves something is never a renaming of the one that moves nothing. |
| one tests only the arrows that can be undone | striking out repetitions passes, since a one-to-one translation keeps different words different. This may be what one wants. Then say so. |

The second line deserves a proof, because it was for such cases that the notion was made.

:::note
![rename-two]
*What the exchange of $1$ and $2$ does.* It leaves each of the two permutations as it is, and turns each of the two orders into the other.
:::

:::claim orders | As many, but not alike
For a finite set $X$ let $O(X)$ be the set of its orders (all elements in a row), and $P(X)$ the set of its permutations. A bijection $f : X \to Y$ renames the elements, and so turns orders into orders, and a permutation $s$ of $X$ into the permutation $f \circ s \circ f^{-1}$ of $Y$. $O(X)$ and $P(X)$ always have equally many elements. But there is no natural transformation from $P$ to $O$, when the arrows are the bijections between finite sets.
+++
Both sets have $n!$ elements, if $X$ has $n$. Suppose that $\alpha$ were natural. Take $X = \lbrace 1, 2 \rbrace$ and the permutation $i$ that moves nothing. Let $f$ exchange $1$ and $2$. Renaming by $f$ does not change $i$. So by the square it would not change the order $\alpha_X(i)$ either. But it turns $1, 2$ into $2, 1$ and $2, 1$ into $1, 2$.
:::

The notion was worked out by Samuel Eilenberg and Saunders Mac Lane in *General theory of natural equivalences* ([Transactions of the American Mathematical Society 58, 1945](https://doi.org/10.1090/S0002-9947-1945-0013131-6)). A vector space and its second dual is their first example. They defined categories and functors in order to be able to say what *natural* means.

::drills found-out

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write choose-one proof | No rule can choose
Show that there is no rule which names for each non-empty set $X$ one of its elements $c_X$, such that $f(c_X) = c_Y$ for every map $f : X \to Y$ between non-empty sets.
+++ hint
Take $Y = X$.
+++
Let $X = \lbrace 1, 2 \rbrace$ and let $f$ exchange $1$ and $2$. The rule would need $f(c_X) = c_X$, but $f$ leaves no element in its place.

In the language of the page: there is no natural transformation from the functor that sends every non-empty set to $\lbrace \ast \rbrace$ to the functor that changes nothing. This does not say that one cannot choose. It says that the choices cannot agree with all maps.
:::

The next problem goes on with the claim about orders and permutations. There the letters are different: $L(X)$ is the set of orders of $X$, and no longer the set of lists.

::problem x.cat.natural.orders
