---
id: lin.spaces.quotient
status: draft
reading:
  - id: dev.lin.spaces.quotient.make-it-zero
    says: How a subspace is made zero, and why one does not choose one vector from each coset.
says: |-
  Let $W$ be a subspace of a vector space $V$. Two vectors *count as one* if their difference lies in $W$. All vectors that count as one with $v$ form the *coset*
  $$v + W = \{ v + w : w \in W \} .$$
  The *quotient space* $V/W$ is the set of all cosets. One calculates with cosets by calculating with any vectors in them:
  $$\begin{aligned} (v + W) + (v' + W) &= (v + v') + W, \\ r(v + W) &= rv + W . \end{aligned}$$
  **It does not matter which vectors one takes.** The zero of $V/W$ is $W$ itself.
needs: 'What a *vector space* over a field, a *subspace* and a *linear map* are. The *kernel* of a linear map is the set of the vectors that it sends to $0$, its *image* the set of its values. An *isomorphism* is
  a linear map that is one to one and onto. If there is one, each of the two spaces is called a *copy* of the other. The *span* of some vectors is the smallest subspace that contains them. A few places use the *dimension*, the determinant or the derivative.'
techniques:
  - name: Look for a map, not for the cosets
    says: 'To find out what $V/W$ is, find a linear map on $V$ whose kernel is exactly $W$. Then $V/W$ is a copy of its image.'
  - name: Define it above, check it on $W$
    says: 'To define a linear map on $V/W$, define one on $V$ and check that it is $0$ on $W$. It is enough to check it on vectors that span $W$.'
  - name: First up to $W$, then inside $W$
    says: 'Prove something in $V/W$. That gives it in $V$ up to a mistake that lies in $W$. Then deal with the mistake. Both spaces have smaller dimension than $V$, if $V$ has finite dimension and $W$ is neither $\lbrace 0 \rbrace$ nor $V$.'
neighbours:
  same:
    items:
      - atom: lin.spaces.isomorphism
        name: The image of any linear map with the kernel $W$
        says: 'The coset $v + W$ goes to the value $T(v)$. So one may think of $V/W$ as the values of such a map, before one has decided what the map is.'
      - atom: lin.spaces.quotient-maps
        name: The space whose linear maps are those of $V$ that are $0$ on $W$
        says: 'This says what $V/W$ is for, without saying what its elements are.'
  weaker:
    items:
      - name: $W = \lbrace 0 \rbrace$, and $W = V$
        says: 'In the first case only equal vectors count as one, and $V/W$ is a copy of $V$. In the second all do, and $V/W$ has one element.'
  elsewhere:
    items:
      - atom: mod.kernel.quotient
        name: The quotient of a module by a submodule
        how: the same definition, with a ring in place of the field
        says: 'But there a submodule need not have a complement: $\mathbb{Z}/2\mathbb{Z}$ has no copy inside $\mathbb{Z}$.'
      - atom: grp.cosets.quotient-group
        name: The quotient of a group by a normal subgroup
        how: the same definition, with the group operation in place of the addition
        says: 'In a group the subgroup has to be normal, or the cosets cannot be multiplied. In a vector space the addition is commutative, so every subgroup is normal. Only the multiples ask for more: $W$ has to be closed under them.'
  confused:
    items:
      - atom: lin.spaces.false-kept-complement
        name: A complement of $W$
        says: 'A subspace $C$ that contains exactly one vector from each coset. It is a copy of $V/W$ inside $V$. But in general there are many, and none is singled out.'
      - name: What is left when $W$ is taken away
        says: 'No vector is taken away. The set of the vectors outside $W$ is not a space, it does not even contain $0$.'
      - name: A map that is known on $W$ and on $V/W$
        says: 'It need not be known on $V$. The map $f(x, y) = (x + y,\, y)$ leaves each point of the line $y = 0$ where it is, and it carries every coset of this line to itself. But it is not the identity.'
  next:
    items:
      - atom: lin.dimension.quotient
        name: The dimension
        says: 'If $V$ has finite dimension, $\dim V/W = \dim V - \dim W$.'
      - atom: lin.invariant.subspace
        name: A map in two parts
        says: 'If $f : V \to V$ is linear and carries $W$ into $W$, it acts on $W$ and on $V/W$. In finite dimension its determinant is the product of the two determinants.'
      - name: Subspaces of a quotient
        says: 'They are the $U/W$, where $U$ is a subspace of $V$ that contains $W$. Different $U$ give different ones.'
---

## What is a loaf worth?

:::note
![fairlines]
*Two of the three goods.* To the right apples, upwards loaves. Baskets on the same line are worth the same. On the red line, $8$ apples can be exchanged for $2$ loaves, or for $4$ apples and a loaf. Left of the upright line and below the level one, one owes something. The line $W$ through the empty basket consists of the baskets that are worth nothing. With the cheeses it becomes a plane.
:::

There is a market without money. One can exchange a loaf of bread for $4$ apples, and a cheese for $3$ loaves, in both directions, and any part of them in the same ratio: half a loaf is $2$ apples. One may also owe something. What is a loaf worth?

A basket with $x$ apples, $y$ loaves and $z$ cheeses is a vector $(x, y, z)$. In the first exchange one gets $4$ apples and gives a loaf. This changes the basket by $(4, -1, 0)$. The second changes it by $(0, 3, -1)$. So by exchanging one can change a basket by exactly the vectors of the subspace $W$ that these two span, and by no others.

Two baskets are worth the same if one can be exchanged for the other, that is, if their difference lies in $W$. So the *worth* of a basket $v$ is no number. It is the set of all baskets that it can be exchanged for, and this is $v + W$. That is not a way out for lack of a better answer. One can calculate with it: to add two worths, put any two such baskets together. Whoever chooses other baskets of the same worth may get another basket at the end, but it is worth the same.

So there are values before there is money. How does one get numbers?

:::claim market | Choosing a coin
Let $W$ be the span of $(4, -1, 0)$ and $(0, 3, -1)$ in $\mathbb{R}^3$, and $p(x, y, z) = x + 4y + 12z$. Then $W$ consists of the baskets with $p = 0$, and $V/W$ is a line. If $b$ is any basket that is not in $W$, every basket can be exchanged for exactly one multiple of $b$. The linear maps $V \to \mathbb{R}$ that are $0$ on $W$ are the multiples of $p$.
+++
Both vectors have $p = 0$. Conversely let $x + 4y + 12z = 0$. Then $(x, y, z) = -(y + 3z)\,(4, -1, 0) - z\,(0, 3, -1)$, as one checks for each entry.

So $p$ is a linear map with the kernel $W$ which reaches every number, and $V/W$ is a copy of $\mathbb{R}$. Let $p(b) \ne 0$. The basket $v$ can be exchanged for $tb$ exactly when $p(v) = t\,p(b)$, and this holds for exactly one $t$.

Let $q : V \to \mathbb{R}$ be linear and $0$ on $W$. Each $v$ can be exchanged for $p(v)$ apples, so $q(v) = p(v)\, q(1, 0, 0)$.
:::

The basket $b$ is the *coin*. With an apple as the coin, a cheese is worth $12$. With a loaf it is worth $3$. The numbers differ, the worth is the same. And a price is a linear map from baskets to numbers that does not notice an exchange.

:::pause
At another stall one can exchange a cheese for $10$ apples, in both directions. What is a loaf worth now?
+++
Nothing. Take a cheese, exchange it for $3$ loaves, these for $12$ apples, and buy a new cheese for $10$. Two apples are left over, and one can go round again. So $W$ now contains $(2, 0, 0)$, and with it all apples, all loaves and all cheeses. It is all of $V$, every basket can be exchanged for every other, and $V/W$ has only one element.
:::

::drills sense

## How one uses it

Nobody writes down cosets if it can be avoided. One looks for a linear map with the right kernel, and then one can read what $V/W$ is.

| The space $V$ | What does not count: $W$ | A map with the kernel $W$ | So $V/W$ is a copy of |
| --- | --- | --- | --- |
| the plane | the line $y = 0$ | $(x, y) \mapsto y$ | the line of numbers |
| real polynomials | the multiples of $(x - 1)^2$ | $p \mapsto (p(1), p'(1))$ | the plane |
| real $n$ by $n$ matrices | the *symmetric* ones, $A^{\mathsf T} = A$ | $A \mapsto A - A^{\mathsf T}$ | the matrices with $B^{\mathsf T} = -B$ |
| all sequences of numbers | those that are $0$ from some place on | $v \mapsto v + W$ | – |

Here $A^{\mathsf T}$ is $A$, mirrored in its diagonal. The second line says that near the place $1$, a polynomial is replaced by its tangent. All polynomials with the same tangent there count as one.

In the last line one keeps only what a sequence does *in the end*. No simpler description is at hand. This is where one really needs the quotient: it exists, and one can calculate with it, before anybody has found a good map.

::drills use

## Why this is the right definition

:::note
![twopairs]
*Adding two cosets.* $L$ and $M$ are cosets of $W$. The dark dots are one choice from $L$ and $M$, with its sum. The light dots are another choice, with its sum. Both sums lie on the same line.
:::

:::write guess-count line
You may decide which vectors count as one, in any way you like. But afterwards sums and multiples must still make sense. How much freedom do you have? Guess in one line.
:::

The definition begins with a subspace. That looks like one way among many to count vectors as one. It is the only way.

:::claim no-other-way | There is no other way to count as one
Let $\sim$ be an equivalence relation on a vector space $V$ over a field $K$. Suppose that sums and multiples respect it: if $v \sim v'$ and $u \sim u'$, then $v + u \sim v' + u'$, and $rv \sim rv'$ for every $r \in K$. Then $W = \{ w \in V : w \sim 0 \}$ is a subspace, and $v \sim v'$ exactly when $v - v' \in W$.
+++
$0 \sim 0$, so $0 \in W$. If $w \sim 0$ and $w' \sim 0$, then $w + w' \sim 0 + 0 = 0$ and $rw \sim r0 = 0$. So $W$ is a subspace.

Let $v \sim v'$. Add $-v'$ on both sides: $v - v' \sim 0$. Conversely, if $v - v' \sim 0$, add $v'$ on both sides: $v \sim v'$.
:::

So it is enough to say what becomes zero. Everything else follows. This is special: for an equivalence relation in general one has to say for each element what it is equal to.

Now change the words of the definition, one at a time.

| If $W$ … | then |
| --- | --- |
| is closed under sums and negatives and contains $0$, but not closed under multiples | cosets can be added, but not scaled: $\mathbb{Z}$ in $\mathbb{R}$, where $0$ and $1$ count as one, but $0$ and $\tfrac12$ do not |
| is only a set of vectors that one wants to be $0$ | take its span. Those in the span become $0$ too |

One can also put a subspace $C$ that contains exactly one vector from each coset in the place of $V/W$. It is called a *complement* of $W$, and it is a copy of $V/W$. But one has chosen it. In the market, the multiples of a coin are such a $C$.

::drills rules

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write small-steps proof | Two steps in which nothing seems to happen
Let $f : V \to V$ be linear. Suppose that there is a subspace $W$ such that $f$ leaves every vector of $W$ where it is, and carries every coset of $W$ to itself. Show that $f(f(v)) - 2f(v) + v = 0$ for every $v$. Is the converse true as well?
+++ hint
Let $g(v) = f(v) - v$. What do the two assumptions say about $g$?
+++ hint
For the converse one has to find $W$. Which vectors does $f$ certainly leave where they are?
+++
Let $g(v) = f(v) - v$. This is a linear map. That $f$ leaves the vectors of $W$ where they are says that $g$ is $0$ on $W$. That $f$ carries $v + W$ to itself says that $f(v)$ lies in $v + W$, that is, $g(v) \in W$. So $g(g(v)) = 0$ for every $v$. And $g(g(v)) = f(f(v) - v) - (f(v) - v) = f(f(v)) - 2f(v) + v$.

The converse is true. Let $g(g(v)) = 0$ for every $v$, and let $W$ be the kernel of $g$. Then $f$ leaves the vectors of $W$ where they are, and $g(v)$ always lies in $W$. So $f(v + w) = v + g(v) + w$ lies in $v + W$ for each $w$ in $W$. And each vector $v + w$ of the coset is reached, from $v + w - g(v)$.
:::

:::write in-the-end proof | What happens in the end
Let $V$ be the space of all sequences $(a_0, a_1, a_2, \dots)$ of real numbers, and $W$ the subspace of those that are $0$ from some place on. Let $S$ delete the first number: $S(a_0, a_1, a_2, \dots) = (a_1, a_2, \dots)$.

(a) Show that $S$ is not one to one on $V$, but that it gives a map $V/W \to V/W$ that is one to one and onto.

(b) Show that $V/W$ does not have finite dimension.
+++ hint
For (a): when does $S(a)$ lie in $W$?
+++ hint
For (b): take the sequences $1, n, n^2, n^3, \dots$ as sequences in $n$. When does a combination of them lie in $W$?
+++
(a) $S(1, 0, 0, \dots) = 0$, so $S$ is not one to one. If $a$ is $0$ from some place on, so is $S(a)$. So $S$ carries $W$ into $W$, and $a + W \mapsto S(a) + W$ makes sense and is linear. If $S(a)$ is $0$ from some place on, so is $a$. So only the coset $W$ goes to $W$, and the map is one to one. It is onto, because already $S$ is: $S(0, a_0, a_1, \dots) = (a_0, a_1, \dots)$.

(b) Let $c_0 + c_1 n + \dots + c_k n^k$ be $0$ for all large $n$. Then this polynomial has infinitely many roots, so all $c_i$ are $0$. So the cosets of $1, n, n^2, \dots, n^k$ are independent, for every $k$. A space of finite dimension has no room for that.
:::

::problem x.lin.spaces.quotient-twice
