---
id: mod.exact.extensions
status: draft
reading:
  - id: dev.mod.glue.one-rule.sixfold-is-two
    says: How one comes to the theorem from a single rule, and the proof.
  - id: dev.mod.glue.sum.where-did-they-go
    says: How two extensions are added.
  - id: dev.mod.glue.six.spiral-staircase
    says: An extension as what stops a map from being lifted.
says: |-
  An *extension* of a module $C$ by a module $A$ is a module $E$ that contains $A$, together with a linear map from $E$ onto $C$ that sends exactly the elements of $A$ to $0$. Two extensions $E$ and $E'$ are *equivalent* if there is an isomorphism $E\to E'$ that leaves each element of $A$ alone and does not change what an element is sent to in $C$. Let $C=P/K$, where $P$ has a basis, or is at least projective. Then the extensions, up to equivalence, correspond to the linear maps $K\to A$, where two of them count as the same if their difference is the restriction of a linear map $P\to A$.
needs: '[Modules given by a basis and relations](/read/dev.mod.free.basis.exactly-one-way), and [short exact sequences](/read/dev.mod.sequences.short.lock-and-counter). A module is *projective* if each linear map from it can be lifted along every surjective map.'
techniques:
  - name: Lift the generators
    says: 'Choose an element over each generator of $C$, and write down what the relations have become. They lie in $A$. That is all one has to know of $E$.'
  - name: Ask what a new choice changes
    says: 'Another choice changes the lifts by elements of $A$, and the relations by what follows from this. What no choice can remove belongs to the extension.'
  - name: Give a name to the mistake
    says: 'To build an extension, do not demand that the relation is $0$. Demand that it is $u(k)$.'
neighbours:
  weaker:
    items:
      - atom: mod.glue.one-rule
        name: One new element and one rule
        says: 'For $C=\mathbb Z/m$ there is one generator and one relation. An extension is a rule $mx=a$, up to $m$-folds of $A$.'
      - atom: mod.exact.split
        name: When a sequence splits
        says: The extension that belongs to $0$.
  elsewhere:
    items:
      - atom: mod.glue.corner
        name: The corner of a block matrix
        how: a case of this
        says: 'Take the polynomials in one variable as scalars. The relations say how the operator acts, and the rule is the corner.'
      - atom: grp.extensions.factor-set
        name: Extensions of groups
        how: only alike
        says: 'There one chooses an element over *each* element of the quotient, and the errors form a table with two entries.'
  confused:
    items:
      - atom: mod.sequences.false-ends
        name: The same ends, the same middle?
        says: 'The two ends do not determine the module in the middle. And the middle does not determine the extension: all $p-1$ extensions of $\mathbb Z/p$ by $\mathbb Z/p$ that do not split have $\mathbb Z/p^2$ in the middle.'
  next:
    items:
      - atom: mod.homological.baer-sum
        name: Adding extensions
        says: 'Linear maps $K\to A$ can be added. So extensions can be added, and one can say how without speaking of $P$.'
      - atom: mod.glue.six
        name: The sequence goes on
        says: 'The group of the extensions continues the sequence of the linear maps.'
      - atom: mod.glue.towers
        name: Three layers
        says: What happens if the relations have relations.
---

## Two patterns with a mirror

Look at patterns that repeat in two directions and have an upright mirror line, [such as many wallpapers][^lattices]. Take one point, and all points to which the repetition carries it. In some patterns these points form rectangles. In others there is one more point in the middle of each rectangle. Is there a third kind? And why is the second kind not simply a finer pattern of the first kind?

[^lattices]: ![mirror-grids]
  Two grids with the same mirror. Full dots: the points on the mirror line. Hollow dots: one step to the side. On the right no point one step to the side lies on the same height as $0$.

The points form a group $L$ under addition, and the reflection $s$ acts on it. The points on the mirror line form a subgroup $A$. If one forgets the height, each point is only so and so many steps to the side, and $s$ changes the sign. So $L$ is an extension: *below stands a copy of $\mathbb Z$ on which $s$ does nothing, and on top one on which $s$ changes the sign.* The scalars are the combinations of $1$ and $s$ with whole coefficients.

:::write mirror proof | How many grids with a mirror are there?
On top stands $C=\mathbb Z$ with $sc=-c$. It has the generator $1$ and the relation $s\cdot1+1=0$. Below stands $A=\mathbb Z a$ with $sa=a$.

1. Choose a point $e$ one step to the side. What has become of the relation? What changes if one chooses another point $e$?
2. How many extensions are there up to equivalence? Which one belongs to the rectangles?
+++ hint
$e+s(e)$ is a point that $s$ leaves alone.
+++
1. $e+s(e)$ lies on the mirror line, so it is $na$ with a whole number $n$. This is what the relation has become. Another point one step to the side is $e+ka$, and $(e+ka)+s(e+ka)=(n+2k)a$. So only $n$ modulo $2$ counts.

2. There are two. If $n$ is even, one can choose $e$ with $e+s(e)=0$. Then $e$ lies at the height of $0$, exactly to the side, and $L$ consists of rectangles. The extension splits. If $n$ is odd, choose $e$ with $e+s(e)=a$. Then $e$ stands at half the height of $a$. This is the grid with the points in the middle.

Does each $n$ occur? The relation $s\cdot1+1$ has a relation itself: $s-1$ kills it, since $s^2=1$. Nothing else does, apart from the multiples of $s-1$, for $(x+ys)(s+1)=(x+y)(s+1)$ is $0$ only for $y=-x$. So $na$ must be killed by $s-1$ too. It is, because $sa=a$. So each $n$ gives a linear map on the relations, and by the theorem it belongs to exactly one class. *There is no third kind.*
:::

So the second kind is not finer. In it no step to the side is horizontal. This cannot be repaired by a better choice, because $n$ is odd for every choice.

## The same move in several places

| on top, with its relation | below | what the relation becomes | what another choice changes |
| --- | --- | --- | --- |
| $\mathbb Z/10$, ten units are $0$ | the tens, $\mathbb Z/10$ | ten units are one ten, *the carry* | tenfolds, so nothing |
| $\mathbb Z/6$, $6x=0$ | $\mathbb Z$ | $6x=a$ | $a$ by multiples of $6$ |
| one step to the side, $sx+x=0$ | the mirror line | $e+s(e)=na$ | $n$ by multiples of $2$ |
| an operator, $tx=\lambda x$ | a space on which $t$ is the multiplication by $\lambda$ | $tx=\lambda x+b$, [a corner](/read/dev.mod.glue.corner.find-the-shear) | nothing |
| a module with a basis, no relation | any module | there is nothing to become | nothing, for every extension splits |

In each line one reads from left to right: *generators, lifts, what has become of the relations, and what is only my choice.*

::drills read

## The move it allows

As soon as $C$ is given by generators and relations, a question about all possible modules $E$ becomes a calculation with linear maps. One need not search for $E$.

This also gives bounds. Let $C$ be generated by $n$ elements with $r$ relations, and let $A$ be finite. There are at most $|A|^r$ linear maps from the relations to $A$. So there are at most $|A|^r$ extensions of $C$ by $A$ up to equivalence, whatever the ring is.

:::pause
Let $p$ be a prime. In how many ways can $(\mathbb Z/p)^n$ stand on $\mathbb Z/p$ as an abelian group? Is the bound reached?
+++
There are $n$ generators and $n$ relations $px_i=0$, which form a basis of $K$. So there are $p^n$ linear maps $K\to\mathbb Z/p$. New lifts change $a_i$ by $p$-folds, and these are $0$ in $\mathbb Z/p$. So there are exactly $p^n$ ways.
:::

It also tells when nothing can happen: if every linear map $K\to A$ extends to $P$. This is so for a projective $C$ and any $A$. And for abelian groups it is so for any $C$ if $A$ is divisible, [because then every homomorphism extends](/atom/mod.lost.divisible-injective).

## Why the maps belong to it

Why does one not simply call two extensions the same if the modules $E$ and $E'$ are isomorphic? Then one would lose three things.

*The addition.* The rules $6x=1$ and $6y=5$ both give $\mathbb Z$. [Their sums with $6x=1$ are different](/read/dev.mod.glue.sum.where-did-they-go). So one could not add classes of modules.

*The zero.* It would not be clear any more what it means that nothing sticks. For infinite sums [there are extensions with $E\cong A\oplus C$ that do not split](/atom/mod.exact.false-split).

*The question.* Whoever lifts a map or wants to clear a corner has $A$ and $C$ given, and not only up to a new name.

:::pause no
"An equivalence is asked to be an isomorphism. If one asks only for a linear map $E\to E'$ that leaves $A$ alone and does not change what an element is over, one gets more pairs, and the classes become larger." Is this right?
+++
No. Such a map is always an isomorphism. If it sends $e$ to $0$, then $e$ is over $0$, so $e\in A$, and there it does nothing. So $e=0$. Let $e'\in E'$. Take $e\in E$ over the same element of $C$. The image of $e$ differs from $e'$ by some $a\in A$, and $e+a$ or $e-a$ is sent to $e'$. So one may ask for less and gets the same.
:::

::drills classes

## Two descriptions, and what each one can do

One can describe an extension by a linear map on the relations, as here. Or one can choose an element $s(c)$ over each $c\in C$, not only over the generators, and write down the errors $s(c)+s(c')-s(c+c')$ and $r\,s(c)-s(rc)$.

The second way needs no $P$ and no relations. It is the way for groups, [where the table of errors](/read/dev.grp.extensions.group-from-cocycle.one-equation-is-enough) has two entries. But the tables are large and have to satisfy conditions. In the first way *every* linear map $K\to A$ is allowed. The conditions are hidden in $K$: a relation between relations is a condition on $u$. If $K$ has a basis, there is none, and one may choose freely.

One gets from the second description to the first if one takes for $P$ a module with one basis element for each $c\in C$. The errors are then the values of $u$ at the most obvious relations.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.mod.glue.rules

:::write other-way proof | Turn it upside down
On top of the mirror line stood the direction to the side. Now exchange the two. Let $A=\mathbb Zb$ with $sb=-b$, and $C=\mathbb Z$ with $sc=c$.

(a) Find all extensions of $C$ by $A$ up to equivalence.

(b) Which grids do they belong to?

(c) Now let $A$ and $C$ both be $\mathbb Z$ with $s$ acting as $1$. Show that every extension splits, and that $s$ acts on $E$ as the identity. What would go wrong with this if $A$ were $\mathbb Z/2$?
+++ hint
The relation of $C$ is $s\cdot1-1=0$.
+++ hint
In (c) calculate $s(s(e))$ in two ways.
+++
(a) Let $e$ be over $1$. The relation becomes $s(e)-e=nb$. With $e+kb$ it becomes $nb+k(sb-b)=(n-2k)b$. So at most two rules are different, $n=0$ and $n=1$. Both occur: let $E=\mathbb Ze\oplus\mathbb Zb$ with $sb=-b$ and $s(e)=e+nb$. Then $s(s(e))=e+nb-nb=e$, as it must be.

(b) The same two. For $n=0$ the point $e$ lies on the mirror line, and we have rectangles. For $n=1$ we have $s(e)-e=b$, so $e$ is half a step $b$ to the side. This is the grid with points in the middle. *It can be read in both directions, once with the mirror line below and once with the direction to the side.*

(c) Let $e$ be over $1$, and $s(e)=e+na$. Then $s(s(e))=s(e)+n\,s(a)=e+2na$. But $s$ applied twice is the identity. So $2na=0$, and in $\mathbb Z$ this says $n=0$. So $s(e)=e$, and $E=\mathbb Ze\oplus A$ splits. For $A=\mathbb Z/2$ the condition $2na=0$ says nothing. There $s(e)=e+a$ is possible, and the extension with this rule does not split.
:::

:::write presentation-bound proof | A bound for the number of modules
Let $p$ be a prime. Show that there are at most $p^{n(n-1)/2}$ abelian groups with $p^n$ elements up to isomorphism. Use only extensions, and the fact that each abelian group with $p^n$ elements, $n\ge1$, has a subgroup with $p$ elements.
+++ hint
Take a subgroup $A$ with $p$ elements. How many generators and relations does $E/A$ need at most?
+++
By induction on $n$. For $n=1$ the group has a subgroup with $p$ elements, so it is $\mathbb Z/p$ itself, and the bound is $p^0=1$.

Let $E$ have $p^{n}$ elements, $n\ge2$, let $A\cong\mathbb Z/p$ be a subgroup, and $C=E/A$, with $p^{n-1}$ elements. $C$ can be generated by $n-1$ elements: take $c_1\ne0$, then $c_2$ outside of the subgroup generated by $c_1$, and so on. Each time the subgroup becomes larger by a factor of at least $p$. So $C=\mathbb Z^{n-1}/K$, and $K$ has a basis with $n-1$ elements. So for each $C$ there are at most $|A|^{n-1}=p^{n-1}$ extensions by $\mathbb Z/p$ up to equivalence, and equivalent ones have isomorphic groups in the middle. By induction there are at most $p^{(n-1)(n-2)/2}$ possible $C$ up to isomorphism. Together these are at most $p^{(n-1)(n-2)/2+(n-1)}=p^{n(n-1)/2}$ groups. (For large $n$ the true number is much smaller, because most of these ways lead to the same groups.)
:::
