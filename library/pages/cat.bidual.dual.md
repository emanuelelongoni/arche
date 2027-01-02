---
id: cat.bidual.dual
status: draft
reading:
  - id: dev.lin.dual.basis.three-heights
    says: Why three heights of a parabola know its area, and which measurements read off the coordinates.
  - id: dev.lin.dual.annihilator.equations-of-a-subspace
    says: How a subspace and its equations determine each other, and when one equation follows from others.
  - id: dev.lin.dual.transpose.all-lamps-on
    says: What a linear map does with measurements, and how this decides whether an equation has a solution.
  - id: dev.lin.dual.second.baskets-and-prices
    says: Why a space of finite dimension fits its second dual without any choice, and its first dual in general only after one.
says: |-
  Let $V$ be a vector space over a field $K$. A *linear functional* on $V$ is a linear map $f : V \to K$: it gives a scalar for each vector, with $f(v + w) = f(v) + f(w)$ and $f(cv) = c\,f(v)$.

  All linear functionals on $V$ together form the *dual space* $V^*$. It is a vector space over $K$ too: one adds two functionals, and multiplies one by a scalar, by doing so with their values.
needs: 'What a *vector space* over a field $K$ is, and a *linear map*. The elements of $K$ are called *scalars*. A *basis* is a family of vectors such that every vector is a combination of finitely many of them in exactly one way. A linear map may have any values on a basis, and they decide it. $\mathbb{F}_2$ is the field with the two elements $0$ and $1$, where $1 + 1 = 0$. In one place the usual product $x \cdot y$ on $\mathbb{R}^n$ is used, and vectors are called *perpendicular* if it is $0$.'
techniques:
  - atom: lin.dual.separate
    name: Ask every question
    says: 'To show that $v = 0$, show that $f(v) = 0$ for every functional $f$. To show that $v$ is *not* in a subspace $U$, one functional is enough that is $0$ on $U$ and not at $v$.'
  - atom: tech.move-it-to-the-other-side
    name: Let the map act on the question
    says: 'In $f(Tv)$ the map $T$ acts on the vector. Read it as $(f \circ T)(v)$: now the vector has stayed, and the question has changed.'
  - atom: tech.dualise-the-statement
    name: Turn the statement round
    says: 'Take a statement about sums, intersections, inclusions and dimensions of subspaces that is true in every space of dimension $n$ over $K$. It stays true if one takes the annihilator of each subspace, everywhere and also in the hypotheses: exchange sums with intersections and $0$ with the whole space, reverse the inclusions, and write $n - d$ for each dimension $d$.'
neighbours:
  same:
    items:
      - atom: cat.bidual.finite
        name: Rows, if the vectors are columns
        says: 'If $V$ has a basis with $n$ members, $f$ is the same thing as the row of its $n$ values on the basis. This needs the basis. The definition does not.'
      - name: A partner in a product that misses nothing
        says: 'In finite dimension: a space $W$ with a product of its vectors and those of $V$ that is linear in each of the two, and in which only $0$ gives $0$ with everything, on both sides. See the claim above.'
  stronger:
    items:
      - atom: mod.free.dual
        name: Functionals on a module
        says: 'The scalars come from a commutative ring. For a module with a basis much stays true. But a module may be different from $0$ and have only the functional $0$: for example $\mathbb{Z}/2$ over the whole numbers.'
  weaker:
    items:
      - atom: lin.spectral.riesz
        name: Functionals on a space with an inner product
        says: 'Let the inner product $\langle v, w \rangle$ be linear in $v$. In finite dimension each functional is $v \mapsto \langle v, w \rangle$ for exactly one vector $w$. So there one may write arrows instead of functionals, as long as the inner product stays the same.'
  elsewhere:
    items:
      - atom: grp.abelian.dual-group
        name: The dual of a finite commutative group
        how: only alike
        says: 'Homomorphisms to the complex numbers of absolute value $1$ take the place of functionals. Again one can multiply them, again the second dual gives the group back, and the first one in general only after a choice.'
      - atom: ana.duality.sequence-spaces
        name: Continuous functionals
        how: a subspace of this
        says: 'On a space with a length, analysis admits only the functionals that are continuous. In infinite dimension there are others, and *dual space* then has a narrower meaning than here.'
  confused:
    items:
      - atom: cat.bidual.detour
        name: The space $V$ itself
        says: 'In finite dimension both have the same dimension, so they are isomorphic. But in general the space alone marks out no isomorphism. And one cannot choose an isomorphism $\varphi_V : V \to V^*$ for every $V$ of finite dimension so that they fit all linear maps $T : V \to W$, that is, $\varphi_W(Tv) \circ T = \varphi_V(v)$ for all $v$. For $T = 0$ this would already say $\varphi_V = 0$, which is false for $V \ne 0$.'
      - atom: lin.maps.dual
        name: A partner $v^*$ for each vector $v$
        says: 'The dual vector $b_1^*$ belongs to the whole basis $b_1, \dots, b_n$ and not to $b_1$. If $b_2$ changes, $b_1^*$ may change.'
  next:
    items:
      - atom: lin.maps.annihilator
        name: The equations of a subspace
        says: 'The functionals that are $0$ on a subspace $U$ form a subspace of $V^*$. From it $U$ comes back.'
      - atom: cat.bidual.pull
        name: The dual map
        says: 'A linear map $V \to W$ gives one from $W^*$ to $V^*$, in the other direction. In coordinates, rows and columns change places.'
      - atom: cat.bidual.evaluation
        name: The second dual
        says: 'A vector $v$ asks each functional for its value at $v$. So vectors are functionals on $V^*$. In finite dimension these are all of them.'
---

## Which way does the hill go up?

:::note
![widemap]
*One hill, two prints.* The lines join points of equal height. The arrow on the left is a step. It crosses four lines in both prints. The arrow on the right shows the steepest way up. Only in the upper print is it perpendicular to the lines.
:::

A hillside is flat like a tilted board. One step to the east brings you $2$ metres higher, one step to the north $1$ metre. How would you draw on a map *how steep it is, and where it goes up*?

Many people would draw an arrow, to the side where it is steepest. Others would draw the lines of equal height, one for every metre. On most days the two drawings say the same thing: the arrow is perpendicular to the lines.

Now the map is printed again, twice as wide as before, but not taller. The place where you stand, the place where you want to go, the step between them, the lines of equal height: all of this is still right in the new print. You still find the metres that you climb by counting the gaps between the lines along a step, with the right part of a gap at each end, and with a minus sign downhill. But the arrow of the steepest way is no longer perpendicular to the lines. Whoever draws the perpendicular on the wide map walks off in a wrong direction.

So what *is* the slope of the hill? It gives a number for each step, $2x + y$ for the step $(x, y)$, and it respects sums of steps. That is all. It is a linear functional. The arrow says something more. It needs right angles, and the slope knows nothing of them.

Steps can be added. Slopes can be added too: put a layer of earth on the hill that is itself a tilted board, and the heights add up. So the slopes form a space of their own, the dual of the space of the steps. It has the same dimension, but its members are other things.

| Vectors | Functionals | The number |
| --- | --- | --- |
| steps on a hillside | slopes | metres climbed |
| columns with $n$ entries from $K$ | rows with $n$ entries | row times column |
| metres of cloth, with a minus sign for what one gives back | prices per metre | what one has to pay |
| real functions on a finite set | a weight for each point | the sum of the values, each times its weight |
| subsets of a finite set, over $\mathbb{F}_2$ | subsets again | $0$ if the two have an even number of common elements, $1$ if odd |
| lists $(x_0, x_1, \dots)$ over $K$ with only finitely many entries other than $0$ | *all* lists $(a_0, a_1, \dots)$ | $a_0 x_0 + a_1 x_1 + \dots$ |

In the row on subsets the sum $A + B$ holds what is in exactly one of the two. In the last row the sum has only finitely many terms that are not $0$, whatever the $a_i$ are. Here there are more functionals than one might expect.

::drills read

## What happens when one describes the vectors anew

Write the steps as columns $x$ and the slopes as rows $a$. The climb is $ax$. For a new print or new units, a new column $x' = Mx$ is written for the same step, with an invertible matrix $M$. Then the row must become $a' = aM^{-1}$, since
$$a' x' = a M^{-1} M x = a x$$
has to be the same number of metres. *The vectors are multiplied by $M$, and the functionals by its inverse.* When one counts in centimetres instead of metres, a length gets a number a hundred times as large, and a price per length one that is a hundred times as small.

This is how one tells the two kinds apart in practice. A list of numbers does not say on its own whether it is a vector or a functional. One sees it when the units change.

:::claim arrow | When may one draw an arrow?
Turn each row $a$ into the column $a^{\mathsf T}$ with the same entries. Let $M$ be an invertible real matrix. The arrow of the new row is the new arrow, that is,
$$(aM^{-1})^{\mathsf T} = M a^{\mathsf T} \qquad \text{for every row } a ,$$
if and only if $M^{\mathsf T} M = I$. These are the matrices that leave the usual product $x \cdot y$ of any two columns as it is.
+++
$(aM^{-1})^{\mathsf T} = (M^{-1})^{\mathsf T} a^{\mathsf T}$. This is $M a^{\mathsf T}$ for every $a$ exactly if $(M^{-1})^{\mathsf T} = M$. Multiply by $M^{\mathsf T}$ from the left: $I = M^{\mathsf T} M$. For columns $x, y$ the product $Mx \cdot My$ is $x^{\mathsf T} M^{\mathsf T} M y$. It is always $x^{\mathsf T} y$ exactly if $M^{\mathsf T} M = I$.
:::

So as long as one only turns and reflects the map, slopes may be drawn as arrows, and nobody will notice. The wide print is no such map.

::drills change

## How one uses it

*To recognise a vector, ask all questions.* If $v \ne 0$, complete $v$ to a basis and prescribe the value $1$ at $v$. So for each $v \ne 0$ there is a functional with $f(v) \ne 0$. Two vectors are equal if every functional has the same value at both.

*To show that something is impossible, find one question.* Is $(3, 1, 1)$ a combination of $(1, 1, 0)$ and $(1, 0, 1)$? The functional $x - y - z$ is $0$ at the two, so it is $0$ at each of their combinations. At $(3, 1, 1)$ it is $1$. So the answer is no, and one line is a complete proof.

*To know a functional, ask it on a basis.* Then all its values are known. And since the functionals form a space, one can ask for a basis of *them*, and write any functional as a combination.

:::pause
Let $f$ and $g$ be functionals on $V$ with $f(v)\, g(v) = 0$ for every $v \in V$. Must one of them be $0$?
+++
Yes. If not, there are $v$ with $f(v) \ne 0$ and $w$ with $g(w) \ne 0$. Then $g(v) = 0$ and $f(w) = 0$. For $v + w$ the values are $f(v + w) = f(v)$ and $g(v + w) = g(w)$, and their product is not $0$.
:::

## Why this is the right definition

:::write why-all line
In $K^n$ there are $n$ obvious functionals: the first entry, the second entry, and so on. Why does the definition take *all* functionals, and not only these?
:::

The $n$ entries belong to a basis, and the space $V$ does not come with one. On a hillside nobody has written down where east is. The definition names what is there before any choice is made. If one *has* a finite basis, nothing is lost: each functional is a combination of the coordinates.

Now take away one word at a time.

| Change … | and one gets |
| --- | --- |
| “linear” | all functions $V \to K$. They form a space too. But such a function may have any value at each vector, so in general its values on a basis do not decide the others |
| “all”, and take only the combinations of coordinates in one basis | the same in finite dimension. For an infinite basis some functionals are missing, for example the one with the value $1$ at every member of the basis |
| “to $K$”, and take values in $K^m$ | lists of $m$ functionals. So the functionals to $K$ are enough to know these maps too |
| “space”, and speak only of a set | one can no longer say that an equation is a combination of others |

There is also a theorem that says how a dual space shows itself when it comes in disguise, as in the table above.

:::claim pairing | How to recognise a dual space
Let $V$ and $W$ be spaces of finite dimension over $K$. For $w \in W$ and $v \in V$ let a scalar $[w, v]$ be given that is linear in $w$ and linear in $v$. Suppose that

- only $w = 0$ has $[w, v] = 0$ for all $v \in V$, and
- only $v = 0$ has $[w, v] = 0$ for all $w \in W$.

Then for every functional $f$ on $V$ there is exactly one $w \in W$ with $f(v) = [w, v]$ for all $v$. So $W$ is the dual space of $V$, and in the same way $V$ is the dual space of $W$. In particular $\dim V = \dim W$.
+++
Send $w$ to the functional $v \mapsto [w, v]$. This is a linear map $W \to V^*$, and by the first condition only $0$ goes to $0$. So $\dim W \le \dim V^* = \dim V$. In the same way the second condition gives $\dim V \le \dim W^* = \dim W$. So the dimensions are equal, and a linear map between spaces of the same finite dimension that sends only $0$ to $0$ reaches everything.
:::

For the subsets of a finite set take $[B, A] = 0$ if $A$ and $B$ have an even number of common elements, and $1$ otherwise. This is linear in both places. If $B$ is not empty, it has one element in common with some set $A$ of one element. So both conditions hold, and we get for nothing: *every* linear rule that says $0$ or $1$ for each subset counts the common elements with one fixed set $B$.

In infinite dimension this fails. Let $V$ and $W$ both be the space of the lists with only finitely many entries other than $0$, with $[w, v] = w_0 v_0 + w_1 v_1 + \dots$. Both conditions hold. But the functional $v_0 + v_1 + v_2 + \dots$ is not of the form $[w, v]$, since $w$ would have to be the list $(1, 1, 1, \dots)$.

:::recall why-all
This was your answer to the question why all functionals are taken:
:::

::drills why

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write kept proof | A question that is kept
Let $V$ have finite dimension over $K$, and let $T : V \to V$ be linear.

(a) Suppose that there is a functional $f \ne 0$ with $f(Tv) = f(v)$ for all $v$. Show that there is a vector $v \ne 0$ with $Tv = v$. Show the converse too.

(b) A town has $n \ge 1$ places where one can take a bicycle and leave it. Of the bicycles that are at place $j$ in the morning, the part $p_{ij}$ is at place $i$ the next morning, every day the same. No bicycle gets lost. Show that there are real numbers $v_1, \dots, v_n$, not all $0$, that do not change overnight. (That they can be chosen without a minus sign is true, but it is another theorem.)

(c) Let $V$ be the space of the real lists $(x_0, x_1, \dots)$ with only finitely many entries other than $0$. Let $S$ move each entry one place on: $S(x_0, x_1, \dots) = (0, x_0, x_1, \dots)$. Find a functional $f \ne 0$ with $f(Sx) = f(x)$ for all $x$. Is there $x \ne 0$ with $Sx = x$? Where does the proof of (a) fail?
+++ hint
(a) The condition on $f$ says that $f$ is $0$ at all vectors $Tv - v$. Can the map $v \mapsto Tv - v$ reach every vector?
+++ hint
(b) What does it mean for the numbers $p_{ij}$ that no bicycle gets lost?
+++
(a) Let $D(v) = Tv - v$. If $f(Tv) = f(v)$ for all $v$, then $f$ is $0$ on the image of $D$. As $f \ne 0$, the image is not all of $V$. In finite dimension a linear map $V \to V$ that does not reach everything sends some vector other than $0$ to $0$. So there is $v \ne 0$ with $D(v) = 0$, that is, $Tv = v$.

Conversely let $Tv = v$ for some $v \ne 0$. Then $D$ sends $v$ to $0$, so its image is a subspace $U \ne V$. There is a functional $f \ne 0$ that is $0$ on $U$. So $f(Tv) - f(v) = f(D(v)) = 0$ for all $v$.

(b) Let $T$ send the numbers of the morning to those of the next morning, $(Tv)_i = \sum_j p_{ij} v_j$. No bicycle gets lost: $\sum_i p_{ij} = 1$ for each $j$. So $f(v) = v_1 + \dots + v_n$ satisfies $f(Tv) = \sum_j \bigl(\sum_i p_{ij}\bigr) v_j = f(v)$. It is not $0$. Now use (a).

(c) The sum of all entries is such an $f$. But if $Sx = x$, then $x_0 = 0$, $x_1 = x_0 = 0$, and so on, so $x = 0$. The map $D = S - 1$ does not reach everything, and still sends only $0$ to $0$. In infinite dimension this is possible.
:::

:::write more-questions proof | More questions than vectors
Let $V$ be the space of the real polynomials, with the infinite basis $1, t, t^2, \dots$. For each real number $s$ let $f_s(p) = p(s)$.

(a) Show that $f_{s_1}, \dots, f_{s_k}$ are independent if $s_1, \dots, s_k$ are different.

(b) Show that no list $g_1, g_2, g_3, \dots$ of functionals spans $V^*$, in the sense that every functional is a combination of finitely many of them.

(c) So there is no isomorphism at all between $V$ and $V^*$. Compare this with finite dimension.
+++ hint
(a) For each $i$ find a polynomial that is $0$ at all $s_j$ except $s_i$.
+++ hint
(b) There are uncountably many real numbers. If each of infinitely many boxes held only finitely many of them, and there is one box for each $n = 1, 2, 3, \dots$, how many real numbers would there be?
+++
(a) Let $\sum c_i f_{s_i} = 0$. Apply it to $p(t) = \prod_{j \ne i} (t - s_j)$. All terms are $0$ except the $i$-th, so $c_i\, p(s_i) = 0$, and $p(s_i) \ne 0$. So $c_i = 0$, for each $i$.

(b) Suppose that $g_1, g_2, \dots$ span $V^*$. Let $G_n$ be the span of $g_1, \dots, g_n$. Each $f_s$ lies in some $G_n$. The dimension of $G_n$ is at most $n$, so by (a) at most $n$ of the $f_s$ lie in it. So one could list all real numbers: first the $s$ with $f_s \in G_1$, then those with $f_s \in G_2$, and so on. But the real numbers cannot be listed.

(c) An isomorphism $V \to V^*$ would send $1, t, t^2, \dots$ to a list that spans $V^*$. In finite dimension $V$ and $V^*$ have the same dimension, so there are isomorphisms, though in general the space alone marks out none. Here there is not even one.
:::

::problem x.lin.dual.two-readings
