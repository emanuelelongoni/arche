---
id: dev.mod.first.action.what-a-ring-does
title: What does it mean that a ring acts?
status: draft
commission: the reading "what-is-a-ring" of the inquiry "ring-actions" in docs/proposals/levels/designs/ring-actions.yaml (issue 1293)
mathematics: dev.mod.first.action.what-a-ring-does/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Think of a point whose coordinates are integers. Mine is $(3, 1)$. Turn it to the left by a quarter about $(0,0)$, which takes $(x, y)$ to $(-y, x)$, and add the result to the point you had: $(3, 1) + (-1, 3) = (2, 4)$. Do the same with $(2, 4)$, and you get $(-2, 6)$.

I do not know which point you took. But I know that after two steps you have twice its quarter turn. And if you go on, then after eight steps [you have sixteen times your own point][^spiral].

::live mod-first/spiral

[^spiral]: ![spiral]
  Eight steps from the point $(1, 0)$. The last one ends at $(16, 0)$.

One can check this with letters $x$ and $y$. There is a quicker way. Write $T$ for the quarter turn, $1$ for leaving a point where it is, and in general $n$ for multiplying it by the number $n$. One step is then $1 + T$, and two steps are

$$(1 + T)(1 + T) = 1 + 2T + T^2 = 2T .$$

Indeed two quarter turns take every point to its negative, so $T^2 = -1$. Four steps are then $2T \cdot 2T = 4T^2 = -4$, and eight are $(-4)(-4) = 16$.

This was a calculation with *things one can do*, as if they were numbers. We multiplied out a bracket. We even used a square root of $-1$, and nobody had to invent it. What allows us to do that? With which maps can one calculate like this, and which rules may one use?

## Adding maps, and doing one after the other

Let $A$ be an [abelian group][^abelian], written with $+$, such as the points of the plane with integer coordinates, which we call $\mathbb{Z}^2$. Maps from $A$ to $A$ can be combined in two ways:

$$\begin{aligned} (f + g)(a) &= f(a) + g(a) , \\ (fg)(a) &= f(g(a)) . \end{aligned}$$

[^abelian]: A set in which one can add and subtract by the usual rules. The sum does not depend on the order or on brackets, there is a $0$, and each $a$ has a negative $-a$. Examples are the integers $\mathbb{Z}$, pairs of integers, and the hours of a clock.

So $f + g$ does both to the same element and adds the results, and $fg$ does first $g$ and then $f$. To multiply out brackets we need two rules. The first costs nothing:

$$\begin{aligned} \bigl((f + g)h\bigr)(a) &= f(h(a)) + g(h(a)) \\ &= (fh + gh)(a) . \end{aligned}$$

It is the definition of $f + g$, read at the element $h(a)$. The second rule looks the same, and it is not:

$$\begin{aligned} \bigl(f(g + h)\bigr)(a) &= f\bigl(g(a) + h(a)\bigr) , \\ (fg + fh)(a) &= f(g(a)) + f(h(a)) . \end{aligned}$$

Take for $f$ the step to the right, $(x, y) \mapsto (x + 1, y)$, and $g = h = 1$. The first line doubles a point and then takes one step. The second takes the step first and doubles afterwards, which makes two steps in the end. The results are not equal.

:::pause
Which maps $f$ are safe? Suppose that $f(g + h) = fg + fh$ holds for *all* maps $g$ and $h$ from $A$ to $A$. What does this say about $f$? *Hint:* take for $g$ and $h$ maps with only one value.
+++
Let $g$ send everything to $u$, and $h$ everything to $v$. Then the rule says $f(u + v) = f(u) + f(v)$. As $u$ and $v$ were any elements, $f$ respects all sums. And if $f$ does so, then the two lines above are equal, whatever $g$ and $h$ are.
:::

So the rule itself tells us which maps to take. Call $f$ *additive* if $f(u + v) = f(u) + f(v)$ for all $u$ and $v$ in $A$. The quarter turn is additive, since both $T((x, y) + (s, t))$ and $T(x, y) + T(s, t)$ are $(-y - t,\ x + s)$. It leaves $0$ in place, and [it takes the parallelogram with the corners $0$, $u$, $u + v$, $v$ to a parallelogram][^parallel]. The step to the right is not additive. It takes parallelograms to parallelograms too, but it moves $0$.

[^parallel]: ![parallel]
  The fourth corner is $T(u + v)$, and it is also $Tu + Tv$.

:::pause yes
Let $f$ and $g$ be additive. Is $f + g$ additive too? Watch which rule for $A$ you use.
+++
It is. One finds $(f + g)(u + v) = f(u) + f(v) + g(u) + g(v)$. For this to be $f(u) + g(u) + f(v) + g(v)$, the two in the middle must change places. Here it matters that the addition in $A$ does not depend on the order.
:::

The composite of two additive maps is additive as well, since $f(g(u + v)) = f(g(u) + g(v)) = f(g(u)) + f(g(v))$. So are $1$, the map $0$ that sends everything to $0$, and $-f$. We can calculate without ever leaving the additive maps.

:::atom ring.seq.endomorphisms | The additive maps of an abelian group
Let $A$ be an abelian group. The additive maps from $A$ to $A$, with $f + g$ and $fg$ as above, form an abelian group under addition. Composition does not depend on brackets, the map $1$ changes nothing when composed with another, and

$$f(g + h) = fg + fh , \qquad (f + g)h = fh + gh .$$

This system is written $\operatorname{End}(A)$. In it an integer $n \ge 1$ stands for $1 + \cdots + 1$ with $n$ terms, the map $a \mapsto na$, and $-n$ for its negative.
:::

These rules are all that one needs to multiply out brackets. So whatever we derive from them holds wherever they hold, whether or not we see any maps, and the list deserves a name.

:::atom ring.divisors.ring | Rings
A *ring* is an abelian group $R$, written with $+$, together with a multiplication such that for all $a, b, c$ in $R$

$$\begin{aligned} (ab)c &= a(bc) , \\ a(b + c) &= ab + ac , \\ (a + b)c &= ac + bc , \end{aligned}$$

and such that there is an element $1$ with $1a = a = a1$ for all $a$.
:::

Look at what the list leaves out. It does not say that $ab = ba$. A ring in which this always holds is called [*commutative*](/atom/ring.commutative). It does not say that one can divide. A commutative ring with $1 \ne 0$ in which every $a \ne 0$ has an inverse, a $b$ with $ab = 1$, is a [*field*](/atom/ring.witt.field). It does not even say that $1 \ne 0$. If $A$ has only the element $0$, then there is only one map from $A$ to $A$, and it is both $0$ and $1$.

The integers form a commutative ring, and the fractions form a field. And $\operatorname{End}(\mathbb{Z}^2)$ is a ring that contains $T$. This is what allows us to multiply out the bracket.

::drills brackets

## What do these maps look like?

Let $f$ be an additive map from $\mathbb{Z}$ to $\mathbb{Z}$, and let $f(1) = a$. Then $f(2) = f(1) + f(1) = 2a$, and so on. From $f(0) = f(0) + f(0)$ we get $f(0) = 0$, and from $f(1) + f(-1) = f(0)$ we get $f(-1) = -a$. So $f(n) = na$ for every integer $n$. The one value $a$ says everything, and it can be any integer. If $g$ belongs to $b$ in the same way, then $f + g$ belongs to $a + b$ and $fg$ to $ab$. Up to the names of its elements, the ring $\operatorname{End}(\mathbb{Z})$ is the ring of integers.

Now let $f$ be an additive map from $\mathbb{Z}^2$ to $\mathbb{Z}^2$. As $(x, y)$ is $x$ times $(1, 0)$ plus $y$ times $(0, 1)$, [two values say everything][^columns]. Write them side by side as the columns of a square, which is called a *matrix*. If $f(1, 0) = (a, c)$ and $f(0, 1) = (b, d)$, then

$$\begin{pmatrix} a & b \\ c & d \end{pmatrix} \quad\text{stands for}\quad (x, y) \mapsto (ax + by,\ cx + dy) .$$

Conversely, every map of this form is additive.

[^columns]: ![columns]
  The quarter turn has the columns $(0, 1)$ and $(-1, 0)$.

Which matrix belongs to $fg$? Its columns are the values at $(1, 0)$ and at $(0, 1)$. So they are $f$ of the columns of $g$. For example

$$\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & 4 \\ 2 & 3 \end{pmatrix} = \begin{pmatrix} -2 & -3 \\ 1 & 4 \end{pmatrix} ,$$

because the quarter turn takes $(1, 2)$ to $(-2, 1)$ and $(4, 3)$ to $(-3, 4)$. If one writes this out with letters, one gets the rule by which matrices are multiplied everywhere: the entry in row $i$ and column $j$ comes from row $i$ of the first and column $j$ of the second. Nobody had to make it up, for it is what composition does. And it makes sense for entries from any ring.

:::atom ring.divisors.matrices | Matrices over a ring
Let $R$ be a ring and $n \ge 1$. The $n \times n$ matrices with entries in $R$ form a ring $M_n(R)$. Sums are taken place by place. If $a_1, \dots, a_n$ is row $i$ of $A$ and $b_1, \dots, b_n$ is column $j$ of $B$, then the entry of $AB$ in row $i$ and column $j$ is $a_1b_1 + \cdots + a_nb_n$. The $1$ of this ring has $1$ on the diagonal, from the top left to the bottom right, and $0$ elsewhere. If $n \ge 2$ and $1 \ne 0$ in $R$, this ring is not commutative.
:::

[Why this is so for every $R$ and $n$](/atom/ring.divisors.matrices) is a calculation of the same kind. Up to names, $\operatorname{End}(\mathbb{Z}^2)$ is $M_2(\mathbb{Z})$, and here two maps show that the order matters. Let $p(x, y) = (x, 0)$ and $w(x, y) = (y, x)$. First exchange and then erase, and $(1, 0)$ goes to $(0, 0)$. First erase and then exchange, [and it goes to $(0, 1)$][^order]. So $pw \ne wp$.

[^order]: ![order]
  Above: first $w$, then $p$. Below: first $p$, then $w$.

::drills matrices

## Letting a ring act

So far we had the group first and found a ring among its maps. Now let the ring come from outside. The *Gaussian integers* $a + bi$, with integers $a$ and $b$, form a commutative ring $\mathbb{Z}[i]$. One adds and multiplies them with $i^2 = -1$, and need not think of points at all. But we can let them act on the points: let $a + bi$ do what $a + bT$ does.

They can act elsewhere too. Take the hours $0, 1, 2, 3, 4$ of a clock with five hours, where one adds and multiplies and keeps [only the remainder on division by $5$][^residue]. We call this ring $\mathbb{Z}/5$. Multiplying by $2$ twice is multiplying by $4$, and $4$ is $-1$ here. So let $i$ act as multiplication by $2$, and $a + bi$ as multiplication by $a + 2b$. [This clock has a quarter turn as well][^clock].

[^residue]: For each $n \ge 1$ the numbers $0, \dots, n - 1$, with sums and products replaced by their remainders on division by $n$, form [a commutative ring](/atom/ring.residues.classes) $\mathbb{Z}/n$.

[^clock]: ![clock]
  Times $2$ on the clock with five hours. After two steps each number has become its negative. The $0$ stays where it is.

What do we expect when we say that a ring $R$ *acts* on an abelian group $A$? Each $r$ in $R$ should be a map $a \mapsto ra$ from $A$ to $A$, and it should be additive. The sum of $r$ and $s$ should do what the sum of the maps does. The product $rs$ should do first $s$ and then $r$. And $1$ should do nothing.

:::atom mod.balance.linear | Modules
Let $R$ be a ring. An *$R$-module* is an abelian group $A$ with an element $ra$ of $A$ for every $r$ in $R$ and every $a$ in $A$, such that for all $r, s$ in $R$ and $a, b$ in $A$

$$\begin{aligned} r(a + b) &= ra + rb , & (r + s)a &= ra + sa , \\ (rs)a &= r(sa) , & 1a &= a . \end{aligned}$$
:::

If $R$ is a field, these are the laws of a *vector space* over $R$, and for many readers they have been a list to learn. Let us read the list once more. A [*ring homomorphism*](/atom/ring.forced.map) is a map from one ring to another that respects sums and products and sends $1$ to $1$. Let $\lambda_r$ be the map $a \mapsto ra$.

| The law | says |
|---|---|
| $r(a + b) = ra + rb$ | $\lambda_r$ is additive, so it lies in $\operatorname{End}(A)$ |
| $(r + s)a = ra + sa$ | $\lambda_{r + s} = \lambda_r + \lambda_s$ |
| $(rs)a = r(sa)$ | $\lambda_{rs} = \lambda_r \lambda_s$ |
| $1a = a$ | $\lambda_1 = 1$ |

The four laws are one sentence: *$r \mapsto \lambda_r$ is a ring homomorphism from $R$ to $\operatorname{End}(A)$.* And from such a homomorphism $\rho$ one gets the module back, by $ra = \rho(r)(a)$. Each line of the table can be read from right to left.

:::atom mod.first.action | A module is a homomorphism into the additive maps
Let $R$ be a ring and $A$ an abelian group. To make $A$ an $R$-module is the same as to give a ring homomorphism $R \to \operatorname{End}(A)$.
:::

The elements of the ring that acts are often called *scalars*. The last law is easily forgotten. [Without it, every ring could act on every abelian group by sending everything to $0$][^unit].

[^unit]: The other three laws hold if $ra = 0$ for all $r$ and $a$. What else can happen without $1a = a$ is the last problem below.

::drills laws

:::write guess short
Before you read on, guess. In how many ways can the integers act on a given abelian group? The fractions? The Gaussian integers? For each: exactly one way for every group, never more than one but sometimes none, or sometimes several?
:::

## In how many ways?

A module is a homomorphism, so on a given group we can count the actions by counting homomorphisms. And a homomorphism is less free than it looks, because it must send $1$ to $1$.

*The integers.* As $1$ must act as $1$, the number $2 = 1 + 1$ must act as $a \mapsto a + a$, and so on. So $n$ acts as $a \mapsto na$, and $-n$ as its negative. This is a homomorphism, since $(m + n)a = ma + na$ and $(mn)a = m(na)$. So there is exactly one way. Every abelian group is a $\mathbb{Z}$-module, and we never have to say how.

*The residues.* Let $n \ge 1$. In $\mathbb{Z}/n$ the element $1$, added to itself $n$ times, is $0$. If this ring acts on $A$, then $na = 0$ for all $a$ in $A$. If that holds, the multiples of $a$ depend only on the remainder of the factor, and again there is exactly one way.

*The fractions.* If $\mathbb{Q}$ acts, then $\tfrac12$ must undo doubling. So every element of $A$ is the double of exactly one element, and the same holds for each $q \ge 1$ in place of $2$. If $A$ has this property, then $\tfrac pq a$ can only be the element $b$ with $qb = pa$. Does this $b$ depend on how the fraction is written? Let $\tfrac pq = \tfrac{p'}{q'}$, so that $pq' = p'q$, and let $q'b' = p'a$. Then $qq'b = pq'a = p'qa = qq'b'$, and so $b = b'$. The laws follow when one multiplies both sides by the product of the denominators that occur, which is allowed because $a \mapsto qa$ never sends two elements to one.

:::atom mod.first.numbers | Three rings that leave no choice
Let $A$ be an abelian group.

- $A$ is a $\mathbb{Z}$-module in exactly one way.
- Let $n \ge 1$. Then $A$ can be made a $\mathbb{Z}/n$-module if and only if $na = 0$ for all $a$ in $A$, and then in exactly one way.
- $A$ can be made a $\mathbb{Q}$-module if and only if for every integer $q \ge 1$ the map $a \mapsto qa$ is a bijection from $A$ to $A$, and then in exactly one way.
:::

So the group $\mathbb{Z}$ is not a vector space over $\mathbb{Q}$, for $1$ is not the double of an integer. And being a vector space over $\mathbb{Q}$ is a property that a group has or does not have. One never has to say which action is meant.

*The Gaussian integers.* Here $i$ is not a sum of ones, and unlike $\tfrac12$ it is not determined by them either. So there may be something to choose. Let $J$ be the map by which $i$ acts. It must be additive with $J^2 = -1$. And if it is, then $m + ni$ can act as $m + nJ$. So $A$ is a $\mathbb{Z}[i]$-module in as many ways as there are additive maps $J$ from $A$ to $A$ with $J^2 = -1$. For $\mathbb{Z}^2$ there are infinitely many. The turn $T$ is one, and for each integer $k$

$$(x, y) \mapsto (kx - (k^2 + 1)y,\ x - ky)$$

is another, except that $k = 0$ gives $T$ again. It is additive, and doing it twice gives $(-x, -y)$. As it takes $(1, 0)$ to $(k, 1)$, different $k$ give different maps. For smaller groups one can count.

::drills ways

::live mod-first/turns

:::recall guess
This was your guess. Which ring surprised you?
:::

## What the ring sees

Let a ring act on $A$. Which parts of $A$ does it leave whole? A *submodule* of a module is a subset that contains $0$ and is closed under addition and under everything the ring does. If $a$ and $b$ lie in it, so do $a + b$ and all $ra$. (Then $-a$ lies in it too, for it is $(-1)a$, because $a + (-1)a = (1 - 1)a = 0a$, and $0a = 0$ since $0a = (0 + 0)a = 0a + 0a$.)

Let four rings act on the same group $\mathbb{Z}^2$: the integers by multiples, the Gaussian integers with $T$ for $i$, the pairs of integers, added and multiplied place by place, by $(a, b)(x, y) = (ax, by)$, and all matrices. And look at [four subsets][^four]: the line $L$ of all $(x, 0)$, the diagonal $D$ of all $(x, x)$, the set $C$ of all $(x, y)$ with $x + y$ even, and the set $E$ in which both $x$ and $y$ are even.

[^four]: ![four]
  $L$, $D$, $C$ and $E$, each a part of $\mathbb{Z}^2$.

| | $\mathbb{Z}$ | $\mathbb{Z}[i]$ | pairs | $M_2(\mathbb{Z})$ |
|---|---|---|---|---|
| $L$ | yes | no | yes | no |
| $D$ | yes | no | no | no |
| $C$ | yes | yes | no | no |
| $E$ | yes | yes | yes | yes |

For the integers a submodule is just a *subgroup*, a part that contains $0$ and is closed under sums and negatives. The quarter turn throws $L$ and $D$ off themselves. It keeps $C$, which looks like a chessboard. The scalar $(1, 0)$ from the ring of pairs erases the second coordinate. It takes the point $(1, 1)$ of $C$ to the point $(1, 0)$, which is not in $C$. The matrices can do all of this. What do they leave whole? One can show that it is only [the sets $g\mathbb{Z}^2$](/atom/mod.first.eg-plane) of all $g$-fold points, with $g \ge 0$. Letting more maps act, besides those that acted before, can make submodules disappear, and never brings a new one.

A map between two $R$-modules should respect what one can do there. It is called *linear* if $f(a + b) = f(a) + f(b)$ and $f(ra) = rf(a)$. The second condition says that it makes no difference whether the ring acts before $f$ or after it. For $\mathbb{Z}$-modules it follows from the first: every additive map is $\mathbb{Z}$-linear. For additive maps from $\mathbb{Z}^2$ to itself, with $i$ acting as $T$, it says that $fT = Tf$.

::drills sees

::live mod-first/generates

## On which side do the scalars stand?

One often writes $ar$ instead of $ra$, and with numbers nobody minds. May one do so for every ring? Let us define $a \cdot r = ra$ and compare. Doing first $r$ and then $s$ gives

$$(a \cdot r) \cdot s = s(ra) = (sr)a ,$$

but doing $rs$ gives $a \cdot (rs) = (rs)a$. If the ring is commutative, this is the same. If not, it may differ. Take $\operatorname{End}(\mathbb{Z}^2)$, acting on $\mathbb{Z}^2$, with $r = p$ and $s = w$ from above. They send $(1, 0)$ to different points, depending on which comes first.

So there are two kinds of modules, and they differ in the order in which a product acts. In a *left module*, which is what we defined, $rs$ does first $s$ and then $r$. In a *right module* one writes $ar$ and has $a(rs) = (ar)s$, so $rs$ does first $r$ and then $s$. [The side on which one writes the letter is only there to make this easy to see][^side].

[^side]: Turning a left module into a right one by changing the way one writes it [works for commutative rings, and may fail for others](/atom/mod.first.false-sides).

## Is every ring a ring of maps?

We found rings by looking at maps. Then we wrote down the laws, and since then a ring may be anything that obeys them. Have we let in something new? Is there a ring that cannot be found among the additive maps of any abelian group?

To find a ring among maps, we need a group on which it acts. The first group that a ring $R$ brings with it is its own. So let $R$ act on itself: for $r$ in $R$ let $\lambda_r(x) = rx$. The laws of a ring say that $R$ is a module over itself. So $r \mapsto \lambda_r$ is a ring homomorphism from $R$ to $\operatorname{End}(R)$.

Could it be that two different elements act in the same way? [Look at where they send $1$][^one]:

$$\lambda_r(1) = r \cdot 1 = r .$$

[^one]: ![one]
  In $\mathbb{Z}[i]$, multiplication by $2 + i$ takes the small square to the large one. It takes $1$ to $2 + i$, and so the map shows which element it came from.

The map $\lambda_r$ remembers $r$. Nothing is lost, and $R$ is, up to the names of its elements, a ring of additive maps.

:::atom mod.first.cayley | Every ring is a ring of additive maps
Let $R$ be a ring. The map $r \mapsto \lambda_r$ from $R$ to $\operatorname{End}(R)$, with $\lambda_r(x) = rx$, is a ring homomorphism, and different elements have different images.

An additive map $f$ from $R$ to $R$ is one of the $\lambda_r$ if and only if $f(xs) = f(x)s$ for all $x$ and $s$ in $R$. Then $r = f(1)$.
:::

For the second part, $\lambda_r(xs) = rxs = \lambda_r(x)s$. And if $f(xs) = f(x)s$ holds, then $f(s) = f(1 \cdot s) = f(1)s$, so $f$ is multiplication by $f(1)$. In general there are other additive maps too. [In $\mathbb{Z}[i]$ take the mirror][^mirror] $a + bi \mapsto a - bi$. It sends $1$ to $1$, but it is not multiplication by $1$.

[^mirror]: ![mirror]
  Multiplying by an element other than $0$ keeps the sense in which the corners follow one another. The mirror turns it round: $0$, $1$, $1 + i$, $i$ go to the left about, and their images to the right about.

:::note
*If you know groups:* the same idea works there. Each element of a group moves the elements of the group by multiplication, and one recognises it by where it sends the identity. So every group is, up to the names of its elements, a group of permutations. This is [Cayley's theorem](/atom/grp.permutations.cayley). For a ring there is more to check, since sums have to be respected too.
:::

So the answer to our first question is complete. The rules of a ring are exactly the rules for calculating with additive maps: they hold for all such maps, and every system in which they hold consists, up to names, of such maps.

::drills itself


:::write whole-proof proof | Every ring, with nothing in front of you
You have seen all of this in pieces. Now put it together without looking back. Let $R$ be a ring. For $r$ in $R$ let $\lambda_r$ be the map $x \mapsto rx$ from $R$ to $R$. Prove that every $\lambda_r$ is additive, that $r \mapsto \lambda_r$ is a ring homomorphism into $\operatorname{End}(R)$, and that different elements give different maps. Say at each step which law of a ring you use.
+++ hint
There are five things to show. The first four use one law each.
+++ hint
For the fifth, evaluate at one well chosen element.
+++
*Additive:* $r(x + y) = rx + ry$, by the first distributive law.

*Sums:* $(r + s)x = rx + sx$, by the second distributive law. So $\lambda_{r + s} = \lambda_r + \lambda_s$.

*Products:* $(rs)x = r(sx)$, because products do not depend on brackets. So $\lambda_{rs} = \lambda_r\lambda_s$.

*Identity:* $1x = x$, so $\lambda_1$ is the identity map.

*Different elements:* if $\lambda_r = \lambda_s$, then $r = r1 = \lambda_r(1) = \lambda_s(1) = s1 = s$. This uses $a1 = a$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Things one can do can be calculated with. Ask what their sum and their product are, and then which rules hold.
- When a rule fails, ask for which objects it holds. That question found the additive maps.
- A list of laws may be one sentence. The laws of a module say that a ring is mapped to additive maps, and that this map respects sums, products and $1$.
- To count the ways in which a ring can act, ask where its elements must go. The $1$ has no choice, and often nothing else has.
- To see that nothing is lost, look at what happens to one well chosen element. Here it was $1$.
:::

## Problems

::problem x.mod.first.quarter-turn

:::write golden proof | A map that knows the Fibonacci numbers
Let $F$ be the map $F(x, y) = (x + y, x)$ from $\mathbb{Z}^2$ to itself, and let $f_0 = 0$, $f_1 = 1$ and $f_{n + 1} = f_n + f_{n - 1}$ for $n \ge 1$, so that the numbers go on $1, 2, 3, 5, 8, \dots$

Show that $F^2 = F + 1$, and then that $F^n = f_nF + f_{n - 1}$ for all $n \ge 1$. Deduce, without another induction, that

$$f_{m + n} = f_mf_n + f_mf_{n - 1} + f_{m - 1}f_n$$

for all $m, n \ge 1$.
+++ hint
For the second part, multiply $F^n = f_nF + f_{n - 1}$ by $F$, and use the first part.
+++ hint
For the third part, write $F^{m + n}$ in two ways, and compare the two maps at the point $(0, 1)$.
+++
$F$ is additive, so we may calculate in the ring $\operatorname{End}(\mathbb{Z}^2)$. We have $F(F(x, y)) = (2x + y, x + y) = F(x, y) + (x, y)$, so $F^2 = F + 1$.

For $n = 1$ the second claim says $F = F + 0$. If it holds for $n$, then

$$\begin{aligned} F^{n + 1} &= f_nF^2 + f_{n - 1}F \\ &= (f_n + f_{n - 1})F + f_n \\ &= f_{n + 1}F + f_n . \end{aligned}$$

Now $F^{m + n} = F^mF^n$ gives

$$\begin{aligned} &f_{m + n}F + f_{m + n - 1} \\ &= (f_mF + f_{m - 1})(f_nF + f_{n - 1}) \\ &= f_mf_n(F + 1) \\ &\quad + (f_mf_{n - 1} + f_{m - 1}f_n)F + f_{m - 1}f_{n - 1} . \end{aligned}$$

A map $aF + b$ takes $(0, 1)$ to $(a, b)$, so it determines $a$. Comparing these gives the formula. For example $f_6 = f_3f_3 + f_3f_2 + f_2f_3 = 4 + 2 + 2 = 8$.
:::

:::write no-unit proof | Without the last law
Let $R$ be a ring and $A$ an abelian group, and let a product $ra$ in $A$ be given for all $r$ in $R$ and $a$ in $A$. Suppose that it satisfies all laws of a module except perhaps $1a = a$. Let $A_1$ be the set of all $a$ with $1a = a$, and $A_0$ the set of all $a$ with $1a = 0$. Show that each element of $A$ is $b + c$ with $b$ in $A_1$ and $c$ in $A_0$ in exactly one way, and that $ra = 0$ for all $r$ in $R$ and all $a$ in $A_0$. What does the law $1a = a$ protect us from?
+++ hint
Let $e$ be the map $a \mapsto 1a$. What is $e^2$?
+++ hint
Every $a$ is $1a + (a - 1a)$.
+++
Let $a$ be in $A$, and put $b = 1a$ and $c = a - 1a$. Then $1b = 1(1a) = (1 \cdot 1)a = 1a = b$, so $b$ lies in $A_1$. And $1c = 1a - 1(1a) = 0$, so $c$ lies in $A_0$.

There is only one way: if $a = b + c$ with $b$ in $A_1$ and $c$ in $A_0$, then $1a = 1b + 1c = b$. So $b$ is $1a$, and $c$ is the rest.

For $a$ in $A_0$ we have $ra = (r1)a = r(1a) = r0 = 0$.

So without the last law a group on which $R$ acts consists of a true module $A_1$ and a part $A_0$ that every $r$ sends to $0$. Both are subgroups, because $a \mapsto 1a$ is additive, and the action stays in $A_1$, for $1(ra) = (1r)a = ra$. The law says that the second part, about which $R$ has nothing to say, is only $0$.
:::
