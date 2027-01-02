---
id: dev.ring.quotient.kill.what-else-is-zero
title: What else becomes zero?
status: draft
commission: what-else-becomes-zero in docs/proposals/levels/designs/kill.yaml
checks: dev.ring.quotient.kill.what-else-is-zero/checks/
mathematics: dev.ring.quotient.kill.what-else-is-zero/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
purpose: >-
  For a reader who knows rings, ring maps and quotient groups: which elements of a ring become zero when some are set to
  zero, why this leads to the definition of an ideal, the ring in which nothing more has become zero, how to compare
  ideals by sums and intersections, and why normal subgroups answer the same question for groups.
assumes:
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.foundations.subgroups-of-z, capability: state}
  - {atom: ring.divisors.ring, capability: apply}
  - {atom: ring.divisors.laws, capability: apply}
  - {atom: ring.forced.map, capability: apply}
---

Take the numbers $a + bi$, where $a$ and $b$ are integers and $i^2 = -1$. They are called the *Gaussian integers*, and the ring of all of them is written $\mathbb{Z}[i]$.

Now decide that $i$ is $2$, and go on calculating. Then $i^2$ is $4$. But $i^2$ is also $-1$. So $4$ equals $-1$, and $5$ is $0$. Nobody had asked for that.

What is left? Each $a + bi$ has become the integer $a + 2b$, and $5$ has become $0$. So every number is now one of $0, 1, 2, 3, 4$. Infinitely many numbers have shrunk to five at most.

Decide instead that $i$ is $0$. Then $-1 = i^2 = 0$, so $1$ is $0$, and every number is $0$. This time nothing is left but $0$.

Are the five safe? It took one line to find that $5$ is $0$. Perhaps a longer and more cunning calculation shows that $1$ is $0$ there as well.

:::write guess short | A guess
Decide that $i$ is $2$. How would you find all the numbers that become zero? And what could convince you that $1$ is not among them?
:::

## The same calculation, done twice

To say that $i$ is $2$ is to say that $x = i - 2$ is zero. In $\mathbb{Z}[i]$ it is not. So we go to another ring $S$ by a [ring map][^map] $f \colon \mathbb{Z}[i] \to S$ with $f(x) = 0$, and calculate there.

[^map]: Our rings have an identity $1$, and the multiplication need not commute. A ring map respects sums and products, and sends $1$ to $1$. The *zero ring*, with the one element $0 = 1$, is allowed.

In general let $X$ be a set of elements of a ring $R$. An element of $R$ *must become zero* if every ring map out of $R$ that sends all of $X$ to $0$ sends this element to $0$ too, whatever the other ring is.

The number $5$ must. For $5 = -(i + 2)x$, and so $f(5) = -f(i + 2) \cdot f(x) = -f(i+2) \cdot 0 = 0$. We did not need to know anything about $f(i + 2)$. All we used is that the expression $-(i + 2)x$ gives $0$ if one writes $0$ in the place of $x$.

The same argument works for every *calculation*. Begin with elements of $X$ and with any elements of $R$, the constants. Add, subtract and multiply them, in any order and finitely often. Now do this twice, the second time with $0$ wherever an element of $X$ stood. A map $f$ that sends $X$ to $0$ sees no difference between the two at the start, and it respects every step. So it sees no difference at the end either: $f$ sends both results to the same element. In particular:

*If a calculation gives $z$, and gives $0$ when $0$ is put for the elements of $X$, then $z$ must become zero.*

:::pause no
Let $x = i - 2$ again. Somebody writes $1 = x - (i - 3)$. Does this calculation show that $1$ must become zero?
+++
Put $0$ for $x$, and it gives $3 - i$. So $1$ and $3 - i$ become equal, and that is all it shows. This is no surprise: if $i$ is $2$, then $3 - i$ is $1$.
:::

Draw $a + bi$ on squared paper as the point $(a, b)$. Then to multiply by $i$ is to make a quarter turn to the left about $0$. Below, two steps of a calculation have been taken. Go on. Which points can you make zero? Try to reach $5$, and then $1$. Then let $i$ be another integer.

::live ring-quotient/twice

::drills forced

## One map is enough

Suppose that nobody finds a calculation that makes $1$ zero. This proves nothing, for somebody may find one tomorrow. But one ring map that sends $x$ to $0$, and $1$ not, would settle the matter for ever.

:::pause
Find a map from $\mathbb{Z}[i]$ to $\mathbb{Z}/5$ that could do this. Does it respect products?
+++
If $i$ goes to $2$, then $a + bi$ has to go to the class of $a + 2b$.

We have $(a + bi)(c + di) = (ac - bd) + (ad + bc)i$, and this goes to $ac - bd + 2ad + 2bc$. On the other side $(a + 2b)(c + 2d) = ac + 4bd + 2ad + 2bc$. The two differ by $5bd$, and this is $0$ in $\mathbb{Z}/5$.
:::

If $i$ is to go to $2$, then $a + bi$ has to go to $a + 2b$. Let $f(a + bi)$ be the class of this number in $\mathbb{Z}/5$. This map respects products, because $f$ of a product and the product of the values differ by a multiple of $5$, which is $5bd$ for $a + bi$ and $c + di$: in $\mathbb{Z}/5$ the number $2$ really has the square $-1$. Sums and the number $1$ are no problem. So $f$ is a ring map. It sends $i - 2$ to $0$, and the numbers $0, 1, 2, 3, 4$ to five different elements. *So no calculation, however long, makes $1$ zero, and exactly five numbers are left.*

:::figure digits
At each point $a + bi$ stands its value $f(a + bi)$. A step to the right adds $1$, and a step up adds $2$. The dark points are those that $f$ sends to $0$. They form a tilted net of squares. Adding and subtracting $i - 2$ gives only one row of it. Turn this row by a quarter about $0$, and add each of its points to each point of the first row. This gives the whole net.
:::

Any other integer $n$ will do in the place of $2$. Then $n^2 + 1$ becomes $0$, so at most $n^2 + 1$ numbers are left. Send $a + bi$ to $a + nb$ in $\mathbb{Z}/(n^2 + 1)$, and the two sides differ by $(n^2 + 1)bd$. So if $i$ is set equal to $n$, exactly $n^2 + 1$ numbers are left. For $n = 0$ this is a single one.

:::recall guess
Patience proves nothing here, and one map does. You wrote:
:::

Now there are two kinds of evidence. A calculation shows that an element must become zero, and a map shows that it need not. They can never both exist for the same element. *But is there always one of the two?* There might be an element that no calculation makes zero, and that every map sends to zero all the same. Then neither kind of evidence would ever tell us.

To find out, we have to know everything that calculations can do.

## Everything that calculations give

Let $x$ and $y$ be in $X$, and let $a$ and $b$ be constants. If one puts $0$ for $x$ and $y$, then $(a + x)(b + y) - ab$ gives $0$. Multiplied out, it is $ay + xb + xy$.

:::pause
Take any calculation that gives $0$ when $0$ is put for the elements of $X$. Multiply it out, until only a sum of products is left. What do you know about the products without an element of $X$? And what do the others look like, if the multiplication need not commute?
+++
The products without an element of $X$ stay what they are when $0$ is put in, and the others become $0$. So the first kind adds up to $0$.

In a product of the other kind choose one of the elements $x$ of $X$. Something stands before it and something behind it, so the product is $rxs$ with $r$ and $s$ in $R$. If nothing stands on one side, take $1$. A minus sign goes into $r$.
:::

The products without an element of $X$ do not notice whether $0$ is put in. So together they give $0$, and we may leave them out. Each of the others is $rxs$, where $x$ is in $X$ and $r$ and $s$ are [any elements of $R$][^inside]. So the result is a sum of such products. The other way round, every such sum is itself a calculation that gives $0$ if $0$ is put in.

[^inside]: There may be further elements of $X$ in $r$ or in $s$. This does no harm, for they are elements of $R$ like all the others.

So what calculations make zero are the finite sums of products $rxs$. The number of products may be zero, so $0$ is among them. If $u$ and $v$ are among them, one can go on calculating: $u + v$, $-u$, and $ru$ and $ur$ for every $r$ in $R$ are among them too. A set with this property has [a name][^dedekind].

[^dedekind]: Richard Dedekind introduced it in 1871, for numbers, and named it after Ernst Kummer's "ideal numbers". He needed only two conditions, one for sums and differences and one for products. [His text in English, translated by Jeremy Avigad](https://www.andrew.cmu.edu/user/avigad/Papers/ideals71.pdf)

:::atom ring.split.ideals | Ideals
An *ideal* of a ring $R$ is a subgroup $I$ of $R$ under addition such that, for every $u$ in $I$ and every $r$ in $R$, both $ru$ and $ur$ lie in $I$. To stress *both*, one also says *two-sided ideal*.

If only the products $ru$ are asked for, one speaks of a *left ideal*, and if only the products $ur$, of a *right ideal*.
:::

Note that $r$ may be any element of $R$, and not only one of $I$.

:::atom ring.ideals.elements | What calculations give
Let $X$ be a set of elements of $R$. The finite sums

$$r_1x_1s_1 + r_2x_2s_2 + \dots + r_nx_ns_n$$

with $x_1, \dots, x_n$ in $X$ and all $r_k$ and $s_k$ in $R$ form an ideal, written $(X)$. The sum with no terms is $0$. The same element of $X$ may be used several times.
:::

It contains $X$, since $x = 1x1$. And an ideal that contains $X$ must contain the products $rxs$ and their sums. So $(X)$ is the smallest one.

:::atom ring.ideals.generated | The ideal generated by $X$
$(X)$ lies in every ideal that contains $X$, and it is the intersection of all these ideals. It is called the ideal *generated by* $X$. For $X = \{x, y\}$ one writes $(x, y)$. An ideal $(x)$ with one generator is called *principal*.
:::

A ring map $f$ out of $R$ brings an ideal with it, its *kernel*. This is the set of all elements that $f$ sends to $0$. If $f(u) = 0$, then $f(ru) = f(r) \cdot 0 = 0$ and $f(ur) = 0 \cdot f(r) = 0$. So if the kernel contains $X$, it contains all of $(X)$. *A map that sends the generators of an ideal to zero sends the whole ideal to zero.*

If the ring is commutative, $rxs$ is $(rs)x$. Then $(x)$ consists of the multiples of $x$, and $(x, y)$ of all $rx + sy$. Otherwise one may need both sides, and [several terms with the same $x$][^twice]. In the ring of the $2 \times 2$ matrices with integer entries let $E$ have a single $1$, in the upper left corner. Then

$$\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} = E + \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix} E \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} .$$

[^twice]: One term $rEs$ is never the identity matrix. [Why not](/atom/ring.ideals.repeated-generator)

So whoever sets $E$ to zero sets the identity to zero, and with it every matrix. For this is how one sees that everything becomes zero: $1$ does, and then $r = r \cdot 1$ does for every $r$. *An ideal is the whole ring exactly if it contains $1$.* It is enough that it contains a *unit*, that is, an element $u$ with an inverse, for then it contains $u^{-1}u = 1$. In the rational numbers every element except $0$ is a unit. If one sets $2$ to zero there, nothing but $0$ is left.

::drills everything

## One ring for all the others

Calculations reach exactly the elements of $(X)$. Is there, for each of the others, a map that spares it?

In the polynomials with integer coefficients, $\mathbb{Z}[t]$, set $2t$ to zero. Every multiple of $2t$ has even coefficients and the constant term $0$. So neither $2$ nor $t$ is a multiple of $2t$.

:::pause
Find a ring map out of $\mathbb{Z}[t]$ that sends $2t$ to $0$, but not $2$. Then find one that sends $2t$ to $0$, but not $t$.
+++
Put $0$ for $t$. This gives a map to $\mathbb{Z}$, and $2$ stays $2$.

Put $1$ for $t$ and count modulo $2$. This gives a map to $\mathbb{Z}/2$, and $t$ goes to $1$.
:::

The map $t \mapsto 0$ into $\mathbb{Z}$ spares $2$ and loses $t$. The map $t \mapsto 1$ into $\mathbb{Z}/2$ spares $t$ and loses $2$. Each of them destroys more than it was told to. Must one look for a new map each time? Or is there *one* ring in which nothing is zero except what must be?

Let $I$ be any ideal of $R$, for instance $(X)$. For a normal subgroup of a group we know what to do: [the cosets form a group, and the whole subgroup has become its identity](/read/dev.grp.cosets.quotient-group.cosets-form-a-group). Under addition $R$ is a commutative group, so $I$ is normal in it, and the cosets $a + I$ can be added. All elements of $I$ lie in the coset of $0$, and no others do.

What is missing is the product. We should like to say that $(a + I)(b + I)$ is $ab + I$. But $a$ is only one member of its coset, and $b$ of its own. Take other members, $a + u$ and $b + v$ with $u$ and $v$ in $I$. The product is *well defined* if

$$(a + u)(b + v) - ab$$

always lies in $I$.

:::pause
Does it always lie in $I$? Answer without multiplying out.
+++
Yes. It is a calculation with $u$ and $v$. Put $0$ for both, and it gives $ab - ab = 0$. So it gives an element of $(u, v)$, and this lies in $I$.
:::

It does, for this is a calculation with $u$ and $v$, and it gives $0$ if $0$ is put for both. *So its value lies in every ideal that contains $u$ and $v$.* If one does multiply out, [one sees the three terms][^area] $av + ub + uv$. For $av$ one needs the products from the left, and for $ub$ those from the right.

[^area]: ![area]
  The product as an area. The three shaded parts lie in $I$.

:::atom ring.quotient.ring | The quotient ring
Let $I$ be an ideal of $R$. The cosets $a + I$ form a ring $R/I$ with

$$\begin{gathered} (a + I) + (b + I) = (a + b) + I, \\ (a + I)(b + I) = ab + I . \end{gathered}$$

Its zero is $I$ and its identity is $1 + I$. The map $a \mapsto a + I$ is a ring map from $R$ onto $R/I$, and it sends exactly the elements of $I$ to zero.
:::

The laws need no new work. The coset of $a(b + c)$ is the coset of $ab + ac$, because the two elements are equal in $R$. It is the same with every other law.

Would less than an ideal have been enough? Take only the integer multiples of $x = i - 2$, without the other products. [They lie on one line][^line], and under addition they are a subgroup of $\mathbb{Z}[i]$. Then $i$ and $2$ share a coset. But their squares $-1$ and $4$ do not, because $5$ is no integer multiple of $i - 2$. So these cosets cannot be multiplied.

[^line]: ![line]
  The dark points are the integer multiples of $i - 2$. The step from $2$ to $i$ is such a multiple. The step from $4$ to $-1$ is not.

It is always so. Let $H$ be a subgroup of $R$ under addition, and suppose that the rule $(a + H)(b + H) = ab + H$ gives the same coset whichever members one takes. An element $h$ of $H$ shares its coset with $0$. So $rh$ shares its coset with $r \cdot 0 = 0$, and $hr$ does as well. This says that $rh$ and $hr$ lie in $H$, for every $r$ in $R$. *Cosets can be multiplied exactly if the subgroup is an ideal.*

::drills members

So every ideal is the kernel of a ring map, and every kernel is an ideal. And now we can answer whether there is always one of the two kinds of evidence.

:::claim calculation-or-map | A calculation or a map
Let $X$ be a set of elements of a ring $R$, and let $z$ be in $R$. Then exactly one of these two exists:

- a calculation that gives $z$, and gives $0$ when $0$ is put for the elements of $X$;
- a ring map out of $R$ that sends all of $X$ to $0$, but not $z$.
:::

Both cannot exist, since a map that sends $X$ to $0$ cannot tell $z$ from $0$ if there is such a calculation. And one of them does. If $z$ lies in $(X)$, a sum of products $rxs$ is the calculation. If it does not, take the map from $R$ to $R/(X)$. This one map spares everything that can be spared. *What you cannot calculate to be zero is different from zero in $R/(X)$.*

The theorem does not say [how to find out][^decide] which of the two exists.

[^decide]: If an ideal of $\mathbb{Z}[i]$ is given by finitely many elements, one can always find out, and so one can for polynomials over $\mathbb{Q}$. But take polynomials in several letters that do not commute. There are finite sets $X$ of them for which no computer program can do it for every $z$. This follows from a theorem that Andrei Markov and Emil Post found in 1947, the unsolvable *word problem* for semigroups.

::drills kernels

Now go back to $\mathbb{Z}[t]$ and set $2t$ to zero there. In $\mathbb{Z}[t]/(2t)$ both $2$ and $t$ are spared. It is easy to get this wrong.

:::atom ring.quotient.false-reduction | More than was asked
*"If $kt = 0$ in the polynomials with integer coefficients, then one may compute with all coefficients modulo $k$. So $\mathbb{Z}[t]/(kt)$ is isomorphic to $(\mathbb{Z}/k)[t]$, for each $k \ge 1$."*

Every multiple of $kt$ has the constant term $0$. So the constant $k$ is not a multiple of $kt$, and it has not become zero. In $(\mathbb{Z}/k)[t]$ the sum of $k$ ones is zero, and in $\mathbb{Z}[t]/(kt)$ it is not. So the two rings are not isomorphic.
:::

If one sets something to zero, one can also gain something. Set $t^2 + 1$ to zero in $\mathbb{Z}[t]$. Then the coset of $t$ has the square $-1$. Out of nothing but polynomials with integer coefficients we have made an $i$. This is how [one adjoins a root](/read/dev.ring.quotient.kill.adjoin-root).

## Two wishes

Decide that $i$ is $2$, and five numbers are left. Decide that $i$ is $-2$, and five are left again. What if somebody wants both?

:::pause
Set $i - 2$ and $i + 2$ both to zero. What is left? And which numbers become zero under the first wish alone, and also under the second alone?
+++
The difference of the two is $4$, so $4$ becomes zero. Already $i - 2$ alone makes $5$ zero. So $1 = 5 - 4$ becomes zero, and nothing else than $0$ is left.

The first wish makes $a + bi$ zero exactly if $5$ divides $a + 2b$, and the second exactly if $5$ divides $a - 2b$. If both hold, then $5$ divides the difference $4b$, so it divides $b$, and then also $a$. These are the multiples of $5$.
:::

Each wish leaves five numbers. Together they leave only $0$, for they make $4 = (i + 2) - (i - 2)$ zero as well as $5$, and so $1 = 5 - 4$. And [the numbers that become zero either way][^both], under the first wish alone and also under the second alone, are the multiples of $5$. So two ideals have two companions, a larger and a smaller one.

[^both]: ![both]
  The small green points become zero if $i$ is $2$, and the hollow ones if $i$ is $-2$. The large points become zero either way.

:::atom ring.ideals.lattice | Below both and above both
Let $I$ and $J$ be ideals of $R$.

- The largest ideal contained in both is $I \cap J$.
- The smallest ideal that contains both is the ideal generated by the elements of $I$ and of $J$. It is $I + J$, the set of all sums $u + v$ with $u$ in $I$ and $v$ in $J$.

For any number of ideals, also for infinitely many, the intersection is the largest ideal contained in all of them, and the ideal generated by all their elements is the smallest that contains them.
:::

What lies in both ideals stays in both, whatever one multiplies it by and whichever of these elements one adds. So $I \cap J$ is an ideal. For the second one, take a sum of products $rxs$ in which each $x$ lies in $I$ or in $J$. Collect the terms of the first kind and those of the second. This gives $u + v$. Split the terms by their generators, and you get in the same way:

:::atom ring.ideals.principal-sum | One generator at a time
For elements $x_1, \dots, x_n$ of a ring,

$$(x_1, \dots, x_n) = (x_1) + \dots + (x_n) .$$

Here the sum on the right consists of all sums with one term from each $(x_k)$.
:::

In $\mathbb{Z}$ set $6$ and $10$ to zero. Then $2 \cdot 6 - 10 = 2$ becomes zero, and $6$ and $10$ are even, so $(6, 10) = (6) + (10) = (2)$. And $(6) \cap (10) = (30)$. The sum of two ideals of $\mathbb{Z}$ belongs to the greatest common divisor, and the intersection to the least common multiple. The numbers that lie in $(6)$ or in $(10)$ do not form an ideal: $4 = 10 - 6$ lies in neither.

::drills sums

In $\mathbb{Z}$ the two wishes $6$ and $10$ were only one wish, $2$. It need not be so. In $\mathbb{Z}[t]$ set $2$ and $t$ to zero. Suppose that one polynomial $p$ did the same work alone. Then $2$ would be a multiple of $p$, so $p$ would be a constant, $\pm 1$ or $\pm 2$. But $t$ is no multiple of $2$. So $p$ would be $\pm 1$, and everything would be zero. Yet the map that puts $0$ for $t$ and counts modulo $2$ spares $1$. *So some ideals do not consist of the multiples of a single element.*

One can also fulfil the wishes one after the other. First divide by $I$. Then set some cosets to zero in $R/I$. Which cosets follow? Calculate with members in $R$, and find the ideal $J$ that is generated by $I$ and these members. What becomes zero in $R/I$ are the cosets of the elements of $J$. For a sum of products of cosets is the coset of the same sum in $R$, and to add an element of $I$ changes no coset. Is the coset of $r$ among the cosets of the elements of $J$? One need only look at $r$ itself.

:::atom ring.quotient.membership | Which cosets belong
Let $I$ be an ideal of $R$, and let $H$ be a subgroup of $R$ under addition that contains $I$. The coset $r + I$ is one of the cosets $h + I$ with $h$ in $H$ exactly if $r$ itself lies in $H$.
:::

For if $r + I = h + I$, then $r - h$ lies in $I$, and so in $H$. That $H$ contains $I$ is needed. Otherwise some $r$ in $I$ is not in $H$, and yet $r + I = 0 + I$.

For example, set $12$ to zero in $\mathbb{Z}/30$. In $\mathbb{Z}$ we have $(30, 12) = (6)$, since $30 - 2 \cdot 12 = 6$ divides both. So the cosets of $0, 6, 12, 18$ and $24$ become zero, and six elements are left.

::drills left

## The same question in a group

In a group one sets elements equal to $e$. What else becomes $e$? Again one calculates twice. This time there are only products and inverses, and whatever gives $e$ when $e$ is put for the chosen elements must become $e$.

Let $x$ and $y$ be set equal to $e$, and let $g_0$, $g_1$ and $g_2$ be any elements. The product $g_0\,x\,g_1\,y\,g_2$ gives $e$ if $e$ is put for $x$ and $y$, provided that $g_0g_1g_2 = e$.

:::pause
Let $g_0g_1g_2 = e$. Write $g_0\,x\,g_1\,y\,g_2$ as a product of two factors. In the first one only $x$ occurs besides constants, and in the second one only $y$, and each gives $e$ by itself if $e$ is put in.
+++
Close the first factor at once: $g_0\,x\,g_0^{-1}$. To continue, one has to open $g_0$ again, and so the second factor is $g_0g_1\,y\,g_2$. Since $g_2 = (g_0g_1)^{-1}$, this is $(g_0g_1)\,y\,(g_0g_1)^{-1}$.
:::

It is $\bigl(g_0\,x\,g_0^{-1}\bigr) \cdot \bigl((g_0g_1)\,y\,(g_0g_1)^{-1}\bigr)$, a product of two conjugates. With more factors it goes on in the same way, and the inverse of a conjugate of $x$ is a conjugate of $x^{-1}$. So what calculations make equal to $e$ are the products of conjugates of the chosen elements and of their inverses. Nothing else must become $e$, for these products form a subgroup that is closed under conjugation, and one can divide by it.

In a ring, what becomes zero is closed under sums and differences, and under multiplication by all elements. This is an ideal. In a group, what becomes $e$ is closed under products and inverses, and under conjugation by all elements. This is a *normal subgroup*. So the two definitions, which look so different, say the same thing twice: *closed under every calculation that makes nothing out of nothing.*

In $S_3$ set $(1\,2\,3)$ equal to $e$. Its conjugates are $(1\,2\,3)$ and $(1\,3\,2)$. With $e$ they are a subgroup of three elements, and two elements are left. Set $(1\,2)$ equal to $e$. All three swaps are conjugate, their products are all of $S_3$, and only $e$ is left.

::drills conjugates

In both cases it is enough to know what has become zero, or $e$. For $a$ and $b$ become equal exactly if $a - b$ becomes zero, or $ab^{-1}$ becomes $e$. Where one cannot take differences, this can fail. Add the numbers $0, 1, 2, \dots$, and send $0$ to $0$ and every other number to one new symbol $\infty$, with $\infty + 0 = 0 + \infty = \infty + \infty = \infty$. This map respects sums. Nothing except $0$ has become zero, and yet $1$ and $2$ have become equal. [There one has to list what becomes equal](/read/dev.alg.structures.quotient.what-one-may-forget), and not only what becomes zero.

In a group this cannot happen, so there one may also begin with equalities. Here is a game for a long journey. Each of the 26 letters is to be an element of a group, and a word is the product of its letters. You may choose the group and the elements as you like. But two English words that sound alike must be the same element. How many letters can you keep different from the identity?

*Knight* sounds like *night*. So $\mathtt{knight} = \mathtt{night}$, and if one cancels $\mathtt{night}$ on the right, $\mathtt{k}$ is the identity. *Sea* sounds like *see*, so $\mathtt{a} = \mathtt{e}$. To cancel letters on the left is to conjugate:

$$\mathtt{sea} \cdot \mathtt{see}^{-1} = (\mathtt{se})\,\mathtt{a}\mathtt{e}^{-1}\,(\mathtt{se})^{-1} .$$

:::pause
Suppose that these two pairs are the only ones. Must $\mathtt{a}$ be the identity?
+++
No. Take the integers with addition. Let $\mathtt{a}$ and $\mathtt{e}$ be $1$, and let all other letters be $0$. Then *sea* and *see* are both $2$, and *knight* and *night* are both $0$. One map spares $\mathtt{a}$.
:::

With two pairs $\mathtt{a}$ can be saved, by a map to the integers. But *be* sounds like *bee*. So $\mathtt{e}$ is the identity, and now $\mathtt{a}$ is too. A letter that has gone helps to remove others: without $\mathtt{a}$ and $\mathtt{e}$, *maid* and *made* are $\mathtt{mid}$ and $\mathtt{md}$, and $\mathtt{i}$ goes.

:::pause
Go on with pairs of your own. How many letters can you remove?
+++
All of them. In this order each pair removes one more letter, if one leaves out those that have gone:

- $\mathtt{e}$ be, bee; $\mathtt{a}$ see, sea; $\mathtt{k}$ knight, night; $\mathtt{u}$ by, buy; $\mathtt{o}$ to, too; $\mathtt{w}$ to, two;
- $\mathtt{n}$ in, inn; $\mathtt{d}$ ad, add; $\mathtt{r}$ bur, burr; $\mathtt{t}$ but, butt; $\mathtt{b}$ climb, clime; $\mathtt{h}$ hour, our;
- $\mathtt{i}$ maid, made; $\mathtt{s}$ base, bass; $\mathtt{c}$ cent, sent; $\mathtt{y}$ die, dye; $\mathtt{l}$ all, awl; $\mathtt{g}$ rein, reign;
- $\mathtt{q}$ key, quay; $\mathtt{x}$ tax, tacks; $\mathtt{f}$ draft, draught; $\mathtt{p}$ coup, coo; $\mathtt{m}$ comptroller, controller; $\mathtt{z}$ phase, faze;
- $\mathtt{j}$ gene, jean; $\mathtt{v}$ chivvy, chivy.
:::

You cannot keep a single one. Twenty-six pairs of words, each of them a short calculation, make all 26 letters the identity, whichever group you choose. English spelling has the fate of $\mathbb{Z}[i]$ when $i$ is $0$. [In Turkish one map saves most of the alphabet.][^letters]

[^letters]: Jean-François Mestre, René Schoof, Lawrence Washington and Don Zagier showed in 1993 that nothing is left [in English and in French](https://geodesic.mathdoc.fr/item/EXMA_1993__2_3_233741). For Turkish, Herbert Gangl, Gizem Karaali and Woohyung Lee find [22 letters with no equation between them](https://arxiv.org/abs/1808.04254). Both results are quoted here. Which words sound alike depends a little on who speaks. And some pairs, such as *bur* and *burr*, *draft* and *draught*, *chivvy* and *chivy*, can be taken as two spellings of one word.

## What to take with you

- To show that an element must become zero, calculate it from the chosen elements, so that the same calculation gives $0$ from zeros. To show that it need not, find one ring map that sends the chosen elements to zero, and not this one. Exactly one of the two is possible.
- To see whether everything has become zero, ask whether $1$ has.
- Ideals and normal subgroups need not be learned as conditions. Ask under which calculations the set of zeros must be closed.
- If a map destroys more than it was told to, this says something about the map. Ask for the quotient before you conclude that an element must be zero.

:::write whole-proof proof | Ideals and kernels, from memory
Let $R$ be a ring and $I$ a subset of $R$. Prove that $I$ is the kernel of some ring map from $R$ if and only if $I$ is an ideal of $R$.
+++
Let $I$ be the kernel of a ring map $f$. It is a subgroup under addition, since $f(0) = 0$ and $f(u - v) = f(u) - f(v)$. If $u$ lies in $I$, then $f(ru) = f(r) \cdot 0 = 0$ and $f(ur) = 0 \cdot f(r) = 0$ for every $r$ in $R$. So $I$ is an ideal.

Now let $I$ be an ideal. Addition in $R$ commutes, so the cosets $a + I$ form a group under addition. We want to set $(a + I)(b + I) = ab + I$. If $a + u$ and $b + v$ are other members, with $u$ and $v$ in $I$, then

$$(a + u)(b + v) - ab = av + ub + uv ,$$

and each of the three terms lies in $I$, because $I$ takes in products from both sides. So the rule does not depend on the members.

The laws of a ring hold for the cosets because they hold for the members, and $1 + I$ is the identity. So the cosets form a ring, and $a \mapsto a + I$ is a ring map. It sends $a$ to zero exactly when $a + I = I$, that is, when $a$ lies in $I$. So its kernel is $I$.
:::

## Problems

:::write three-plus-two-i short | Three plus two i
Set $3 + 2i$ to zero in $\mathbb{Z}[i]$. Show that $i$ becomes equal to an integer, and say which integers it becomes equal to. How many numbers are left?
+++
Multiply by $i$: with $3 + 2i$ also $-2 + 3i$ becomes zero. The difference of the two is $i - 5$. So $i$ becomes equal to $5$, and every $a + bi$ to the integer $a + 5b$.

Since $i^2 + 1$ becomes $26$, the number $26$ becomes zero. But more is true: $(3 + 2i)(3 - 2i) = 13$ becomes zero. So at most $13$ numbers are left.

There are not fewer. Send $a + bi$ to $a + 5b$ in $\mathbb{Z}/13$. This respects sums and $1$. It respects products, because the two sides differ by $26bd$. And $3 + 2i$ goes to $13 = 0$. The numbers $0, 1, \dots, 12$ go to different elements. So exactly $13$ numbers are left, and $i$ becomes equal to the integers $5 + 13k$ and to no others.
:::

:::write two-colours short | Two colourings
Colour the points $a + bi$ of the squared paper in two colours, according to whether $a$ is even or odd. The colour of a sum then depends only on the colours of its two terms. Is this true for products as well? And what if one goes by whether $a + b$ is even or odd?
+++
With the first colouring it is false. Both $i = 0 + 1i$ and $0$ have an even $a$. But $i \cdot i = -1$ has an odd one, and $0 \cdot 0 = 0$ an even one. The points with even $a$ are a subgroup under addition, and no ideal: $i$ lies in it and $i \cdot i$ does not.

With the second colouring it is true. The colour of $a + bi$ is the class of $a + b$ in $\mathbb{Z}/2$, and $a + bi \mapsto a + b$ is a ring map to $\mathbb{Z}/2$. The two sides of the product rule differ by $2bd$. This is what one gets if one decides that $i$ is $1$. The colours are those of a chessboard.
:::

:::write seven proof | Exactly seven
Somebody sets some numbers of $\mathbb{Z}[i]$ to zero. Can it happen that exactly seven numbers are left?
+++
One may set as many numbers to zero as one likes. So one cannot go through all cases, and the seven numbers that are left have to tell us something.

Suppose that $\mathbb{Z}[i]/I$ has seven elements. Under addition it is a group of order $7$. The order of the coset of $1$ divides $7$, and it is not $1$, because otherwise $1$ would lie in $I$ and only one coset would be left. So it is $7$. Then $7$ lies in $I$, and the cosets of $0, 1, \dots, 6$ are different and are all that there are. So $i$ lies in the coset of an integer $c$.

Then $c^2 + 1$ lies in the coset of $i^2 + 1 = 0$, that is, in $I$. An integer lies in $I$ exactly if it is a multiple of $7$, so $7$ divides $c^2 + 1$. But the squares of $0, 1, \dots, 6$ leave the remainders $0, 1, 4, 2, 2, 4, 1$ after division by $7$, and $6$ is not among them. So it cannot happen.

Only two things were used about $7$: it is a prime number, and no square leaves the remainder $-1$. So $3$ and $11$ are impossible as well.
:::

:::write counts-as-empty proof | What counts as empty
Let $M$ be a set. Somebody decides that certain subsets of $M$ count as empty. One calculates with unions, intersections and differences $A \setminus B$, and any subsets of $M$ may be used as constants. A subset must count as empty if some calculation gives it, and the same calculation gives $\varnothing$ when $\varnothing$ is put for each of the chosen subsets. Which subsets are these?
+++
They are the subsets of the finite unions $A_1 \cup \dots \cup A_n$ of chosen subsets.

Multiplying out is of little help here. Look at a single point instead. Let a calculation use the chosen subsets $A_1, \dots, A_n$, and let the point $p$ lie in none of them. Whether $p$ lies in a union, an intersection or a difference depends only on whether it lies in the two parts. So $p$ sees no difference if $\varnothing$ is put for the $A_k$. The result is then $\varnothing$, and $p$ is not in it. So $p$ was not in the first result either, and this result lies in $A_1 \cup \dots \cup A_n$.

The other way round, let $Z$ lie in $A_1 \cup \dots \cup A_n$. Then $Z = (Z \cap A_1) \cup \dots \cup (Z \cap A_n)$. This is a calculation, and it gives $\varnothing$ if $\varnothing$ is put in.

Unions have taken the place of sums, and intersections with any set that of products with any element. Such a family of sets is called an *ideal* too. If, for example, each set with one point counts as empty, then exactly the finite sets must.
:::

:::write two-squares proof | Two squares that vanish
In $\mathbb{Z}/8$ and $\mathbb{Z}/36$, and in every $\mathbb{Z}/m$ that you try, you will find this: if $x^2 = 0$ and $y^2 = 0$, then $xy = 0$. Is this true in every commutative ring?
+++
One would first try to derive it, or look for an exception in larger $m$. Both are in vain. In $\mathbb{Z}/m$ it is always true: if $m$ divides $a^2$ and $b^2$, then $m^2$ divides $(ab)^2$, and so $m$ divides $ab$. But this speaks about division of integers, and not about the laws of a ring.

So ask what the two conditions force, and nothing else. Begin with a commutative ring in which nothing is known about $x$ and $y$: the polynomials $\mathbb{Z}[s, t]$ in two letters. Set $s^2$ and $t^2$ to zero. An element of $(s^2, t^2)$ is $s^2p + t^2q$ with polynomials $p$ and $q$. In each of its terms the exponent of $s$ or that of $t$ is at least $2$. So $st$ is not in this ideal.

In the quotient $\mathbb{Z}[s, t]/(s^2, t^2)$ let $x$ and $y$ be the cosets of $s$ and $t$. Then $x^2 = 0$ and $y^2 = 0$, but $xy \ne 0$. So the answer is no.

*If an equation does not follow from others by calculating, it fails in the ring that is made from these others alone.* One need not guess the example, for the conditions themselves build it.
:::
