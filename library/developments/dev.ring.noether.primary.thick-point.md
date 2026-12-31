---
id: dev.ring.noether.primary.thick-point
title: What is left of factorisation into primes?
status: draft
commission: the reading "what-replaces-prime-factorisation-for" of the inquiry "noetherian" in docs/proposals/levels/designs/noetherian.yaml
mathematics: dev.ring.noether.primary.thick-point/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

In the integers the multiples of $72$ are the common multiples of $8$ and $9$. As ideals, $(72) = (8) \cap (9)$. Every ideal other than $0$ and the whole ring is in this way an intersection of ideals $(p^k)$ with different primes $p$. That is what factorisation into primes says, in the language of ideals.

Now take the integer polynomials whose constant term is a multiple of $4$. They form the ideal $(4, X)$. How does it fall apart?

A *prime* ideal is an ideal other than the whole ring that contains a product only if it contains a factor. Which prime ideals contain $(4, X)$? In such an ideal lies $4 = 2 \cdot 2$, hence $2$, and $X$. So it contains $P = (2, X)$. Modulo $P$ one calculates modulo $2$, with $0$ and $1$ only. So no ideal lies strictly between $P$ and the whole ring, $P$ is prime, and it is the only one. But $P$ is larger than $(4, X)$. And $P^2 = (4, 2X, X^2)$ does not contain $X$.

:::pause
Can $(4, X)$ be a product of prime ideals? Can it be an intersection of powers of prime ideals?
+++
All prime ideals that occur would contain $(4, X)$, so all would be equal to $P$. A product is then a power of $P$, and an intersection of powers of $P$ is $P$ itself or lies in $P^2$. But $P$ is too large, and $P^2$ does not contain $X$. So neither is possible.
:::

:::write guess line
And it is no intersection of larger ideals of any kind. For modulo $(4, X)$ one calculates modulo $4$, and there the only ideals are $0$, $(2)$ and everything. So the only ideals larger than $(4, X)$ are $P$ and the whole ring. So $(4, X)$ must be accepted as a building block of its own. Which kind of ideals would you accept as blocks?
:::

All rings here are commutative and have a $1$.

## What is a block?

What do $(8)$ and $(9)$ have that $(72)$ does not? Calculate modulo $8$. An odd number has an inverse. An even number has a power that is $0$. *There is nothing in between.* Modulo $72$ there is: $8$ kills $9$, and no power of $8$ is $0$.

And modulo $(4, X)$? There $X$ is $0$ and $4$ is $0$, so one calculates modulo $4$. Again each element has an inverse or a power that is $0$.

So here is a reasonable demand. *If something kills an element other than $0$, one of its powers is $0$.* An element with a power that is $0$ is called *nilpotent*, and one that kills something other than $0$ is a *zero divisor*. So every zero divisor shall be nilpotent.

:::pause
A block shall also not be the whole ring, so that something other than $0$ is left modulo it. Say both demands for an ideal $Q$ of a ring $R$, without speaking of calculation modulo $Q$.
+++
$Q$ is not the whole ring, and if a product $ab$ lies in $Q$ and $a$ does not, then some power $b^n$ lies in $Q$.
:::

Such an ideal is called *primary*. Once more, since everything rests on it:

*An ideal $Q$ of $R$ is primary if $Q \ne R$ and if from $ab \in Q$ and $a \notin Q$ it follows that $b^n \in Q$ for some $n \ge 1$.*

The elements that have a power in $Q$ form an ideal $P$, the *radical* of $Q$. For a primary ideal [it is prime][^radical]. For $(8)$ it is $(2)$, for $(4, X)$ it is $(2, X)$.

[^integers]: $0$ is prime. Every other ideal that is not the whole ring is $(n)$ with $n > 1$. Modulo $p^k$ a multiple of $p$ has the $k$-th power $0$, and any other number has an inverse, since it has no common factor with $p^k$. If $n$ has at least two different prime factors, let $u$ be the full power of one of them in $n$, and $v = \frac nu$. Then $u, v > 1$ have no common factor. Then $uv$ lies in $(n)$, but $u$ does not, and no power of $v$ is a multiple of $u$.

[^radical]: *Why?* It is an ideal. It contains $0$. If $a^m$ lies in $Q$, so does $(ra)^m = r^ma^m$ for every $r$ in $R$. And if $a^m$ and $b^n$ lie in $Q$, then so does $(a + b)^{m+n}$, because each of its terms contains $a^m$ or $b^n$. It does not contain $1$, since $Q \ne R$. Let $ab$ have a power $a^nb^n$ in $Q$, and let no power of $a$ lie in $Q$. Then a power of $b^n$ does.

Prime ideals are primary. In the integers the primary ideals are $0$ and the $(p^k)$ with a prime $p$ and $k \ge 1$, [and no others][^integers]. In other rings there are more, and they do not always look like powers.

::drills primary

## What cannot be split

Now let $R$ be *Noetherian*, so that [no climb of ideals goes on for ever](/read/dev.ring.noether.finish.what-is-missing). We want to write every ideal other than the whole ring as an intersection of primary ideals. As with numbers, split as long as it is possible: write $I = I_1 \cap I_2$ with two larger ideals, and go on with these. This ends. For suppose that some ideals can be split without end. As $R$ is Noetherian, one of them lies in no larger one of this kind. After its first splitting at least one of the two parts can be split without end. But both parts are larger, which is impossible. So we arrive at finitely many ideals that cannot be split.

So the question is whether an ideal, other than the whole ring, that cannot be split is primary. We may calculate modulo this ideal, so let it be $0$. Suppose that $ab = 0$, and that no power of $b$ is $0$. We must show that $a = 0$. Suppose that $a \ne 0$. Then we look for two ideals other than $0$ whose intersection is $0$, for this is a contradiction. The first is $(a)$. For the second take $(b^n)$ with a large $n$.

:::pause
Which elements does $b$ kill, which does $b^2$ kill, and so on? What happens in the Noetherian ring? Now let $y$ lie in $(a)$ and in $(b^n)$.
+++
The elements that $b^n$ kills form an ideal, and it grows with $n$. So from some $n$ on nothing is added: what $b^{n+1}$ kills, $b^n$ kills already.

Let $y = db^n$ be also a multiple of $a$. Then $yb = 0$, because $ab = 0$. So $db^{n+1} = 0$, hence $db^n = 0$, and $y = 0$. So $(a) \cap (b^n) = 0$. But $(a) \ne 0$ and $(b^n) \ne 0$, and $0$ cannot be split. This is the contradiction, so $a = 0$.
:::

*An ideal other than the whole ring that cannot be split is primary.* So we have the decomposition. The primary ideals that occur are called the *components*. If two components have the same radical, [their intersection is again primary][^collect] with this radical, and we put them together. If a component contains the intersection of the others, we leave it out. What remains is called a *minimal* decomposition.

[^collect]: Let $ab$ lie in $Q \cap Q'$ and $a$ not, say not in $Q$. Then $b$ lies in the common radical. So a power of $b$ lies in $Q$ and a power in $Q'$, and a high power in both.

:::atom ring.primary.decomposition | Primary decomposition
Let $R$ be a commutative Noetherian ring and $I \ne R$ an ideal.

(a) There is a minimal decomposition $I = Q_1 \cap \cdots \cap Q_r$ into primary ideals.

(b) The radicals $P_1, \dots, P_r$ of the components are determined by $I$. They are exactly the prime ideals of the form $(I : x)$, the ideal of all $a$ with $ax$ in $I$, for an element $x$ of $R$.

(c) If $P_i$ contains no other $P_j$, then the component $Q_i$ is determined by $I$ too.
:::

Emanuel Lasker, who was world champion in chess, proved (a) for polynomials in 1905. In 1921 Emmy Noether saw that only the climb of ideals matters.

The prime ideals in (b) are called the *associated prime ideals* of $I$. They are old friends. They are [the prime annihilators](/read/dev.ring.noether.killers.one-partner) of elements in $R/I$. For $(72)$ they are $(2) = (72 : 36)$ and $(3) = (72 : 24)$.

:::pause
Let $P_1$ contain no other $P_j$. Then for each $j \ne 1$ there is an $s_j$ that lies in $P_j$ and not in $P_1$. How can one say which $a$ lie in $Q_1$, using only $I$ and $P_1$?
+++
Those $a$ for which some $s$ outside $P_1$ satisfies $sa \in I$.

Let $a$ lie in $Q_1$. A high power of $s_j$ lies in $Q_j$. The product $s$ of these powers lies in all $Q_j$ with $j \ne 1$, and not in $P_1$. So $sa$ lies in all components, hence in $I$. Conversely let $sa$ lie in $I$, hence in $Q_1$, with $s$ outside $P_1$. No power of $s$ lies in $Q_1$. As $Q_1$ is primary, $a$ lies in $Q_1$.

So $Q_1$ can be read off from $I$ and $P_1$, and $P_1$ is known by (b). This is (c).
:::

[The proof of (b)](/atom/ring.primary.decomposition.proof) goes along the same lines.

## The component that nobody can pin down

What if one $P_i$ does contain another? Then $Q_i$ is called an *embedded* component, because its zeros lie within the zeros of another one. Take $I = (x^2, xy)$ in the polynomials in $x$ and $y$ over a field $K$. The common zeros of $x^2$ and $xy$ are the points of the line $x = 0$, no more. But $x$ itself does not lie in $I$. What do the polynomials in $I$ know, apart from being $0$ on the line? (By this we mean that $f(0, y)$ is the polynomial $0$, so that $f$ is a multiple of $x$. If $K$ is finite, this says more than that all values on the line are $0$.)

:::pause
Let $f$ be a multiple of $x$, say $f = xg$. When does it lie in $I$?
+++
$x^2$ and $xy$ generate $x$ times everything without a constant term. So $f$ lies in $I$ exactly if $g$ has no constant term, that is, if $g$ is $0$ at the origin. This means that $f$ has no term $cx$.
:::

So $I$ sees the line, and [at the origin a little more][^thick]: whether $f$ begins to grow there *off* the line. For any field, [this is a statement about terms][^grow]. One can write this as

[^grow]: To leave the origin in the direction $(1, -c)$ means to put $x = t$ and $y = -ct$. That $f$ does not begin to grow means that $f(t, -ct)$ has no term with $t$ to the first power.

[^thick]: ![thick]
  The line, and at the origin one direction that leads away from it. A polynomial in $I$ is $0$ on the line, and it does not grow at first if one leaves the origin along the arrow.

$$I = (x) \cap (x^2, y) .$$

The ideal $(x^2, y)$ asks that $f$ is $0$ at the origin and does not begin to grow in the direction of $x$. But any other direction that leaves the line would do as well. For we know already that $f$ does not grow along the line. Turn the arrow, and see.

::live ring-noether/thick-point

So $I = (x) \cap (x^2, y + cx)$ for every $c$ in $K$. The component $(x)$ is always there. The radical $(x, y)$ of the other component is always the same. But [the component itself is not determined][^minimal]. The ideal $I$ has the same zeros as its radical $(x)$, the points of the line. But at the origin it asks for more than lying in $(x)$. Such a point may be called *thick*. *One sees where the thick point is, and not in which direction it is thick.*

[^minimal]: These are minimal decompositions. Let $Q_c = (x^2, y + cx)$. Modulo $Q_c$ one has $y = -cx$, and the elements $\alpha + \beta x$ with $x^2 = 0$ are left. Each has an inverse or the square $0$. So $Q_c$ is primary, with the radical $(x, y)$. The ideal $(x)$ is prime. $x$ does not lie in $Q_c$, and $y + cx$ does not lie in $(x)$, so neither component contains the other. And $y + cx$ lies in $Q_c$, but not in $Q_{c'}$ if $c' \ne c$. (The last problem has the details.)

::drills components

## A power that is not a block

Every power of a prime number gives a primary ideal. For prime ideals this breaks down as well.

:::atom ring.climb.false-prime-power | Is a power of a prime ideal primary?
Let $P$ be a prime ideal in a commutative Noetherian ring. Then $P^2$ is primary.
:::

This is false. Take the surface $xy = z^2$ in space. [It is a cone][^cone], and the line $x = z = 0$ lies on it. Let $R$ be the ring $K[x, y, z]$ with a field $K$, in which one puts $xy - z^2$ equal to $0$. It is Noetherian, like [every such ring](/read/dev.ring.noether.parts.more-than-the-whole). The zeros of the ideal $P = (x, z)$ of $R$ on the cone are the points of this line. It is prime, since modulo $P$ the polynomials in $y$ are left.

[^cone]: ![cone]
  The cone $xy = z^2$ with one of its lines.

:::pause
Find a product that lies in $P^2$ and shows that $P^2$ is not primary.
+++
$z^2$ lies in $P^2$, and $z^2 = xy$. But $x$ does not lie in $P^2$, since all elements of $P^2$ come from polynomials without terms of degree $1$, and so does the relation $xy - z^2$. And no power of $y$ lies in $P^2$, not even in $P$, since modulo $P$ the polynomials in $y$ are left, and there no power of $y$ is $0$.
:::

It is the tip that does it. For $P^2$ is generated by $x^2$, $xz$ and $z^2 = xy$, so it consists of the multiples of $x$ by elements of $(x, y, z)$. So modulo $P^2$ the element $x$ is not $0$, and it is killed by all of $(x, y, z)$, the ideal of the tip. On the line, away from the tip, $y$ is not $0$. If one may divide by $y$, then $x = \frac{z^2}y$, and [there the square is primary][^away]. Also the number of generators differs. Away from the tip $z$ alone generates the ideal of the line. At the tip [one generator is not enough][^two], even if one may divide by everything that is not $0$ there.

[^away]: The ring is then $K[y, y^{-1}, z]$, and $P$ is generated by the prime element $z$. Let $ab$ be a multiple of $z^2$, and let no power of $b$ be one. Then $b$ is no multiple of $z$. So $a = za'$, and $a'b$ is a multiple of $z$. So $a'$ is one, and $a$ is a multiple of $z^2$.

[^two]: Suppose that $x = au$ and $z = bu$ with one $u$ in the ideal of the line, where fractions with denominators other than $0$ at the origin are allowed. Like all elements of this ideal, $u$ begins with terms $\alpha x + \beta z$. This makes sense, since the relation $xy - z^2$ has only terms of degree $2$. So $x$ and $z$ would begin with multiples of the same $\alpha x + \beta z$, which is impossible.

:::write whole-proof proof | What cannot be split, with nothing in front of you
Let $R$ be a commutative Noetherian ring in which $0$ is not the intersection of two ideals other than $0$. Let $ab = 0$ and $a \ne 0$. Prove that $b^n = 0$ for some $n \ge 1$.
+++ hint
Look at the elements that $b$, $b^2$, $b^3$ and so on kill.
+++ hint
Show that $(a) \cap (b^n) = 0$ for some $n$.
+++
For $n \ge 1$ let $A_n$ be the ideal of all $c$ with $cb^n = 0$. Then $A_1 \subseteq A_2 \subseteq \cdots$. As $R$ is Noetherian, $A_n = A_{n+1}$ for some $n$.

Let $y$ lie in $(a)$ and in $(b^n)$. From $y = ra$ we get $yb = rab = 0$. From $y = db^n$ we get $db^{n+1} = yb = 0$. So $d$ lies in $A_{n+1} = A_n$, and $y = db^n = 0$. Hence $(a) \cap (b^n) = 0$. As $(a) \ne 0$, the assumption on $R$ gives $(b^n) = 0$.
:::

:::recall guess
These were the ideals that you would accept as blocks:
:::

Hold your kind against two examples. Does it admit $(4, X)$? And does it keep out $(xy)$ in $K[x, y]$, which is the intersection of $(x)$ and $(y)$?

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a Noetherian ring every ideal other than the whole ring is a finite intersection of primary ideals. Modulo each of these primary ideals, whatever kills something other than $0$ has a power that is $0$.
- In a Noetherian ring an ideal other than the whole ring that cannot be split is primary. The reason is that the elements killed by $b$, $b^2$, $b^3$ and so on cannot go on growing.
- All minimal decompositions of an ideal have the same radicals, which are prime ideals, and the same components for those radicals that contain no other.
- The remaining components are embedded: their zeros lie within those of others. They need not be determined, as $(x^2, xy)$ shows.
- A primary ideal need not be a power of a prime ideal, and a power of a prime ideal need not be primary.
:::

## Problems

In part (d) of the first problem the points are the prime ideals $P$ that contain $I$, and an element is zero at the point $P$ if it lies in $P$. Compare this with being zero modulo a component.

::problem x.ring.climb.hidden-point

:::write maximal-radical proof | When the radical is maximal
Let $Q$ be an ideal of a commutative ring $R$, and let the elements that have a power in $Q$ form a maximal ideal $M$. Show that $Q$ is primary. Conclude that all powers $M^n$ with $n \ge 1$ of a maximal ideal are primary.
+++ hint
If $b$ does not lie in $M$, then $1 = rb + m$ with $m$ in $M$.
+++
$Q$ is not the whole ring, since otherwise all elements would have a power in $Q$, and $M$ would be $R$. Let $ab$ lie in $Q$, and let no power of $b$ lie in $Q$. Then $b$ is not in $M$. As $M$ is maximal, $1 = rb + m$ with $r$ in $R$ and $m$ in $M$. A power $m^k$ lies in $Q$. Then $1 = (rb + m)^k = sb + m^k$ for some $s$ in $R$, since all other terms contain $b$. So $a = sab + am^k$ lies in $Q$.

The elements with a power in $M^n$ are those of $M$. For $m$ in $M$ has $m^n$ in $M^n$, and if a power of $b$ lies in $M^n \subseteq M$, then $b$ lies in $M$, because $M$ is prime. So $M^n$ is primary.
:::

:::write many-thick-points proof | Every direction but one
Let $K$ be a field, $c$ in $K$, and $Q_c = (x^2, y + cx)$ in $K[x, y]$.

(a) Show that $f$ lies in $Q_c$ if and only if $f$ has the constant term $0$ and its terms $\alpha x + \beta y$ of degree $1$ satisfy $\alpha = c\beta$.

(b) Conclude that $(x) \cap Q_c = (x^2, xy)$, and that the $Q_c$ with different $c$ are different.
+++ hint
Modulo $Q_c$ one can replace $y$ by $-cx$, and $x^2$ by $0$.
+++
(a) Calculate modulo $Q_c$. There $y = -cx$ and $x^2 = 0$, hence $xy = -cx^2 = 0$ and $y^2 = c^2x^2 = 0$. So a polynomial with the constant term $\gamma$ and the terms $\alpha x + \beta y$ is equal to $\gamma + (\alpha - c\beta)x$. If $\gamma = 0$ and $\alpha = c\beta$, it lies in $Q_c$. Conversely the generators $x^2$ and $y + cx$ satisfy the two conditions. Sums of elements that satisfy them do too, and so do products with any polynomial $g$: only the constant term of $g$ changes the terms of degree $1$, and it multiplies both $\alpha$ and $\beta$.

(b) A multiple of $x$ has the constant term $0$ and $\beta = 0$. So it lies in $Q_c$ exactly if $\alpha = 0$. A multiple $xg$ of $x$ with $\alpha = 0$ has a $g$ without a constant term, so it lies in $(x^2, xy)$, and conversely. If $c \ne c'$, then $y + cx$ lies in $Q_c$ and not in $Q_{c'}$, by (a).
:::
