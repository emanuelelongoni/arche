---
id: dev.ring.near.checking.bring-a-solution
title: What may be checked near each point?
status: draft
commission: the reading "which-properties-can-checked-at" of the inquiry "local" in docs/proposals/levels/designs/local.yaml (issue 1632)
mathematics: dev.ring.near.checking.bring-a-solution/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take all fractions whose denominator in lowest terms is not divisible by the square of a prime number. So $\frac56$ is one of them, and $\frac7{30}$, but not $\frac14$ and not $\frac5{18}$. Sums stay of this kind. For example $\frac12 + \frac13 = \frac56$ and $\frac12 + \frac12 = 1$. So these fractions form a group under addition, and we call it $M$.

Now let somebody care only about the prime number $5$. This person may divide by every whole number that $5$ does not divide. Then the one element $\frac15$ is enough to make all of $M$. For example

$$\frac56 = \frac{25}6 \cdot \frac15 , \qquad \frac23 = \frac{10}3 \cdot \frac15 .$$

Another person cares only about $7$. For that person $\frac17$ is enough. And so it goes for every prime number.

:::write guess line
The group of integers is made from one element, too. Near every prime number $M$ looks like the integers. Is $M$ the group of integers in disguise, that is, is it isomorphic to $\mathbb{Z}$? Guess.
:::

## Near a point

Let $R$ be a commutative ring and $P$ a prime ideal. We know how to look at the ring [near $P$][^near]: every element outside $P$ may be a denominator. In the same way we can look at an $R$-module $M$. Its elements become numerators.

[^near]: This gives the ring $R_P$ of all fractions $\frac as$ with $s$ outside $P$. It has only one maximal ideal. For $R = \mathbb{Z}$ and the multiples of $5$ the ring $R_P$ consists of the fractions whose denominator in lowest terms is not divisible by $5$. [What is left if one looks only near a prime ideal?](/read/dev.ring.points.near.around-a-prime)

:::atom ring.comm.fractions | Modules of fractions
Let $M$ be a module over a commutative ring $R$, and let $S$ be a set of elements of $R$ that contains $1$ and all products of its elements. The module $S^{-1}M$ consists of the fractions $\frac xs$ with $x$ in $M$ and $s$ in $S$. Here $\frac xs = \frac yt$ if $u(tx - sy) = 0$ for some $u$ in $S$. Fractions are added as usual and multiplied by fractions $\frac as$ with $a$ in $R$ and $s$ in $S$.

If $S$ consists of the elements outside a prime ideal $P$, one writes $M_P$.
:::

:::aloud
$S^{-1}M$ | S inverse M
$M_P$ | M localised at P, or M near P
$\frac xs$ | x over s
:::

So an element $x$ of $M$ becomes $0$ near $P$ exactly if $ux = 0$ for some $u$ outside $P$. This is the whole difference between $M$ and what one sees of it: *near $P$ an element disappears if something outside $P$ kills it.*

:::pause
Take $M = \mathbb{Z}/12$, the hours of the clock, as a module over $\mathbb{Z}$. Which hours disappear near the prime number $2$? What is left? And near $3$, near $5$, and near $\lbrace 0 \rbrace$, where every number other than $0$ may be a denominator?
+++
Near $2$ all odd numbers may be denominators. An hour $x$ disappears if an odd number $u$ gives $ux = 0$. These are the multiples of $4$, killed by $3$. The denominators add nothing new, since every odd number has an inverse modulo $4$. So $\mathbb{Z}/4$ is left.

Near $3$ the number $4$ kills all multiples of $3$, and $\mathbb{Z}/3$ is left. Near $5$ the number $12$ is allowed, and it kills everything. Near $\lbrace 0 \rbrace$ it is allowed too, and again nothing is left.
:::

Now back to the group $M$ of the beginning. No whole number other than $0$ kills one of its elements other than $0$. So near a prime number $p$ nothing disappears, and we may calculate with rational numbers. The number $\frac1p$ is in $M$, and $p$ divides the denominator of an element of $M$ at most once. So near $p$ the elements of $M$ are exactly the multiples of $\frac1p$ by fractions without $p$ in the denominator. [Near every prime number $M$ looks like the integers][^copies].

[^copies]: ![copies]
  Over each prime number $p$ stands what one sees of $M$ near $p$. There one element, the dark one, makes all others. But it is another one each time.

Is it a disguise? Suppose that one element $g$ makes all of $M$, now with whole numbers only. Or let even finitely many elements do it together. They have a common denominator $b$, and so has every sum of their multiples. Take a prime number $q$ that does not divide $b$. Then $\frac1q$ is in $M$, but it is not among those sums.

:::recall guess
So $M$ is not isomorphic to $\mathbb{Z}$. It is not even made from finitely many elements. And near every prime number one cannot tell the two apart.
:::

::drills hours

::live ring-near/near-clock

## Who does the work?

So something can be true near every point and still be false. But [we have seen][^zero] that something else can be checked in this way: if an element is $0$ near every maximal ideal, then it is $0$. What is the difference?

[^zero]: For elements of the ring, but the same argument works for an element $x$ of a module. All $r$ with $rx = 0$ form an ideal. Near each maximal ideal $P$ some $r$ outside $P$ is among them. So the ideal lies in no maximal ideal, and it is the whole ring. Then $1 \cdot x = 0$.

Let us look at how the good case works, on a slightly larger question. Let $N$ be a submodule of $M$ and $x$ an element of $M$. Near every maximal ideal $x$ lies in $N$. Is $x$ in $N$?

:::pause
Say in words what "$\frac x1$ is in $N_P$" means for $x$ itself. Then collect all numbers that do the work.
+++
There are $y$ in $N$ and $s$ outside $P$ with $\frac x1 = \frac ys$. So $u(sx - y) = 0$ for some $u$ outside $P$. Then $us$ is outside $P$, and $us \cdot x = uy$ is in $N$.

So a number $r$ does the work if $rx$ is in $N$. These $r$ form an ideal. For every maximal ideal $P$ there is one outside $P$. So the ideal lies in no maximal ideal, and [it contains $1$][^above]. The number $1$ does the work, and $x$ is in $N$.
:::

[^above]: Every ideal of a commutative ring other than the ring itself [lies in a maximal ideal](/atom/ring.maximal.above).

For $N = 0$ this is the statement about zero. If we apply it to all elements of a submodule, we can check an inclusion, and with two inclusions an equality:

:::atom ring.comm.local-zero | What can be seen near the points
Let $M$ be a module over a commutative ring $R$.

An element of $M$ is $0$ if and only if it is $0$ near every maximal ideal. Two submodules of $M$ are equal if and only if they are equal near every maximal ideal.

A linear map $f : M \to N$ is injective if and only if it is so near every maximal ideal. The same is true of "surjective".
:::

::live ring-near/who-works

In each case somebody gives us *the things that are to be compared*. An element, two submodules, a map. For each maximal ideal $P$ a number outside $P$ does the work, and the numbers can be collected.

:::pause
Try the same for the false statement. Near every maximal ideal $P$ the modules $M_P$ and $N_P$ are isomorphic. Which $r$ do the work?
+++
There is nothing to ask of $r$. Each point brings its own isomorphism, and no common map is given that one could test. For the group of the beginning, multiplication by $\frac1p$ is an isomorphism from the integers near $p$ to $M$ near $p$. It sends $1$ to $\frac1p$. A single map from $\mathbb{Z}$ to $M$ would have to send $1$ to $\frac12$ and to $\frac13$.
:::

If a map $f : M \to N$ is given, and *this* map is an isomorphism near every maximal ideal, then it is one. *What is given can be checked near each point. But if something exists near each point, it need not exist altogether.*

## Kernels and images

We have not yet said why the last lines of the theorem are true. For this we must know that kernels and images do not change their nature near a point. A map $f : M \to N$ gives a map $f_P : M_P \to N_P$ with $\frac xs \mapsto \frac{f(x)}s$. Is the kernel of $f_P$ what one sees of the kernel of $f$?

Let us ask this for two maps in a row, $A \xrightarrow{f} B \xrightarrow{g} C$. They are *exact* if [the kernel of $g$ is the image of $f$][^exact]. In other words, $g$ kills exactly what comes from $A$.

[^exact]: For $A = 0$ this says that $g$ is injective, and for $C = 0$ that $f$ is surjective. [What does it mean that an arrow kills exactly what arrives?](/read/dev.mod.sequences.ends.twice-on-four-hours)

:::pause
Let the two maps be exact, and let $\frac bs$ be a fraction with $\frac{g(b)}s = 0$. Find a fraction of $A$ from which $\frac bs$ comes.
+++
That $\frac{g(b)}s = 0$ means that $u \cdot g(b) = 0$ for some allowed $u$. We cannot conclude that $g(b) = 0$. But $g(ub) = 0$. So $ub = f(a)$ for some $a$ in $A$. And $\frac bs = \frac{ub}{us} = \frac{f(a)}{us}$, which comes from $\frac a{us}$.
:::

The number $u$ was in the way, and we have [put it into the denominator][^absorb]. This small trick is all one needs. In the other direction there is nothing to do, because $g(f(a)) = 0$ gives $\frac{g(f(a))}s = 0$.

[^absorb]: ![absorb]
  Above, $b$ need not come from $A$. But $ub$ does. Below one divides by $us$ in place of $s$, and $\frac bs$ comes from $A$ after all.

:::atom ring.comm.fractions-exact | Fractions keep exact sequences exact
Let $A \to B \to C$ be linear maps of modules over a commutative ring $R$, with the image of the first equal to the kernel of the second. Then the same is true of $S^{-1}A \to S^{-1}B \to S^{-1}C$, for every set $S$ of denominators.
:::

So near $P$ the kernel of $f_P$ is what one sees of the kernel of $f$, and the same holds for the image. [Now the theorem on submodules does the rest][^both]: a map is injective if its kernel is equal to $0$, and surjective if its image is equal to $N$. These are equalities of submodules. And with the image of one map and the kernel of the next we get at once:

[^both]: The kernel $K$ gives the exact maps $0 \to K \to M \to N$. After passing to fractions they say that $K_P$ is the kernel of $f_P$. For the image $f(M)$ take the maps $M \to f(M) \to 0$ and $0 \to f(M) \to N$.

:::atom ring.near.exact | Exactness can be checked near each point
Let $f : A \to B$ and $g : B \to C$ be linear maps of modules over a commutative ring $R$. The image of $f$ is the kernel of $g$ if and only if this is so near every maximal ideal of $R$.
:::

::drills checks

## A fraction that is no fraction

Here is a use of it that needs no modules. Let $R$ be a domain, a commutative ring with $1 \ne 0$ in which a product is $0$ only if a factor is. Let $x$ be an element of its field of fractions. Suppose that for every maximal ideal $P$ one can write $x$ with a denominator outside $P$. It may be another denominator each time.

:::pause
Show that $x$ is in $R$.
+++
A number $r$ of $R$ does the work if $rx$ is in $R$. These $r$ form an ideal, and for each $P$ there is one outside $P$, a denominator of $x$. So $1$ is among them.
:::

:::atom ring.near.intersection | A domain is the intersection of its local rings
Let $R$ be a domain. An element of its field of fractions lies in $R$ if and only if it lies in $R_P$ for every maximal ideal $P$ of $R$.
:::

For the integers this is clear from lowest terms, where one denominator divides all the others. But it holds in every domain, also where [there is no such denominator][^closed].

[^closed]: Take the ring of the numbers $a + b\sqrt{-5}$ with integers $a$ and $b$, and the fraction $\frac{1 + \sqrt{-5}}2 = \frac3{1 - \sqrt{-5}}$. The norm $a^2 + 5b^2$ of a denominator that divides both $2$ and $1 - \sqrt{-5}$ divides $4$ and $6$. It is not $2$, so it is $1$. Then the denominator is $1$ or $-1$, but the fraction is not in the ring. For readers who know integral elements: the theorem also shows that [being integrally closed can be checked near each point](/atom/ring.near.intersection).

## One more thing that fails

The group $M$ has shown two failures at once. Near every prime number it is isomorphic to $\mathbb{Z}$, and near every prime number one element is enough, and neither is true of $M$ itself. Is this because $M$ is a strange module? Let us look at a ring.

Take all infinite sequences of zeros and ones, and calculate in each place modulo $2$. This is a commutative ring $B$. Each of its elements satisfies $x \cdot x = x$, because $0$ and $1$ do.

:::pause
Let $P$ be a prime ideal of $B$. Show that near $P$ every element is $0$ or $1$.
+++
We have $x(1 - x) = 0$, and this is in $P$. So $x$ or $1 - x$ is in $P$, but not both, since their sum is $1$. If $x$ is outside $P$, it may be a denominator, and it kills $1 - x$. So near $P$ we have $1 - x = 0$. If $1 - x$ is outside $P$, then near $P$ we have $x = 0$.
:::

So near each point this ring has only two elements, and its only ideals there are $0$ and everything. A ring can hardly be simpler. In particular every ideal is made from one element near each point. But look at the sequences that have only finitely many ones. They form an ideal $I$ of $B$.

:::pause
Why is $I$ not made from finitely many of its elements?
+++
Finitely many elements of $I$ have only finitely many ones together. After some place they are all $0$, and so are all sums of their multiples. But $I$ contains a sequence with a single one that stands later.
:::

So [one cannot check near each point that the ideals of a ring are made from finitely many elements][^noether]. Again each point brings its own generators, and nothing holds them together.

[^noether]: Rings in which every ideal is generated by finitely many elements are called *Noetherian*. A ring can be so near each maximal ideal and [fail to be so itself](/atom/ring.near.false-noetherian).

::drills whole

:::write whole-proof proof | Surjective, from memory
Let $f : M \to N$ be a linear map of modules over a commutative ring $R$. Suppose that for every maximal ideal $P$ the map $f_P : M_P \to N_P$, $\frac xs \mapsto \frac{f(x)}s$, is surjective. Prove that $f$ is surjective. You may use that every ideal other than $R$ lies in a maximal ideal, and that maximal ideals are prime.
+++ hint
Fix $y$ in $N$. Which $r$ in $R$ do the work?
+++ hint
What does $\frac y1 = \frac{f(x)}s$ mean?
+++
Let $y$ be in $N$, and let $I$ be the set of all $r$ in $R$ for which $ry$ is in $f(M)$. As $f(M)$ is a submodule, $I$ is an ideal.

Let $P$ be a maximal ideal. As $f_P$ is surjective, there are $x$ in $M$ and $s$ outside $P$ with $\frac y1 = \frac{f(x)}s$. So $u(sy - f(x)) = 0$ for some $u$ outside $P$. Then $us \cdot y = f(ux)$, and $us$ is in $I$. As $P$ is prime, $us$ is outside $P$. So $I$ does not lie in $P$.

So $I$ lies in no maximal ideal, and $I = R$. In particular $1$ is in $I$, and $y$ is in $f(M)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Near a prime ideal $P$ an element of a module disappears if something outside $P$ kills it.
- To check near each point, collect all numbers that do the work. If they form an ideal, and for each maximal ideal one of them lies outside it, then $1$ does the work.
- So one can check equalities, inclusions and exactness between things that are given. That something exists, such as an isomorphism or a finite set of generators, need not follow from what one sees near each point.
- If an equation holds only after multiplication by an allowed denominator, put this factor into the denominator.
:::

## Problems

:::write two-solutions proof | Bring a solution
Somebody asks for whole numbers that solve a system of linear equations $Ax = b$. The table $A$ and the column $b$ consist of whole numbers. You bring a solution in fractions, and all your denominators are powers of $2$. I bring another one, and all my denominators are powers of $3$.

(a) Let your solution be $x = \left(\frac14, 0\right)$ and mine $x = \left(0, \frac29\right)$, for the single equation $8x_1 + 9x_2 = 2$. Make a solution in whole numbers out of the two. Where on the line through your point and my point does it lie?

(b) Show that two such solutions can always be combined to one in whole numbers.

(c) Now suppose only that for every prime number $p$ there is a solution in fractions whose denominators $p$ does not divide. Show that there is a solution in whole numbers.

(d) The equation $x^2 + 11y^2 = 3$ has the solutions $\left(\frac12, \frac12\right)$ and $\left(\frac43, \frac13\right)$. Has it a solution in whole numbers? What is different?
+++ hint
If $Ax = b$ and $Ay = b$, for which numbers $\lambda$ and $\mu$ is $A(\lambda x + \mu y) = b$?
+++ hint
In (b), choose whole numbers $\lambda$ and $\mu$ such that $\lambda x$ and $\mu y$ are whole.
+++
(a) We have $9 - 8 = 1$. Take $9$ times my solution and $-8$ times yours. This gives $(0, 2) - (2, 0) = (-2, 2)$, and indeed $-16 + 18 = 2$. The point lies on the line through the two points, on the side of mine. Its place is an [average in which one weight is negative](/read/dev.grp.actions.torsor.points-without-origin).

(b) Let $x$ and $y$ be the solutions. If $\lambda + \mu = 1$, then $A(\lambda x + \mu y) = \lambda b + \mu b = b$. There are $k$ and $l$ such that $2^kx$ and $3^ly$ are whole. As $2^k$ and $3^l$ have no common prime divisor, there are integers $c$ and $d$ with $c \cdot 2^k + d \cdot 3^l = 1$. Take $\lambda = c \cdot 2^k$ and $\mu = d \cdot 3^l$.

(c) A whole number $r$ does the work if $Az = rb$ has a solution $z$ in whole numbers. These $r$ form an ideal. For each $p$ take a solution $x$ without $p$ in the denominators, and let $r$ be the product of its denominators. Then $p$ does not divide $r$, and $z = rx$ is whole with $Az = rb$. So the ideal lies in no maximal ideal of $\mathbb{Z}$, and it contains $1$. In the words of this page, $b$ lies in the image of $A$ near every prime number, so it lies in the image.

(d) No. If $y = 0$, then $x^2 = 3$, and otherwise $x^2 + 11y^2 \ge 11$. For every prime number one of the two solutions has denominators that it does not divide. But the equation is not linear. The point halfway between the two solutions is $\left(\frac{11}{12}, \frac5{12}\right)$, and there $x^2 + 11y^2$ is $\frac{11}4$. And the numbers that do the work do not form an ideal. As in (c), let $r$ do the work if $x^2 + 11y^2 = 3r$ has a solution in whole numbers. Then $4$ and $9$ do, since $1 + 11 = 12$ and $16 + 11 = 27$. But $9 - 2 \cdot 4 = 1$ does not.
:::

::problem x.ring.near.true-or-false
