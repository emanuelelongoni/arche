---
id: dev.mod.lost.solutions.four-on-the-circle
title: Which equations have more solutions after dividing out than before?
status: draft
commission: the reading "what-exact-sequence-say" of the inquiry "exact" in docs/proposals/levels/designs/exact.yaml
mathematics: dev.mod.lost.solutions.four-on-the-circle/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Solve $4x = 0$. Among the whole numbers there is one solution, and among the fractions there is one.

Now count fractions modulo $1$, as on a clock whose hand comes back after one whole turn. The elements are the fractions, but two of them count as equal if they differ by a whole number. There $4x = 0$ has [four solutions][^three],

$$0, \quad \tfrac14, \quad \tfrac12, \quad \tfrac34 .$$

This group is the quotient $\mathbb{Q}/\mathbb{Z}$. Both $\mathbb{Q}$ and $\mathbb{Z}$ have only the solution $0$.

[^three]: ![three]
  The solutions of $4x = 0$ among the whole numbers, among the fractions and among the fractions modulo $1$. No arrow ends in the three hollow points.

:::write guess line
Where do the three others come from? The quotient was made from the fractions, and nothing was added. Try to say it in one sentence.
:::

## A solution that is none

Take the solution $\frac14$ on the circle. There is a fraction over it, $\frac14$ itself. So does $\frac14$ solve the equation among the fractions?

It does not, for $4 \cdot \frac14 = 1$. On the circle $1$ counts as $0$. Above, among the fractions, it does not. We only know that the result is *some whole number*.

Another fraction over the same point is $\frac54$, and $4 \cdot \frac54 = 5$. Whatever fraction we take over $\frac14$, four times it is $1 + 4k$ for a whole number $k$, and this is never $0$. So nothing over $\frac14$ solves the equation. The solution on the circle is new.

::live mod-lost/lift

Let us call the whole number $4 \cdot \frac14 = 1$ the *miss*. It is worth keeping in mind. It depends on the fraction that we choose, but not on much. Its remainder modulo $4$ is always the same.

::drills circle

## Equations are maps

To say what happens in general, we want a single thing in the place of "the solutions of some equations". Let $R$ be a [ring][^ring] and $M$ the module with generators $x_1, \dots, x_n$ and some relations. A linear map from $M$ to a module $A$ [may be prescribed on the generators][^prescribe], as long as the images satisfy the relations. So linear maps $M \to A$ are the same as solutions in $A$ of the equations that the relations write down.

[^ring]: With $1$. If you like, think of the integers. Then a module is an abelian group, and a linear map is a homomorphism.

[^prescribe]: If the $a_i$ in $A$ satisfy the relations between the $x_i$, there is exactly one linear map with $x_i \mapsto a_i$. [More about generators and relations](/read/dev.mod.free.basis.exactly-one-way).

For example, $\mathbb{Z}/4$ has one generator with the relation $4x = 0$. So the homomorphisms $\mathbb{Z}/4 \to A$ correspond to the solutions of $4x = 0$ in $A$.

:::atom mod.lost.solutions | Linear maps are solutions of equations
Let $M$ be a left $R$-module with generators $x_1, \dots, x_n$, and let the rows $(r_{i1}, \dots, r_{in})$ generate all relations between them. For a left $R$-module $A$ let $S(A)$ be the set of all $(a_1, \dots, a_n)$ in $A^n$ with

$$r_{i1}a_1 + \dots + r_{in}a_n = 0 \quad\text{for all } i .$$

(a) $u \mapsto (u(x_1), \dots, u(x_n))$ is a bijection from the set $\operatorname{Hom}(M, A)$ of all linear maps $M \to A$ to $S(A)$, and it respects sums. Both are abelian groups.

(b) A linear map $f : A \to B$ carries solutions in $A$ to solutions in $B$. If $u$ belongs to a solution, then $fu$ belongs to its image under $f$.
:::

:::pause
Which equations belong to $M = \mathbb{Z}/2 \oplus \mathbb{Z}/3$, with one generator from each part? How many homomorphisms are there from $M$ to $\mathbb{Z}/12$?
+++
Two unknowns, $2x = 0$ and $3y = 0$. In $\mathbb{Z}/12$ the first has the solutions $0, 6$ and the second $0, 4, 8$. So there are $2 \cdot 3 = 6$.
:::

## What survives

Let $A$ be a submodule of $B$, and $C = B/A$. More generally let

$$0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$$

be a [short exact sequence][^short]. Then $f$ matches $A$ with the submodule $f(A)$ of $B$, and we say "$A$" for this submodule too, whenever $f$ is injective. Which solutions does one find in the three modules?

[^short]: $f$ is injective, $g$ is surjective, and $g$ sends to $0$ exactly the elements of $f(A)$. [More about exact sequences](/read/dev.mod.sequences.ends.twice-on-four-hours).

- *In a submodule nothing surprising happens.* A solution in $A$ is a solution in $B$ that happens to lie in $A$. Whether an equation holds does not depend on where one reads it.
- *A solution in $B$ that becomes $0$ in $C$ lies in $A$.* For its entries do.
- *A solution in $C$ need not come from a solution in $B$*, as the circle shows.

:::atom mod.exact.hom | Maps from a fixed module
Let $M$ be a module and $0 \to A \xrightarrow{f} B \xrightarrow{g} C$ exact. Then

$$\begin{aligned} 0 &\to \operatorname{Hom}(M, A) \\ &\to \operatorname{Hom}(M, B) \\ &\to \operatorname{Hom}(M, C) \end{aligned}$$

is an exact sequence of abelian groups, where the maps are $u \mapsto fu$ and $v \mapsto gv$.
:::

Of abelian groups, and not of $R$-modules: one may add linear maps, but if $R$ is not commutative, a multiple $m \mapsto r\,u(m)$ of a linear map need not be linear.

There is no $0$ at the right end, even if $g$ is surjective. For $M = \mathbb{Z}/4$ and the sequence $0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0$ one gets $0 \to 0 \to 0 \to \mathbb{Z}/4$.

:::pause
Prove the theorem without equations, for any module $M$. Let $v : M \to B$ be linear with $gv = 0$. Where are its values?
+++
In the kernel of $g$, and this is $f(A)$. As $f$ is injective, for each $m$ there is exactly one $u(m)$ in $A$ with $f(u(m)) = v(m)$. This $u$ is linear, because $f(u(m + m'))$ and $f(u(m) + u(m'))$ are both $v(m + m')$, and in the same way with scalars. So $v = fu$. Conversely $g(fu) = 0$ always. And if $fu = 0$, then $u = 0$, because $f$ is injective.
:::

The proof has one idea. *A map that becomes zero on the right has its values in the kernel, and the kernel is $f(A)$, a copy of $A$.*

::drills survive

## The other way round

Now fix the target. Let $N$ be a module, and look at the linear maps from $A$, from $B$ and from $C$ *to* $N$. The arrows turn round, since a map $B \to N$ gives one on $A$ by first applying $f$ (if $f$ is injective, this is the restriction to the copy of $A$), and a map $C \to N$ gives one on $B$ by first applying $g$.

:::atom mod.exact.hom | Maps to a fixed module
Let $N$ be a module and $A \xrightarrow{f} B \xrightarrow{g} C \to 0$ exact. Then

$$\begin{aligned} 0 &\to \operatorname{Hom}(C, N) \\ &\to \operatorname{Hom}(B, N) \\ &\to \operatorname{Hom}(A, N) \end{aligned}$$

is an exact sequence of abelian groups, where the maps are $u \mapsto ug$ and $v \mapsto vf$.
:::

If $C = B/A$, this says that a linear map from $B/A$ is a linear map from $B$ that is $0$ on $A$. That is [how one makes maps on a quotient](/read/dev.mod.first.cyclic.one-element). Again there is no $0$ at the right end. A linear map from $A$ need not extend to $B$.

:::pause
Let $A = 2\mathbb{Z}$ be the even numbers in $B = \mathbb{Z}$. Which homomorphisms $2\mathbb{Z} \to \mathbb{Z}$ extend to all integers? And which homomorphisms $2\mathbb{Z} \to \mathbb{Q}$?
+++
A homomorphism on $2\mathbb{Z}$ is known from its value $c$ at $2$. If $v$ extends it, then $2v(1) = c$. In $\mathbb{Z}$ this is possible only if $c$ is even. And if $c = 2d$, then $v(k) = kd$ extends it, for $v(2k) = 2kd = kc$. So exactly the homomorphisms with an even value at $2$ extend, and "take half", with $2 \mapsto 1$, does not extend. In $\mathbb{Q}$ one can always take $v(1) = \frac c2$.
:::

So this too is an equation, $2x = c$. But now it has a right side that need not be $0$, and the question is whether it has a solution at all.

| | *is kept* | *may be lost* |
|---|---|---|
| maps from $M$ | what lies in the submodule | maps to the quotient that do not lift |
| maps to $N$ | what vanishes on the submodule | maps on the submodule that do not extend |

If the *short* exact sequence $0 \to A \to B \to C \to 0$ [splits][^split], nothing is lost at either end.

[^split]: Let $s : C \to B$ be linear with $gs = 1$. Then $w : M \to C$ lifts to $sw$. Let $r : B \to A$ be linear with $rf = 1$. Then $w : A \to N$ extends to $wr$. For a short exact sequence, if one of the two maps exists, [so does the other](/read/dev.mod.sequences.sections.two-small-clocks).

## Two halves do not make a whole

One might draw a hasty conclusion. Suppose that a construction makes from every module a module and from every linear map a linear map, and that it respects identities, composites and sums. If it keeps injective maps and surjective maps, then nothing can be lost at either end. Must it then keep short exact sequences?

:::pause no
Try the doubles. For an abelian group $A$ let $T(A)$ be the group of all $2a$ with $a$ in $A$, and let homomorphisms act by restriction. Does $T$ keep short exact sequences?
+++
It keeps injective maps, since restrictions of these are injective. It keeps surjective maps, for if $b = f(a)$, then $2b = f(2a)$. But from $0 \to \mathbb{Z} \xrightarrow{2} \mathbb{Z} \to \mathbb{Z}/2 \to 0$ it makes
$$0 \to 2\mathbb{Z} \xrightarrow{2} 2\mathbb{Z} \to 0 \to 0 .$$
The first map reaches only the multiples of $4$, and the second sends everything to $0$. [The hole is in the middle.](/atom/mod.lost.false-ends-enough)
:::

If a construction shall keep short exact sequences, one has to look at all three places.

:::recall guess
The three new solutions come from fractions that are not solutions. They only miss by a whole number. Dividing out makes such a miss invisible.
:::

::drills ends

:::write whole-proof proof | Both halves, from memory
Let $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be a short exact sequence of modules and $M$ a module.

(a) Show that a linear map $v : M \to B$ satisfies $gv = 0$ if and only if $v = fu$ for some linear $u : M \to A$, and that there is then only one $u$.

(b) Show that a linear map $w : B \to M$ satisfies $wf = 0$ if and only if $w = ug$ for some linear $u : C \to M$, and that there is then only one $u$.

(c) Give a short exact sequence of abelian groups and a homomorphism $\mathbb{Z}/3 \to C$ that does not lift to $B$.
+++ hint
In (b), to find $u(c)$, choose some $b$ over $c$. Does the choice matter?
+++
(a) $gfu = 0$ since $gf = 0$. Let $gv = 0$. Then $v(m)$ lies in $\ker g = f(A)$, so $v(m) = f(u(m))$ for exactly one $u(m)$, as $f$ is injective. Because $f$ and $v$ are linear and $f$ is injective, $u$ is linear.

(b) $ugf = 0$. Let $wf = 0$. For $c$ in $C$ choose $b$ with $g(b) = c$ and put $u(c) = w(b)$. If also $g(b') = c$, then $b' - b$ lies in $\ker g = f(A)$, so $w(b') = w(b)$. So $u$ makes sense. It is linear, because sums and multiples of choices are choices. And $ug = w$. There is only one $u$, because $g$ is surjective.

(c) $0 \to \mathbb{Z} \xrightarrow{3} \mathbb{Z} \to \mathbb{Z}/3 \to 0$ and the identity of $\mathbb{Z}/3$. A homomorphism $\mathbb{Z}/3 \to \mathbb{Z}$ is $0$, since $3x = 0$ has only the solution $0$ in $\mathbb{Z}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Linear maps from a module are the solutions of its relations.
- Solutions in a submodule are solutions in the whole module that lie there. Solutions in a quotient may be new.
- To test whether an element of a quotient solves $nx = 0$, take an element $b$ over it. The miss $nb$ has to lie in the submodule. To test whether the solution comes from above, look at the miss up to $n$ times the elements of the submodule: another choice of $b$ may remove it. For several equations one choice has to remove all the misses at once.
- Maps on a quotient are maps on the whole module that vanish on the submodule. Maps on a submodule need not extend.
- That injective and surjective maps are kept does not say that exact sequences are.
:::

## Problems

:::write sources proof | Which solutions come from above?
(a) In the sequence $0 \to \mathbb{Z} \xrightarrow{4} \mathbb{Z} \to \mathbb{Z}/4 \to 0$ solve $6x = 0$ in each of the three groups. Which solutions in $\mathbb{Z}/4$ come from solutions in $\mathbb{Z}$?

(b) Do the same with $2x = 0$ in $0 \to \mathbb{Z}/2 \xrightarrow{2} \mathbb{Z}/4 \to \mathbb{Z}/2 \to 0$. Then find a homomorphism $\mathbb{Z}/2 \to \mathbb{Z}/2$ that cannot be extended along the first map to $\mathbb{Z}/4$.
+++
(a) In $\mathbb{Z}$ only $0$. In $\mathbb{Z}/4$ the equation says $2x = 0$, with the solutions $0$ and $2$. Only $0$ comes from above.

(b) In $\mathbb{Z}/2$ both elements are solutions, and in $\mathbb{Z}/4$ the elements $0$ and $2$. Both go to $0$ in the quotient, so its solution $1$ does not come from above. The identity of $\mathbb{Z}/2$ does not extend. The first map sends $1$ to $2$. If $v$ is a homomorphism on $\mathbb{Z}/4$, then $v(2) = 2v(1) = 0$ in $\mathbb{Z}/2$, and not $1$.
:::

:::write fixed proof | Numbers that a symmetry leaves alone
Let $\sigma$ act on each of three abelian groups as an automorphism, and let $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be exact, with $f\sigma = \sigma f$ and $g\sigma = \sigma g$. Write $X^\sigma$ for the elements of $X$ that $\sigma$ leaves alone.

(a) Show that $0 \to A^\sigma \to B^\sigma \to C^\sigma$ is exact.

(b) Let $B$ and $C$ both be the group of the complex numbers other than $0$ with multiplication, $g(z) = z^2$, and let $\sigma$ be complex conjugation. What is $A$? Which elements of $C^\sigma$ do not come from $B^\sigma$?
+++ hint
In (a), if $f(a)$ is left alone, compare $f(\sigma(a))$ with $f(a)$.
+++
(a) The maps carry elements that $\sigma$ leaves alone to such elements. The restriction of $f$ is injective, and $gf = 0$. Let $b$ in $B^\sigma$ go to $0$. Then $b = f(a)$ for some $a$ in $A$, and $f(\sigma(a)) = \sigma(f(a)) = \sigma(b) = b = f(a)$. As $f$ is injective, $\sigma(a) = a$.

(b) $A$ consists of the $z$ with $z^2 = 1$, that is, $1$ and $-1$. Conjugation leaves the real numbers alone. The squares of the real numbers other than $0$ are the positive ones. So the negative numbers do not come from $B^\sigma$. For example $-1 = i^2$, but conjugation sends $i$ to $-i$. The miss $\frac{\sigma(i)}i = -1$ lies in $A$.
:::

:::write only-integers proof | Which equations have new solutions?
Let $n \ge 1$. In the sequence $0 \to m\mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/m \to 0$ with $m \ge 1$, how many solutions has $nx = 0$ in the quotient? For which $m$ and $n$ are there no new ones? And for which $n \ge 1$ has $nx = 0$ a new solution in $\mathbb{Q}/\mathbb{Z}$?
+++
In $\mathbb{Z}/m$ the equation $nx = 0$ says that $m$ divides $nx$. With $d = \gcd(m, n)$ this holds exactly if $\frac md$ divides $x$, so there are $d$ solutions. In $\mathbb{Z}$ there is only $0$. So there are no new ones exactly if $m$ and $n$ have no common factor larger than $1$.

In $\mathbb{Q}/\mathbb{Z}$ the solutions are $0, \frac1n, \dots, \frac{n-1}n$. So for every $n \ge 2$ there are new ones.
:::
