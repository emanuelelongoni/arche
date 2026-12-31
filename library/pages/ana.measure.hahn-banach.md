---
id: ana.measure.hahn-banach
status: draft
reading:
  - id: dev.ana.measure.hahn-banach.price-of-a-pear
    says: How the price of a pear leads to the theorem, and how much freedom one has at each step.
  - id: dev.ana.duality.distance.cart-in-one-second
    says: What a measurement that is blind on a subspace proves about distances.
  - id: dev.ana.duality.banach-limit.never-settles
    says: A limit for every bounded sequence, with another bound than a norm.
  - id: dev.ana.duality.separation.last-entry
    says: The same theorem as a wall between two convex sets.
says: |-
  Let $V$ be a real vector space and $p : V \to \mathbb R$ a function with $p(x + y) \le p(x) + p(y)$ for all $x, y$ and $p(tx) = t\,p(x)$ for $t \ge 0$. Let $U$ be a subspace and $f : U \to \mathbb R$ linear with $f(x) \le p(x)$ for $x \in U$.

  Then there is a linear $F : V \to \mathbb R$ with $F = f$ on $U$ and $F(x) \le p(x)$ for all $x \in V$.
  **What is honest on a part can be continued honestly to the whole.**

  In particular for every vector $x \ne 0$ of a real normed space there is a linear $F$ with $|F(y)| \le \|y\|$ for all $y$ and $F(x) = \|x\|$.
needs: 'For spaces that no sequence of vectors reaches, the proof uses [Zorn’s lemma](/atom/grp.order.zorn).'
techniques:
  - name: Choose the bound that says what you want
    says: 'The function $p$ need not be a norm. With $p(x) = \sup x$ the extension takes no negative value on a function without negative values. With $p = \limsup$ it continues the limit.'
  - name: Begin with almost nothing
    says: 'Take for $U$ a line, or $\{0\}$. On the line through $x$ put $f(tx) = t\,p(x)$. This gives an $F \le p$ that reaches the bound at $x$.'
  - name: Turn an estimate into a measurement
    says: 'To show that $x$ keeps a distance from a subspace, look for an $F$ that is $0$ on the subspace and not at $x$. The theorem says that one will always find it.'
  - name: One new vector at a time
    says: 'If something has to be extended to a whole space, extend it by one dimension with all bounds kept. Then use Zorn’s lemma, or a dense sequence and a limit.'
neighbours:
  same:
    items:
      - atom: ana.duality.separation
        name: Walls between convex sets
        says: 'The picture of the theorem. The set where $F = 1$ is a wall that does not enter the convex set where $p < 1$.'
  stronger:
    items:
      - atom: ana.duality.freedom
        name: How much freedom there is
        says: 'Which values $F(v)$ are possible? Exactly those in a closed interval, and it can be calculated from $f$ and $p$.'
  weaker:
    items:
      - atom: ana.operators.dual-norm
        name: Measurements see the whole length
        says: 'The case of a norm and a line: some $f$ with $\|f\| = 1$ shows $\|x\|$ at $x$.'
  elsewhere:
    items:
      - atom: ana.duality.distance
        name: The distance is a largest measurement
        how: used there
        says: 'How far is $x$ from a subspace? As far as a measurement of norm $1$ that is blind on the subspace can show.'
      - atom: ana.duality.banach-limit
        name: Banach limits
        how: used there
        says: 'A limit for every bounded sequence, one that does not notice shifts.'
      - atom: geo.convex.helly
        name: Helly’s theorem
        how: the same step
        says: 'For intervals on the line it is this: if every left end is at most every right end, there is a common point. The one-step extension uses just that.'
  confused:
    items:
      - name: The extension is unique
        says: 'Mostly it is not. It is unique for a norm that comes from an inner product, if $p$ is $\|f\|$ times this norm.'
      - name: Every bounded map can be extended
        says: 'The theorem is about maps to the numbers. The map from $c_0$ to $c_0$ that changes nothing has no bounded linear extension to all bounded sequences, by a theorem of Phillips.'
      - name: One can write the extension down
        says: 'For a limit of all bounded sequences no formula exists. The theorem says that there is one, and not which.'
---

## One theorem, four bounds

:::note
![turning]
*Where the freedom comes from.* A line on which $F = 1$ must not enter the set $p < 1$. At a corner it can be turned, on a smooth edge it cannot.
:::

The space and the bound can be chosen. Here are four choices on the space of all bounded functions $h$ on a set $S$, or on the bounded sequences.

| $U$ and $f$ | $p$ | what one gets |
| --- | --- | --- |
| the line through $h$, $f(th) = t\sup\lvert h\rvert$ | $\sup\lvert h\rvert$ | a measurement of size $1$ that shows the full length of $h$ |
| $\{0\}$ and $f = 0$ | $\sup h$ | an *average*: it lies between $\inf h$ and $\sup h$ for every $h$ |
| the convergent sequences, $f = \lim$ | $\limsup h$ | a limit for every bounded sequence, between $\liminf$ and $\limsup$ |
| a subspace $U$ with a point $v$ outside, $f(u + tv) = td$ | the norm | a measurement that is blind on $U$. Here $d$ is the distance of $v$ from $U$. |

In the last line $f$ lives on $U + \mathbb Rv$, and one has to check that it is honest: $|t|\,d \le \|u + tv\|$, because $-\frac ut$ is a point of $U$ and is at least $d$ away from $v$.

::drills bounds

## The move it allows

**Assume that a measurement exists that shows what you need.** It has to be honest only on the few vectors that you talk about. The theorem takes care of all others. So one proves statements about vectors with numbers: *two vectors that no measurement tells apart are equal.*

## The proof, line by line

Take a condition away, and say which line falls first.

::bench ana.measure.hahn-banach

:::pause
Line 2 is where the number comes from. Which property of the real numbers does it use?
+++
Every set of numbers with an upper bound has a least one. If only fractions were allowed as values, the theorem would be false. Let $V$ consist of the fractions, let $U = \{0\}$ and $p(x) = \sqrt2\,x$. From $F(x) = cx \le \sqrt2\,x$ for all fractions $x$, positive and negative, follows $c = \sqrt2$, and this is no fraction.
:::

## What it does not say

- *How the extension looks.* Different choices of $c$ in the steps give different extensions.
- *That $F$ is continuous.* This follows only if $p$ is bounded by a multiple of a norm.
- *Anything without a bound.* Without $p$ each linear $f$ has linear extensions, by completing a basis. The art is to stay below $p$.

:::write complex proof | With complex numbers
Let $X$ be a complex normed space, $U$ a complex subspace and $f : U \to \mathbb C$ complex linear with $|f(x)| \le \|x\|$. Show that there is a complex linear $F$ on $X$ with $F = f$ on $U$ and $|F(x)| \le \|x\|$.
+++ hint
How can one get $f(x)$ back from the real part $g(x)$ of $f(x)$? What is the real part of $f(ix)$?
+++
Let $g$ be the real part of $f$. Since $f(ix) = if(x)$ has the real part $-\operatorname{Im}f(x)$, we have $f(x) = g(x) - ig(ix)$. Extend the real linear $g$ to a real linear $G \le \|\cdot\|$ on $X$, and put $F(x) = G(x) - iG(ix)$. Then $F = f$ on $U$. $F$ is real linear, and $F(ix) = G(ix) - iG(-x) = G(ix) + iG(x) = iF(x)$. So $F$ is complex linear.

For the bound let $F(x) = re^{i\alpha}$ with $r = |F(x)|$. Then $r = F(e^{-i\alpha}x)$ is real, so it is $G(e^{-i\alpha}x) \le \|e^{-i\alpha}x\| = \|x\|$.
:::

::drills limits

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write length proof | A length for every set
Show that there is a rule that gives a number $\mu(A) \ge 0$ to *every* subset $A$ of $[0, 1]$, such that $\mu(A \cup B) = \mu(A) + \mu(B)$ for disjoint $A$ and $B$, and such that $\mu(A)$ is the length for all sets that have a length in the sense of Lebesgue. Why does this not contradict the fact that there are sets without a Lebesgue measure?
+++ hint
On which functions do you know the integral? Which bound makes the extension non-negative on functions without negative values?
+++
Let $V$ be the space of all bounded functions on $[0, 1]$, $U$ the measurable ones among them, $f(h) = \int_0^1h$ and $p(h) = \sup h$. Then $p(h + k) \le p(h) + p(k)$, $p(th) = tp(h)$ for $t \ge 0$, and $f \le p$. Take the extension $F$ and put $\mu(A) = F(1_A)$, where $1_A$ is $1$ on $A$ and $0$ elsewhere.

For disjoint sets $1_{A \cup B} = 1_A + 1_B$, so $\mu$ is additive. And $F(-1_A) \le \sup(-1_A) \le 0$, so $\mu(A) \ge 0$.

The sum rule is proved only for two sets, and so for finitely many. For a sequence of disjoint sets it may fail. Also nobody says that $\mu(A)$ stays the same if $A$ is moved. The usual [set without a measure](/atom/set.size.vitali) needs both.
:::

:::write data proof | Is there a measurement with these data?
Let $x_1, \dots, x_n$ be vectors of a real normed space, $c_1, \dots, c_n$ numbers and $C \ge 0$. Show that there is a linear $F$ with $|F(x)| \le C\|x\|$ for all $x$ and $F(x_i) = c_i$ for all $i$ *if and only if* for all numbers $a_1, \dots, a_n$
$$\Bigl|\sum a_ic_i\Bigr| \le C\,\Bigl\|\sum a_ix_i\Bigr\| .$$
The $x_i$ may be linearly dependent.
+++ hint
Where must $f$ be defined first? Why is it well defined?
+++
If there is such an $F$, then $\sum a_ic_i = F\bigl(\sum a_ix_i\bigr)$, and the inequality is the bound for $F$.

Conversely let $U$ be spanned by the $x_i$, and put $f\bigl(\sum a_ix_i\bigr) = \sum a_ic_i$. If $\sum a_ix_i = \sum b_ix_i$, the inequality for the numbers $a_i - b_i$ says $\bigl|\sum(a_i - b_i)c_i\bigr| \le 0$. So $f$ is well defined, linear, and $f(u) \le C\|u\|$. Extend it with $p(x) = C\|x\|$. From $F(x) \le C\|x\|$ and $F(-x) \le C\|x\|$ follows $|F(x)| \le C\|x\|$.
:::

:::write into-bounded proof | Into the bounded sequences
Let $U$ be a subspace of a real normed space $X$, and let $T : U \to \ell^\infty$ be linear with $\|Tu\| \le C\|u\|$. Show that $T$ has a linear extension $X \to \ell^\infty$ with the same $C$. Why does the same argument fail for maps to $c_0$, the sequences that tend to $0$?
+++ hint
What is the $n$th entry of $Tu$, as a function of $u$?
+++
The $n$th entry $f_n(u)$ of $Tu$ is linear in $u$, and $|f_n(u)| \le C\|u\|$. Extend each $f_n$ to $F_n$ with $|F_n(x)| \le C\|x\|$ on $X$. The sequence $Sx = (F_1(x), F_2(x), \dots)$ is bounded by $C\|x\|$, and $S$ is a linear extension of $T$.

If $Tu$ tends to $0$ for each $u$, nobody guarantees that $F_n(x) \to 0$ for the new $x$. The extensions were chosen one by one, without looking at each other.
:::
