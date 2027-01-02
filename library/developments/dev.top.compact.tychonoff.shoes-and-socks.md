---
id: dev.top.compact.tychonoff.shoes-and-socks
title: What does it cost that every product of compact spaces is compact?
status: draft
commission: the reading "why-products-compact-spaces-compact" of the inquiry "compact" in docs/proposals/levels
mathematics: dev.top.compact.tychonoff.shoes-and-socks/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

From infinitely many pairs of shoes one can take one shoe each: take all the left ones. From infinitely many pairs of socks nobody can say which to take, for the two socks of a pair look alike. That one *can* choose, although no rule is given, has to be assumed. [The axiom of choice](/read/dev.set.maps.choice.hats-in-a-line) says so for every family of nonempty sets, not only for pairs: one can take one element from each.

Here is a theorem that seems to have nothing to do with socks: *every product of compact spaces is compact.* It speaks of open sets and finite coverings.

Now let infinitely many nonempty sets be given, and no rule for choosing. Put into every set [one additional point][^cup], and give this point a name. Then *one* list can be written down at once, the list of all the additional points. Call few sets open, so that each enlarged set is compact, and use the theorem. Out comes a list of elements of the *old* sets.

[^cup]: ![columns]
  Each column is one of the sets, with the additional point above it. A path along the upper points can dip into finitely many sets.

How can a theorem about open sets choose?

:::write guess line | Where does the list come from?
Try to say in one line where the theorem finds an element of each old set. (You may be wrong. Come back to this line later.)
:::

## Socks

Let $X_i$ be nonempty sets, one for each $i$ in some set $I$. Let $Y_i$ be the set $X_i$ with one new point, which we call $*_i$. We need no choice for this: [the new point has a name][^name]. In $Y_i$ we call four sets open, namely the empty set, $\lbrace *_i \rbrace$, $X_i$ and $Y_i$.

[^name]: For example one can take the set $X_i$ itself as the new point of $Y_i$. No set is an element of itself.

:::pause
Why is $Y_i$ compact, however large $X_i$ is? And why is $X_i$ a *closed* subset?
+++
Among the sets of an open covering of $Y_i$ there are at most four different ones. Keep each of them once, and finitely many sets cover. The complement of $X_i$ is $\lbrace *_i \rbrace$, and this set is open.
:::

A point of the product of all $Y_i$ is a list $y$ with an entry $y_i$ in each $Y_i$. By the theorem the product is compact. Now we state wishes. For each $i$ we wish that *the entry $y_i$ lies in the old set $X_i$*. This is a closed condition.

Any finitely many of these wishes can be granted together. For the finitely many places choose elements of the old sets, one after another. (To choose finitely many times needs no axiom.) At all other places take the additional points.

In a compact space [closed sets have a common point if any finitely many of them have one](/read/dev.top.tube.projection.light-from-above). So there is a list that grants *all* the wishes. Each of its entries lies in an old set. The additional points were only a scaffold, and it is gone.

:::atom top.compact.tychonoff-choice | The price
If every product of compact spaces is compact, then the axiom of choice holds: from any family of nonempty sets one can choose an element of each.
:::

So whoever wants the theorem has to pay with the axiom of choice. (John Kelley [published this in 1950](https://scispace.com/pdf/the-tychonoff-product-theorem-implies-the-axiom-of-choice-tsldyp4jo0.pdf), with the new points and the wishes. His open sets were the empty set and the sets that miss only finitely many points. But then an infinite $X_i$ is not closed in $Y_i$, [a small gap](https://www.impan.pl/shop/publication/transaction/download/product/89205) that was soon noticed and is easy to repair. With our four open sets it does not arise.) Is this enough? Does the axiom give the theorem?

:::recall guess
The theorem never goes through the sets one after another. It gives one point of the product that grants all wishes together, and the elements are its coordinates. Was this your line?
:::

## Strips

What is an open set in a product? We allow only conditions on [finitely many coordinates](/read/dev.top.built.product-map.all-coordinates) at a time. The simplest open sets look at one coordinate $i$, and ask that $x_i$ lies in some open set $U$ of $X_i$. Let us call them *strips*. All other open sets are made of strips: one intersects finitely many strips, and then takes unions. This is the *product topology*.

Suppose first that a product of compact spaces is covered *by strips*. In a square there are upright strips and lying ones.

::live top-compact/strips

In the tool you see that strips are clumsy. If the upright ones leave a gap below and the lying ones a gap at the side, then the point with these two coordinates [lies in no strip][^gap].

[^gap]: ![gap]
  One gap in each direction, and one point in both gaps.

This is the whole proof. Let a family of strips be given. For each $i$ look at those strips that make a condition on the coordinate $i$, with the open sets $U$ of $X_i$ that belong to them.

- If for some $i$ these sets $U$ cover $X_i$, then finitely many of them do, since $X_i$ is compact. The strips that belong to them cover the product. So finitely many strips are enough.
- If for no $i$ they cover $X_i$, *choose for each $i$ a point $x_i$ that they leave out*. Then the point with these coordinates lies in no strip, and the family is no covering.

So every covering by strips has a finite part that covers.

:::pause
Now let an arbitrary covering be given. Could we replace each of its open sets by a strip that contains it, take finitely many of the strips, and go back?
+++
No. The strips are larger than the sets. If finitely many strips cover, the sets inside them need not. Consider a square covered by small discs. All strips may be the whole square.
:::

::drills strips

## As bad as possible

We need a bridge from strips to all open sets. It does not matter now that we have a product. Let $X$ be any space, and let $\mathcal S$ be some family of open sets from which all open sets can be made by finite intersections and then unions. Such a family is called a [*subbase*](/read/dev.top.nearness.base-criterion.a-few-sets).

:::atom top.compact.subbase | Alexander's lemma
If every covering of $X$ by sets of the subbase $\mathcal S$ has a finite part that covers, then $X$ is compact.
:::

Call a covering of $X$ by open sets *bad* if no finite part of it covers $X$. Suppose that there is a bad covering. We want to find a bad covering that consists of sets of $\mathcal S$. The idea is surprising. We do not make the covering simpler. *We make it as large as possible.*

Among all bad coverings there is one, $\mathcal M$, to which no further open set can be added without making it good. For this we use the axiom of choice once more, in the form of [Zorn's lemma][^zorn]. What does it give? If an open set $V$ does not belong to $\mathcal M$, then $V$ together with finitely many sets of $\mathcal M$ covers $X$. So for each open set there are only two possibilities. It belongs to $\mathcal M$, or finitely many sets of $\mathcal M$ cover everything outside of it.

[^zorn]: A *chain* consists here of bad coverings such that of any two of them one contains the other. The union of the members of a nonempty chain is a bad covering again. It covers $X$, since a single member does. And a finite part of the union lies already in one member of the chain, so it does not cover $X$. *Zorn's lemma* says: if for each nonempty chain there is a bad covering that contains all its members, and if there is a bad covering at all, then there is one to which nothing can be added.

Now let us show that *those sets of $\mathcal M$ that belong to $\mathcal S$ already cover $X$.* Let $x$ be a point. It lies in some set $U$ of $\mathcal M$. As $\mathcal S$ is a subbase, there are finitely many sets of $\mathcal S$ with
$$x \in S_1 \cap \dots \cap S_k \subseteq U.$$
Suppose that none of the $S_j$ belongs to $\mathcal M$. Then for each $j$ finitely many sets of $\mathcal M$ cover everything outside of $S_j$. Take all these sets together, for $j = 1, \dots, k$. They are still finitely many, and they cover every point that is missing in at least one $S_j$. The points that are missing in none lie in $U$. So with $U$ we have finitely many sets of $\mathcal M$ that cover $X$. But $\mathcal M$ is bad.

So some $S_j$ belongs to $\mathcal M$, and it contains $x$. This holds for each $x$. We have found a covering by sets of $\mathcal S$ that is a part of $\mathcal M$, so it is bad. This contradicts the assumption, and the lemma is proved.

:::pause
Where did we use that only *finitely* many $S_j$ are needed?
+++
Each $S_j$ brings finitely many sets of $\mathcal M$ with it. For infinitely many $S_j$ these might be infinitely many altogether, and there would be no contradiction. This is why the lemma speaks of finite intersections, and this again is why in a product only finitely many coordinates may be restricted at a time.
:::

## The theorem

The strips are a subbase of the product, and we have seen that coverings by strips have finite parts that cover. So nothing is left to do.

:::atom top.compact.tychonoff | Tychonoff's theorem
Every product of compact spaces is compact, however many factors there are.
:::

The axiom of choice was used in two places: for a covering that is as large as possible, and for a point $x_i$ in each factor. There is another proof, with [limits of ultrafilters](/read/dev.top.filters.compact-tests.every-set-decided). It is as short as the proof with subsequences for two compact metric spaces, and it uses the axiom in the same two places: for the ultrafilters, and for a limit in each factor.

:::note
*What if one called more sets open?* Take infinitely many factors $\lbrace 0, 1 \rbrace$ with all subsets open. If every product of open sets of the factors were called open, with conditions on all coordinates at once, then every single point of the product would form an open set, the product of the sets $\lbrace x_i \rbrace$. These sets cover the product, and no finite part of them does. So the product would not be compact.
:::

## Rays

Alexander's lemma is useful also where no product is in sight. Let $X$ be a set with a *total order*, so that of any two different elements exactly one is the smaller one, and from $x < y$ and $y < z$ follows $x < z$. Call the *rays* open, all $x < a$ and all $x > a$, and what one can make from them. This is the *order topology*. On the real line this gives the usual open sets.

:::atom top.finite.order | When is an ordered set compact?
A nonempty set with a total order is compact if and only if every subset has a least upper bound in it.
:::

"Every subset" includes the empty one. Its least upper bound is the smallest element of all. So $[a, b]$ with $a \le b$ is compact, and here is the reason: *every nonempty set of real numbers that is bounded above has a least upper bound.* For a nonempty subset of $[a, b]$ it lies in $[a, b]$, and for the empty subset one takes $a$. The fractions from $0$ to $1$ are not compact, for the set of those with $x^2 < \frac12$ has no least upper bound among the fractions. The proof is the last problem below, and [two rays][^rays] are all one needs.

[^rays]: ![rays]
  Only some of the rays $x < a$ are drawn. The least upper bound of all their ends $a$ is $s$, so none of them contains $s$. Some ray $x > b$ contains $s$, and then $b < a$ for one of the $a$. These two rays cover everything, also if no element lies between $b$ and $a$.

::drills orders

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Every product of compact spaces is compact. This is as strong as the axiom of choice: each follows from the other.
- A theorem can choose. One adds points with names, writes down the wrong list, and lets compactness pass from finitely many right entries to all.
- To test whether a space is compact, coverings by the sets of a subbase are enough.
- If you want to know more about a bad thing, make it as large as possible. Then everything outside of it helps you.
- In a product, an open set contains around each of its points a smaller one that restricts only finitely many coordinates. If all coordinates could be restricted at once, the theorem would be false.
:::

## Problems

:::write memory proof | From memory
Prove Tychonoff's theorem from Alexander's lemma. Mark the place where a point is chosen in each factor. Then explain why this choice needs no axiom if there are only finitely many factors.
+++ hint
Which sets of a product form a subbase?
+++
The sets that restrict one coordinate, the strips, form a subbase of the product. By Alexander's lemma it is enough to consider a covering by strips. For each $i$ let $\mathcal C_i$ be the family of the open sets $U$ of $X_i$ whose strips belong to the covering. If some $\mathcal C_i$ covers $X_i$, finitely many sets of it do, and their strips cover the product. If no $\mathcal C_i$ covers $X_i$, choose for each $i$ a point $x_i$ outside all sets of $\mathcal C_i$. This is the place. The point $(x_i)$ lies in no strip of the family, so it is no covering.

For finitely many factors one chooses finitely many times, one after another. That one may do so is proved by ordinary induction.
:::

:::write mean proof | An average for every set of numbers
One would like to say how large a part of the numbers $1, 2, 3, \dots$ a set $A$ of them takes up. For the even numbers it should be $\frac12$. For each $n$ let $m_n(A)$ be the number of elements of $A$ among $1, \dots, n$, divided by $n$. For many sets $A$ the numbers $m_n(A)$ have a limit, but not for all.

(a) Find a set $A$ for which $m_n(A)$ has no limit.

(b) Show that there is a way to assign to *every* set $A$ of positive whole numbers a number $m(A)$ from $0$ to $1$ such that $m(A) = \lim m_n(A)$ whenever this limit exists, such that $m(A \cup B) = m(A) + m(B)$ if $A$ and $B$ have no common element, and such that $m$ does not change if one adds $1$ to all elements of $A$.
+++ hint
An assignment is a point of the product of intervals $[0, 1]$, one for each set $A$. Each $m_n$ is such a point.
+++ hint
Let $F_n$ be the smallest closed set that contains $m_n, m_{n+1}, m_{n+2}, \dots$ What do all points of $F_n$ have in common?
+++
(a) Let $A$ consist of the numbers with an even number of decimal digits, and of no others. After all numbers with $2k$ digits at least $\frac9{10}$ of the numbers so far belong to $A$. After all numbers with $2k + 1$ digits at most $\frac1{10}$ do.

(b) Let $X$ be the product of intervals $[0, 1]$, one for each set $A$. It is compact by Tychonoff's theorem. The closed sets $F_1 \supseteq F_2 \supseteq \dots$ are not empty. So any finitely many of them have a common point, and there is a point $m$ in all of them.

*A closed condition that holds for all $m_k$ with $k \ge n$ holds on $F_n$, and so for $m$.* The condition $x(A \cup B) = x(A) + x(B)$ looks at three coordinates of $x$ only, and is an equation between continuous functions, so it is closed. It holds for all $m_k$ if $A$ and $B$ have no common element. If $m_k(A)$ tends to $L$, then for every $\varepsilon > 0$ the closed condition $|x(A) - L| \le \varepsilon$ holds for all $m_k$ with large $k$. So $|m(A) - L| \le \varepsilon$ for all $\varepsilon$, and $m(A) = L$. If $A'$ consists of all $a + 1$ with $a \in A$, then the number of elements up to $k$ differs by at most $1$ for $A$ and $A'$. So $|m_k(A') - m_k(A)| \le \frac1k \le \frac1n$ for all $k \ge n$. Hence $|m(A') - m(A)| \le \frac1n$ for all $n$, and $m(A') = m(A)$.

The proof does not say what $m(A)$ is for the set in (a), and it cannot. Look only at the $n$ at which the numbers with $2k$ digits end. Up to $n = 10^{2k} - 1$ the set $A$ has $90 \, (1 + 100 + \dots + 100^{k-1}) = \frac{10}{11} (100^k - 1)$ elements, so there $m_n(A)$ is exactly $\frac{10}{11}$. Take for $F_n$ the smallest closed set that contains the later $m_k$ with such $k$ only, and the same proof gives an $m$ with $m(A) = \frac{10}{11}$. Up to $n = 10^{2k+1} - 1$ no further element is added, so at the ends of the numbers with $2k + 1$ digits $m_n(A)$ tends to $\frac1{11}$, and from these ends one gets an $m$ with $m(A) = \frac1{11}$. Which $m$ one gets, the theorem has chosen.
:::

:::write rays-proof proof | Two rays are enough
Prove that a nonempty set $X$ with a total order in which every subset has a least upper bound is compact. Then prove the converse.
+++ hint
It is enough to look at coverings by rays. Let $A$ be the set of all $a$ for which the ray of all $x < a$ belongs to the covering, and let $s$ be its least upper bound. Who covers $s$?
+++ hint
For the converse let $A$ be a subset. Consider the closed sets of all $x \ge a$ with $a \in A$ and of all $x \le u$ with an upper bound $u$ of $A$.
+++
The rays are a subbase. So let a covering by rays be given. Let it consist of the rays $x < a$ with $a \in A$ and the rays $x > b$ with $b \in B$. Let $s$ be the least upper bound of $A$. No ray $x < a$ contains $s$, since $a \le s$. So some ray $x > b$ does, that is, $b < s$. Then $b$ is no upper bound of $A$, for $s$ is the least one. So there is $a \in A$ with $b < a$. Now every $x$ satisfies $x > b$ or $x \le b < a$. The two rays cover $X$. By Alexander's lemma $X$ is compact.

Conversely let $X$ be compact and $A \subseteq X$. The sets of all $x \ge a$ and of all $x \le u$, as in the hint, are closed, for their complements are rays. Take finitely many of them. If some $a$ occur, the largest of these lies in all of the sets, since each $u$ is an upper bound. If only $u$ occur, take the smallest of these. If nothing is taken, any point of $X$ will do. So all the sets have a common point $s$. It is an upper bound of $A$, and it is not greater than any other one.
:::
