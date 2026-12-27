---
id: dev.top.filters.compact-tests.every-set-decided
title: What if a filter decides about every set?
status: draft
commission: the reading "what-if-a-filter-decides-everything" of the inquiry "convergence" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.filters.compact-tests.every-set-decided/checks/
mathematics: dev.top.filters.compact-tests.every-set-decided/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The sequence $0, 1, 0, 1, \dots$ has no limit. Let us give it one all the same. In fact, let us give a limit to *every* bounded sequence of real numbers, and be strict about it:

- a sequence that converges keeps its usual limit;
- the limit of a sum is the sum of the limits, and the limit of a product is the product of the limits.

It sounds too good to be true. What would the limit $L$ of $0, 1, 0, 1, \dots$ be?

:::pause
Find two or three things that $L$ must satisfy. What about the limit of $1, 0, 1, 0, \dots$?
+++
Each term is its own square. So $L^2 = L$, and $L$ is $0$ or $1$. The value $\frac 12$, which one would perhaps have liked, is not possible.

The two sequences have the sum $1, 1, 1, 1, \dots$ So the other one has the limit $1 - L$. If one gets $0$, the other gets $1$. The limit changes when the sequence is moved by one place.
:::

So such a limit has to take sides. The two sequences ask: which of them counts, the even places or the odd ones? And this is only the beginning. For any set $A$ of places take the sequence that is $1$ at the places in $A$ and $0$ at the others. Again each term is its own square, and the limit is $0$ or $1$. So every set of places must be *decided*. Let us call $A$ *large* if the limit is $1$, and *small* if it is $0$.

## Large and small

Suppose that we have such a limit, and let $\mathcal U$ be the family of all large sets. What do our rules say about it?

:::aloud
$\mathcal U$ | U, the family of the large sets
$X \setminus A$ | X without A
$f_* \mathcal U$ | the image of U under f
:::

- *The set of all places is large.* Its sequence is $1, 1, 1, \dots$
- *If $A$ and $B$ are large, so is $A \cap B$.* The product of their sequences belongs to $A \cap B$, and $1 \cdot 1 = 1$.
- *If $A$ is large and $A \subseteq B$, then $B$ is large.* The product of their sequences is the one of $A$. So $1$ times the limit for $B$ is $1$.
- *The empty set is not large.* Its sequence is $0, 0, 0, \dots$
- *Of $A$ and its complement exactly one is large.* Their sequences have the sum $1, 1, 1, \dots$

The first four say that $\mathcal U$ is a [proper filter][^filter]. The last is new.

[^filter]: A *filter* is a non-empty family of subsets that contains with each set every larger one, and with any two sets their intersection. It is *proper* if the empty set does not belong to it. [What does a limit remember of a family?](/read/dev.top.filters.filters-suffice.close-enough)

:::atom top.compact.ultrafilter | Ultrafilters
An *ultrafilter* on a set $X$ is a proper filter $\mathcal U$ on $X$ such that for every subset $A$ of $X$ either $A$ or $X \setminus A$ belongs to $\mathcal U$.
:::

Some ultrafilters are easy to find. Let a set be large if it contains the place $5$. Then the "limit" of a sequence is its value at the place $5$. This respects sums and products, but it is not what we want, for a sequence that converges need not keep its limit. The sequence $1, \frac 12, \frac 13, \dots$ would get $\frac 15$. The limit must not notice a change at finitely many places. So the finite sets have to be small, and all sets with a finite complement have to be large.

::drills decide

Is there an ultrafilter that contains [all sets with a finite complement][^frechet]?

[^frechet]: These sets form a proper filter. A sequence has a limit along it exactly if it has the usual limit for $n \to \infty$. It is not an ultrafilter, since it contains neither the even numbers nor the odd ones.

## Deciding one set after the other

Let us try. We start with the filter $\mathcal F$ of the sets with a finite complement, and decide about the even numbers. We are free to call them large, because they are not yet excluded: they meet every set of $\mathcal F$. So we add them, and with them all sets that must follow. Then come the multiples of $3$, and so on.

At each step at least one of the two answers is possible. For let $\mathcal F$ be any proper filter and $A$ any set. If $A$ meets every set of $\mathcal F$, we can add $A$: the sets that contain some $A \cap F$ with $F$ in $\mathcal F$ form a proper filter. If $A$ does not meet some $F$, then $F$ lies in the complement of $A$. So the complement is in $\mathcal F$ already.

But where does this end? The subsets of $\lbrace 1, 2, 3, \dots \rbrace$ [cannot be put on a list][^list]. We never get through, one after the other. What we need is a filter that is so large that no set can be added any more. That there is one follows from [Zorn's lemma][^zorn].

[^list]: A subset is a sequence of zeros and ones, and these can no more be listed than [the real numbers](/atom/top.trace.interval-uncountable).

[^zorn]: Let an order be given in which there is some element, and in which every chain has an upper bound. (In a *chain* any two elements can be compared.) Then there is an element with none above it. We use it without a proof. [Zorn's lemma](/atom/grp.order.zorn) Here the elements are the proper filters that contain $\mathcal F$, and "above" means "contains". The union of a non-empty chain of proper filters is one again.

:::atom top.compact.ultrafilter | Every wish can be decided to the end
Let $X$ be a non-empty set, and let $\mathcal S$ be a family of subsets of $X$ such that any finitely many of them have a common point. Then some ultrafilter on $X$ contains all sets of $\mathcal S$.
:::

Think of the sets in $\mathcal S$ as wishes that do not contradict each other.

*Proof.* By [the last theorem on filters][^wishes] some proper filter $\mathcal F$ contains $\mathcal S$. By Zorn's lemma there is a proper filter $\mathcal U$ that contains $\mathcal F$, and that lies in no larger proper filter. Let $A$ be any subset of $X$. If $A$ meets every set of $\mathcal U$, we can add it, as we have just seen. But nothing can be added any more. So $A$ is in $\mathcal U$ already. If $A$ does not meet some set of $\mathcal U$, the complement of $A$ is in $\mathcal U$. So every set is decided.

[^wishes]: The intersections of finitely many members of $\mathcal S$, together with $X$, are not empty, and they generate the filter.

So there is an ultrafilter that contains all sets with a finite complement. The proof does not show us one. It does not say whether the even numbers are large. We only know that one can choose, and that the choices fit together.

There are three ways to recognise an ultrafilter.

:::atom top.filters.ultra | Three tests
For a proper filter $\mathcal U$ on a set $X$ the following are equivalent.

1. $\mathcal U$ is an ultrafilter.
2. No proper filter on $X$ is larger than $\mathcal U$.
3. If $A \cup B$ belongs to $\mathcal U$, then $A$ or $B$ does.

If $\mathcal U$ is an ultrafilter on $X$ and $f : X \to Y$ a function, then the [image][^image] $f_* \mathcal U$ is an ultrafilter on $Y$.
:::

[^image]: It consists of all $B \subseteq Y$ for which $f^{-1}(B)$ belongs to $\mathcal U$. A function $f$ *has the limit $y$ along $\mathcal U$* if $f_* \mathcal U$ converges to $y$, that is, if it contains every open set around $y$.

*From 1 to 2.* If a filter contains $\mathcal U$ and one more set $A$, then it contains the complement of $A$ as well, and so the empty set. *From 2 to 1* we have just gone. *From 1 to 3.* If neither $A$ nor $B$ is in $\mathcal U$, then both complements are, and their intersection. This is the complement of $A \cup B$. *From 3 to 1.* The union of $A$ and its complement is $X$, so one of them is in $\mathcal U$. Both cannot be, because $\mathcal U$ is proper.

*The image.* The image of a proper filter is a proper filter, because $f^{-1}(\varnothing) = \varnothing$. And the sets $f^{-1}(B)$ and $f^{-1}(Y \setminus B)$ are complements of each other. So exactly one of them is in $\mathcal U$.

:::note
*For those who know rings.* "If no proper filter is larger, then the filter decides about every union" is like "a maximal ideal is prime": if a product lies in a maximal ideal, then one of the factors does. It is more than a likeness. The small sets form [an ideal in the ring of all subsets](/read/dev.top.filters.filters-suffice.close-enough), in which the product is the intersection, and for this ring the two statements are the same.
:::

## Asking the way to the limit

Now let $\mathcal U$ be an ultrafilter on the closed interval from $0$ to $1$. Cut it into two closed halves. By the third test at least one of the halves is large. [Go there, and cut again][^halves]. We get intervals of length $\frac 12, \frac 14, \frac 18, \dots$, each inside the one before, and all are large. They have exactly one common point $x$. Every open set around $x$ contains one of these intervals, and so it is large. So $\mathcal U$ converges to $x$. Whoever decides about every set also says where the limit is.

[^halves]: ![halves]
  The thick half is the large one, and it is cut again. If both are, then their common point is large by itself, and it is the limit.

Which spaces have this property, that every ultrafilter finds a limit? On the open interval from $0$ to $1$ take an ultrafilter that contains all intervals $(0, \frac 1n)$. In the open interval it converges to nothing: the open set $(\frac x2, 1)$ around $x$ has no point in common with $(0, \frac 1n)$ if $n$ is large. The point is missing to which it goes.

:::atom top.filters.compact-tests | Compact means that every decision finds its limit
A space $X$ is [compact][^compact] if and only if every ultrafilter on $X$ converges to at least one point.
:::

[^compact]: From every family of open sets with the union $X$ one can choose finitely many with the union $X$. [When are there enough opens to tell points apart?](/read/dev.top.separation.compact.enough-opens)

*Let $X$ be compact, and suppose that an ultrafilter $\mathcal U$ converges to no point.* Then every point $x$ has an open set $U_x$ around it that is not large. Finitely many of these small sets cover $X$. But by the third test, if $X$ is a union of finitely many sets, then one of them is large. (If $X$ is empty, there is no ultrafilter on it.)

*Suppose that every ultrafilter converges.* Let open sets be given that cover $X$, and suppose that no finitely many of them do. Then $X$ is not empty, and any finitely many of their complements have a common point. So some ultrafilter $\mathcal U$ contains all the complements. It converges to a point $x$. This $x$ lies in one of the given open sets, and so this set belongs to $\mathcal U$. But its complement does too, and that cannot be.

And how many limits are there? In a [Hausdorff space][^hausdorff] a proper filter has at most one. So **in a compact Hausdorff space every ultrafilter has exactly one limit.**

[^hausdorff]: Any two different points have disjoint open sets around them, and no proper filter contains two disjoint sets.

::drills find

This gives a limit to every bounded sequence. Let $\mathcal U$ be an ultrafilter on the places $1, 2, 3, \dots$ that contains all sets with a finite complement. A bounded sequence is a function from the places into a closed interval from $-M$ to $M$. The image of $\mathcal U$ under it is an ultrafilter on this interval, which is a compact Hausdorff space. So there is exactly one limit. That it obeys our rules is the first problem at the end.

::live top-filters/own-verdict

::drills along

## And without ultrafilters?

One can also describe compact spaces without deciding about everything. A filter that is not an ultrafilter need not converge in a compact space, and a net need not either. But they come back to some point again and again.

:::atom top.filters.compact-tests | Five ways to say compact
For a space $X$ the following are equivalent.

1. $X$ is compact.
2. Every ultrafilter on $X$ converges to at least one point.
3. Every proper filter on $X$ has a [cluster point][^cluster].
4. Every net in $X$ has a cluster point.
5. Every net in $X$ has a subnet that converges.
:::

[^cluster]: A point $x$ is a cluster point of a filter if each open set around $x$ meets each set of the filter. It is a cluster point of a net if the net comes back into each open set around $x$ after every stage. This is so if and only if some subnet converges to $x$. [How does one converge without counting?](/read/dev.top.filters.nets-suffice.many-early-stages)

That 1 and 2 say the same is the last theorem. *From 2 to 3.* A proper filter lies in some ultrafilter. Let this one converge to $x$. Then an open set around $x$ and a set of the filter are both large, so they meet. *From 3 to 4.* The sets in which a net finally stays form a proper filter. If $x$ is a cluster point of this filter, then each open set around $x$ meets the set of all values from any stage on. *From 4 to 1.* Let open sets cover $X$, and suppose that no finitely many of them do. The stages are the finite families $E$ of these sets, a larger family is later, and for each choose a point $x_E$ outside all sets in $E$. Let $x$ be a cluster point of this net, and $U$ one of the given open sets that contains $x$. After the stage $\lbrace U \rbrace$ the net avoids $U$ for ever. So it cannot come back. A net has a cluster point if and only if it has a convergent subnet, so the last two statements say the same.

On the line one learns that every bounded sequence has a convergent subsequence. Is "every sequence in $X$ has a convergent subsequence" a sixth way?

:::pause
Let us look for a sequence in a compact space without any convergent subsequence. There is a lamp for every real number, and a *picture* says which lamps are on. An open set around a picture contains, for some finitely many lamps, all pictures that agree with it there. In [the $n$-th picture][^digits] let the lamp $t$, for $0 \le t < 1$, be on if the $n$-th digit of $t$ in base two is $1$. (If $t$ can be written in two ways, take the one that ends in zeros.) All other lamps are off. Suppose that somebody chooses places $n_1 < n_2 < n_3 < \dots$ Find a lamp that shows that these pictures do not converge.
+++
For instance the lamp of the number $t$ whose digits at the places $n_1, n_2, n_3, n_4, \dots$ are $1, 0, 1, 0, \dots$, and which has the digit $0$ at all other places. In the chosen pictures this lamp is on, off, on, off, and so on. If the pictures converged, each lamp would finally stay as it is.

There are so many lamps that there is one against each choice.
:::

[^digits]: ![digits]
  Eight lamps in the first three pictures, one row for each picture. A full dot is a lamp that is on. Below each lamp stand the first digits of its number, from top to bottom.

The space of all pictures is a product of spaces with two points, *on* and *off*, one for each lamp, and all sets of such points are open. [It is compact][^tychonoff]. So this sequence of pictures has a cluster point, and a convergent subnet, but no convergent subsequence. In general compactness does not speak about subsequences.

[^tychonoff]: A product of compact spaces is compact. This is Tychonoff's theorem, and with ultrafilters it takes a few lines. It is the last problem below.

What does the limit of these pictures along our ultrafilter $\mathcal U$ look like? The lamp $t$ is on if the set of the places at which $t$ has the digit $1$ is large. So this one picture shows how $\mathcal U$ decides, lamp by lamp. It is no wonder that no choice of places leads there.

For spaces with a distance both properties agree.

:::atom top.compact.sequential | Sequential compactness
A space with a distance is *sequentially compact* if every sequence in it has a subsequence that converges in it.
:::

If a space with a distance is compact, then each sequence has a cluster point $x$. Choose $n_1 < n_2 < \dots$ such that the $n_k$-th term is nearer than $\frac 1k$ to $x$. That the converse is true as well is [a theorem of its own](/atom/top.compact.three-forms).

## The limit as an operation

In a compact Hausdorff space every ultrafilter $\mathcal U$ has one limit, and we may write $\lim \mathcal U$. This is an operation, like a sum or a product, only that it takes an ultrafilter and gives a point. How much of the space does it know?

:::atom top.filters.limit-map | The limits know everything
Let $X$ and $Y$ be compact Hausdorff spaces.

1. A point $x$ lies in the closure of $A \subseteq X$ if and only if $x = \lim \mathcal U$ for some ultrafilter $\mathcal U$ that contains $A$.
2. A function $f : X \to Y$ is continuous if and only if $f(\lim \mathcal U) = \lim f_* \mathcal U$ for every ultrafilter $\mathcal U$ on $X$.
:::

For [filters][^suffice] in place of ultrafilters we know both. An ultrafilter that contains a filter converges wherever the filter does. So the first statement follows at once, and half of the second. For the other half let $f$ be not continuous at $x$. There is an open set $V$ around $f(x)$ such that each open set around $x$ contains points that $f$ does not send into $V$. The intersection of finitely many open sets around $x$ is one again, so finitely many of these sets, together with the set of all points that $f$ does not send into $V$, have a common point. So some ultrafilter $\mathcal U$ contains all open sets around $x$ and this set. Its limit is $x$, but $V$ does not belong to $f_* \mathcal U$. So $f_* \mathcal U$ does not converge to $f(x)$.

[^suffice]: A point lies in the closure of $A$ if some proper filter that contains $A$ converges to it, and only then. A function is continuous at $x$ if it sends each proper filter that converges to $x$ to one that converges to $f(x)$, and only then.

The second statement looks like the definition of a homomorphism: *first the operation, then $f$* is the same as *first $f$, then the operation*. In this sense compact Hausdorff spaces are a kind of algebra, and continuous maps are its homomorphisms. [This can be made precise](/atom/cat.monads.compact).

:::write whole-proof proof | A limit for every decision
Without looking back, prove: if every ultrafilter on a space $X$ converges to some point, then $X$ is compact. Which theorem gives you the ultrafilter?
+++ hint
Suppose that open sets cover $X$ and that no finitely many of them do. What do you know about their complements?
+++ hint
Find an ultrafilter to which all the complements belong. Where can it converge to?
+++
Let $\mathcal C$ be a family of open sets with the union $X$, and suppose that no finitely many of them have the union $X$. Then $X$ is not empty, since otherwise no set at all would be needed. For any finitely many sets of $\mathcal C$ some point of $X$ lies in none of them, that is, in all their complements. So **any finitely many of the complements have a common point**.

By the theorem that every wish can be decided to the end, there is an ultrafilter $\mathcal U$ on $X$ that contains all these complements. It converges to a point $x$. Since $\mathcal C$ covers $X$, there is $U$ in $\mathcal C$ with $x \in U$. As $U$ is an open set around $x$, it belongs to $\mathcal U$. But $X \setminus U$ belongs to $\mathcal U$ too. So their intersection does, and it is empty. This contradicts that $\mathcal U$ is proper.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An ultrafilter is a proper filter that decides about every set: the set or its complement belongs to it.
- On a non-empty set, every family of subsets of which any finitely many have a common point lies in an ultrafilter. One proves this without naming one.
- If a large set is cut into finitely many pieces, one of the pieces is large.
- Compact means: every ultrafilter has a limit. In a Hausdorff space none has two.
- In a compact space every sequence has a cluster point, but it need not have a convergent subsequence.
- Between compact Hausdorff spaces the continuous maps are those that respect the limits of ultrafilters.
:::

## Problems

:::write rules proof | A limit for every bounded sequence
Let $\mathcal U$ be an ultrafilter on $\lbrace 1, 2, 3, \dots \rbrace$ that contains all sets with a finite complement. For a bounded sequence $x_n$ let $\lim_{\mathcal U} x_n$ be the only number $L$ such that for every $\varepsilon > 0$ the set of all $n$ with $\lvert x_n - L \rvert < \varepsilon$ belongs to $\mathcal U$.

1. Show that this is the usual limit if the sequence converges.
2. Show that $\lim_{\mathcal U} (x_n + y_n) = \lim_{\mathcal U} x_n + \lim_{\mathcal U} y_n$ and $\lim_{\mathcal U} x_n y_n = \lim_{\mathcal U} x_n \cdot \lim_{\mathcal U} y_n$ for bounded sequences.
3. Why does no limit that obeys the rules from the beginning of this page stay the same for *all* bounded sequences when they are moved by one place? Find one that does, if one gives up the rule for products.
+++ hint
For the second part, two sets of places are large. Where are both inequalities true?
+++ hint
For the last question look at the averages $\frac{x_1 + \dots + x_n}n$.
+++
*First part.* Let $x_n \to L$ in the usual sense and $\varepsilon > 0$. The set of all $n$ with $\lvert x_n - L \rvert < \varepsilon$ misses only finitely many $n$. So it belongs to $\mathcal U$.

*Second part.* Let $L$ and $L'$ be the two limits, let all $\lvert x_n \rvert$ and $\lvert y_n \rvert$ be at most $M$, and let $\varepsilon > 0$. Then $\lvert L' \rvert \le M$ as well, for otherwise no $y_n$ would be nearer than $\lvert L' \rvert - M$ to $L'$. The set $S$ of all $n$ with $\lvert x_n - L \rvert < \varepsilon$ and $\lvert y_n - L' \rvert < \varepsilon$ is an intersection of two sets in $\mathcal U$, so it is in $\mathcal U$. For $n$ in $S$ we have
$$\lvert x_n + y_n - (L + L') \rvert < 2 \varepsilon$$
and
$$\lvert x_n y_n - L L' \rvert \le \lvert x_n \rvert \lvert y_n - L' \rvert + \lvert L' \rvert \lvert x_n - L \rvert \le 2 M \varepsilon.$$
Since $\varepsilon$ is any positive number, and larger sets belong to $\mathcal U$ too, $L + L'$ and $L L'$ are the limits.

*Third part.* The sequence $0, 1, 0, 1, \dots$ would have a limit $L$ with $L^2 = L$ and $L + L = 1$. So one must give something up. If it is the rule for products, let $m_n = \frac{x_1 + \dots + x_n}n$ and take $\lim_{\mathcal U} m_n$. The averages are bounded, and the average of a sum is the sum of the averages. If $x_n$ converges, then $m_n$ converges [to the same limit](/atom/ana.series.cesaro). If the sequence is moved by one place, $m_n$ changes by $\frac{x_{n + 1} - x_1}n$, which tends to $0$. So the limit stays the same. The sequence $0, 1, 0, 1, \dots$ now gets $\frac 12$, and nobody has to take sides.
:::

:::write ramsey proof | Two colours, infinitely many points
Take infinitely many points $1, 2, 3, \dots$, and join any two of them by a line. Colour each line red or blue, as you like. Show that there are infinitely many of the points such that all lines between them have the same colour.
+++ hint
Let $\mathcal U$ be an ultrafilter that contains all sets with a finite complement. For a point $n$, is the set of the points that are joined to $n$ by a red line large, or the set of those that are joined to it by a blue line?
+++ hint
Call a point *red* in the first case and *blue* in the second. One of these two sets of points is large. Now choose points in it, one after the other.
+++
Let $R_n$ be the set of all points that are joined to $n$ by a red line, and $B_n$ the same for blue. Together they contain all points except $n$, so $R_n \cup B_n$ is in $\mathcal U$. So one of them is in $\mathcal U$, and only one, as they have no common point. Call $n$ red if $R_n$ is in $\mathcal U$, and blue otherwise. Each point is red or blue. So the set of the red points or the set of the blue points is in $\mathcal U$. Let it be the set $R$ of the red ones; the other case is the same.

Choose $a_1$ in $R$. If $a_1, \dots, a_k$ are chosen in $R$, then $R \cap R_{a_1} \cap \dots \cap R_{a_k}$ belongs to $\mathcal U$. So it is not empty, and we can choose $a_{k + 1}$ in it. It is joined to each of $a_1, \dots, a_k$ by a red line. In particular it is different from them, since no point $a$ lies in $R_a$. So we get infinitely many points, and all lines between them are red.

This is a theorem of Ramsey on [graphs](/read/dev.comb.graphs.maps.same-graph). The ultrafilter has decided about all points beforehand, and so nothing can go wrong while we choose.
:::

:::write products proof | Products of compact spaces
Let $X_i$ be a compact space for each $i$ in a set $I$, and let $X$ be the product with its coordinates $p_i : X \to X_i$. Show that $X$ is compact. You may use that a filter on $X$ converges to $x$ if and only if for each $i$ its image under $p_i$ converges to $x_i = p_i(x)$.
+++ hint
Take an ultrafilter on $X$. What are its images?
+++
Let $\mathcal U$ be an ultrafilter on $X$. For each $i$ the image $(p_i)_* \mathcal U$ is an ultrafilter on $X_i$. Since $X_i$ is compact, it converges to at least one point. Choose such a point $x_i$ for each $i$. (If the $X_i$ are Hausdorff spaces, there is only one, and nothing has to be chosen.) Let $x$ be the point of $X$ with the coordinates $x_i$. For each $i$ the image of $\mathcal U$ converges to $x_i$. So $\mathcal U$ converges to $x$. Every ultrafilter on $X$ converges, so $X$ is compact.

This holds for any number of factors. With [open sets that restrict all coordinates at once](/read/dev.top.built.product-map.all-coordinates) it would be false: then a product of infinitely many spaces with two points, all of them open, would be an infinite space in which every point is open.
:::
