---
id: dev.grp.renaming.no-sign.endless-hotel
title: What becomes of even and odd when there are infinitely many points?
status: draft
commission: the reading "what-happens-when-there-infinitely" of the inquiry "alternating" in docs/proposals/levels
mathematics: dev.grp.renaming.no-sign.endless-hotel/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A hotel has a room for every whole number, also for the negative ones, and every room is taken. One evening the guests of the rooms $0$ and $1$ change places, those of $2$ and $3$, those of $4$ and $5$, and so on without end. Nothing happens in the negative rooms.

Then it is announced that the exchange was a mistake, and all go back, except the first pair. So the guests of $2$ and $3$ change places again, those of $4$ and $5$, and so on.

[In the end only the guests of the rooms $0$ and $1$ have changed places][^two-rows]. This is a single exchange. If there were anything odd in the hotel, it would be this.

[^two-rows]: ![two-rows]
  Above, the first action. Below, the second. Every pair from $2$ and $3$ on is exchanged twice.

But compare the two actions. Is there any difference between them, except that the second begins two rooms later?

:::write guess line
Suppose that somebody has a rule that gives every rearrangement of this hotel a sign, $1$ or $-1$, so that the sign of a product is always the product of the signs. Can the two actions have different signs? And can a single exchange have the sign $-1$?
:::

## Two actions of the same kind

With finitely many points every permutation is even or odd, and the sign respects products. We should like to have such a rule for the hotel. Perhaps it is a very complicated one. We ask only two things of it: that the sign of a product is the product of the signs, and that a single exchange has the sign $-1$.

Let $a$ be the first action, and let $s$ be the step in which every guest moves on by two rooms. So $s$ sends room $k$ to room $k + 2$, for every whole number $k$. The second action is

$$b = s a s^{-1} .$$

For if all go two rooms back, then $a$ is done, and then all go two rooms forward, the pair $0, 1$ has become the pair $2, 3$. And together the two actions give $ba = (0\,1)$.

Now look at the signs. Whatever the sign of $s$ may be, it occurs in $s a s^{-1}$ once forward and once back. So $b$ has the same sign as $a$. Then $ba$ has the same sign as $aa$. But $aa = e$, since exchanging twice changes nothing. So $ba$ has the sign $(\pm 1)^2 = 1$. But $ba$ is a single exchange, and this should have the sign $-1$.

So there is no such rule, however complicated. We have hardly used that there are only two signs. It is enough that the values commute, for then $b$ has the same value as $a$, and $ba$ the same as $aa = e$. So the exchange $(0\,1)$ has the value $1$, and the same works for any two points in place of $0$ and $1$. And every permutation that moves only finitely many points is a product of exchanges.

:::atom grp.renaming.no-sign | No sign on an infinite set
Let $X$ be an infinite set, and let $\varphi$ be a homomorphism from the group $\operatorname{Sym}(X)$ of all permutations of $X$ to a commutative group. Then $\varphi(\sigma) = 1$ for every $\sigma$ that moves only finitely many points.

The reason is that an exchange can be written as $(p\,q) = a\,s\,a^{-1}s^{-1}$.
:::

In a general infinite set $X$ one finds the hotel inside: take different points $x_k$ for all whole numbers $k$, with $x_0 = p$ and $x_1 = q$, and leave everything else alone.

:::pause
With finitely many points $a\,s\,a^{-1}s^{-1}$ is always even. Try to imitate the hotel with the rooms $0$ to $9$. What goes wrong?
+++
The step by two rooms has nowhere to send the guests of $8$ and $9$. If they go to $0$ and $1$, the action $a$ is not moved on to a smaller one. It becomes $a$ again, and $a \cdot a = e$. If one lets only some of the pairs change places, the copy has just as many pairs, and an even number is left. The hotel works because infinitely many pairs without the first are again infinitely many.
:::

::live grp-renaming/hotel

On the bench the number of pairs that are left is always even if the action moves only finitely many guests. If all pairs from some place on change places, it is odd exactly if the step is odd. For let the action consist of all pairs from one place on, and move it on by $m$ pairs. Then exactly $m$ pairs are left. If now a single pair is added to the action or taken out of it, this changes what is left at two places only, at this pair and $m$ pairs further on. So the number stays even or stays odd.

The same idea forbids many other things. Suppose that a collection without one of its members looks like the whole collection. If a number is given to such collections, and collections that look alike get the same one, then the whole and the part get the same number. If besides the numbers of two separate parts add up to the number of the whole, and if the numbers are whole numbers, or at least such that $a = a + b$ makes $b = 0$, the single member can only have the number $0$, and not $1$. The second problem at the end applies this to dimensions.

::drills no-sign

## What moves only finitely much

So a sign cannot be given to all permutations. But the permutations $(0\,1)$ and $(0\,1\,2)$ are surely odd and even, in the hotel as anywhere. For which permutations can we calculate the sign as before, on a finite set that contains all points they move?

:::atom grp.permutations.finitary-permutation | Finitary permutations
A permutation $\sigma$ of $X$ is called *finitary* if it moves only finitely many points. These permutations form the group $\operatorname{FSym}(X)$.
:::

It is a group, because $e$ moves nothing, the inverse of $\sigma$ moves the same points as $\sigma$, and a product moves only points that one of its factors moves.

Take a finitary $\sigma$ and a finite set $Y$ that contains all points it moves and is not empty. Then $\sigma$ shuffles the points of $Y$, and there it has a sign. If one takes a larger $Y$, only points are added that $\sigma$ leaves alone. A product of exchanges that gives $\sigma$ on the smaller set also gives it on the larger one. So the sign [depends only on $\sigma$][^compare].

[^compare]: Two sets $Y$ and $Y'$ need not lie one in the other. But both lie in their union, and it is finite. For the same reason two finitary permutations $\sigma$ and $\tau$ can be looked at on one finite set. There the sign of $\sigma\tau$ is the product of the two signs.

:::atom grp.permutations.finitary-sign | The sign that remains
Let $X$ be a set with at least one point. Every finitary permutation of $X$ has a sign, the sign that it has on any finite set which contains all points it moves and is not empty. For two finitary permutations the sign of the product is the product of the signs.
:::

The even ones among them form the group $\operatorname{FAlt}(X)$. It consists of the even permutations of all finite sets $Y$ in $X$, where the points outside $Y$ stay. For $X = \mathbb N$ it is what becomes of $A_n$ when $n$ grows without end. Has it become more complicated?

:::pause
Let $x$ and $y$ be even finitary permutations of an infinite set, and $x \ne e$. Can $y$ be built from renamed copies of $x$ and of $x^{-1}$? The renamings should be even and finitary too.
+++
The two together move only finitely many points. Add some points, if necessary, so that there are at least five, and call this finite set $Y$. On $Y$ we are back at [the shuffles of five or more cards](/read/dev.grp.renaming.three-cycle.hundred-cards), and there $y$ can be built from $x$.
:::

So a normal subgroup of the even finitary permutations that contains some $x \ne e$ contains every $y$. Each time one needs only finitely many points, though not always the same ones. And there are infinitely many even finitary permutations: fix two points $p$ and $q$, and take $(p\,q\,r)$ for all other $r$.

:::atom grp.permutations.finitary-alternating-group-simple | An infinite simple group
Let $X$ be infinite. Then $\operatorname{FAlt}(X)$ is an infinite group, and its only normal subgroups are $\lbrace e \rbrace$ and $\operatorname{FAlt}(X)$ itself.
:::

::drills finitary

## Everything from one

Now take all permutations of $\mathbb{N}$, and ask our old question. Which normal subgroups are there? So far we know $\lbrace e \rbrace$, the even finitary ones, all finitary ones, and everything. A renamed copy of a permutation moves just as many points as the permutation itself, so the finitary ones do form a normal subgroup. And if $\sigma$ is a product of exchanges, the copy is the product of the renamed exchanges, just as many. So the even finitary ones form a normal subgroup too, whatever the renaming is.

Let $N$ be a normal subgroup that contains a permutation $\sigma$ which moves infinitely many numbers. It need not be a nice one. We show in four steps that $N$ contains *all* permutations of $\mathbb{N}$.

**First: something simple.** For finitely many points we compared $\sigma$ with a renamed copy that was *almost* the same, and little was left. Now [we want much to be left][^free].

[^free]: ![free]
  Above are numbers $a_1, a_2, \dots$, below them their images under $\sigma$. The renaming $g$ exchanges pairs above. What is left exchanges pairs above and below, and $a_3, a_4, a_7, a_8, \dots$ stay where they are.

Choose numbers $a_1, a_2, a_3, \dots$ that are moved by $\sigma$, one after the other, so that none of them is the image of another. This is possible, since each number that has been chosen forbids at most three, itself, its image, and the number whose image it is. Let $g$ exchange $a_1$ and $a_2$, then $a_5$ and $a_6$, then $a_9$ and $a_{10}$, and so on. The renamed copy $g\sigma g^{-1}$ lies in $N$, and so does

$$t = (g\sigma g^{-1})\,\sigma^{-1} = g \cdot (\sigma g^{-1} \sigma^{-1}) .$$

In the second form we can read off what $t$ does. It is $g$ together with a copy of $g^{-1}$ that acts on the images $\sigma(a_i)$. So $t$ exchanges infinitely many pairs of numbers, and leaves all others alone, and these are infinitely many too. Such a permutation, which consists of infinitely many exchanged pairs and infinitely many numbers that stay, and of nothing else, we call an *exchange with room*.

**Second: all of this kind.** Two exchanges with room look the same. Both consist of pairs that can be numbered $1, 2, 3, \dots$, and of single numbers that can be numbered too. Rename pair by pair and single by single. So $N$ contains every exchange with room.

**Third: also those without room.** If $t$ exchanges numbers in pairs and nothing or little is left alone, divide the infinitely many pairs into two infinite heaps. The exchange of the first heap has room, namely the second heap, and conversely. The product of the two is $t$. If $t$ has only finitely many pairs, take an exchange $v$ with room that does not touch them, and such that $tv$ also has room. Then $t = (tv)\,v$.

**Fourth: everything.** Every permutation is a product of two that are exchanges of pairs.

:::pause
Let $\rho$ send every whole number $k$ to $k + 1$. Find two maps $r$ and $r'$, each its own inverse, so that first $r$ and then $r'$ gives $\rho$.
+++
Think of two mirrors. Let $r(k) = -k$ and $r'(k) = 1 - k$. Then $r'(r(k)) = 1 + k$. The first mirror stands at $0$ and the second at $\tfrac12$. [Two reflections give a step of twice the distance][^mirrors].
:::

[^mirrors]: ![mirrors]
  The reflection $r$ above, $r'$ below. Starting with $-3$, $-2$, $-1$, $1$ or $2$, go along an arc above and then along one below: you have moved on by one. The number $0$ has no arc above, because $r$ leaves it where it is. Starting with $3$ also works: above to $-3$, and below to $4$. For $4$ the arc above leads out of the picture, to $-4$, but the rule is the same.

Every permutation $\rho$ moves its points in separate cycles. Take a point $x_0$ in each, and let $x_i = \rho^i(x_0)$ for every whole number $i$. If the cycle is endless, all $x_i$ are different. If it has the finite length $l$, the indices count modulo $l$. In both cases let $r(x_i) = x_{-i}$ and $r'(x_i) = x_{1-i}$. Each of the two is its own inverse, and $r'(r(x_i)) = x_{i+1}$, also for the lengths $1$ and $2$. Do it on all cycles at once. So $\rho = r'r$, both factors lie in $N$ by the third step, and $\rho$ lies in $N$. So $N$ is everything.

And if $N$ contains only finitary permutations? Then we meet $N$ with $\operatorname{FAlt}(\mathbb{N})$, as [with finitely many points](/read/dev.grp.permutations.normal-subgroups-of-sn.two-notes). What they have in common is normal in $\operatorname{FAlt}(\mathbb{N})$, and this group is simple. So it is everything or only $e$.

*Only $e$.* Suppose that some $n \ne e$ lies in $N$, say $n(a) = b$ with $b \ne a$. Let $t = (a\,c\,d)$ with $c$ and $d$ different from $a$ and $b$. Then $ntn^{-1}t^{-1}$ lies in $N$, and it is even, so it is $e$. Hence $ntn^{-1} = t$. But $ntn^{-1} = (b\;n(c)\;n(d))$ moves $b$, and $t$ does not. So $N = \lbrace e \rbrace$.

*Everything.* Then $N$ lies between $\operatorname{FAlt}(\mathbb{N})$ and $\operatorname{FSym}(\mathbb{N})$. An exchange is odd, and the sign respects products, so $\operatorname{FSym}(\mathbb{N})$ consists of $\operatorname{FAlt}(\mathbb{N})$ and one other coset, the odd ones. If $N$ contains one odd element, it contains this whole coset. So $N$ is one of the two.

:::atom grp.renaming.normal-in-sym | Four normal subgroups
The normal subgroups of the group of all permutations of $\mathbb{N}$ are exactly
$$\lbrace e \rbrace, \quad \operatorname{FAlt}(\mathbb{N}), \quad \operatorname{FSym}(\mathbb{N}), \quad \operatorname{Sym}(\mathbb{N}) .$$
:::

Onofri found this between 1927 and 1929, and Schreier and Ulam found it again in 1933.

::drills which-group

## What the four groups say

Take any permutation of $\mathbb{N}$ that moves infinitely many numbers, however chaotic. Every other permutation is a product of finitely many renamed copies of it and of its inverse. For example the exchange of $2k$ and $2k + 1$ for all $k$ is enough to get the one endless cycle
$$\dots \to 5 \to 3 \to 1 \to 0 \to 2 \to 4 \to \dots$$

Compare [the two towers][^towers]. For finitely many points, the sign lies on top. Whoever forgets the even permutations still sees something. In the infinite group the sign lies near the bottom, between two groups that are tiny compared with the whole.

[^towers]: ![towers]
  On the left five or more points, on the right all of $\mathbb{N}$. At each step stands the index.

:::atom grp.permutations.finitary-groups-in-the-symmetric-group | How small the finitary groups are
Let $X$ be infinite. Then $\operatorname{FSym}(X)$ and $\operatorname{FAlt}(X)$ are normal subgroups of $\operatorname{Sym}(X)$, and both have infinite index.
:::

For the step $s$ in the hotel shows it: no power $s^m$ with $m \ne 0$ is finitary, so the powers of $s$ all lie in different cosets.

And what lies above the finitary permutations? The group $\operatorname{Sym}(\mathbb{N})/\operatorname{FSym}(\mathbb{N})$ describes what one still sees of a permutation if one does not care about finitely many numbers. It is simple, because no normal subgroup lies between. So in this way the infinite group has been [taken apart into three simple pieces](/atom/grp.series.composition-series): one infinite, one with two elements, and one infinite again.

:::recall guess
If the rule respects products, it must give both actions the same sign, because the second is a renamed copy of the first. So the single exchange comes out even, and this is where every rule fails.
:::

For sets that are larger than $\mathbb{N}$, such as [the set of the real numbers](/atom/top.trace.interval-uncountable), there are further normal subgroups. The last problem finds one.

:::write whole-proof proof | No sign, from memory
Show that there is no homomorphism from the group of all permutations of $\mathbb{Z}$ to $\lbrace 1, -1 \rbrace$ that sends $(0\,1)$ to $-1$.
+++ hint
Write $(0\,1)$ as a product of an action and a renamed copy of it.
+++
Let $a$ exchange $2k$ and $2k + 1$ for all $k \ge 0$ and leave the negative numbers alone. Let $s(k) = k + 2$ for all $k$. The permutation $sas^{-1}$ exchanges $s(2k) = 2k + 2$ and $s(2k + 1) = 2k + 3$ for all $k \ge 0$, and leaves all other numbers alone. So in $a \cdot sas^{-1}$ all pairs from $2, 3$ on are exchanged twice, and the pair $0, 1$ once. So $a \cdot sas^{-1} = (0\,1)$.

If $\varphi$ is a homomorphism to $\lbrace 1, -1 \rbrace$, then $\varphi(sas^{-1}) = \varphi(s)\varphi(a)\varphi(s)^{-1} = \varphi(a)$. So $\varphi((0\,1)) = \varphi(a)^2 = 1$.
:::

## What to take with you

- To refute every rule of some kind at once, use only what the rule must do in any case. Here it was that it respects products.
- In an infinite collection a part can look like the whole. Then a quantity that is a whole number, adds up, and is equal for things that look alike must give the difference between them the value $0$.
- To check an equation between products of finitely many *finitary* permutations, or to find their signs, look at them on one finite set that is not empty and contains everything they move. For other permutations this fails: $asa^{-1}s^{-1} = (0\,1)$ has a solution in the hotel and none on a finite set.
- A thing and its renamed copy: if they are almost equal, the quotient is small and precise. Or let the renaming $g$ exchange infinitely many separate pairs and leave all other points alone. If $\sigma$ carries the points of these pairs to other points, and infinitely many points are neither among them nor among their images, then $g\sigma g^{-1}\sigma^{-1}$ is an exchange with room. Both can be useful.
- To get everything from one element, first make something simple out of it, then all of the same shape, then their products.

## Problems

:::write commutative proof | Nothing remains
Show that every homomorphism from $\operatorname{Sym}(\mathbb{N})$ to a commutative group sends everything to the identity.
+++ hint
Which kernels are possible after the theorem on a single exchange?
+++ hint
If the kernel were $\operatorname{FSym}(\mathbb{N})$, any two permutations would commute up to finitely many numbers. Find two that do not.
+++
Let $K$ be the kernel. It contains $(0\,1)$, so it is not $\lbrace e \rbrace$ or $\operatorname{FAlt}(\mathbb{N})$. So it is $\operatorname{FSym}(\mathbb{N})$ or everything.

Let $u$ exchange $3k$ and $3k + 1$ for all $k \ge 0$, and let $v$ exchange $3k + 1$ and $3k + 2$ for all $k \ge 0$. The values commute, so $uvu^{-1}v^{-1}$ lies in $K$. On each three numbers $3k, 3k + 1, 3k + 2$ this is the commutator of two different exchanges with one common point. The exchanges do not commute, so it is not $e$ there. So $uvu^{-1}v^{-1}$ moves infinitely many numbers, and $K$ is everything.
:::

:::write dimension proof | No dimension for all spaces
For finite-dimensional real vector spaces $\dim V = \dim U + \dim V/U$ holds for every subspace $U$ of $V$. Somebody wants to give a whole number $d(V)$, perhaps a negative one, to *every* real vector space, so that isomorphic spaces get the same number, $d(V) = d(U) + d(V/U)$ always holds, and $d(\mathbb{R}) = 1$. Show that this is impossible.
+++ hint
Look for a space that stays the same if one dimension is taken away.
+++
Let $V$ be the space of all sequences $(v_0, v_1, v_2, \dots)$ of real numbers, and let $U$ be the subspace of those with $v_1 = v_2 = \dots = 0$. Then $U$ is isomorphic to $\mathbb{R}$. The map $(v_0, v_1, v_2, \dots) \mapsto (v_1, v_2, \dots)$ is linear from $V$ onto $V$, and its kernel is $U$. So $V/U$ is isomorphic to $V$. Then $d(V) = d(U) + d(V/U) = 1 + d(V)$, which is false for every whole number.
:::

::problem x.grp.renaming.place
