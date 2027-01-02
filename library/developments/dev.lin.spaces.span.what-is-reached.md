---
id: dev.lin.spaces.span.what-is-reached
title: What can be reached from a few vectors?
status: draft
commission: the reading "what-is-reached" of the inquiry "adding-scaling" in docs/proposals/levels (issue 1297)
checks: dev.lin.spaces.span.what-is-reached/checks/
mathematics: dev.lin.spaces.span.what-is-reached/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes: []
---

Three lamps stand in a row, all of them dark. You and Ben take turns. Whoever's turn it is builds a switch and joins it to one, two or all three of the lamps. To press a switch changes exactly its lamps: what was dark lights up, and what was lit goes out. There are two rules.

- Each new switch must make a state of the lamps possible that was not possible before.
- Whoever makes it possible to light *lamp 1 and no other* loses.

You begin.

::live lin-spaces/game

Ben is careful. As long as there is a switch that does not lose, he builds such a one. Play against him as often as you like: you lose. Let him begin, and you can make him lose, if you are as careful as he is. Then take four lamps, and it is the other way round.

:::write mistake line | Where was the mistake?
With three lamps whoever begins loses, if the other one is careful. Which of their moves was the mistake? Guess in one line.
:::

## Every switch doubles what is possible

Write a state of the lamps as a column with three entries, $1$ for a lit lamp and $0$ for a dark one. To save space we write it as a row. A switch for lamps $1$ and $2$ adds the vector $(1, 1, 0)$. To press it twice is to leave everything alone. So we calculate in the field with two elements, in which $1 + 1 = 0$, and the states form a [vector space][^space] over it. The order of pressing doesn't matter. Whatever one does with the switches, the result is a sum of some of their vectors.

[^space]: Things that can be added, and multiplied by the elements of a field, with the usual rules. A field is a set of numbers with which one can calculate as with fractions. A *subspace* is a part that contains $0$ and is not left by adding or scaling. [More about both](/read/dev.lin.spaces.laws.adding-and-scaling).

:::atom grp.linear.linear-span | Combinations and span
Let $S$ be a set of vectors in a vector space over a field $K$. A *combination* of vectors of $S$ is a finite sum $\lambda_1s_1 + \cdots + \lambda_ks_k$ with scalars $\lambda_i$ in $K$ and vectors $s_i$ in $S$. The set of all combinations is the *span* of $S$, written $\langle S \rangle$.
:::

The sum with no terms counts too, and it is $0$. So the empty set has the span $\{0\}$: before the first switch is built, the only possible state is the dark one.

Now count. At the beginning one state is possible, and after the first switch there are two. Build $a = (1, 1, 0)$ and then $b = (0, 1, 1)$, and there are four: $0$, $a$, $b$ and $a + b = (1, 2, 1) = (1, 0, 1)$.

:::pause
Let $R$ be the set of the states that are possible so far, and let $v$ be a new switch that does not lie in $R$. Why does the number of possible states exactly double?
+++
With $v$ one also reaches $v + r$ for each $r$ in $R$. No two of these are equal: if $v + r = v + r'$, then $r = r'$. And none of them was possible before. If $v + r$ were some $r'$ in $R$, then $v = r' - r$, and this lies in $R$ too.
:::

So $v + R$, the set of all $v + r$, is a second copy of $R$ beside the first. If the two met, in $v + r = r'$, then $v = r' - r$ would have been possible before. *If two ways lead to the same place, subtract one from the other.* We shall need this thought again and again. The copy $v + R$ is called a *translate* of $R$, or [a *coset*](/read/dev.lin.spaces.quotient.make-it-zero).

## Two halves

Let $t = (1, 0, 0)$ be the forbidden state, and $R$ the states that are possible now, without $t$.

:::pause
Which new switches $v$ lose?
+++
A new switch $v$ makes the states $v + r$ possible, with $r$ in $R$. It loses if one of them is $t$. Then $v = t - r$, and $-r$ lies in $R$ as well. So the switches that lose are exactly those in $t + R$.
:::

The losing switches are the vectors $t + r$: take a state that is possible, and change lamp $1$ in it. This is a copy of $R$ again, and it has nothing in common with $R$, since $t$ is new. The switches in $R$ are useless, and the first rule forbids them. What is left is safe.

$$\begin{array}{c|ccc} \text{built} & \text{useless} & \text{losing} & \text{safe} \\ \hline 0 & 1 & 1 & 6 \\ 1 & 2 & 2 & 4 \\ 2 & 4 & 4 & 0 \end{array}$$

(The switch without any lamp is counted among the useless ones.) After two safe switches [there are two halves and nothing between them][^halves]. Let us call such a board *finished*: every new switch loses. Whoever began has to build the third one.

[^halves]: ![halves]
  The eight states as corners of a cube, with $a$ and $b$ built. Dark: possible, and useless as a switch. Hollow: losing. Along the edge from $0$ to $t$, and along the three edges that are parallel to it, lamp $1$ changes.

With $n$ lamps there are $2^n$ states. After $k$ safe switches $2^k$ are useless, $2^k$ are losing, and together these are $2^{k+1}$. So there is a safe switch as long as $k < n - 1$, and none when $k = n - 1$. *A careful game with $n$ lamps has exactly $n - 1$ safe switches, whatever they are, and the next one loses.*

:::recall mistake
No move decided it. With three lamps, whoever begins and builds a losing switch early only loses sooner. Each careful game has the same length, so the number of lamps alone decides who has to build the losing switch. You wrote:
:::

:::note
*Other games of this kind.* [M. Anderson and F. Harary asked in 1987](https://doi.org/10.1007/BF01756028) who wins if two players choose elements of a finite commutative group in turn, and whoever first generates the whole group with them loses.
:::

## One line forbids it

On a finished board nobody can light lamp $1$ alone. You know this because you have counted. But how do you convince somebody who sees only the switches and goes on pressing? Look for a set of lamps of which every switch changes an even number.

::live lin-spaces/game show=even

Suppose that you have found one, and that lamp $1$ belongs to it. At first none of the marked lamps is lit. Every press changes their number by an even amount, so it stays even for ever. If lamp $1$ were lit alone, it would be one. This is the whole proof, and it doesn't ask how often anybody presses.

Nobody planned the marked lamps when the switches were built. Why is there such a set on every finished board? We know that the states fall into two halves, $R$ and $t + R$.

:::pause
Take two states and add them. In which half is the sum, if both lie in the same half? And if they lie in different ones?
+++
In the same half: $r + r'$ lies in $R$, and so does $(t + r) + (t + r') = r + r'$, because $t + t = 0$. In different halves: $(t + r) + r'$ lies in $t + R$.
:::

So the halves are added like even and odd numbers: if both states come from $t + R$, the two $t$ cancel, since $t + t = 0$. Let $T(x) = 0$ for the states $x$ in $R$, and $T(x) = 1$ for those in $t + R$. Then always $T(x + y) = T(x) + T(y)$, where $1 + 1 = 0$: the map $T$ is [linear][^linear]. Now a state is the sum of its lit lamps, each lit alone. So $T$ counts, up to even numbers, how many lit lamps are among those with the value $1$. *These are the marked lamps.* Lamp $1$ is one of them, since $T(t) = 1$.

And there is no other choice, except to mark nothing. For if a linear map is $0$ on $R$ and not everywhere, it has the value $1$ somewhere in $t + R$, and then on all of it.

[^linear]: It respects sums and multiples: $T(v + w) = T(v) + T(w)$ and $T(\lambda v) = \lambda T(v)$.

What the marked lamps prove holds over every field.

> If a linear map is zero on all vectors of $S$ and not zero on $v$, then $v$ is not in the span of $S$.

For the map is zero on every combination of vectors of $S$ too. We call such a map a *witness*. If its values are scalars, as here, the usual name is a *linear functional*.

::drills lamps

## Dials

Now replace the switches by dials, and let the brightness of a lamp be any rational number, at first $0$. A dial raises all its lamps by the same amount, as much as you like, or lowers them. A lamp may even go below zero. The rules are the same, and the forbidden state is lamp $1$ at $1$ and the others at $0$.

On the board are $a = (1, 1, 0)$ and $b = (0, 1, 1)$. With switches $c = (1, 0, 1)$ was useless, since it was $a + b$. With dials $a + b = (1, 2, 1)$, and $c$ is new. Ben builds it. Has he lost?

::live lin-spaces/lamps show=dials

:::write guess line
Why should it matter whether one has switches or dials? Guess in one line.
:::

He has lost, for $\tfrac12(a + c - b) = (1, 0, 0)$. Where does the half come from? Look for a witness on the board with $a$ and $b$. The sum $x + y + z$ is no longer one: at $a$ it is $2$. But $T(x, y, z) = x - y + z$ is zero on $a$ and on $b$, and it is $1$ at $t$. At $c$ it is $2$. So $c$ lies [two levels up][^levels]:

$$c = (b - a) + 2t .$$

[^levels]: ![levels]
  A slice through the space of the states of three lamps with dials. The numbers on the right are the values of $T$. What $a$ and $b$ make possible lies on level $0$, and $t$ on level $1$.

This one line holds for switches and for dials. With switches $2 = 0$. Then $c = b - a$ lies among the states that are possible already, and it is useless. With dials one can divide by $2$. Then $t = \tfrac12(c - (b - a))$, and $c$ loses.

:::recall guess
It is the number $2$ that matters. Dials can halve, and for switches $2$ is zero. You wrote:
:::

With dials, once $a$, $b$ and $c$ are built, each lamp can be lit alone, by symmetry, and so every state is possible. In every field in which $1 + 1$ is not $0$, the vectors $a, b, c$ span everything. Over the field with two elements they span only $\{0, a, b, c\}$, four of the eight states.

::drills fields

## There is no third case

With dials a board has infinitely many states as soon as one dial is built, and counting halves doesn't help. Could there be a board on which nobody can reach $t$, and yet no witness says why?

No. The careful player finds the witness, by playing on.

:::pause
Let $R$ be a subspace that does not contain $t$. You would like to add the vector $e$, but you must not: $t = r + \lambda e$ with $r$ in $R$. What do you learn about $e$?
+++
Here $\lambda \neq 0$, since $t$ is not in $R$. So one can divide, and $e = \lambda^{-1}(t - r)$. Up to something in $R$, the vector $e$ is a multiple of $t$.
:::

*A vector that must not be added is a multiple of $t$, up to something that is possible already.* For if $t = r + \lambda e$ with $r$ in $R$, then $\lambda \neq 0$, since $t$ is not in $R$, and so $e = \lambda^{-1}t - \lambda^{-1}r$.

> Let $S$ be a set of vectors in a vector space $V$ over $K$, and let $t$ be a vector that is not in the span of $S$. Then there is a linear map $T : V \to K$ that is zero on $S$ and has the value $1$ at $t$.

*Proof, if $V$ is spanned by finitely many vectors $e_1, \dots, e_n$.* Begin with $R = \langle S \rangle$. Go through $e_1, \dots, e_n$. If $e_i$ lies in $R$ already, pass over it. If it would make $t$ possible, refuse it. Otherwise add it to the board, and let $R$ grow to the new span. At the end $t$ is still not in $R$. Each $e_i$ that was not refused lies in $R$, and each one that was refused is $r + \mu t$ with $r$ in $R$ and a scalar $\mu$, as we have just seen. So every vector of $V$ is of the form

$$r + \lambda t \qquad \text{with } r \text{ in } R \text{ and } \lambda \text{ in } K ,$$

since sums and multiples of such vectors have this form too. And it is so in only one way. For if $r + \lambda t = r' + \lambda't$, subtract: $(\lambda - \lambda')t = r' - r$ lies in $R$. If $\lambda \neq \lambda'$, we could divide, and $t$ would lie in $R$.

Let $T(r + \lambda t) = \lambda$. If one adds two vectors, their $\lambda$ are added, and the same goes for multiples. So $T$ is linear. It is zero on $R$, which contains $S$, and $T(t) = 1$.

:::pause
Play it once, with dials on three lamps. Only $a = (1, 1, 0)$ is built, and $t = (1, 0, 0)$ is forbidden. Go through $e_1 = (1, 0, 0)$, $e_2 = (0, 1, 0)$ and $e_3 = (0, 0, 1)$. Which of them are refused, and which witness comes out?
+++
The first is $t$ itself and is refused. The second is refused too, for $a - e_2 = t$. So $e_2 = a - t$, and $T(e_2) = -1$. The third is harmless: with $a$ and $e_3$ the lamps $1$ and $2$ stay equally bright. So $T(e_3) = 0$, and the witness is $T(x, y, z) = x - y$. If somebody builds $b = (0, 1, 1)$ first, $e_3$ is refused as well, for $e_3 = b - e_2 = (b - a) + t$. Then $x - y + z$ comes out, the witness that we found before.
:::

If no finite list spans $V$, one never gets to a last vector in this way. [One can still finish the board](/read/dev.lin.bases.existence.always-a-basis), with a principle from set theory, and [the statement is true for every vector space](/read/dev.lin.dual.annihilator.equations-of-a-subspace). One says that the map *separates* $t$ from the subspace $\langle S \rangle$.

*What cannot be reached is forbidden by one equation.* With finitely many lamps, if a state is possible, somebody can name the combination, and if it is not, somebody can name a witness. Either answer fits on one line.

::live lin-spaces/lamps show=network

This also works the other way round. If no witness speaks against a state, it can be reached, even if nobody has said how. So one proves that [all the lamps of a hall can be lit](/read/dev.lin.dual.transpose.all-lamps-on) if each button changes its own lamp and the neighbours of this lamp.

## You know it, or you know nothing

Take a sheet of paper and a friend, and no lamps at all. Your friend draws three circles, numbers them, and secretly marks some of them, perhaps none. You may point at some of the circles and ask: *is the number of marked ones among these even or odd?* You would like to know whether circle $1$ is marked.

:::pause
You ask about circles $1$ and $2$, and then about $2$ and $3$. Both times the answer is "odd". Which sets can your friend have marked? What do you know about circle $1$?
+++
Either only $2$ is marked, or exactly $1$ and $3$ are. So you know nothing about circle $1$. But you know without asking that the number among $1$ and $3$ is even.
:::

On the board below there are four circles, and the page has marked some of them, or perhaps none. At first half of all sets contain circle $1$. Try to get a hunch: ask until circle $1$ is not certain yet, but more sets speak for one answer than for the other.

::live lin-spaces/secret

Nobody succeeds. Write a question as a vector again, with $1$ at the circles to which you point. Your friend's answer is then the value of a linear map, which counts the marked ones up to even numbers. So the answers to two questions, added, are the answer to their sum. *What lies in the span of your questions you know without asking.*

And if $t = (1, 0, 0, 0)$ is not in the span, there is a witness. It is zero on all your questions, and $1$ at $t$. Suppose that your friend changes the marks at exactly the circles that this witness counts: what was marked no longer is, and the others now are. Then every answer that you were given stays as it was, and the answer about circle $1$ is the other one. So the sets that fit your answers come in pairs, one with circle $1$ and one without. Exactly half of them contain it, as at the beginning.

This is the game with the lamps, move for move. Let two players ask in turn. Each must ask something to which the answer is not known yet, and whoever makes it known whether circle $1$ is marked loses. What was possible is now what is known.

The same holds over every field $K$. Let the secret be a linear map $V \to K$, and let its values on $S$ be told to you. If $v$ is in the span of $S$, you can calculate the value at $v$. If it is not, add multiples of a witness to the secret: the values on $S$ stay, and at $v$ every element of $K$ can occur. *In a vector space, what you are told on $S$ settles the value at $v$ exactly if $v$ can be reached from $S$.* [More can be asked in this way](/read/dev.lin.rank.factor.from-what-you-know).

## The smallest subspace

When we counted halves and when we looked for a witness, it did not matter how a vector of $R$ was put together. Three things mattered: $R$ contains $0$ and the switches, sums and multiples do not lead out of it, and it contains nothing that is not forced by this. In other words, $R$ is a subspace that contains the switches, and the smallest one. This describes the span completely.

The span is a subspace: a combination plus a multiple of a combination is again a combination. It contains every $s$ in $S$, since $s = 1s$. And if any subspace $U$ contains $S$, it contains all multiples and all sums of these, and so the whole span.

:::atom lin.spaces.span-closure | The span from outside
The span $\langle S \rangle$ is a subspace that contains $S$, and every subspace that contains $S$ contains $\langle S \rangle$. So it is the smallest subspace that contains $S$, and it is the common part of all of them.
:::

Combinations show what is there. Being the smallest is what one uses in proofs. Why is a switch $v$ useless if it lies in $\langle S \rangle$? The subspace $\langle S \rangle$ contains $S$ and $v$. So it contains the span of both. Nothing new, and there was no sum to write down.

In the same way one sees three facts, and none needs a calculation.

- $S$ is contained in $\langle S \rangle$.
- If $S \subseteq S'$, then $\langle S \rangle \subseteq \langle S' \rangle$.
- $\langle\langle S \rangle\rangle = \langle S \rangle$. Whoever has reached everything that can be reached cannot go further.

Any way of enlarging sets that obeys these three rules is called a *closure*. [Other subjects have closures of their own][^generated], and wherever you find one, the short proofs come with it.

[^generated]: If you know groups: [the smallest subgroup that contains a set](/atom/grp.foundations.generated-subgroup) obeys the same rules. Its elements are products of any length, made of elements of the set and their inverses. Sums are easier. Each vector is needed only once, since $\lambda s + \mu s = (\lambda + \mu)s$, while in a group $ghgh$ can in general not be shortened.

:::pause no
Lamps stand in an endless row, and each has a switch of its own. The switches are $e_0 = (1, 0, 0, \dots)$, $e_1 = (0, 1, 0, \dots)$, $e_2 = (0, 0, 1, \dots)$ and so on. Is $(1, 1, 1, \dots)$ in their span?
+++
It would be the sum of all of them. But a combination is a *finite* sum, and in a finite sum of multiples of the $e_n$ only finitely many places are not $0$. Conversely, every list with only finitely many places that are not $0$ is such a sum. So the span consists of these lists, over every field, and $(1, 1, 1, \dots)$ is not one of them. To add infinitely many vectors one must first say what this means, for instance with limits, and the rules of a vector space say nothing about it.
:::

::drills smallest

## Two players on one board

Now let Ann and Ben each have switches or dials of their own. Ann's reach the subspace $U$, and Ben's the subspace $W$, in the same space $V$. The states that one of them can make alone form the union of $U$ and $W$.

:::pause no
Ann can make $u$, and Ben cannot. Ben can make $w$, and Ann cannot. Is there one of them who can make $u + w$ alone?
+++
If Ann could, she could make $u + w$ and then take $u$ away. So she could make $w$, and this she cannot. In the same way Ben cannot do it, for otherwise he could make $u$.
:::

If $u + w$ were in $U$, then $w = (u + w) - u$ would be there too, and the same goes for $W$. So as soon as each of them can do something that the other cannot, [their union is left by a single sum][^cross].

[^cross]: ![cross]
  Two lines through $0$ in the plane. $u$ and $w$ lie in the union, and $u + w$ does not.

:::atom lin.spaces.union | The union of two subspaces
The union of two subspaces is a subspace only if one of them contains the other.
:::

And what can they do together? In a combination of Ann's and Ben's vectors collect Ann's terms into one vector $u$, and Ben's into one vector $w$.

:::atom lin.spaces.sum | The sum of two subspaces
Let $U$ and $W$ be subspaces of $V$. The set $U + W$ of all vectors $u + w$ with $u$ in $U$ and $w$ in $W$ is the smallest subspace that contains both.
:::

Five lamps stand in a row, as in one of the exercises above. Each has a button, which changes the lamp and its neighbours. Ann holds the buttons of lamps $1$ and $2$, and Ben those of $4$ and $5$. At first all lamps were dark, and now lamp $3$ alone is lit.

:::pause
Who was it?
+++
Nobody can tell. Ann's buttons are $(1, 1, 0, 0, 0)$ and $(1, 1, 1, 0, 0)$, and Ben's are $(0, 0, 1, 1, 1)$ and $(0, 0, 0, 1, 1)$. Ann lights lamp $3$ alone by pressing both of hers, and Ben by pressing both of his.
:::

When can one tell from $u + w$ what $u$ and $w$ were? Two ways lead to the same place, so subtract. If $u + w = u' + w'$, then

$$u - u' = w' - w .$$

The left side lies in $U$ and the right side in $W$. So this vector lies in both. Conversely, whatever vector $x$ they can both make can be moved across: $u + w = (u + x) + (w - x)$. With these buttons the only states that both can make are $0$ and lamp $3$ alone. So here each state of $U + W$ can come about in exactly two ways.

:::atom lin.spaces.sum | When the parts can be told
Every vector of $U + W$ is $u + w$ in only one way, with $u$ in $U$ and $w$ in $W$, if and only if $U \cap W = \{0\}$. Then the sum is called *direct*, and one writes $U \oplus W$.
:::

If moreover $U \oplus W$ is the whole space $V$, then $U$ and $W$ are called *complements* of each other. We have met this before. Let $Kt$ be the line of all multiples of $t$. On a finished board every vector is $r + \lambda t$ in only one way, so $V = R \oplus Kt$, and the witness reads off the second part. A line has in general many complements. On three lamps the line of $t$ has four, one for each set of marked lamps that contains lamp $1$, and a game can end with any of them: build for each lamp except lamp $1$ a switch that changes this lamp alone, if it is not marked, and this lamp together with lamp $1$, if it is.

:::note
*If you know groups.* For subgroups $H$ and $K$, every element of $HK$ is $hk$ in exactly as many ways as $H \cap K$ has elements. It is [the same argument](/atom/grp.cosets.product-fibres), if one keeps the order: for $x$ in both, $hk = (hx)(x^{-1}k)$.
:::

::drills parts

:::write whole-proof proof | One way or many, with nothing in front of you
Let $U$ and $W$ be subspaces of a vector space. Prove that every vector of $U + W$ can be written as $u + w$, with $u$ in $U$ and $w$ in $W$, in only one way, if and only if $U \cap W = \{0\}$.
+++
Let $U \cap W = \{0\}$ and $u + w = u' + w'$. Then $u - u' = w' - w$. This vector lies in $U$ and in $W$, so it is $0$. Hence $u = u'$ and $w = w'$.

Conversely let the writing be unique, and let $x$ be in $U \cap W$. Then $0 = 0 + 0 = x + (-x)$, where $x$ is in $U$ and $-x$ is in $W$. By uniqueness $x = 0$.
:::

## A tempting mistake

Two careful games on three lamps have ended with different sets of marked lamps, and we look at the finished boards without the switches that lost. On neither can one light lamp $1$ alone. Now somebody puts all the switches of both on one board.

:::pause yes
Can one light lamp $1$ alone now?
+++
Let $W$ and $X$ be what the two boards reach. Each is half of the eight states, and they are different. So $X$ contains a state that is not in $W$. For the first board this is a new switch, and on a finished board every new switch loses.
:::

On a finished board every new switch loses, and the other board has one that is new. So together they can always light lamp $1$ alone, although neither board can do it by itself. Now compare this with a rule that looks quite natural. For sets, what $U$ has in common with $W \cup X$ is made of what it has in common with $W$ and with $X$. For subspaces the sum has taken the place of the union.

:::atom lin.spaces.false-distributive | Meeting a sum
For all subspaces $U$, $W$, $X$ of a vector space, $U \cap (W + X) = (U \cap W) + (U \cap X)$.
:::

Take for $U$ the two states $0$ and $t$, and for $W$ and $X$ the two boards. On the left $W + X$ contains $t$, so the left side is $U$. On the right $U$ has only $0$ in common with each of the boards, so the right side is $\{0\}$. [Three different lines through $0$ in a plane][^trap] do the same over every field.

[^trap]: ![trap]
  $W + X$ is the whole plane. A vector on the line $U$, with its two parts. In coordinates: let $(p, q) \neq 0$ lie on $W$ and $(r, s) \neq 0$ on $X$. The lines are different, so $D = ps - qr$ is not $0$, and every $(x, y)$ is $\frac{sx - ry}{D}(p, q) + \frac{py - qx}{D}(r, s)$.

Where does the argument for sets break? A point of $W \cup X$ lies in $W$ or in $X$. A vector of $W + X$ is $w + x$, and it may lie in neither.

The right side always lies in the left side. And one useful case is safe. If $W$ is contained in $U$, the two sides are equal: if $u = w + x$ is in $U$, then so is $x = u - w$. [Subgroups obey a rule of the same kind][^dedekind].

[^dedekind]: There the set $WX$ of all products $wx$ stands in place of the sum, and it need not be a subgroup: if $W \subseteq U$, then $U \cap WX = W(U \cap X)$. This is called [Dedekind's law](/atom/grp.cosets.dedekind-law).

::drills trap

## Where one cannot divide

The proof that there is always a witness divided twice by a scalar: when a vector was refused, and when we saw that $r + \lambda t$ can be written in only one way. Take the dividing away. There is one lamp, and its brightness is a whole number. A dial has a *step*, a positive whole number, and each turn raises or lowers the brightness by this step. Forbidden is the brightness $2$. Ann has built a dial with step $4$.

:::pause
Ben must build a dial that makes something new possible. Is there one that doesn't lose?
+++
No. With step $4$ one reaches the multiples of $4$, so Ben's step $w$ is not one of them. If $w$ leaves the remainder $2$ on division by $4$, he reaches $w - 4k = 2$ at once. If $w$ is odd, then $2w$ leaves the remainder $2$, and he reaches $2$ in the same way.
:::

The board is finished: every new dial loses. But there are no two halves any more. The multiples of $4$ are possible, and $2$ plus a multiple of $4$ is losing. The odd steps lose too, and they lie in neither of the two sets. The step $1$ loses because twice $1$ is $2$, and nobody can turn this round and get $1$ from $2$.

And there is no witness, at least not among the whole numbers. If a map $T$ from the whole numbers to themselves respects sums and $T(4) = 0$, then $4\,T(1) = 0$. So $T(1) = 0$, and $T$ is zero everywhere. What forbids the brightness $2$ is the remainder on division by $4$. Its values lie in another world, in which four times $1$ is $0$.

So with whole numbers you can know more than you can reach. A shop sells eggs only in boxes of four, all eggs at the same price, and a box costs $12$. You cannot buy two eggs. But you know what two eggs cost.

Go back to dials that can be turned by any rational amount. There one can divide, but when we left the switches we lost the count. Does every careful game with such dials and $n$ lamps also have $n - 1$ safe moves? It does, but one cannot see it by doubling, for a board with a dial has infinitely many states from the first move on. One has to [exchange one vector for another](/read/dev.lin.dimension.size.changing-places), and what one finds is called the dimension.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that something can be reached, build it. To show that it cannot, find a linear map that is zero on all you may use and not zero on it. In a vector space one of the two is always there.
- If you are told the values of a secret linear map $V \to K$ on $S$, and nothing else about it, you know its value at $v$ exactly if $v$ is in the span of $S$. Otherwise every value is still possible.
- If two ways lead to the same place, subtract one from the other, and ask where the difference lies.
- The same vectors, written with $0$ and $1$, may reach everything over one field and less over another. Look at the numbers by which you divide. In the field they must not be $0$.
- In a proof, use that the span is the *smallest* subspace, and leave the sums alone.
- The union of two subspaces is a subspace only if one contains the other. What they reach together is their sum.
:::

## Problems

:::write six-lamps short | Six lamps
Six lamps are dark. This time the forbidden state is the one in which *all six* are lit. Three switches have been built, one for lamps $1$ and $2$, one for lamps $2$ and $3$, and one for lamps $4$, $5$ and $6$. How many more safe switches will a careful game have? Find *all* sets of lamps that prove that the forbidden state is not possible yet. Then choose one of these sets, and build the switches that end the game with just this set.
+++
Each of the three switches was new, so $2^3 = 8$ states are possible. A board on six lamps is finished with $2^5 = 32$. So there will be two more safe switches.

Every switch has to change an even number of the marked lamps. Because of the first two, either all of the lamps $1, 2, 3$ are marked or none. Because of the third, none or two of the lamps $4, 5, 6$ are marked. And if all six are lit, the number of lit lamps among the marked ones must be odd. So $1, 2, 3$ are marked, and there are four sets: $\{1, 2, 3\}$, $\{1, 2, 3, 4, 5\}$, $\{1, 2, 3, 4, 6\}$ and $\{1, 2, 3, 5, 6\}$.

For $\{1, 2, 3\}$ build a switch for lamp $4$ alone and one for lamp $5$ alone. Both are new, neither changes a marked lamp, and now $32$ states are possible. Every careful game that goes on from the three given switches ends with exactly one of the four sets.
:::

:::write whole-steps proof | Brightness six
There is one lamp, and its brightness is a whole number, at first $0$. Each dial has a positive whole number as its step, and each turn raises or lowers the brightness by this step. Ann and Ben take turns to build dials, and Ann begins. Each new dial must make a new brightness possible, and whoever makes $6$ possible loses. Ben says: "With $n$ lamps there are $n - 1$ safe moves. We have one lamp, so there is none, and whoever begins loses." Is he right? Find all first steps with which Ann wins, if both play as well as they can.
+++
He is not right. His count needs a field, and whole numbers cannot be divided. If Ann builds the step $4$, she has not lost, for $6$ is not a multiple of $4$.

What is possible at any time? If exactly the multiples of $d$ are possible, with $d$ positive, and a dial with step $w$ is added, one reaches exactly [the multiples of the greatest common divisor](/read/dev.nt.division.linear-equation.reached-from-two) of $d$ and $w$. It divides both numbers, so it divides everything that is reached, and it is itself a sum of a multiple of $d$ and a multiple of $w$. So after the first move the state of the game is one number $d$. A new dial replaces it by a divisor of $d$ that is smaller than $d$, and every such divisor can be had: take it as the step. Whoever arrives at a divisor of $6$ loses.

So a step $d$ that does not divide $6$ is safe for Ann. Ben then needs a divisor of $d$, smaller than $d$, that does not divide $6$ either. If there is none, he loses. If there is one, he takes the smallest of them, and now Ann finds none and loses. So Ann wins exactly with those $d$ that do not divide $6$, while all smaller divisors of $d$ do.

These are $4$, $9$ and the prime numbers from $5$ on. They have the property. And if $d$ is divisible by none of them, its only prime factors are $2$ and $3$, each at most once, so $d$ divides $6$. Therefore every other $d$ that does not divide $6$ has one of them as a smaller divisor. With $12$, for instance, Ann loses, for Ben answers $4$.
:::

::problem x.lin.spaces.even-odd

:::write network proof | A network of lamps
Finitely many lamps are given, and some switches. Each switch joins two of the lamps and changes both. Suppose that one can walk from any lamp to any other along switches. All lamps are dark. Show that exactly those states can be reached in which the number of lit lamps is even. What changes if one cannot walk from every lamp to every other?
+++
Each switch changes two lamps, so the number of lit lamps stays even. In other words, the sum of all entries is a witness against every other state.

For the other half, look for the simplest states with an even number of lit lamps: two lamps $p$ and $q$, and no other. Take a walk from $p$ to $q$ that visits no lamp twice. (If a walk comes back to a lamp, leave out the round trip.) Press each switch on it once. Every lamp strictly between is changed twice, and $p$ and $q$ once. So this state can be reached. If an even number of lamps is lit, put them in pairs. The state is the sum of the states of the pairs, so it can be reached too.

If one cannot walk everywhere, the lamps fall into pieces, in each of which one can. A switch belongs to one piece. So a state can be reached exactly when the number of lit lamps is even in every piece. For each piece there is a witness of its own.
:::

:::write many-together proof | Can smaller spaces fill a large one?
Two subspaces never fill a space together if each is smaller than the whole. Three can: over the field with two elements the four states $0, a, b, a + b$ are the union of $\{0, a\}$, $\{0, b\}$ and $\{0, a + b\}$. Can a vector space over the rational numbers be the union of finitely many subspaces, each of them smaller than the whole space?
+++
No. One may first try to repeat the argument for two: take $u$ only in the first subspace and $w$ only in the second. But now $u + w$ may lie in the third, as it does with switches. One sum is not enough. With dials, however, there are many sums to choose from, $w + u$, $w + 2u$, $w + 3u$ and so on, and only finitely many subspaces to catch them.

Suppose that $V$ is the union of the subspaces $U_1, \dots, U_n$, none of them the whole of $V$. Leave out, one after another, those that are not needed, that is, those contained in the union of the others. At least two remain, since no single one is $V$. Now some vector $u$ lies in $U_1$ and in no other $U_i$. And some $w$ does not lie in $U_1$, for $U_1$ is not $V$.

Look at the vectors $w + \lambda u$ for all rational numbers $\lambda$. None lies in $U_1$, for otherwise $w$ would. How many can lie in $U_2$? If $w + \lambda u$ and $w + \mu u$ both do, with $\lambda \neq \mu$, subtract: $(\lambda - \mu)u$ lies in $U_2$. Divide, and $u$ does, which is false. So $U_2$ contains at most one of them, and the same holds for each other $U_i$. Together they contain at most $n - 1$ of these vectors. But there are infinitely many, and every vector of $V$ lies in some $U_i$.

We used of the rational numbers only that there are infinitely many, so the same holds over every infinite field. Over a field with $q$ elements the argument says that at least $q + 1$ subspaces are needed. With $q = 2$ these are the three from above.
:::
