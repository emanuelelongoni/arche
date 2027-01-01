title: The pile that changes nothing
question: What have groups, rings and lattices in common?
design: structures
needs: remainders on division, maps between sets, equivalence relations, how to follow a proof
colour: #7b3f00
form: chapters

# Sand
@ Can one add heaps of sand?

A small board with four fields, and sand on it. A field may carry up to three grains. As soon as there are four or more, it *topples*: four grains leave it, one to each side. If there is no field on that side, the grain falls off the board.

A field that has received a grain may now topple in its turn, and give one back. When does it end? And if several fields are ready at the same time, which one goes first?

Two boards can be added: put the grains of both together, field by field, and let everything topple until nothing moves any more.

:::piece sand
:::

*Press a field of the first or of the second board to put a grain on it.* The third board is their sum, after all toppling. Is there a second board that leaves the first one as it is? The empty board does. *Look for another one.*

It is not clear at all that this is a kind of adding. Two people who let the same heap topple in different orders might end with different boards. Let us see.

:::try ends
Show that the toppling comes to an end, whatever the order, on every board with finitely many fields.
+++ A hint
Grains never become more. A field at the edge loses one for ever each time it topples.
+++ Another hint
If a field topples without end, what happens to its neighbour?
+++ Ours
The number of grains on the board never grows. A field at the edge sends at least one grain off the board whenever it topples. So it can topple only finitely often.

Suppose that some field toppled without end. Each time it would give a grain to its neighbour on the left, if it has one. Then the neighbour would receive infinitely many grains, and as it can never hold more than there are on the whole board, it too would have to topple without end. In this way we go on to the left until we reach the edge. But a field there topples only finitely often.
:::

:::try order
Now the main thing. Two people begin with the same heap and topple until nothing moves. Show that each field has toppled equally often for both, and that both have the same board at the end.
+++ A hint
Suppose the first has finished. Let the second one topple step by step, and look at the first moment at which some field $f$ topples more often than it did for the first person.
+++ Another hint
Until then every neighbour of $f$ has toppled at most as often as for the first person. So how many grains can $f$ hold?
+++ Ours
For the first person let field $f$ topple $s_f$ times. At the end there are fewer than four grains on each field.

Suppose that for the second person some field topples more often than that, and let $f$ be the field where this happens first. Just before this step $f$ has toppled exactly $s_f$ times, and each neighbour $g$ at most $s_g$ times. So $f$ has lost as many grains as in the first person's final board and has received at most as many. So it holds fewer than four and cannot topple. This is a contradiction.

So for the second person no field topples more often than for the first. The same holds the other way round. Thus the numbers agree. The final board is known from the first heap and from how often each field has toppled, so it is the same.
:::

:::law The order does not matter
On a finite board every heap comes to rest after finitely many topplings. The board at the end does not depend on the order in which they are done.
:::

[Per Bak, Chao Tang and Kurt Wiesenfeld introduced the toppling sand in 1987, and three years later Deepak Dhar saw that it can be added](https://en.wikipedia.org/wiki/Abelian_sandpile_model). We write $P \oplus Q$ for the sum of two boards that are at rest.

:::try adding
Show that $P \oplus Q = Q \oplus P$ and $(P \oplus Q) \oplus R = P \oplus (Q \oplus R)$.
+++ A hint
Compare both with the board that one gets by putting $P$, $Q$ and $R$ together at once.
+++ Ours
The first is clear, since the heap is the same. For the second put all grains of $P$, $Q$ and $R$ on one board. One may begin by toppling only as the grains of $P$ and $Q$ alone allow it. The grains of $R$ do not disturb this, since a field that has four grains without them has four with them. After that the board is $P \oplus Q$ with $R$ on top, and one goes on until everything is at rest. This is one possible order, and it gives $(P \oplus Q) \oplus R$. In the same way one can begin with $Q$ and $R$. By the law both end alike.
:::

So one can calculate with sand. There are four fields with $0, 1, 2$ or $3$ grains, that is $256$ boards at rest, and an operation that takes two of them to a third. It has the two laws that we know from adding numbers, and the empty board plays the part of zero.

And there is something else that numbers do not do. Put a grain on the empty board. However much sand you add from now on, the empty board never comes back.

:::try never
Show it: if $P$ is not the empty board and $Q$ is any board at rest, then $P \oplus Q$ is not empty.
+++ Ours
Before the toppling there is a grain somewhere. If nothing topples, it is still there. If something topples, look at the last field that does. It has a neighbour, since the board has more than one field, and the neighbour has just received a grain. Nothing topples afterwards, so it keeps it.
:::

:::answer 0
Sand, numbers and the hours of a clock can be added. Other things can be multiplied, or compared. **What have groups, rings and lattices in common?** Give a first answer: what must be there, so that one can speak of *calculating* at all?
:::

# The piles that return
@ What is left when one adds for ever?

The empty board does not come back. Are there boards that do come back, from wherever one begins?

:::try full
Show that the board with three grains on each field can be reached from every board at rest by adding a suitable one.
+++ Ours
From $P$ add on each field what is missing to three. This is again a board at rest, and nothing topples.
:::

Let us call a board *returning* if for every board $P$ at rest there is a $Q$ at rest with $P \oplus Q$ equal to it. From such a board one can never get lost: whatever is added, there is a way back. The full board is returning, the empty one is not.

Now forget the sand for a moment. The question can be asked wherever there is an operation. Take the last digit of a product. Among the digits $0, 1, \dots, 9$ we calculate $4 \cdot 7 = 8$ and $5 \cdot 6 = 0$. Look only at $2, 4, 6, 8$.

:::try six
Write down the table of products for $2, 4, 6, 8$. Which of them plays the part of the one?
+++ Ours
$$\begin{array}{c|cccc} & 2 & 4 & 6 & 8 \\ \hline 2 & 4 & 8 & 2 & 6 \\ 4 & 8 & 6 & 4 & 2 \\ 6 & 2 & 4 & 6 & 8 \\ 8 & 6 & 2 & 8 & 4 \end{array}$$
The digit $6$ changes nothing: $6 \cdot 2 = 2$, $6 \cdot 4 = 4$, $6 \cdot 8 = 8$, $6 \cdot 6 = 6$. In each row every digit occurs once, so one can also divide: from $2$ one comes to $8$ by $4$. These four digits are a group, and its one is $6$.
:::

So inside a world with the one $1$ there is another world with a one of its own. This happens all the time.

:::piece powers
:::

*Choose a number $n$ and a number $a$.* The path shows the last remainder of $a, a^2, a^3, \dots$ on division by $n$. First comes a piece that is never seen again, perhaps of length zero, and then a ring. The marked number on the ring satisfies $e \cdot e = e$.

:::try ring
A finite set has an operation with $(xy)z = x(yz)$. Take one element $a$ and its powers $a, a^2, a^3, \dots$ Show that one of the powers satisfies $e \cdot e = e$.
+++ A hint
Two powers must be equal: $a^s = a^{s+p}$ with $p \ge 1$. What does this say about $a^k$ for larger $k$?
+++ Another hint
You want $a^{2k} = a^k$. When is this so?
+++ Ours
The set is finite, so $a^s = a^{s+p}$ for some $s, p \ge 1$. Multiply by further factors $a$: then $a^k = a^{k+p}$ for all $k \ge s$, and so $a^k = a^{k + mp}$ for all $m \ge 0$. Take for $k$ a multiple of $p$ that is at least $s$. Then $a^k = a^{k+k} = a^k \cdot a^k$.
:::

:::law The group in the middle
Let $S$ be a finite set with at least one element and an operation with $xy = yx$ and $(xy)z = x(yz)$. Let $K$ consist of all $k$ that can be reached from everywhere: for each $s$ in $S$ there is a $t$ in $S$ with $st = k$. Then $K$ is not empty, if $k$ is in $K$ then so is $sk$ for every $s$ in $S$, and with this operation $K$ is a group.
:::

:::try kernel
Prove the law. First find one element of $K$. Then show that one can divide in $K$.
+++ A hint
Multiply all elements of $S$ with each other.
+++ Another hint
Given $k$ and $l$ in $K$, you want an $x$ *in $K$* with $kx = l$. One knows that $l$ can be reached from $k^2$.
+++ Ours
Let $p$ be the product of all elements of $S$, each taken twice. For each $s$ one can put a factor $s$ in front, and the rest is a $t$ with $st = p$. So $p$ is in $K$.

If $k$ is in $K$ and $s$ in $S$, then for each $r$ there is a $t$ with $rt = k$, and $r(ts) = ks = sk$. So $sk$ is in $K$.

Let $k$ and $l$ be in $K$. As $k^2$ is an element of $S$ and $l$ can be reached from everywhere, there is a $t$ with $k^2t = l$. Put $x = kt$. It is in $K$, and $kx = l$. So in $K$ one can divide. In particular there is an $e$ in $K$ with $ke = k$. Each $l$ in $K$ is $kx$, and so $le = kxe = kex = kx = l$. So $e$ changes nothing in $K$. And each $k$ has an $x$ in $K$ with $kx = e$. This is a group.
:::

So the sand contains a group: the returning boards. In it there must be a board that changes nothing in all the others, and it is not the empty one.

:::try identity
Which board with four fields is it? Find a recipe that works for every board.
+++ A hint
A returning board $x$ with $x \oplus x = x$, or with $x \oplus s = s$ for a single returning $s$, must be it. Why?
+++ Another hint
Put six grains on each field, and let them topple. Call the result $s$. How many grains must one add to $s$ to have six on each field again?
+++ Ours
In a group $xs = s$ is true only for the one, since one can divide by $s$.

For four fields it is the board with two grains on each field. Adding it to itself gives four on each. All fields topple once, each loses four and gets one from each of its two neighbours. So two remain. It is returning, by the recipe below.

*The recipe.* Put six on each field and let it topple. The result is $s$. Then put $6 - s$ on the fields, that is as many as are missing to six in each field, and let this topple. The result is $x$.

Both are returning. For each field got at least three grains, so each board $P$ at rest can be filled up with a further heap $H$ to the same heap, and if $H$ is allowed to topple first, we get a board $Q$ at rest with $P \oplus Q = s$, or $= x$. And $x \oplus s$ is what remains when $6 - s$ and $s$ are put together, that is six on each field. So $x \oplus s = s$.
:::

On the board with nine fields the recipe gives
$$\begin{array}{ccc} 2 & 1 & 2 \\ 1 & 0 & 1 \\ 2 & 1 & 2 \end{array}$$
On larger boards it gives strange and beautiful pictures, and nobody has fully described them.

Now for the words. The returning boards are closed under $\oplus$: two of them give a third. Are they a *part* of the world of all boards, as the even numbers are a part of all numbers?

:::try part
The answer depends on what one has agreed to name. Suppose that the world of the boards has the operation $\oplus$ and, as a second thing with a name, the empty board. Which of the following are closed under everything that has a name: the returning boards; the empty board alone; the full board alone; the returning boards together with the empty one?
+++ Ours
The returning boards are closed under $\oplus$ but do not contain the empty board. So they are a part if only $\oplus$ has a name, and they are none if the empty board has one too. The empty board alone is a part in both cases, since it gives itself. The full board alone is none: twice the full board gives six on each field and is not at rest, and what remains is the $s$ of the recipe, two on each field. The returning boards with the empty one are a part in both cases.
:::

The same happens with whole numbers. If only adding has a name, the positive numbers are a part. If "minus" has a name too, they are not. The set has not changed, and the numbers have not changed. What has changed is what one is allowed to do.

*An algebra is a set in which certain operations have names.* An operation takes one, two, three or more things and gives one, and a thing with a name, such as zero, is an operation that takes nothing. A *part* is a subset from which no named operation leads out.

:::read R:dev.alg.structures.homomorphisms.which-keys | Which keys are on the calculator?
Naming operations, the parts that belong to them, and the maps that respect them.
:::

:::try endings
Back to digits. We look at the last *two* digits of a product. Which endings $e$ satisfy $e \cdot e = e$? Show that for the last $k$ digits, $k \ge 1$, there are always exactly four of them.
+++ A hint
$e^2 - e = e(e - 1)$ should be divisible by $10^k = 2^k 5^k$. Can the factor $2$ be divided between $e$ and $e - 1$?
+++ Ours
Of $e$ and $e - 1$ only one is even, and at most one is divisible by $5$. So $2^k$ divides one of them entirely, and so does $5^k$. This leaves four cases: $e$ leaves the remainder $0$ or $1$ on division by $2^k$, and $0$ or $1$ on division by $5^k$. As $2^k$ and $5^k$ have no common factor, each case has exactly one solution below $10^k$.

For two digits they are $00$, $01$, $25$ and $76$. For three digits $000$, $001$, $625$ and $376$. Each is the one of a group of its own: for instance $76 \cdot 24 = 1824$, which ends in $24$.
:::

# One, two, many
@ What may one forget and still calculate?

Somebody can count only like this: one, two, many. Can they add?

One and one is two. One and two is many. Two and many is many. Many and many is many. It works without a hitch. Now somebody who counts: one, two, three or four, many. Is one more than "three or four" still "three or four", or is it many? They cannot say.

So some things may be forgotten, and others not. Paint the things in colours, and look only at the colours. *Does the colour of the result depend only on the colours of what was put in?*

:::piece forget
:::

*Choose an operation and paint the twelve numbers.* The line says whether one can still calculate with the colours alone, and if not, where it goes wrong.

:::try clock
Take the clock, with adding. Which colourings are allowed? Then take "the larger of the two". Find all allowed colourings here as well.
+++ A hint
On the clock: let $0$ and $d$ have the same colour. Then $1$ and $d + 1$ do too.
+++ Another hint
For the larger of two: let $x \le y \le z$, and let $x$ and $z$ have the same colour. What about $y$?
+++ Ours
*Clock.* Let $0$ and $d$ have the same colour, $d \neq 0$, and let $d$ be the smallest such number. Adding the same thing to both keeps the colours equal. So $x$ and $x + d$ have the same colour for each $x$. If $x$ and $x + r$ are of the same colour for some $x$, then so are $0$ and $r$, by adding $-x$. Divide $r$ by $d$: the remainder $r'$ has the colour of $0$ too, and is smaller than $d$, so $r' = 0$. Also $12$ stands for $0$, so $d$ divides $12$. So the colours are the remainders by a divisor $d$ of $12$. There are six colourings, for $d = 1, 2, 3, 4, 6, 12$.

*The larger one.* If $x$ and $z$ have the same colour, then so have $\max(x, y) = y$ and $\max(z, y) = z$. So each colour fills a stretch without gaps. Every division into such stretches is allowed: if $a, a'$ are in one stretch and $b, b'$ in one, the larger of $a, b$ lies in the higher of the two stretches, and so does the larger of $a', b'$. With twelve numbers there are eleven places where a new stretch may begin. That makes $2^{11} = 2048$ colourings.
:::

:::law One place at a time
Let an algebra be coloured. One can calculate with the colours alone if and only if the following holds for each named operation and each of its places: if only the thing in this place is exchanged for another one of the same colour, the colour of the result stays the same.
:::

*Proof.* If one can calculate with colours, the condition is a special case. Conversely, to go from $a_1, \dots, a_n$ to $b_1, \dots, b_n$ with the same colours, exchange one after the other. The colour of the result never changes. $\square$

[This is the first thing to know about every algebra whatever](A:alg.structures.quotient). A colouring of this kind is called a *congruence*, and the colours, with the operations that they inherit, are the *quotient*. The clock with $12$ hours forgets its way to clocks with $6$, $4$, $3$ and $2$ hours, and to the clock with a single one.

On the clock all colours occur equally often. With "the larger one" they need not. What makes the difference?

:::try same
Let the operations contain those of a group. Show that in every allowed colouring all colours occur equally often, and that the set of things with the colour of the one already gives away the whole colouring.
+++ A hint
How does one get from the things coloured like $e$ to those coloured like $a$, and back?
+++ Ours
If $n$ has the colour of $e$, then $an$ has the colour of $ae = a$. If $b$ has the colour of $a$, then $a^{-1}b$ has the colour of $a^{-1}a = e$. So $n \mapsto an$ and $b \mapsto a^{-1}b$ are maps between the two sets that undo each other. The sets are equally large. And $b$ has the colour of $a$ exactly if $a^{-1}b$ has the colour of $e$. So the colour class of $e$ tells everything.
:::

It is division that carries the classes onto each other. In [groups, rings and vector spaces](A:alg.structures.one-class) one class is enough. This is where one speaks of normal subgroups, of ideals and of subspaces: each is the class of the neutral element. In the row of numbers with "the larger one" no class knows what the others do.

Now back to one, two, many. What else can be forgotten about the whole numbers, if one wants to go on adding?

:::try counting
Take $1, 2, 3, \dots$ with addition. Show that for each allowed colouring, except the one in which all colours are different, there are numbers $s \ge 1$ and $p \ge 1$ such that $x$ and $y$ have the same colour exactly if $x = y$, or if $x$ and $y$ are both at least $s$ and $p$ divides $x - y$.
+++ A hint
Let $s$ be the smallest number that shares its colour with a different one, and let $p$ be the smallest positive distance between two numbers of the same colour.
+++ Another hint
Show first that $s$ and $s + p$ have the same colour. You know that $s$ and $s + d$ do for some $d \ge 1$, and so $s$ and $s + kd$ for all $k$.
+++ Ours
Write $x \sim y$ for "the same colour". If $x \sim y$, then $x + c \sim y + c$.

Take $s$ and $p$ as in the hint. There is an $a$ with $a \sim a + p$, and so $c \sim c + p$ for all $c \ge a$. The number $s$ has a partner, which is larger by the choice of $s$, so $s \sim s + d$ with $d \ge 1$. Adding $d$ again and again gives $s \sim s + kd$ for all $k \ge 0$. Choose $k$ so large that $s + kd \ge a$. Then
$$s \sim s + kd \sim s + kd + p \sim s + p .$$
The last step comes from $s + kd \sim s$ by adding $p$. So $x \sim x + p$ for every $x \ge s$, and all numbers from $s$ on whose distance is a multiple of $p$ have the same colour.

Conversely let $x \sim y$ and $x < y$. Then $x \ge s$ by the choice of $s$. Divide: $y - x = qp + r$ with $0 \le r < p$. Then $x \sim y \sim x + r$. As $p$ was the smallest distance, $r = 0$.
:::

"One, two, many" is $s = 3$ and $p = 1$. A clock is $s = 1$. In general there is a stretch that is never seen again, and then a ring. We have met this picture: it is the path of the powers of $a$. Counting how often $a$ is multiplied, one adds, and what the result can still tell about the number of factors is a colouring of the numbers $1, 2, 3, \dots$ of exactly this kind.

:::try signs
The sign of a number: positive, negative, zero. For which of the operations $+$, $-$, $\cdot$ may one forget everything about the whole numbers except the sign? Which colourings are allowed for a *field*, such as the rational numbers, where $+$, $-$ and $\cdot$ are named?
+++ A hint
For the field: let two different numbers $x$ and $y$ have the same colour. Subtract and multiply.
+++ Ours
For $\cdot$ one may: the rule of signs says so. For $+$ one may not. Positive plus negative can be anything: $3 + (-2)$, $2 + (-2)$ and $2 + (-3)$ have three different signs. The same for $-$.

In a field, if $x$ and $y$ have the same colour and $x \neq y$, then $x - y$ has the colour of $0$. Multiply by $\frac{z}{x - y}$: then $z$ has the colour of $0$, for each $z$. So all things have one colour. A field can forget nothing, or everything.
:::

:::answer 1
**What have groups, rings and lattices in common?** You know now what a part is, and what may be forgotten. Neither needs to know what is being calculated with. Which things did need it?
:::

# Two clocks for the sand
@ How does one look into something without taking it apart?

Let us go back to the board with four fields,
$$\begin{array}{cc} a & b \\ c & d \end{array}$$
where the letters say how many grains there are. While it topples, almost everything changes. The number of grains changes too, since some fall down. Is there anything that does not?

:::try hold
When field $a$ topples, $a$ becomes smaller by $4$, and $b$ and $c$ larger by $1$ each. Look at $a - d$. How does it change when one of the four fields topples? What stays the same?
+++ Ours
If $a$ topples, $a - d$ falls by $4$. If $d$ topples, it rises by $4$. If $b$ or $c$ topples, $a$ and $d$ both get one grain, and $a - d$ stays. So *the remainder of $a - d$ on division by $4$* never changes.
:::

This is a clock with four hours that one can hang on the board. A grain on $a$ moves its hand one hour on, a grain on $d$ one hour back, and toppling does not move it at all. So one knows at once whether two heaps can come to the same end: if the clock shows different hours, they cannot.

What can one put on a clock? Let a grain on the four fields move the hand by $\alpha, \beta, \gamma, \delta$ hours. The clock has $n$ hours. When $a$ topples, the hand goes back by $4\alpha$ and forward by $\beta + \gamma$. So one needs
$$4\alpha = \beta + \gamma, \quad 4\beta = \alpha + \delta, \quad 4\gamma = \alpha + \delta, \quad 4\delta = \beta + \gamma$$
on this clock.

:::try best
Find a clock with $24$ hours that toppling does not move and on which a grain on $a$ moves the hand by one hour.
+++ A hint
$\alpha = 1$. Try $\beta = \gamma$ first.
+++ Another hint
Then $4 = 2\beta$. Take $\beta = \gamma = 2$. What must $\delta$ be?
+++ Ours
With $\alpha = 1$ and $\beta = \gamma = 2$ the second demand is $8 = 1 + \delta$, so $\delta = 7$. The last one is $28 = 4$ on the clock, and this is right for $24$ hours. So the hand stands at $a + 2b + 2c + 7d$.
:::

:::piece clocks
:::

*Press a field to put a grain on it, then let it topple, one field at a time.* The large clock shows $a + 2b + 2c + 7d$, with $24$ hours. The small one shows $b + 7c + 4d$, with $8$ hours. Try to bring both hands to the top with something other than the empty board.

A map from one algebra to another *respects* the operations if it does not matter whether one calculates first and then maps, or the other way round. The clocks do this: adding boards moves the hands by the sum of the hours. To forget and to map with respect are the same thing. If one paints together what the map takes to the same place, one can calculate with the colours. And in turn the way from a thing to its colour respects the operations.

How much do the two clocks see?

:::law Two clocks see everything
On the board with four fields, a returning board is known if one knows what its two clocks show. Every pair of hours occurs, for exactly one returning board. So there are $24 \cdot 8 = 192$ returning boards. If one adds two boards, the hours are added on both clocks.
:::

The last sentence and the clocks we have. For the rest call two heaps *related* if one can get from one to the other by topplings done or undone, where fields may hold any whole number of grains for the time being, negative ones too.

:::try related
Show that two *returning* boards that are related are equal.
+++ A hint
Let $k$ and $l$ be related. Undoing topplings of $k$ is the same as doing them for $l$: there are numbers of topplings after which the *same* heap arises from $k$ and from $l$, if one does not ask whether there is enough sand.
+++ Another hint
Then give both enough sand first.
+++ Ours
Let $l$ arise from $k$ if each field $f$ topples $m_f$ times, where a negative number means undoing. Write $m_f = u_f - v_f$ with $u_f, v_f \ge 0$. So if $k$ topples $u_f$ times on each field and $l$ topples $v_f$ times on each field, the same heap arises from both.

Now put a very large heap $H$ on $k$ and on $l$, so large that all these topplings are allowed. So $k + H$ and $l + H$ lead to a common heap, and by the first law to the same board at rest. If $h$ is the board at rest that arises from $H$, this says $k \oplus h = l \oplus h$.

Let $e$ be the one of the group of returning boards. Then $k \oplus (e \oplus h) = l \oplus (e \oplus h)$, and $e \oplus h$ is returning. In the group one can divide by it. So $k = l$.
:::

:::try count
Show that each heap is related to one that has $x$ grains on $a$, $y$ grains on $b$ and none elsewhere, and that one can choose $x$ and $y$ so that at most $24 \cdot 8$ different cases remain. Then finish the proof of the law.
+++ A hint
A toppling of $a$ says: four grains on $a$ are worth one on $b$ and one on $c$. So a grain on $c$ is worth $4a - b$, if we write $a$ and $b$ for a single grain on these fields.
+++ Another hint
Use all four topplings to get two relations between $a$ and $b$ alone. Then take $a$ and $b - 2a$ instead of $a$ and $b$.
+++ Ours
Write $a, b, c, d$ for one grain on the fields and $=$ for related. The topplings say
$$4a = b + c, \quad 4b = a + d, \quad 4c = a + d, \quad 4d = b + c .$$
So $c = 4a - b$ and $d = 4b - a$. The third becomes $16a - 4b = 4b$, that is $16a = 8b$. The fourth becomes $16b - 4a = 4a$, that is $16b = 8a$. Hence $32a = 16b = 8a$ and so $24a = 0$. And $8(b - 2a) = 8b - 16a = 0$.

So each heap is related to $xa + y(b - 2a)$, where only the remainder of $x$ by $24$ and of $y$ by $8$ matters. There are at most $192$ cases.

*All of them occur and are different.* The clocks show for $a$ the hours $1$ and $0$. For $b - 2a$ they show $2 - 2 = 0$ and $1 - 0 = 1$. So for $xa + y(b - 2a)$ they show $x$ and $y$. As toppling does not move the hands, different cases are not related.

*To each case belongs a returning board.* Take any heap of the case. If a field has too few grains, add $24$ grains on each field, as often as you like. This does not change the case, since $24a = 0$, and $24b = 24(b - 2a) + 48a = 0$, and likewise for $c$ and $d$. Let it topple, once each field has at least three grains. By the argument of the recipe the board at the end is returning. And by the last task there is only one in each case.
:::

So the $192$ returning boards calculate exactly like pairs of hours, on a clock with $24$ hours and one with $8$. Of the sand nothing is left. *The board that changes nothing* is the one for which both hands are at the top. For two grains on each field they show $2 + 4 + 4 + 14 = 24$ and $2 + 14 + 8 = 24$. Both are at the top, as they should be.

Each clock is a shadow of the sand. A shadow shows less than the thing. But it is a shadow in which one can still calculate, and here two of them are enough to know the thing.

:::found
- Parts, colourings that one may forget with, and maps that respect the operations exist in every algebra, whatever its operations are.
- To forget is to map: the colours are the shadow.
:::

# Three shadows
@ When do shadows determine a body?

A cube is built from $27$ small ones. Take some of them away, so that the body looks full from the front, from the side and from above: in each of the three directions no ray gets through. *How few can remain?*

:::piece cubes
:::

*Press a field in one of the three layers to take a small cube out or to put it in.* Below are the three shadows. Gravity is switched off.

:::try nine
Show that at least nine are needed, and that nine are enough. What do the solutions with nine look like, if one writes the number of the layer into the $3 \times 3$ fields seen from above?
+++ A hint
The shadow from above has nine fields.
+++ Ours
Each small cube darkens one field of the shadow from above, and there are nine fields. So nine are needed, and if nine are enough, exactly one stands in each column. Write its layer, $1$, $2$ or $3$, into the field. In the view from the front no field may be free. So in each row each of the numbers occurs, and then exactly once. In the view from the side the same holds for the columns. For instance
$$\begin{array}{ccc} 1 & 2 & 3 \\ 2 & 3 & 1 \\ 3 & 1 & 2 \end{array}$$
These are Latin squares. There are twelve.
:::

So the shadows do not know the body at all. With $9$ and with $27$ cubes they are the same. The square that we have just written down is moreover not any square. It is the table of the clock with three hours: if one names the layers suitably, the body consists of all $(x, y, z)$ with $x + y + z = 0$ on this clock. And this is a part, in the sense of the operations: if $(x, y, z)$ and $(x', y', z')$ satisfy the equation, so does their sum, place by place.

:::try groups
Show for every group with more than one element: there are two different parts of the triples $(x, y, z)$ of its elements with the same three shadows on two places each.
+++ A hint
Choose an element $c \neq e$ and look only at its powers.
+++ Ours
Let $C$ consist of all powers of $c$, negative ones included. In $C$ the order does not matter. One part consists of all triples from $C$. The other one consists of the triples from $C$ with $xyz = e$. It is closed under products and inverses, because in $C$ the order does not matter. In both cases all pairs from $C$ occur in each shadow: for two given places the third can be calculated. The parts are different, since $(c, e, e)$ lies only in the first.
:::

In a group, then, one can hide something from all who see only two places at a time. Is there also an operation with which nothing can be hidden?

Take the numbers $1, \dots, n$ and the operation "the middle one", with three places: $m(5, 1, 3) = 3$ and $m(2, 2, 7) = 2$. It takes the one that stands in the middle if the three are ordered by size. We say that a set of lists of length $k$ is *closed under the middle* if, with any three lists, it also contains the list that arises if one takes the middle one in each place.

:::law Nothing hidden from pairs
Let two sets $R$ and $S$ of lists of length $k \ge 2$ be closed under the middle. If for each two places both have the same shadow, that is, if the same pairs occur there, then $R = S$.
:::

:::try middle
Prove it for lists of length three first. Take a list $(x, y, z)$ in $R$. What do you know of $S$?
+++ A hint
In $S$ there is a list that begins with $x, y$. There are two more of this kind.
+++ Another hint
If two of three numbers are equal, this number is the middle one.
+++ Ours
In $S$ there are lists $(x, y, *)$, $(x, *, z)$ and $(*, y, z)$, since the shadows agree. We do not know what stands at the stars. In the first place two of the three have $x$, so the middle one is $x$. In the second place two have $y$, and in the third two have $z$. So the middle one of the three lists is $(x, y, z)$, and it is in $S$, since $S$ is closed. In the same way every list of $S$ is in $R$.
:::

:::try longer
Now for lists of arbitrary length $k$.
+++ A hint
Show for growing $j$: for each choice of $j$ places $R$ and $S$ have the same shadow there.
+++ Ours
For $j = 2$ this is given, and then it holds for $j = 1$ too. Let $j \ge 3$, and let the claim hold for $j - 1$ places. Take $j$ places and a list $r$ in $R$. Choose three of the places. For each of these three there is a list in $S$ that agrees with $r$ in the other $j - 1$ places. Take the middle one of these three lists. In each of the $j$ places at least two of the three agree with $r$. So the middle one agrees with $r$ in all of them, and it is in $S$. So the shadow of $R$ on these places lies in that of $S$, and conversely. For $j = k$ we have $R = S$.
:::

What was used of the middle? Only this: *if two of three are equal, it returns this one.* [Kirby Baker and Alden Pixley proved in 1975](https://arxiv.org/abs/2210.07383) that in a finite algebra there is no other way: if all parts that consist of lists are known from their shadows on pairs, then an operation with this property can be put together from the named ones. A clock with more than one hour cannot have such an operation, not even a hidden one that is put together from adding and subtracting.

:::try nogroup
Show it on the clock with two hours: no expression $m(x, y, z)$ made of $+$ and $-$ returns the value that occurs at least twice.
+++ A hint
There is a way with the last law, and one without.
+++ Ours
If there were one, every set of triples that is closed under $+$ and $-$ would be closed under $m$ too. Then by the law such sets would be determined by their shadows on pairs. But all triples, and those with $x + y + z = 0$, have the same shadows and are different.

One can also calculate. With $+$ and $-$ on this clock only sums of some of the letters $x, y, z$ arise. If $m(x, x, y)$ is always $x$, then $z$ does not occur in the sum. In the same way $y$ and $x$ do not occur. Then $m$ is always $0$. But $m(1, 1, 1)$ should be $1$.
:::

:::answer 2
**What have groups, rings and lattices in common?** And what separates them? Try to say it without the words adding and comparing, only with parts, with forgetting and with shadows.
:::

# Zeros and ones
@ What must one test, to be sure of everything?

Four numbers come in on four wires. Between two wires one can put a bridge. It compares the two numbers and lets the smaller one go on above and the larger one below. The bridges stand there once and for all, before anybody knows the numbers. *Do the numbers come out in order, whatever they are?*

:::piece network
:::

*Press a button to add a bridge at the end.* The line says how many inputs come out sorted. On the wires you see one that does not.

:::try four
Find a network for three wires with three bridges and one for four wires with five.
+++ A hint
For four: first compare two pairs, then the two smaller and the two larger ones.
+++ Ours
Three wires: $1$ and $2$, then $2$ and $3$, then $1$ and $2$ again. After the first two the largest is at the bottom, and the third orders the other two.

Four wires: $1$ and $2$, $3$ and $4$, then $1$ and $3$, $2$ and $4$. Now the smallest is at the top, since it won against its neighbour and then against the other winner. In the same way the largest is at the bottom. The last bridge between $2$ and $3$ orders the rest.
:::

How does one *test* a network? For $n$ wires the numbers can come in $n!$ orders. For $16$ wires that is more than twenty million times a million. The piece tests something else. It lets only zeros and ones in.

:::law Zeros and ones are enough
If a network sorts every input of zeros and ones, it sorts every input of numbers.
:::

For $16$ wires these are $65\,536$ inputs. But why should a machine that can deal with zeros and ones be able to deal with $17$ and $4$?

:::try threshold
Let $k$ be a number, and let $h(x) = 1$ if $x \ge k$ and $h(x) = 0$ if $x < k$. What happens if one puts $h$ of the numbers in, instead of the numbers? Prove the law.
+++ A hint
Is $h(\min(x, y)) = \min(h(x), h(y))$?
+++ Another hint
If the network once lets numbers out in the wrong order, choose $k$ so that one can still see this.
+++ Ours
The map $h$ keeps the order: if $x \le y$, then $h(x) \le h(y)$. So $h$ of the smaller one is the smaller one of the two values, and the same for the larger. So $h$ respects the operations $\min$ and $\max$, and a bridge does nothing else. So it does not matter whether one applies $h$ before the first bridge or after the last one.

Suppose the network lets out $u$ above $v$, though $u > v$, for some input. Take $k = u$. Then $h(u) = 1$ and $h(v) = 0$. If one puts $h$ of the input in, then $1$ comes out above $0$. So the network fails for an input of zeros and ones.
:::

This is the thought from the sand. There we hung two clocks on the board. Here we hang on the row of numbers a great many of the smallest shadows there are, one for each $k$. Each shows only "small" or "large". But different numbers $x < y$ are told apart by one of them, namely $k = y$. And *if the shadows tell all things apart, every equation can be tested in the shadows.*

:::try equation
Let $A$ be an algebra, and let there be maps from $A$ to algebras $B_1, B_2, \dots$ that respect the operations and together tell all elements of $A$ apart. Show: an equation with letters that holds for all insertions in every $B_i$ holds for all insertions in $A$.
+++ Ours
Insert elements of $A$ and let $s$ and $t$ be the values of the two sides. Each map $f_i$ respects the operations. So $f_i(s)$ is the value of the left side if one inserts the images, and $f_i(t)$ that of the right side. In $B_i$ these are equal. So no $f_i$ tells $s$ from $t$, and $s = t$.
:::

What else is seen in zeros and ones? Something that does not look like it.

:::try gcd
Is it true for all positive whole numbers $a, b, c$ that
$$\gcd\big(\operatorname{lcm}(a, b), \operatorname{lcm}(b, c), \operatorname{lcm}(c, a)\big) = \operatorname{lcm}\big(\gcd(a, b), \gcd(b, c), \gcd(c, a)\big) ?$$
And is $\operatorname{lcm}(a, \gcd(b, c)) = \gcd(\operatorname{lcm}(a, b), c)$? Decide it with zeros and ones.
+++ A hint
How often does a prime $p$ divide $\gcd(a, b)$ and $\operatorname{lcm}(a, b)$?
+++ Another hint
Ask of each number only: does $p^k$ divide it, yes or no?
+++ Ours
Let $h(a) = 1$ if $p^k$ divides $a$, and $0$ otherwise. The number of factors $p$ in $\gcd(a, b)$ is the smaller of the two numbers, and in $\operatorname{lcm}(a, b)$ it is the larger. So $h$ takes $\gcd$ to $\min$ and $\operatorname{lcm}$ to $\max$. And two different positive numbers are told apart by some prime power that divides only one of them. So an equation in $\gcd$ and $\operatorname{lcm}$ holds for all positive whole numbers if it holds for zeros and ones with $\min$ and $\max$.

The first one: with three zeros both sides are $0$, with three ones they are $1$. With one $1$ the left side has a factor $\max(0, 0) = 0$, and all minima on the right are $0$. With two ones all maxima on the left are $1$, and on the right one minimum is $1$. So it is true.

The second one fails for $a = 1$, $c = 0$: left $1$, right $0$. In numbers: $a = 2$, $b = c = 1$ gives $2$ and $1$.
:::

The same test works for sets with $\cap$ and $\cup$: for each point ask whether it is in the set. And it works for every world with two operations that satisfy the rules of $\min$ and $\max$, the distributive law included. [Each such world can be seen through maps to $\{0, 1\}$, and they tell everything apart](A:alg.structures.distributive).

:::read R:dev.alg.structures.distributive.eight-cases | Eight cases are enough
Equations between sets, and why three letters need eight tests.
:::

So with regard to $\min$ and $\max$ the numbers, the divisors and the sets are the same: they are built of a single brick with two elements. The clocks are different. A clock with $24$ hours can be seen through one with $8$ and one with $3$. Can the one with $8$ be replaced by smaller ones?

:::try eight
Show that the clock with eight hours cannot be told apart by maps to clocks with fewer hours that respect adding.
+++ Ours
Let $f$ be such a map to a clock with $m < 8$ hours. The colours that belong to it are the remainders by a divisor $d$ of $8$, as we have seen for twelve hours. As there are at most $m < 8$ colours, $d$ is $1$, $2$ or $4$. In each case $0$ and $4$ have the same colour. So no such map tells $0$ from $4$.
:::

Eight hours are a brick. So the question arises what the bricks of each kind of world are. [Garrett Birkhoff showed in 1944](https://en.wikipedia.org/wiki/Subdirect_product) that there are always enough of them: every algebra can be seen completely through its shadows on bricks, that is on algebras that cannot themselves be seen completely through smaller shadows.

# What the pieces do not say
@ Is a thing known when its pieces are known?

Numbers have prime factors, and if $xc = yc$ with $c \neq 0$, then $x = y$. Can one calculate in this way with algebras as well? We take the simplest operation that there is, one with a single place: from each thing an arrow leads to a thing. Let the things stand on rings, and let the arrow lead to the next one.

The *product* of two such worlds consists of the pairs, and both places go on at the same time.

:::piece rings
:::

*Choose the lengths of two rings.* Each field is a pair. Fields of the same colour lie on the same ring of the product.

:::try howmany
A ring of length $m$ times a ring of length $n$: how many rings are there, and how long are they?
+++ Ours
From a pair $(x, y)$ one comes back after $t$ steps exactly if $m$ and $n$ both divide $t$. The first time is $\operatorname{lcm}(m, n)$. This is the length of each ring. There are $mn$ pairs, so there are $\frac{mn}{\operatorname{lcm}(m, n)} = \gcd(m, n)$ rings.
:::

So for $m = n = 2$ there are two rings of length two. Now take a ring of length two times *two single points*, each with an arrow to itself. This gives two rings of length two as well.
$$C_2 \times C_2 \quad \text{and} \quad C_2 \times (C_1 + C_1)$$
are the same thing up to the names, but $C_2$ and $C_1 + C_1$ are not. *One cannot cancel.* What a world is as a product does not tell uniquely what the factors are.

The next loss is a worse one. There are worlds in which nothing can be split off, though one sees everything in small shadows.

:::try integers
Take the whole numbers with addition. Show that their finite shadows, the clocks, tell all of them apart. Then show that the whole numbers are not the product of two groups with more than one element each.
+++ A hint
For the second: in a product $A \times B$ there are the pairs $(a, 0)$ and the pairs $(0, b)$. What do these two parts have in common?
+++ Ours
Different numbers $x$ and $y$ show different hours on a clock with more than $|x - y|$ hours.

If the whole numbers were like $A \times B$, the pairs $(a, 0)$ and the pairs $(0, b)$ would correspond to two parts that have only $0$ in common, and each would contain a number other than $0$, say $u$ and $v$. But a part that contains $u$ contains all multiples of $u$, negative ones too. So $uv$ lies in both parts and is not $0$. This is a contradiction.
:::

So "seen through its shadows" and "put together from its pieces" are two different things. All clocks together know every whole number. But the hours that they show are not independent of each other, and there are choices of hours for all clocks, fitting together, that belong to no whole number.

:::try nonumber
Find for each $n \ge 1$ an hour $r_n$ on the clock with $n$ hours, so that they fit together (if $m$ divides $n$, then $r_n$ leaves the remainder $r_m$ on division by $m$), and yet no whole number shows all of them.
+++ A hint
Let the number be $1$ on all clocks with $2^k$ hours and $0$ on all with an odd number of hours.
+++ Ours
Write $n = 2^k u$ with $u$ odd. Let $r_n$ be the hour that leaves the remainder $1$ on division by $2^k$ and $0$ on division by $u$. There is exactly one, since $2^k$ and $u$ have no common factor. If $m = 2^j w$ divides $n$, then $j \le k$ and $w$ divides $u$, so $r_n$ leaves the remainders $1$ by $2^j$ and $0$ by $w$, as $r_m$ does. So they fit together.

A whole number $x$ that shows all of them would be divisible by all odd numbers, so $x = 0$. But then it does not show $1$ on the clock with two hours.
:::

And finally there are worlds that have no smaller shadow at all, except a single point. Fields are of this kind, as we have seen. Here is one with "smaller" and "larger".

:::try three
Five things: a lowest one $0$, a highest one $1$, and between them $p, q, r$, of which none lies below another. Let $x \wedge y$ be the highest thing that lies below both or is equal to them, and $x \vee y$ the lowest above both. Show that no map to $\{0, 1\}$ with $\min$ and $\max$ respects both operations, except for the two that take everything to one value.
+++ A hint
$p \vee q = 1$ and $p \wedge q = 0$. How many of $p, q, r$ go to $1$?
+++ Ours
Let $h$ be such a map. If $h$ takes the lowest and the highest thing to the same value, everything goes to this value, since $h$ keeps the order. Otherwise $h$ takes the highest to $1$ and the lowest to $0$. From $p \vee q = 1$ it follows that one of $h(p), h(q)$ is $1$, and from $p \wedge q = 0$ that one of them is $0$. So $h(p) \neq h(q)$. In the same way $h(q) \neq h(r)$ and $h(p) \neq h(r)$. But there are only two values.
:::

One meets this world when three lines through a point lie in a plane, with the point below and the plane above. So the test with zeros and ones fails for lines and planes, and it has to: for them the distributive law is wrong.

What do we have, then, for all algebras at once? Parts, maps, forgetting, products, and that every one of them can be seen through its bricks. What do we not have? That there are few bricks. That the bricks determine the thing. That one class of a congruence tells the others. That two shadows are enough. Each of these is true in some worlds and wrong in others, and *there* begins the theory of groups, of rings or of lattices.

# Your turn
@ What have groups, rings and lattices in common?

Four problems. In each one something has to be found that respects an operation.

:::try strip
*Sand on a strip.* Now $n \ge 2$ fields lie in a row. A field with two or more grains topples: it loses two and gives one to each side, and at the ends one falls off. As before one can add, and there are returning boards. How many are there, and how does one calculate with them?
+++ A hint
Look for a clock that toppling does not move. Let a grain on field $i$ move the hand by $i$ hours.
+++ Another hint
For the number: a grain on field $i$ is worth $i$ grains on field $1$.
+++ Ours
There are $n + 1$, and they calculate like a clock with $n + 1$ hours.

*The clock.* Let the hand stand at $x_1 + 2x_2 + \dots + n x_n$. When field $i$ topples, it goes back by $2i$ and forward by $(i - 1) + (i + 1)$. For $i = 1$ the grain that falls off counts $0$. For $i = n$ the grain that falls off would count $n + 1$. So on a clock with $n + 1$ hours toppling does not move the hand.

*Not more than $n + 1$ cases.* Write $g_i$ for a grain on field $i$. The first topplings say $g_2 = 2g_1$, $g_3 = 2g_2 - g_1 = 3g_1$, and so on up to $g_n = n g_1$. The toppling of the last field says $2g_n = g_{n-1}$, so $2n g_1 = (n - 1)g_1$ and $(n + 1)g_1 = 0$. So each heap is related to $x g_1$ with $0 \le x \le n$, and the clock tells these apart.

That there is exactly one returning board in each case is proved as for the four fields. There we used only that toppling ends, that the order does not matter, and that one can add enough sand to every field without changing the case.
:::

:::try reverse
*Only neighbours.* A network has bridges only between wires that lie next to each other. Show: if it sorts the single input $n, n - 1, \dots, 2, 1$, it sorts every input.
+++ A hint
Let the reversed input and any other input run through the network side by side. Say that at a moment the wires $i < j$ are *wrong* for an input if the number on $i$ is larger than the one on $j$.
+++ Another hint
Show that at each moment every pair that is wrong for the other input is wrong for the reversed one too.
+++ Ours
It is enough to look at inputs with different numbers: zeros and ones, for instance, can be made different without changing the order of different ones, and if the changed input comes out sorted, so does the original one.

Let $r_1, \dots, r_n$ be what is on the wires for the reversed input, and $w_1, \dots, w_n$ for another one. We claim at each moment: if $i < j$ and $w_i > w_j$, then $r_i > r_j$. At the beginning all pairs are wrong for the reversed input. Let the next bridge lie between $i$ and $i + 1$.

If $r_i < r_{i+1}$, then by the claim $w_i < w_{i+1}$, and nothing changes. If both are wrong, both are exchanged. For each other wire $k$ the pairs of $k$ with $i$ and with $i + 1$ change their roles for both inputs, and the claim is kept.

There remains $r_i > r_{i+1}$ and $w_i < w_{i+1}$. Then only $r$ is exchanged. Let $k > i + 1$. If $w_i > w_k$, then also $w_{i+1} > w_k$, so before the exchange $r_{i+1} > r_k$, and $r_i > r_{i+1} > r_k$. So both pairs are wrong for $r$, before and after. If only $w_{i+1} > w_k$, then $r_{i+1} > r_k$ and so $r_i > r_k$ as well, and again both are wrong. For $k < i$ it is the same with the signs turned round: if $w_k > w_{i+1}$ or $w_k > w_i$, then in any case $w_k > w_i$, so $r_k > r_i > r_{i+1}$, and both are wrong.

If at the end no pair is wrong for the reversed input, then none is wrong for the other.
:::

:::try squarefree
*Endings without a loss.* For the last digit each number $a$ comes back among its powers: $a^5$ ends like $a$. For the last two digits this is wrong: no power of $10$ from the second on ends in $10$. For which $n \ge 2$ does each remainder $a$ on division by $n$ come back, that is, for which $n$ is there to each $a$ a $k \ge 2$ with $a^k = a$? Why does each remainder then lie in a group of its own?
+++ A hint
If a square $p^2$ with a prime $p$ divides $n$, look at $a = \frac np$.
+++ Another hint
If $n$ is a product of different primes, use Fermat for each of them.
+++ Ours
Exactly for those $n$ that are not divisible by the square of any prime.

If $p^2$ divides $n$, let $a = \frac np$. Then $a^2 = n \cdot \frac{n}{p^2}$ is divisible by $n$. So all higher powers are $0$, but $a$ is not.

If $n = p_1 \cdots p_r$ with different primes, let $k = 1 + (p_1 - 1) \cdots (p_r - 1)$, which is at least $2$. If $p_i$ does not divide $a$, then $a^{p_i - 1}$ leaves the remainder $1$ by $p_i$, so $a^k$ leaves the same as $a$. If $p_i$ divides $a$, both leave $0$. So $a^k - a$ is divisible by all $p_i$ and hence by $n$.

If $a^k = a$ with $k \ge 2$, then the powers $a, a^2, \dots, a^{k-1}$ are closed under multiplication, $e = a^{k-1}$ changes none of them, since $a \cdot a^{k-1} = a$, and $a^i \cdot a^{m(k-1) - i} = e$ for $m$ so large that the exponent is positive. So they are a group, with the one $e$. For the digit $4$ it is $\{4, 6\}$.
:::

:::try cancel
*When one can cancel.* Finite worlds with an arrow from each thing to the next one, all lying on rings. Let $A$, $B$ and $C$ be such worlds, and let $A \times C$ and $B \times C$ be the same up to names. Suppose that in $C$ there is a thing whose arrow leads to itself. Show that $A$ and $B$ are the same up to names.
+++ A hint
Let $h_d(A)$ be the number of things in $A$ that have come back to their place after $d$ steps. What is $h_d(A \times C)$?
+++ Another hint
Find the number of rings of length $1$ from $h_1$, then of length $2$ from $h_2$, and so on.
+++ Ours
A pair is back after $d$ steps exactly if both places are. So $h_d(A \times C) = h_d(A) \cdot h_d(C)$. The thing whose arrow leads to itself is back after any number of steps, so $h_d(C) \ge 1$. From $h_d(A) h_d(C) = h_d(B) h_d(C)$ it follows that $h_d(A) = h_d(B)$, for each $d \ge 1$.

These numbers determine the rings. Let $z_m$ be the number of rings of length $m$ in $A$. A thing on such a ring is back after $d$ steps exactly if $m$ divides $d$. So $h_d(A) = \sum_{m \mid d} m\, z_m$. If all $z_m$ with $m < d$ are known, this gives $z_d$. So $A$ and $B$ have equally many rings of each length, and one can give the things names so that they agree.
:::

## Still open

*The board that changes nothing.* For large square boards the recipe seems to give a large square in the middle with exactly two grains on each field. [In December 2026 a preprint by Robin Kaiser](https://arxiv.org/abs/2612.11003) proved for boards with an even side length that from some size on there is such a square, and that its side is at least a fixed fraction of the side of the board. What the rest of the picture looks like is not fully described.

*The smallest networks.* For up to $12$ wires [one knows the smallest number of bridges](https://bertdobbelaere.github.io/sorting_networks_extended.html), for instance $39$ for twelve. For $13$ wires a network with $45$ is known. [A preprint of autumn 2026](https://www.mefyi.com/papers/sorting-networks-13-inputs-45/) claims, with a proof that a computer has checked, that fewer are not enough. For $15$ wires even this preprint leaves open whether $55$ or $56$ are needed.

:::answer 3
**What have groups, rings and lattices in common?** Write your answer for somebody who can calculate and has never asked what calculating is.
:::

:::ours
They are sets in which some operations have names. This sounds like nothing, and it is enough for four ideas. A *part* is what no named operation leads out of. A *map* is good if it does not matter whether one calculates before it or after it. One may *forget* what such a map does not see, and nothing else. And *products* are calculated place by place.

With these four one can look into a thing without knowing what it is made of. We hung clocks on a heap of sand and thresholds on a row of numbers. Where the shadows tell everything apart, one can test every equation in them, and a heap of sand turns out to be two clocks, and a machine that sorts zeros and ones sorts everything.

What they do not have in common shows with the same four ideas. In a group one class of a congruence tells all others, because one can divide, but parts can hide something from all pairs of places. With the middle of three nothing can be hidden from pairs. With the smaller and the larger there is a single brick, with two elements, and clocks need infinitely many. So the common language does not make the worlds alike. It lets us say exactly in what they differ.
:::
