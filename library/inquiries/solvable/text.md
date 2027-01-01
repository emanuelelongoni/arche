title: Wheel under wheel
question: What can be built from wheels if each one is moved only by those above it?
design: solvable
needs: groups, subgroups and quotients; rearrangements of finitely many things and their cycles; calculating with remainders
colour: #0a5c74
form: chapters

# Wheels
@ What can such a machine do?

Three wheels sit one under another. Each shows $0$ or $1$. The machine has one button. When it is pressed, some of the wheels turn on by one, all at the same moment. Which ones, that is laid down by a rule:

- The first wheel turns always, or it turns never.
- Whether the second one turns may depend on what the first one shows.
- Whether the third one turns may depend on what the first two show.

What a wheel does may never depend on itself, nor on a wheel below it.

:::piece wheels
:::

*Set the rule, and press the button.* The rule has seven lamps, one for each case that can occur above. If a lamp burns, the wheel turns in this case. The machine has $8$ settings. After some presses it is back at the one from which it began. How long can you make the way?

A machine that counts is of this kind. When $1$ is added to a number with binary digits, the last digit always changes, the one before it changes if the last one is $1$, and the third from the end changes if the last two are both $1$. The digits have only to be written from top to bottom, with the last one on top.

:::try full
For which rules does the machine go through all $8$ settings before it comes back? How many such rules are there among all of them?
+++ A hint
The first wheel must turn. After two presses it shows the same as before. What has the second wheel done in the meantime?
+++ Another hint
In the time in which the wheels above go once through all their settings, a wheel uses each lamp of its rule exactly once.
+++ Ours
For each wheel there is a row of lamps: one lamp for the first, two for the second, four for the third. The machine goes through all settings exactly if *in each row the number of burning lamps is odd*.

The first wheel must turn, so its lamp burns. After two presses it is back, and it has shown $0$ once and $1$ once. So the second wheel has used each of its two lamps once. It has turned on by the number of burning lamps. If this number is even, the first two wheels are back after two presses, and they never see all their four settings. If it is odd, they need four presses and see all four. Then the third wheel has used each of its four lamps once in this time, and the same holds for it.

There are $2^{1 + 2 + 4} = 128$ rules. In each row half of the choices have an odd number. So $16$ rules go through everything.
:::

Now for the general case. A **clockwork** has finitely many wheels, one under another. The $i$-th one shows a number on the clock $m_i$, that is, a number from $0$ to $m_i - 1$, and after $m_i - 1$ comes $0$. A **move** turns the first wheel on by a fixed number, the second one by a number that depends only on what the first one shows, the third one by a number that depends only on the first two, and so on.

:::try group
Show that two moves done one after the other are again a move, and that every move can be undone by a move. How many moves are there for wheels with the sizes $m_1, m_2, m_3$?
+++ A hint
Let the first move turn wheel $2$ by $u(a)$ and the second one by $v(a)$, where $a$ is what wheel $1$ shows before the move. By how much do both together turn it?
+++ Ours
Let the first move turn wheel $1$ by $c$. Then the second one sees $a + c$ there. Both together turn wheel $2$ by $u(a) + v(a + c)$, and this depends only on $a$. For the wheels below it is the same: what the second move sees above is determined by what stood above at first.

To undo a move, turn wheel $1$ back by $c$. Then one knows what it showed before, so one knows by how much wheel $2$ was turned. Turn it back by that much, and so on downwards. How much a wheel is turned back depends only on the wheels above it.

For wheel $1$ there are $m_1$ choices. For wheel $2$ there are $m_2$ for each of the $m_1$ settings above, so $m_2^{m_1}$. For wheel $3$ there are $m_3^{m_1m_2}$. Together that is $m_1 \cdot m_2^{m_1} \cdot m_3^{m_1m_2}$.
:::

So the moves of a clockwork form a group. For two wheels of size $2$ it has $2 \cdot 2^2 = 8$ elements. You know it: the four settings are the corners of a square. The first wheel says on which diagonal the corner lies, the second one which end of it is meant. A move may exchange the diagonals, and on each diagonal it may exchange the ends. These are the $8$ symmetries of the square.

We say that a group **runs on wheels** if it is a group of moves of some clockwork, possibly under other names. More exactly: if it is isomorphic to a subgroup of the group of all moves of some clockwork.

:::answer 0
**What can be built from wheels if each one is moved only by those above it?** Which groups run on wheels? All finite ones? You may use as many wheels as you like, of any sizes. Guess.
:::

# Eight teams
@ When are two plans the same?

Eight teams play in a knockout. The plan is a tree. In the first round $4$ matches are played, then $2$, then the final. Whoever draws the plan may put the teams on the lines in $8! = 40\,320$ ways. But many of these plans say the same: if one exchanges the two teams of a match, nothing has changed, and neither if one exchanges the two halves of the plan.

:::piece plan
:::

*Exchange halves in the plan on the left until it looks like the one on the right.* At each branching you may exchange what lies above and below. Sometimes it is impossible. Then say so.

:::try plans
How many plans are really different? Two are the same if one arises from the other by exchanging halves.
+++ A hint
How many branchings has the tree? What do two different choices of exchanges do to the plan?
+++ Another hint
The lines of the plan are the settings of a clockwork: upper or lower half, then upper or lower quarter, then upper or lower line.
+++ Ours
There are $7$ branchings, and at each of them one exchanges or not. That is a machine with three wheels of size $2$, one lamp for each branching. So there are $2^7 = 128$ ways to exchange. Different ways give different orders of the teams, because the rule can be read off from where the lines go.

So of the $40\,320$ orders always $128$ belong together. That leaves $40\,320 : 128 = 315$ plans that are really different.
:::

The number $315$ is odd. This is no accident.

:::law The largest power
Let $p$ be a prime, and let a clockwork have $k$ wheels of size $p$. The number of its moves is the largest power of $p$ that divides $(p^k)!$.
:::

:::try largest
Prove it.
+++ A hint
Count the moves: $p \cdot p^p \cdot p^{p^2} \cdots$. Then count how often $p$ divides the numbers from $1$ to $p^k$.
+++ Ours
For $k = 0$ there is one setting and one move, and $1! = 1$. Now let $k \ge 1$. There are $p^e$ moves with $e = 1 + p + p^2 + \dots + p^{k-1}$.

Among the numbers from $1$ to $p^k$ there are $p^{k-1}$ multiples of $p$, then $p^{k-2}$ multiples of $p^2$, and so on, up to a single multiple of $p^k$. A number that $p$ divides exactly $j$ times is counted $j$ times here. So $p$ divides the product of all of them exactly $p^{k-1} + p^{k-2} + \dots + 1 = e$ times.
:::

So if one looks for a group of rearrangements of $p^k$ things whose size is a power of $p$, and as large as possible, the clockwork is one. By [one of Sylow's theorems](A:grp.sylow.containment) every other group of rearrangements of these things with a power of $p$ as its size lies in one that arises from the clockwork by renaming the things. In particular *every group with $p^k$ elements runs on $k$ wheels of size $p$*: it rearranges its own $p^k$ elements when one multiplies by one of them. Later we shall find these wheels without Sylow.

:::try four
Take $4$ things and the two exchanges $1 \leftrightarrow 2$ and $2 \leftrightarrow 3$. Can they both be moves of a clockwork with two wheels of size $2$, if one may choose which setting is which thing?
+++ A hint
Do one after the other.
+++ Ours
No. The exchange $1 \leftrightarrow 2$ and then $2 \leftrightarrow 3$ together pass three things round, and one is back only after three times. But the group of all moves has $8$ elements, and in a group with $8$ elements no element has order $3$.

The same holds on any wheels, also if more things are added that both exchanges leave where they are. A move that exchanges just two settings must turn a wheel of size $2$, at one setting of the wheels above, and no wheel below it may have more than one setting. So two different moves of this kind exchange two pairs without a common setting.

But the *group* that the two exchanges generate does run on wheels, as we shall see. There it acts on six settings, and each of the two exchanges swaps three pairs of them.
:::

# Rounds
@ What is left if one undoes things in the wrong order?

Do a move $a$, then a move $b$. Then undo $a$, and then undo $b$. If the order did not matter, nothing would have happened. In general something is left. Let us call it the *remainder* of $a$ and $b$. (Its usual name is commutator.)

For wheels one can say at once what is left at most. The first wheel turns by a fixed number $c$ with $a$ and by a fixed number $d$ with $b$. All in all it turns by $c + d - c - d = 0$. *It stands still.*

:::law One more wheel stands still
Let a clockwork have more than $j$ wheels, and let $a$ and $b$ be moves of it that never turn the first $j$ wheels. Then their remainder never turns the first $j + 1$ wheels.
:::

:::try still
Prove it. Where does one need that the first $j$ wheels are not turned?
+++ A hint
By how much does $a$ turn the wheel $j + 1$? What does this depend on?
+++ Ours
The first $j$ wheels stand still with $a$ and with $b$, so also with the remainder. By how much $a$ turns the next wheel depends only on what the first $j$ wheels show. These show the same all the time. So doing $a$ turns it by a fixed number $c$, and undoing $a$ turns it by $-c$. For $b$ these numbers are $d$ and $-d$. Together it is $c + d - c - d = 0$.

If an upper wheel turned in between, undoing $a$ could see something else there than doing $a$ did. Then the two numbers need not cancel.
:::

So let us play in rounds. Choose $16$ moves, for example, and write them in a row. In the first round form the remainder of the first and the second, of the third and the fourth, and so on. That leaves $8$ moves. In the second round do the same with these $8$. And so on, until one move is left.

:::piece rounds
:::

*The machine has four wheels, with the sizes $2, 3, 2, 2$. The sixteen moves are chosen by chance.* Each column stands for one move, with one lamp for each wheel. Here a lamp burns if the move turns this wheel in at least one setting. Watch the lamps go out from the top.

:::law After as many rounds as wheels
Let a group run on $k$ wheels. If one begins with $2^k$ of its elements and forms remainders in pairs, then after $k$ rounds the neutral element is left, whatever one has chosen.
:::

For after each round one more wheel stands still. After $k$ rounds no wheel moves.

A group is called [**solvable**](A:grp.solvable.solvable-group) if there is a number of rounds after which nothing is ever left. So we have shown: what runs on wheels is solvable.

:::piece lock
:::

*A lock with two wheels. It opens when both show $0$.* The button $A$ turns the upper wheel on by $1$. The button $B$ turns the lower one, but by how much depends on the upper one. Try to open it before you read on.

:::try lock
**The lock.** The two wheels have the sizes $4$ and $5$. There are two buttons. The button $A$ turns the first wheel on by $1$ and leaves the second one. The button $B$ leaves the first wheel $a$ and turns the second one on by $3^a$. (On the clock $5$ we have $3^4 = 81 = 1$, so it does not matter that $a$ is only known on the clock $4$.) The lock opens at $(0, 0)$. Both buttons can also be used backwards. Show that it can be opened from every setting, and find a way from $(3, 4)$. What is the remainder of $A$ and $B$?
+++ A hint
First bring the upper wheel to a good place. Then use only $B$.
+++ Ours
From $(a, b)$ go with $A$ to $(0, b)$. There $B$ turns the lower wheel by $3^0 = 1$. So use $B$ backwards $b$ times. From $(3, 4)$ this is once $A$ and then once $B$, for $4 + 1 = 0$ on the clock $5$.

The remainder: begin with $(a, b)$. After $A$ we are at $(a + 1, b)$, after $B$ at $(a + 1, b + 3^{a+1})$. Undoing $A$ leads to $(a, b + 3^{a+1})$, and undoing $B$ to $(a, b + 3^{a+1} - 3^a)$. So it turns the lower wheel by $3^{a+1} - 3^a = 2 \cdot 3^a$, and the upper one not at all. It does the same as $B$ done twice.
:::

So one opens such a lock from the top. When the upper wheels stand right, one goes on with moves that leave them where they are now. At other settings such a move may turn them. How does one find moves that also leave the next wheel alone, as it stands now? If it has the size $m$, two kinds are certain: the remainder of any two of these moves, and each of them done $m$ times. In the lock all moves that leave the upper wheel alone are of these kinds. Elsewhere there can be others. Take two wheels of size $2$ and two buttons, each of which turns only its own wheel. Then every move done twice and every remainder of two moves does nothing. But the button of the lower wheel leaves the upper wheel alone, and one needs it.

:::read R:dev.grp.solvable.commutators.order-of-factors | Does the order of the factors matter, and how much?
What remainders know about a group as a whole, and why one can divide by them.
:::

:::answer 1
Every group that runs on wheels comes to rest after finitely many rounds. **Which finite groups run on wheels?** Do you think that this is the only condition?
:::

# Digits
@ How does one build the wheels for a given group?

How can one read off wheels from a group? A number has digits. We want to give digits to the elements of a group as well.

:::piece books
:::

*Exchange books on the shelf, and watch the four wheels.* There are $24$ ways to put up four books, and $2 \cdot 3 \cdot 2 \cdot 2 = 24$ settings. Make the same exchange from several orders of the books. The first wheel always turns by the same number. How about the others?

Where do such digits come from? For the four books there is a chain of groups, each one [normal](A:grp.cosets.normal-subgroup) in the one before it:

- all $24$ rearrangements,
- the $12$ even ones among them,
- the $4$ that exchange books in two pairs, with the one that does nothing,
- $2$ of these $4$, namely the one that exchanges the places $1, 2$ and also the places $3, 4$, and the one that does nothing,
- only the one that does nothing.

At each step the quotient is a clock: with $2$, $3$, $2$ and $2$ elements. This is all that one needs.

:::law Digits
Let $G = G_0 \supset G_1 \supset \dots \supset G_k = \{e\}$ be a chain of subgroups, each normal in the one before it, such that $G_{i-1}/G_i$ is cyclic with $m_i$ elements. Then $G$ runs on $k$ wheels with the sizes $m_1, \dots, m_k$, and the settings correspond to the elements of $G$.
:::

:::try digits
Do it first for three books. Let $t_1$ exchange the places $1$ and $2$, and let $t_2$ carry each book one place on, from $3$ to $1$. Write $gh$ for "first $h$, then $g$". Show that each of the six rearrangements is $t_1^{a_1}t_2^{a_2}$ for exactly one pair with $a_1$ from $0, 1$ and $a_2$ from $0, 1, 2$. Now exchange the places $2$ and $3$ in addition, that is, multiply from the left by this exchange $h$. What happens to $(a_1, a_2)$?
+++ A hint
The three powers of $t_2$ are the even rearrangements. How does one get the odd ones?
+++ Another hint
$h$ is odd. So $h = t_1h_1$ with an even $h_1$, and $h\,t_1$ is even. Calculate both.
+++ Ours
$t_2^{a_2}$ runs through the three even rearrangements and $t_1t_2^{a_2}$ through the three odd ones.

We have $t_1h$: the book at $1$ stays at first and then goes to $2$, the one at $2$ goes to $3$, the one at $3$ goes to $2$ and then to $1$. That is $t_2$. So $h = t_1t_2$, for $t_1$ is its own inverse. In the same way $h\,t_1$ carries $1$ to $3$, $3$ to $2$ and $2$ to $1$, so $h\,t_1 = t_2^2$. This gives

$$h\,t_2^{a_2} = t_1\,t_2^{1 + a_2}, \qquad h\,t_1t_2^{a_2} = t_2^{2 + a_2} .$$

So the first digit is always turned on by $1$, and the second one by $1$ if the first was $0$, and by $2$ if it was $1$. That is a move. The factor $t_2$ or $t_2^2$ is what is *carried down* from the first digit to the second, as in adding numbers.
:::

**The proof** of the law does the same in general, and it gives the digits first. For each $i$ choose an element $t_i$ in $G_{i-1}$ whose class generates $G_{i-1}/G_i$. Let $g$ be in $G$. There is exactly one $a_1$ from $0$ to $m_1 - 1$ with $g = t_1^{a_1}g_1$ and $g_1$ in $G_1$. In the same way $g_1 = t_2^{a_2}g_2$ with $g_2$ in $G_2$, and so on. At the end stands $e$. So each $g$ can be written in exactly one way as

$$g = t_1^{a_1} t_2^{a_2} \cdots t_k^{a_k}, \qquad 0 \le a_i < m_i .$$

Now multiply all elements of $G$ from the left by a fixed $h$. What happens to the digits?

:::try carry
Show that this is a move of the clockwork: the $i$-th digit is turned on by a number that depends only on $h$ and on the digits before it.
+++ A hint
Begin with $h\,t_1^{a_1}$. In which class modulo $G_1$ does it lie?
+++ Another hint
Write $h\,t_1^{a_1} = t_1^{a_1'}h_1$ with $h_1$ in $G_1$. What does $h_1$ depend on? Then go on with $h_1 t_2^{a_2}$.
+++ Ours
Modulo $G_1$ the element $h$ is a power of $t_1$, say with the exponent $c$. So $h\,t_1^{a_1} = t_1^{a_1'}h_1$, where $a_1' = a_1 + c$ on the clock $m_1$, and $h_1$ is in $G_1$. This $h_1$ depends only on $h$ and $a_1$.

Now $h_1$ is in $G_1$, and we can do the same there: $h_1t_2^{a_2} = t_2^{a_2'}h_2$ with $a_2' = a_2 + c_2$ on the clock $m_2$ and $h_2$ in $G_2$. Here $c_2$ depends only on $h_1$, that is, on $h$ and $a_1$. And $h_2$ depends only on $h$, $a_1$ and $a_2$. And so on. In the end

$$h\,t_1^{a_1} \cdots t_k^{a_k} = t_1^{a_1'} \cdots t_k^{a_k'} .$$

Two different elements $h$ give different moves, for $h$ sends $e$ to $h$. And first multiplying by $h$ and then by $h'$ is multiplying by $h'h$. So $G$ is isomorphic to a group of moves. $\square$
:::

So we have to look for such a chain.

:::try flat
Let $G$ be finite and commutative. Show that there is a chain as in the law "Digits".
+++ A hint
Every subgroup is normal. Begin at the bottom, with the powers of one element.
+++ Ours
We use induction on the number of elements. If $G \ne \{e\}$, take $x \ne e$ and let $C$ be the group of its powers. The group $G/C$ has fewer elements, so it has a chain. Replace each subgroup in it by the set of all elements of $G$ whose class lies in it. This gives a chain from $G$ down to $C$ with the same quotients. Then add $\{e\}$. The last quotient is $C$, and it is cyclic.
:::

For a solvable group we need subgroups that go down with the rounds. Let $S_0 = G$, and let $S_{i+1}$ be the set of all remainders of two elements of $S_i$. So $S_i$ is what $i$ rounds can leave. Let $H_i$ be the group that $S_i$ generates. For the four books these groups have $24, 12, 4, 1$ elements.

:::try chain
Let $G$ be finite and solvable. Show that each $H_i$ is normal in $G$, that $H_{i+1} \subseteq H_i$, and that $H_i/H_{i+1}$ is commutative. Why is there now a chain as in the law "Digits"?
+++ A hint
What does one get if one conjugates a remainder?
+++ Another hint
The remainder of two elements of $S_i$ lies in $S_{i+1}$. What does this say in the quotient by $H_{i+1}$?
+++ Ours
*Normal.* If one conjugates a remainder, one gets the remainder of the conjugated elements. So by induction conjugation sends each $S_i$ to itself, and then also $H_i$.

*Smaller.* A remainder $b^{-1}a^{-1}ba$ of two elements of $S_i$ is a product of elements of $H_i$. So $S_{i+1} \subseteq H_i$, and thus $H_{i+1} \subseteq H_i$.

*Commutative.* In $H_i/H_{i+1}$ the classes of any two elements of $S_i$ commute, for their remainder has become $e$. These classes generate the quotient. So it is commutative.

As $G$ is solvable, there is an $r$ with $S_r = \{e\}$, and then $H_r = \{e\}$. So $G = H_0 \supseteq H_1 \supseteq \dots \supseteq H_r = \{e\}$ is a chain with commutative quotients. Each quotient has a chain with cyclic quotients, by the task before. Put the subgroups that belong to it in between.
:::

:::try stack
Let $N$ be a normal subgroup of the finite group $G$. Suppose that $N$ runs on $k$ wheels and $G/N$ on $l$ wheels. Does $G$ run on wheels? And how many rounds are enough?
+++ A hint
Play $l$ rounds first. Where does one arrive?
+++ Ours
Yes. After $l$ rounds nothing is left in $G/N$. So what is left in $G$ lies in $N$. After $k$ more rounds nothing is left at all. So $k + l$ rounds are enough, and $G$ is solvable. By what we have shown it runs on wheels.

Both are needed: knowing only that $N$ runs on wheels says little about $G$, for $N$ may be $\{e\}$.
:::

:::law What runs on wheels
A finite group runs on wheels exactly if it is solvable.
:::

Every solvable group with $n$ elements runs on certain wheels whose sizes have the product $n$. If one refines the chain as far as possible, all wheels have prime sizes. For the four books these are $2, 3, 2, 2$. The *order* of the wheels is another matter.

:::try top
Show that for the $6$ rearrangements of three books, on wheels of the sizes $2$ and $3$, the wheel of size $2$ must be on top. Then let the $12$ even rearrangements of four books run on any wheels. Show that the topmost wheel that ever turns cannot have the size $2$.
+++ A hint
Give to each element the number by which it turns the first wheel. What kind of map is that?
+++ Ours
This map is a homomorphism to the clock $m_1$.

Three books: suppose that the wheel of size $3$ is on top. An exchange of two books goes to a number $x$ with $2x = 0$ on the clock $3$, so $x = 0$. The exchanges generate everything. So the first wheel never turns. Then each element turns only the lower wheel, by numbers that depend only on the first one, and that one stands still. So any two elements commute. But the rearrangements of three books do not all commute.

Four books: above the topmost wheel that ever turns nothing moves. So for each setting of the wheels above it gives a homomorphism to its clock. Each even rearrangement is a product of rings of three. A ring of three goes to a number $x$ with $3x = 0$ on the clock $2$, so $x = 0$. This holds for each setting above. So the wheel would never turn.
:::

# Five books
@ What can wheels never do?

Put a fifth book on the shelf. Now there are $120$ rearrangements. Is there a clockwork for them, perhaps with a hundred wheels?

Take three of the books and pass them round: the one at place $1$ goes to place $2$, the one at $2$ to $3$, the one at $3$ to $1$. We write $1 \to 2 \to 3 \to 1$ and call this a *ring of three*. (The usual name is a cycle of length three.) There are two more books, $4$ and $5$. Let

$$a:\ 3 \to 1 \to 4 \to 3, \qquad b:\ 2 \to 1 \to 5 \to 2 .$$

:::try ring
Do $a$, then $b$, then undo $a$, then undo $b$. Follow the five books one by one. What is left?
+++ A hint
The book at place $1$ goes with $a$ to place $4$. There $b$ does not touch it.
+++ Ours
- From $1$: with $a$ to $4$, $b$ leaves it, $a$ backwards takes it to $1$, $b$ backwards takes it to $2$.
- From $2$: $a$ leaves it, with $b$ to $1$, $a$ backwards takes it to $3$, $b$ backwards leaves it.
- From $3$: with $a$ to $1$, with $b$ to $5$, $a$ backwards leaves it, $b$ backwards takes it to $1$.
- From $4$: with $a$ to $3$, then nothing, then back to $4$, and then nothing.
- From $5$: nothing, then to $2$, then nothing, then back to $5$.

What is left is $1 \to 2 \to 3 \to 1$. It is the ring from which we began.
:::

So *a ring of three is the remainder of two rings of three*. The places have only names, so this holds for each ring of three among five books. But then each of the two is again a remainder of two others. One can go on for ever.

:::piece nested
:::

*Choose a number of rounds.* The ring $1 \to 2 \to 3 \to 1$ is written as a remainder of remainders of remainders, and the books are carried through all steps.

:::law Five books do not run on wheels
Let $n \ge 5$. No group of rearrangements of $n$ books that contains all rings of three runs on wheels, however many wheels one takes and of whatever sizes.
:::

For if it ran on $k$ wheels, after $k$ rounds nothing could be left. But we can choose the $2^k$ rearrangements at the beginning so that the ring $1 \to 2 \to 3 \to 1$ is left. $\square$

With four books this trick fails, for one needs two onlookers, and there is only one.

Chance does not see this. If one chooses the rearrangements independently, each of the $120$ with the same chance, five books are back after five rounds [in about $83$ of $100$ cases](R:dev.grp.solvable.rounds.four-books), and after seven rounds in more than $999$ of $1000$. Somebody who only tries will believe that ten rounds are always enough. For a statement about *all* choices, chance is a poor adviser.

## Five books that do run

But many smaller groups with five books run on wheels.

:::try twenty
Put the five books in a ring, on the places $0, 1, 2, 3, 4$ of the clock $5$. There are two moves: *turn*, which brings a book from $x$ to $x + 1$, and *double*, which brings it from $x$ to $2x$. Show that they generate a group with $20$ elements, and that it runs on the lock from the chapter on rounds, with wheels of the sizes $4$ and $5$.
+++ A hint
All elements have the form $x \mapsto 2^a(x + b)$.
+++ Another hint
Let the setting $(a, b)$ stand for $x \mapsto 2^a(x + b)$. What does one get if one doubles afterwards? What if one turns afterwards?
+++ Ours
The rearrangements $x \mapsto 2^a(x + b)$ with $a$ on the clock $4$ and $b$ on the clock $5$ are $20$, and they are different: $b$ is found from where $0$ goes and where $1$ goes, and $a$ too. (The numbers $2^0, 2^1, 2^2, 2^3$ are $1, 2, 4, 3$, and $2^4 = 1$.)

If one doubles afterwards, one has $2^{a+1}(x + b)$. So $(a, b)$ becomes $(a + 1, b)$. If one turns afterwards, one has $2^a(x + b) + 1 = 2^a(x + b + 2^{-a})$. So $b$ becomes $b + 2^{-a} = b + 3^a$, for $2 \cdot 3 = 1$ on the clock $5$. These are the buttons $A$ and $B$ of the lock. From $(0, 0)$ they lead to every setting, so they generate all $20$.
:::

If a group *that runs on wheels* brings every book to every place, it has at most these $20$ elements, up to the numbering of the books. That goes back to Évariste Galois: if a group of rearrangements of $p$ things, with a prime $p$, is solvable and brings each thing to each place, then after a suitable numbering all its elements have the form $x \mapsto cx + d$ on the clock $p$. He needed it for equations. For an irreducible polynomial of prime degree with rational coefficients it says: [it can be solved with roots](A:fld.inverse-galois.prime-degree) exactly if its roots can be numbered in such a way. In general a polynomial with rational coefficients that is not constant can be solved with roots [exactly if its group runs on wheels](A:fld.galois.radicals). That is where the word solvable comes from. And the wheels tell which roots to draw. First add the numbers $z$ with $z^m = 1$ that one needs. The group over this larger field may be smaller. Take a chain for it whose quotients are clocks of prime sizes. Then each quotient with $m$ elements belongs to a step that [one $m$-th root](A:fld.galois.kummer) can make.

:::answer 2
**What can be built from wheels if each one is moved only by those above it?** What is it about five books that four do not have?
:::

# Endless wheels
@ What if a wheel may stand anywhere?

Lay a sheet of paper on a table. One may turn it about any point and shift it. Where it lies is told by an angle and by the place of one of its corners. That is nearly a clockwork with two wheels: on top the angle, a wheel that can stand anywhere on a circle, and below it the place, a wheel that can stand anywhere in the plane. Such an *endless wheel* shows an element of a commutative group, and to turn it on means to add another one. The proof about rounds used nothing else about wheels. So it holds here too. A turn on the sheet always changes the angle by the same amount.

:::try sheet
Mark a point on the sheet. Let its setting be $(\alpha, z)$, where $\alpha$ is the angle of the sheet and $z$ an arrow *drawn on the sheet* that says how far away, seen from the sheet, a fixed corner of the table is. Why is it wise to measure $z$ on the sheet and not on the table? What happens after two rounds, and what does that say about turns about two different points?
+++ A hint
If one shifts the sheet by the same amount on the table, does the change of the arrow on the sheet depend on the angle?
+++ Another hint
What does a turn do to the angle? And what does it do to an arrow that is measured on the table, and to one that is measured on the sheet?
+++ Ours
A turn of the sheet about the corner of the table changes $\alpha$ and leaves $z$: seen from the sheet, that corner stays at the same place. A shift by $v$ on the table leaves $\alpha$ and changes $z$ by $-v$, but turned back by the angle $\alpha$. So it adds something that depends only on $\alpha$. Every motion is made of these two. So all are moves in our sense: to the lower wheel something is added that depends only on the upper one. If one measured $z$ on the table, a turn would turn the arrow, and that is not adding.

After the first round the angle stands still. So a remainder of two turns is a shift. After the second round nothing is left, for shifts commute.
:::

:::read R:dev.grp.centres.two-centres.paper-on-the-table | How far has the sheet moved?
The shift that is left after four turns about two points, calculated.
:::

Matrices with ones on the diagonal and zeros below it run on endless wheels as well.

:::try matrices
Let $T$ be the group of the matrices $\begin{pmatrix} 1 & a & c \\ 0 & 1 & b \\ 0 & 0 & 1 \end{pmatrix}$ with real numbers $a, b, c$. Find wheels for it. How many rounds are needed?
+++ A hint
Multiply such a matrix from the left by another one. How do $a$, $b$ and $c$ change?
+++ Ours
If one multiplies from the left by the matrix with $u, v, w$, then $a$ becomes $a + u$, $b$ becomes $b + v$ and $c$ becomes $c + ub + w$. So to $a$ and $b$ fixed numbers are added, and to $c$ a number that depends on $b$. Take $a$ and $b$ as the upper wheels and $c$ as the lowest one.

As $a$ and $b$ do not influence each other, both stand still after the first round. Then only $c$ is left, and after the second round nothing. So two rounds suffice, although there are three wheels. One round does not, for the matrices do not all commute.
:::

For larger matrices of this kind, of any fixed size, take the entries above the diagonal in the order of their distance from it, the nearest first. If one multiplies $X$ from the left by $U$, the entry $X_{ij}$ grows by
$$U_{ij} + \sum_{i < r < j} U_{ir}X_{rj} .$$
The entries $X_{rj}$ in this sum are nearer to the diagonal, so they stand further up. So this is a move.

So wheels that lie side by side may be counted as one *layer*. The number of rounds is at most the number of layers. For the sheet and for the matrices of the task there are two layers, and two rounds are needed. For matrices with $n \ge 1$ rows the entries at the same distance from the diagonal form a layer, so there are $n - 1$ layers.

What about a ball, held at its centre? There are no wheels for its turns. It can be turned like a [dodecahedron](A:grp.actions.dodecahedron-is-a5) that sits in it. Each of the $60$ turns of the dodecahedron rearranges five cubes that are inscribed in it, and all even rearrangements occur, the rings of three as well. So the turns of a ball contain a group that never comes to rest. *A sheet of paper runs on wheels, and a ball does not.*

:::try sub
The last conclusion used something: if a group runs on wheels, so does each of its subgroups. Why is that clear? Show also that a quotient $G/N$ of a finite group $G$ that runs on wheels does so too. Why does one need an argument for that?
+++ A hint
For the quotient use the rounds and not the wheels.
+++ Ours
A subgroup consists of some of the moves, and they are moves of the same clockwork.

The elements of a quotient are classes and not moves. If $N \ne \{e\}$, a class $gN$ contains several moves, and they need not agree on the settings. So if one lets a class act as one of its moves, the result can depend on the move, and this need not give an action of the quotient on the old clockwork. But rounds are no problem: a remainder of classes is the class of the remainder. If in $G$ nothing is left after $k$ rounds, then nothing is left in $G/N$. So $G/N$ is solvable, and as it is finite, it has wheels, possibly different ones.
:::

# Machines that forget
@ What if a button cannot be undone?

So far every move could be undone. The machines around us are not like that. A door that is pushed shut is shut, whether it was open before or not. How can one build *any* machine from simple parts?

A **machine** here has finitely many states, at least one, and finitely many buttons. In each state each button leads to a certain state. We build it again from parts, one under another. When a button is pressed, each part gets an order that depends on the button and on what the parts above show. But now we allow a second kind of part next to the wheels: a **switch**. It shows $0$ or $1$, and there are three orders for it: *leave*, *set to $0$*, *set to $1$*. The last two forget what was there before. From now on we build with finitely many parts, and every part has only finitely many settings. So the endless wheels are not allowed any more.

Our machine may have more settings than are needed. We use a set of settings that no button leaves. From each of them one can read a state of the original machine, every state can be read from at least one, and each button changes the settings in such a way that the state changes as it should.

:::try door
A counter counts visitors, but only up to $3$: it has the states $0, 1, 2, 3$, a button *one more*, which leads from $3$ to $3$, and a button *clear*, which leads to $0$. Build it from switches alone.
+++ A hint
Use three switches. The first one says: at least one.
+++ Ours
Let the switches say "at least one", "at least two" and "at least three". For *one more* the first is set to $1$. The second is set to $1$ if the first already showed $1$, and it is left if not. The third is set to $1$ if the second already showed $1$. Each order depends only on parts above. For *clear* all are set to $0$.
:::

:::try lamp
**Even or odd, with a way to forget.** A machine has the states *even* and *odd*, a button $t$, which exchanges them, and a button $r$, which leads to *even* from everywhere. It seems that one needs a part that can turn *and* forget. Build it from one wheel and one switch.
+++ A hint
Let the wheel never forget. It counts all presses of $t$, on the clock $2$.
+++ Another hint
What must one remember at the moment when $r$ is pressed?
+++ Ours
On top stands a wheel of size $2$. With $t$ it turns, with $r$ it stands still. So it counts all presses of $t$ since the beginning. Below it is a switch. With $t$ it is left as it is. With $r$ it is *set to what the wheel shows*. So it remembers what the wheel showed when $r$ was pressed for the last time.

If both show the same, the number of presses since then is even, and otherwise it is odd. So one can read the state from them. The wheel never forgets, and the switch never turns.
:::

:::piece forget
:::

*Press $t$ and $r$ as you like.* One box is the machine that was asked for. The other two are the wheel, and the switch below it.

:::law Every machine
Every machine with $n$ states can be built, one part under another, from switches and from parts that show a rearrangement of at most $n$ things, and whose buttons put another one after it.
:::

**The proof** has a surprising idea: one remembers a state in which the machine is *not*. Let $s$ be the state of the machine, and let $q$ be another one, which we know to be wrong.

:::try wrong
Let $q \ne s$, and let a button be pressed that leads each state $x$ to $f(x)$. How can one find a new state that is certainly wrong, if one knows only $q$ and $f$, but not $s$?
+++ A hint
If $f$ rearranges the states, this is easy. What if two states go to the same one?
+++ Ours
If $f$ rearranges the states, then $f(q) \ne f(s)$. So take $f(q)$.

If not, two states go to the same one, so there is a state that no state goes to. Choose one such state $c$. Then $c \ne f(s)$, whatever $s$ was. So take $c$.
:::

So put on top a part that shows a wrong state $q$. With each button it is either rearranged or set to a fixed $c$. If one knows $q$, only $n - 1$ states are left for $s$. Give them the numbers from $1$ to $n - 1$, for each $q$ in some fixed way. Then below stands a machine with $n - 1$ states. Its orders depend on the button and on what the part above shows. This one is built in the same way, and so on, until a machine with one state is left, and that needs nothing.

:::try split
It remains to build the part that shows $q$. Each of its buttons rearranges the $n$ states or sets it to a fixed one. Take apart what turns and what forgets, as with *even or odd*.
+++ A hint
Let the upper part never forget: it shows a rearrangement $g$ of the $n$ states.
+++ Another hint
Let the lower part show a state $r$ such that always $q = g(r)$. What must happen to $g$ and $r$ if $q$ is rearranged? What if $q$ is set to $c$?
+++ Ours
Above stands a part that shows a rearrangement $g$. If $q$ is to be rearranged by $f$, then $g$ becomes $f$ after $g$, and $r$ is left. Then $g(r)$ has become $f(q)$. If $q$ is to be set to $c$, then $g$ is left, and $r$ is set to the state $g^{-1}(c)$. Which one that is can be seen from the part above.

So the upper part is only rearranged, and the lower one is only left or set. The lower one can be made of switches: number the $n$ states with rows of $0$ and $1$. $\square$
:::

The upper parts show rearrangements of $n$, of $n - 1$, and so on down to $2$ things. And up to four things these run on wheels.

:::law Four states and five
Every machine with at most four states can be built from wheels and switches. There is a machine with five states that cannot. (There are finitely many parts, each with finitely many settings.)
:::

For the second half take five books of which one looks only at a single one: the state is its place. The buttons are the $20$ rings of three.

:::try switches
Suppose that this machine has been built from $k$ parts, wheels and switches. A *row* of buttons is pressed one after the other. Here $k$ is finite, and so is the number of settings of each part. We count only the settings that are used: no button leads out of them, and from each of them one can read the place. For each row look at the set of all settings that are possible after it, whichever of these settings one begins with. Choose a row $z$ for which this set has as few elements as possible, and call the set $X$.

(a) Show: for each row $w$ there is a row that begins with $w$, moves the books like $w$, and rearranges the settings in $X$ among themselves.

(b) Suppose that some of these rows leave the first $j$ parts as they are, for all settings in $X$, and that the next part is a switch. Show that they leave this switch too.

(c) Finish the proof with rounds.
+++ A hint
For (a): $z$ itself sends $X$ into $X$. Why does it rearrange $X$? Then some power $z^t$ leaves each setting in $X$, and the books as well.
+++ Another hint
For (b): look at all settings in $X$ that show the same in the first $j$ parts. The row rearranges them. What if it *set* the switch?
+++ Ours
(a) After $z$ one is always in $X$. If one presses $z$ and then more, at least as many settings remain possible as $X$ has, since $X$ was the smallest set. So on $X$ no row can bring two settings together. In particular $z$ rearranges $X$. Some power $e = z^t$ with $t \ge 1$ leaves each setting in $X$ and also each book. Now press $w$ and then $e$. That moves the books like $w$. It sends $X$ into $X$, because $e$ ends with $z$, and it brings no two settings together. So it rearranges $X$.

(b) Take the settings in $X$ that show a certain $u$ in the first $j$ parts. The row leaves $u$, so it rearranges these settings among themselves. What it does to the switch depends only on $u$: it leaves it or sets it to a certain value $c$. If it sets it, then afterwards all these settings show $c$ there. But afterwards they are the same settings as before. So they all showed $c$ before too, and nothing has changed.

(c) Such a row can be undone on $X$, and on the books, by pressing it sufficiently often. So one can form remainders. In each round one more part stands still on $X$: a row that leaves the parts above as they are turns a wheel by a number that depends only on what they show, so there the usual reason holds, and for a switch it is (b). After $k$ rounds each setting in $X$ is left as it is. Now choose a setting in $X$. It says at which place the book is. Choose a ring of three that moves this place, and choose the $2^k$ rings at the beginning, continued as in (a), so that this ring is left after $k$ rounds. The setting has not changed, but the book stands somewhere else. This is a contradiction, for the place can be read from the setting.
:::

One can say more exactly which rearrangements are needed.

:::law Wheels, books and switches
(Kenneth Krohn and John Rhodes, 1965) Every machine with finitely many states can be built from switches and from [simple groups](A:grp.homs.simple-group). A group as a part shows one of its elements, and each order multiplies it by one. One needs only such simple groups as are quotients of groups that the buttons of the machine produce on some of its states.
:::

This finer form we take on trust. A simple group is one with more than one element that has no normal subgroups except itself and $\{e\}$. Which of them run on wheels?

:::try simple
Show that a finite simple group that runs on wheels is a clock whose size is a prime.
+++ A hint
Look at the topmost wheel that is ever turned. What does it say about the group?
+++ Ours
Let $G$ be simple. Take the topmost wheel that some element turns, and a setting of the wheels above at which this happens. The wheels above stand still for ever. So keep them at this setting. Then each element turns our wheel by a fixed number. That gives a homomorphism to a clock, and it is not trivial. Its kernel is normal and not all of $G$, so it is $\{e\}$. So $G$ is isomorphic to a subgroup of a clock, and thus it is itself a clock. As a clock has a subgroup for each divisor of its size, and all these are normal, the size is a prime.
:::

So there are switches, wheels, and those simple groups that do not run on wheels. The smallest of these are [the $60$ even rearrangements of five books](A:grp.permutations.an-simple).

So five books are not a curiosity. They are the first building stone that wheels and switches cannot replace.

:::read R:dev.grp.solvable.five-objects.four-switches | What can five objects compute?
For any number $n \ge 1$ of switches, five books can tell in fewer than $4n^2$ steps whether all are on. One joins two halves by a remainder, again and again. With five books one can choose the halves so that a ring of three is left each time if all switches in them are on, and nothing if one is off.
:::

# How common are wheels?
@ Which groups run on wheels?

Is it a rare gift to run on wheels? Let us begin with the groups whose size is a power of a prime $p$.

:::try power
We know from Sylow that every group with $p^k$ elements runs on $k$ wheels of the size $p$. Show it again without Sylow, and find the wheels. You may use that such a group, if it is not $\{e\}$, contains an element $z \ne e$ [that commutes with all the others](A:grp.pgroups.centre-nontrivial).
+++ A hint
Find a subgroup with $p$ elements that is normal, and put it at the bottom.
+++ Ours
We need a chain in which each quotient has $p$ elements. For $k = 0$ there is nothing to show. Let $k \ge 1$. Some power $y$ of $z$ has the order $p$, and it commutes with everything as well. So its powers form a normal subgroup $C$ with $p$ elements. The group $G/C$ has $p^{k-1}$ elements, and by induction it has such a chain. The subgroups of $G$ that belong to it reach from $G$ down to $C$, each normal in the one before it, with the same quotients. At the end we add $\{e\}$. By the law about digits $G$ runs on $k$ wheels of size $p$.
:::

So the tree for the knockout of $2^k$ teams contains every group with $2^k$ elements. And there are many of them.

There are $49\,910\,531\,351$ groups with at most $2000$ elements, if one counts isomorphic ones once. Of these [$49\,487\,367\,289$ have exactly $1024$ elements](https://doi.org/10.1080/00927872.2021.2006680).

So more than $99$ of $100$ run on ten wheels with two settings each. What about the rest?

:::law Three theorems that we take on trust
- (William Burnside, 1904) If at most two primes divide the size of a finite group, [it runs on wheels](A:grp.solvable.burnside-paqb).
- (Walter Feit and John Thompson, 1963) Every finite group of odd size [runs on wheels](A:grp.solvable.feit-thompson).
- (John Thompson, 1968) If in a finite group any two elements generate a group that runs on wheels, then the whole group does.
:::

The second one took $255$ pages. It is remarkable what it says: to find a finite group that does not run on wheels one needs elements $x \ne e$ with $x^2 = e$. The third one says that two elements are enough to notice it.

By the first two theorems the size of a group that does not run on wheels must be even and have at least three different primes. Below $100$ these are $30, 42, 60, 66, 70, 78, 84, 90$, and of them [only $60$ occurs](R:dev.grp.solvable.orders.harmless-numbers).

:::read R:dev.grp.solvable.maximal.friends-and-layers | How large can the step to a maximal subgroup be?
In a finite solvable group, refine a chain of subgroups that are normal in the whole group until no more of them can be put in between. Then each quotient is a vector space over a clock of prime size. What this says about the largest subgroups.
:::

:::read R:dev.grp.solvable.hall.several-primes | May one ask for the parts of several primes at once?
Choose some primes. A finite solvable group has a subgroup whose size is exactly the part of the group's size that belongs to these primes.
:::

# Your turn
@ On which wheels does it run?

:::try cube
**The cube.** Its $24$ turns run on wheels. Find them: say for each wheel what one has to look at on the cube.
+++ A hint
The cube has three axes through the centres of opposite faces. What can a turn do to them?
+++ Another hint
The turns that send each axis to itself are four. The three axes can be rearranged in six ways.
+++ Ours
A turn rearranges the three axes, and all $6$ rearrangements occur. The turns that leave each axis in its place are the half turns about the axes and the one that does nothing, four together, and they commute.

Fix a quarter turn $A$ that exchanges the first two axes, and a turn $B$ that passes the three axes round. The six rearrangements of the axes are those of $A^iB^j$ with $i$ from $0, 1$ and $j$ from $0, 1, 2$. So for a turn $R$ the first wheel, of size $2$, shows $i$: whether the rearrangement of the axes is even. The second one, of size $3$, shows $j$. What is left is $(A^iB^j)^{-1}R$, and it leaves each axis in its place. Two wheels of size $2$ say whether it reverses the first axis and whether it reverses the second one. The third axis is then settled, since a turn that leaves each axis in its place reverses none or two of them.

These are digits as in the law, for the chain of sizes $24, 12, 4, 2, 1$. Below the four turns stand the two that do not reverse the first axis. So the wheels have the same sizes as those of the four books. For the cube has four diagonals, and each turn rearranges them like books.
:::

:::try order
**Large orders.** In a clockwork with $k$ wheels of size $2$ there is a move that comes back only after $2^k$ times. Show this. Then show that in no clockwork with three wheels of the sizes $2, 3, 5$, in whatever order, a move needs more than $30$ times.
+++ A hint
For the first part use the rule for the longest way. For the second look at the settings along the way of one setting.
+++ Another hint
In the second part the move may have several rings among the $30$ settings. How long can each be? What are the possible lengths?
+++ Ours
Let each row of lamps have an odd number of burning ones, for example exactly one. As we saw with three wheels, the move then goes through all $2^k$ settings.

For the second part follow the wheels from the top. After $m_1$ times wheel $1$ is back, whatever the setting. After $m_1m_2$ times wheel $2$ is back as well: in $m_1$ times it is turned by some number that depends only on where wheel $1$ was at the beginning, and after $m_2$ repetitions this makes a multiple of $m_2$. In the same way everything is back after $m_1m_2m_3 = 30$ times.
:::

:::try few
**Three books, few settings.** The $6$ rearrangements of three books run on the wheels $2, 3$ with $6$ settings, though there are only $3$ places. Can one manage with fewer than $6$ settings?
+++ A hint
With at most $5$ settings there are few possibilities for the sizes.
+++ Ours
No. We need not count wheels of size $1$, for they do not move. With at most $5$ settings there is no wheel, or one, or there are two of size $2$. Without a wheel there is only one move. The moves of one wheel commute, but the rearrangements of three books do not. The two wheels of size $2$ have $8$ moves, and $6$ does not divide $8$.

So a machine for a group may need more settings than the group has things to move. Here the wheels show more than the places: they show the element of the group.
:::

:::try needed
**No round too many.** Let $k \ge 1$, and take all moves of a clockwork with $k$ wheels of size $2$. We know that $k$ rounds always suffice. Show that $k - 1$ rounds do not always suffice.
+++ A hint
Below the first wheel there are two clockworks with $k - 1$ wheels: the one that is used when the first wheel shows $0$, and the one that is used when it shows $1$.
+++ Another hint
Let $a$ turn only the first wheel. Let $b$ do a move $x$ on the lower wheels if the first one shows $1$, and nothing otherwise. What is the remainder?
+++ Ours
We use induction on $k$. For $k = 1$ no round is allowed, and there is a move that turns the wheel.

Let $k \ge 2$, and let $x$ be any move of the $k - 1$ lower wheels. Take $a$ and $b$ as in the hint, and begin with $0$ on the first wheel. After $a$ it shows $1$. Now $b$ does $x$ below. Undoing $a$ brings the first wheel to $0$, and undoing $b$ does nothing there. So where the first wheel shows $0$, the remainder does $x$ below, and the first wheel stands still.

So the first round can leave moves that do *whatever we like* where the first wheel shows $0$. In the further rounds the first wheel stands still, and the clockwork below $0$ is on its own. It has $k - 1$ wheels. By induction $k - 2$ further rounds can leave something there. Together these are $k - 1$ rounds.
:::

## Still open

**Almost all?** Among the groups with at most $2000$ elements nearly all have $1024$. Many believe that this goes on: if one counts all groups with at most $n$ elements, the share of those whose size is a power of $2$ comes closer and closer to $1$. Nobody has proved it.

**How many layers?** Build a machine from finitely many blocks, one under another, each with finitely many settings. In some blocks all parts are switches, and in the others every part only rearranges its settings. What is the least number of blocks of the second kind, if blocks of switches may stand before, between and after them? This number is called the *complexity* of the machine, after Krohn and Rhodes. Is there a method that finds it for every machine? The question was open for more than fifty years. In June 2024 Stuart Margolis, John Rhodes and Anne Schilling [announced a proof](https://arxiv.org/abs/2406.18477) that there is one.

:::answer 3
**What can be built from wheels if each one is moved only by those above it?** Answer for the last time. How does one recognise it, how does one build it, and what is the smallest thing that cannot be built?
:::

:::ours
**Our answer.** Exactly the solvable groups, if the group is finite. One recognises them by undoing in the wrong order: whoever forms remainders of remainders comes to an end after a fixed number of rounds, since in each round one more wheel stands still. One builds the wheels by giving digits to the elements, along a chain of subgroups with cyclic quotients. What is handed down from wheel to wheel is like the carry when one adds numbers.

Many groups are of this kind: all whose size is a power of a prime, all of odd size, and more than $99$ of $100$ among the small ones. The motions of a sheet of paper are of this kind too, with endless wheels.

The smallest group that cannot be built are the even rearrangements of five books. There a ring of three is what is left of two rings of three, and so something is left for ever. No clockwork, however large, can do what five books do, and switches that forget do not help. From wheels and switches one can build every machine that has at most four states. If one uses finitely many parts, each with finitely many settings, then from five states on there are machines that also need such building stones as the five books.
:::

:::found
- Three wheels that count, and the rule for the longest way
- Why eight teams have $315$ different plans
- In each round of remainders one more wheel stands still
- Digits for the elements of a group, and the wheels that move them
- A finite group runs on wheels exactly if it is solvable
- Five books run on no wheels, and neither do the turns of a ball
- Every machine with at most four states, built from wheels that never forget and switches that never turn
- A machine with five states that cannot be built so from finitely many parts with finitely many settings
- Every group with $p^k$ elements runs on $k$ wheels of size $p$
:::
