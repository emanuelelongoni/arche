title: The blind waiter
question: How much of a finite group can be read off at one prime?
design: sylow
needs: permutations and their cycles, remainders, prime numbers, the words group and subgroup
colour: #3f5a12
form: chapters

# Four glasses
@ Can one succeed without seeing anything?

On a round table stand four glasses, evenly spaced. Some stand upright, others upside down. A waiter shall bring them all into the same position, all upright or all upside down. They are blindfolded and wear thick gloves, so they learn nothing about the glasses. In each move they may take any of the glasses and turn them over, all at the same time. When all four stand alike, a bell rings, and the waiter has won. But after every move the host turns the table as they like.

:::piece waiter
:::

*Press the places whose glasses you want to turn over, and then make the move.* The table is turned by chance. The glasses are covered, but if you cannot bear it, you may look.

Of course one can be lucky. But is there a list of moves that works for certain, for every beginning and whatever the host does?

Three kinds of moves seem useful. The waiter can turn over two opposite glasses (O), or two neighbours (N), or a single one (S). Turning over all four changes nothing that matters, and so three are as good as one.

:::try four
Show that the list O, N, O, S, O, N, O works.
+++ A hint
Suppose first that the waiter knows that two opposite glasses are wrong, and the other two are right. And next, that the number of upright glasses is even.
+++ Ours
Look at the patterns, step by step from the easy ones to the difficult ones.

*Opposite.* If two opposite glasses stand upright and the other two do not, then O leads to four equal glasses, whichever pair the waiter takes.

*Even.* If two glasses stand upright, they are opposite or neighbours. If they are opposite, the first O wins. If they are neighbours, O turns over one upright glass and another one, and again two neighbours stand upright. Now N: it turns over both upright ones, or both others, and then the bell rings, or one of each, and then two *opposite* ones stand upright. The next O wins. So O, N, O is certain if the number of upright glasses is even.

*Odd.* If the number is odd, O, N, O leaves it odd, because every move changes an even number of glasses. Then S makes it even, and a second O, N, O wins.
:::

So seven moves are enough, and nobody has to see anything. Could one do with fewer?

:::try fewer
Show that no list with six moves is certain, not even if the host never turns the table.
+++ A hint
Two patterns that differ in all four places are equally good. How many essentially different patterns are there?
+++ Ours
There are $16$ patterns. If we do not distinguish a pattern from its opposite, in which every glass is turned over, there are $8$. One of them is the goal. Suppose that the table is not turned. After $k$ moves certain places have been turned over an odd number of times, and the waiter wins at this moment if the pattern at the beginning was this one, or its opposite. So each move wins for only one of the $8$ classes. The other $7$ classes need $7$ moves.
:::

Now take three glasses. Then the list S, S, S, ... may go on for ever.

:::try three
Show that for three glasses no list is certain.
+++ A hint
Let the glasses not all stand alike, and let the waiter's next move be fixed. In how many of the three positions of the table does the bell ring?
+++ Ours
If the glasses do not all stand alike, one of them stands differently from the other two. The three positions of the table give three different patterns. The next move wins in only two cases: if the pattern is just the set of the places that are turned over, or if it is the set of the other places. That is at most two of the three positions. In the third one the glasses again do not all stand alike after the move.

Now let any list be given. The host cannot turn the table before the first move. But the list must work for every beginning, and so there is a beginning in which the first move does not win. After that the host turns the table after each move so that the next move of the list does not win either. So the list is not certain.
:::

Four glasses, yes. Three glasses, no. For how many glasses does it work?

:::answer 0
**How much of a finite group can be read off at one prime?** The question will only become clear on the way. For now: the host has a group in hand, the turns of the table. What could be the difference between four turns and three?
:::

:::found
- Seven moves for four glasses, and none can be spared
- With three glasses every list fails for some beginning and some turns of the table
:::

# Differences in a ring
@ Why do powers of two behave so well?

Here is another game with a ring. Write four whole numbers in a circle. Between each number and the next write the difference, always positive or zero. Take away the old numbers, and begin again with the four new ones.

:::piece ring
:::

*Change the numbers, and let the game run.* With four numbers one always comes to four zeros, and mostly quite soon. With three numbers this hardly ever happens. The game is named after Enrico Ducci.

What has this to do with glasses? Let us look only at whether the numbers are even or odd. Then the sign of a difference does not matter, and each place gets the *sum* of itself and one of its neighbours, modulo $2$. A pattern of even and odd numbers is a pattern of glasses.

We write this as a calculation with patterns $x$ of $n$ zeros and ones in a circle, modulo $2$. Let $Tx$ be the pattern turned by one place, so that at each place there stands now what stood at the place before it. Let $Dx = x + Tx$. So $Dx = 0$ means that all glasses stand alike.

:::try power
Show that $D^2x = x + T^2x$, that $D^4x = x + T^4x$, and in general $D^nx = 0$ if $n = 2^k$.
+++ Ours
$D(Dx) = (x + Tx) + T(x + Tx) = x + 2\,Tx + T^2x$, and modulo $2$ this is $x + T^2x$. So $D^2$ is of the same form as $D$, with $T^2$ in place of $T$. By the same calculation $D^4x = x + T^4x$, and so on: $D^{2^k}x = x + T^{2^k}x$. If the ring has $n = 2^k$ places, $T^n$ is a full turn. So $T^nx = x$ and $D^nx = 2x = 0$.
:::

So after four steps with four whole numbers all numbers are even. Then one can halve them all, and the game goes on in the same way with the halves.

:::try zeros
Conclude that a ring of $2^k$ whole numbers always comes to zeros.
+++ A hint
Can the largest number grow?
+++ Ours
After the first step no number is negative. From then on a difference of two numbers is never larger than the larger one of them, so the largest number $M$ does not grow. After $n = 2^k$ steps all numbers are even, after $2n$ steps they are divisible by $4$, for halving commutes with everything, and after $jn$ steps they are divisible by $2^j$. As soon as $2^j > M$, only zeros are possible.
:::

For three numbers $1, 1, 0$ becomes $0, 1, 1$, and then $1, 0, 1$. This is the same up to a turn, and never ends.

Now back to the waiter. The rule $D^n = 0$ orders the patterns by difficulty. Let $V_j$ be the set of all patterns $x$ with $D^jx = 0$. $V_1$ consists of the two patterns in which all glasses stand alike. $V_1$ lies in $V_2$, $V_2$ in $V_3$ and so on, and for $n = 2^k$ the set $V_n$ contains all patterns.

:::try stairs
Let $n = 2^k$. Show that $V_{j+1}$ has twice as many patterns as $V_j$, for $1 \le j < n$. Show also: if $x$ is in $V_{j+1}$, then $x$ and the turned pattern $T^ix$ differ by a pattern in $V_j$.
+++ A hint
$D$ takes $V_{j+1}$ to $V_j$. How many patterns are sent to the same one?
+++ Ours
If $Dx = Dy$, then $D(x + y) = 0$, so $y$ is $x$ or its opposite. So $D$ sends at most two patterns to the same place, and it takes $V_{j+1}$ to $V_j$. So $V_{j+1}$ has at most twice as many patterns as $V_j$. $V_1$ has $2$, so $V_n$ has at most $2^n$. But $V_n$ has all $2^n$ patterns. So there must be a doubling at each step.

$x + T^ix = (x + Tx) + T(x + Tx) + \dots + T^{i-1}(x + Tx)$, since everything in the middle occurs twice. Each term is a turned $Dx$, and it lies in $V_j$, for $Dx$ does, and turning does not lead out of $V_j$.
:::

Imagine the sets $V_j$ as stairs. Turning the table does not lead from one stair to another, and what is more, it moves a pattern only by something that is lower. So if the waiter knew the stair before the turn, they know it afterwards, though they cannot see the pattern.

:::law The waiter's list
Let $n = 2^k$. There is a list of $2^{n-1} - 1$ moves that is certain for $n$ glasses, and no shorter one. If $n \geq 3$ is not a power of $2$, there is no list.
:::

:::try list
Prove that the list exists.
+++ A hint
Let $L_j$ be a list that is certain for all patterns in $V_j$, and which consists of moves in $V_j$. Choose a pattern $w$ in $V_{j+1}$ that is not in $V_j$.
+++ Another hint
Try $L_{j+1} = L_j, w, L_j$.
+++ Ours
$L_1$ is the empty list, since in $V_1$ the bell has rung already. Let $L_j$ be given, and let $w$ be in $V_{j+1}$ but not in $V_j$. As $V_{j+1}$ has twice as many patterns as $V_j$, each of its patterns lies in $V_j$ or is $w$ plus something in $V_j$.

Take the list $L_j$, then $w$, then $L_j$. If the pattern is in $V_j$, the first $L_j$ wins. Otherwise it is $w + v$ with $v$ in $V_j$. A turn makes $T^iw + T^iv$ from it, and this is again $w$ plus something in $V_j$. The moves in $L_j$ are in $V_j$ and change nothing in this. So when it is the turn of $w$, the pattern is $w$ plus something in $V_j$, and afterwards it lies in $V_j$. Then the second $L_j$ wins.

If $l_j$ is the length of $L_j$, then $l_1 = 0$ and $l_{j+1} = 2l_j + 1$. So $l_j = 2^{j-1} - 1$. That one needs so many is shown as for four glasses: there are $2^{n-1} - 1$ classes of patterns to be won, and with a table at rest each move wins one.
:::

:::try odd
Prove that for $n = 2^k \cdot m$ with an odd $m \geq 3$ there is no list.
+++ A hint
Look only at $m$ glasses, evenly spaced.
+++ Another hint
Let the host only use the $m$ turns that lead these glasses to one another. How many of these turns can leave a pattern of the $m$ glasses alone, if they do not all stand alike?
+++ Ours
Look at the places $0, 2^k, 2 \cdot 2^k, \dots$. These are $m$ places, and there are $m$ turns that lead them to one another. Let the glasses on them not all stand alike. We show that for each move of the waiter one of the $m$ positions of the table keeps it so. For the first move this position is a matter of the beginning, and for every later move the host brings it about. So for each list there are a beginning and turns of the table for which the bell never rings.

Let $s$ be the set of places that the waiter turns over next. On the $m$ places the glasses will stand alike only if the turned pattern $x$ is equal to $s$ there, or to its opposite. The turns that leave $x$ alone form a subgroup of the $m$ turns, and it is not everything, since $x$ is not the same in all places. So it has at most $\frac m3$ elements, because $m$ is odd. If two turns both lead $x$ to $s$, they differ by a turn that leaves $x$ alone. So at most $\frac m3$ turns lead $x$ to $s$, and at most $\frac m3$ lead it to the opposite. At least $\frac m3$ turns are left.
:::

What matters is not that a table is round. The host could have any group of moves of the places. Nor does it matter that a glass has two positions. Take a prime $p$, and let a dial stand at each place, with the positions $0, 1, \dots, p - 1$ in a circle. In a move the waiter turns each dial by as many steps as they like. The bell rings when all dials show the same. For $p = 2$ these are the glasses.

:::law Any table
Let $p$ be a prime, and let the things on the table have $p$ positions. Let the host have a finite group $G$ of moves of $n \geq 2$ places, where different elements move the places differently. There is a certain list for the waiter if and only if the number of elements of $G$ is a power of $p$.
:::

:::try anytable
Prove it.
+++ A hint
Let the number be a power of $p$. Build stairs $V_1, V_2, \dots$ again, beginning with the $p$ patterns in which all dials show the same. For the next stair count two patterns as equal if they differ by a pattern in $V_j$, and let $G$ move what is left.
+++ Another hint
If the number is not a power of $p$, another prime $q$ divides it, and some $g$ in $G$ moves $q$ places in a circle. In how many of the $q$ positions that the powers of $g$ give can the next move win?
+++ Ours
Calculate with patterns modulo $p$.

*The number is a power of $p$.* Let $V_1$ consist of the $p$ patterns in which all dials show the same, and $L_1$ be the empty list. Suppose that we have a set $V_j$ of patterns which contains all sums of its patterns, which $G$ leads to itself, and a certain list $L_j$ for the patterns in $V_j$, with moves in $V_j$. If $V_j$ is not everything, count two patterns as equal if they differ by a pattern in $V_j$. The number of the classes is a power of $p$ greater than $1$, and $G$ moves the classes. It divides them into kinds whose sizes are powers of $p$. So the number of classes that [the whole group leaves alone](A:tech.count-fixed-points-mod-p.eg-fixed-vector-and-flag) is divisible by $p$. The class $V_j$ is one of them, so there is another one, the class of some $w$. Let $V_{j+1}$ consist of all patterns $cw + v$ with a number $c$ and $v$ in $V_j$. An element of $G$ makes from $cw + v$ again $cw$ plus something in $V_j$. Take the list
$$L_{j+1} = L_j, w, L_j, w, \dots, w, L_j$$
in which $L_j$ occurs $p$ times. The moves in $L_j$ and the turns of the table do not change $c$, and each $w$ makes it greater by $1$. So before one of the $p$ lists $L_j$ we have $c = 0$, the pattern lies in $V_j$, and this $L_j$ wins. After finitely many steps $V_j$ is everything.

*The number is not a power of $p$.* Then a prime $q \ne p$ divides it, and there is [an element $g$](A:grp.actions.cauchy) with $g^q = 1$, $g \neq 1$. It moves some $q$ places in a circle. We look only at them, and let the dials there not all show the same. The powers of $g$ give $q$ positions. Suppose that the next move wins in two of them. Then two patterns $x$ and $g^ix$ on the circle, with $0 < i < q$, differ by a pattern in which all dials show the same number $c$. Do this turn $q$ times. Then $x$ comes back and $qc$ has been added, so $qc = 0$ modulo $p$. As $q \ne p$, $c = 0$. So $x$ does not change under $g^i$, and as $q$ is a prime, the powers of $g^i$ lead each place of the circle to every other. So all dials there show the same, and this is not so. So the next move wins in at most one of the $q \ge 2$ positions. As with three glasses there are a beginning and moves of the host for which the bell never rings.
:::

So whether the waiter can win depends on one property of the group: whether it belongs to the prime $p$, for glasses to the prime $2$. This is what it means to look at a group *at one prime*. But many groups are not made of one prime. What does one see of them?

:::found
- Differences in a ring of $2^k$ numbers come to zero
- Stairs of patterns, and a list with $2^{n-1} - 1$ moves
- With glasses the waiter has a certain list if and only if the group has $2^k$ elements, and with dials of $p$ positions if and only if it has $p^k$
:::

# Brackets
@ Where do the groups with $2^k$ elements live?

Eight teams play a knock-out tournament. In the first round there are four matches, then two, then the final. Before anybody plays, one has to decide who is to meet whom, and when. Such a plan is called a **bracket**.

:::piece bracket
:::

*Press two teams, and they change places.* If the two sides of a match change places, in the first round, in the second or in the final, it remains the same bracket. The piece counts the different ones that you have seen.

:::try count
Show that there are exactly $315$ brackets for eight teams. How many of the $40\,320$ moves of the teams leave a given bracket the same?
+++ A hint
At how many places of the plan can one exchange two halves?
+++ Ours
One can write the eight teams on the plan in $8! = 40\,320$ ways. There are $7$ matches in the plan, and at each of them one can exchange the two sides without changing the bracket. That gives $2^7 = 128$ ways to write down the same bracket. So there are $40\,320 : 128 = 315$ brackets, and $128$ moves of the teams leave a bracket the same.
:::

$315$ is an *odd* number. That is not much to know, but it has a strong consequence.

:::try odd8
Let $H$ be a group of moves of the eight teams whose number of elements is a power of $2$. Show that there is a bracket that no element of $H$ changes.
+++ A hint
$H$ moves the $315$ brackets. Into how large kinds does it divide them?
+++ Ours
Two brackets are of one kind if an element of $H$ leads from one to the other. The size of a kind is the index of a subgroup of $H$, that is, the number of elements of $H$ divided by that of the subgroup. So it divides the number of elements of $H$ and is a power of $2$: $1, 2, 4, \dots$ If all kinds had an even size, there would be an even number of brackets. So there is a kind with only one bracket.
:::

So every such group, however one has found it, is hidden in the symmetries of a bracket. Mix the teams by any move which returns to the beginning after $2$, $4$ or $8$ times: there is a tournament plan that does not notice it.

:::law Eight teams
Every group of moves of eight things whose number of elements is a power of $2$ consists of symmetries of a bracket. The groups with $128$ elements are exactly the groups of all symmetries of a bracket. There are $315$ of them, and they are looks of each other.
:::

(A **look** of a subgroup $H$ is a subgroup $gHg^{-1}$, the same thing seen from another place. The usual word is *conjugate*.)

:::try looks
Prove the second and the third sentence.
+++ A hint
How large can a group of $2$-power size be, if it lies in the symmetries of a bracket? And can two brackets have the same symmetries?
+++ Another hint
The exchange of two teams is a symmetry of a bracket only if they meet in the first round.
+++ Ours
A group $H$ with $128$ elements lies in the group of the symmetries of a bracket, which has $128$ elements too. So it is this group. If $g$ leads the bracket $B$ to the bracket $B'$, the symmetries of $B'$ are the moves $ghg^{-1}$ with symmetries $h$ of $B$. And every bracket can be led to every other. So the groups are looks of each other.

Two different brackets have different groups. For one can read off the bracket from its symmetries. Two teams meet in the first round exactly if their exchange is a symmetry. Two pairs of the first round meet in the second round exactly if their exchange is a symmetry (one pair for the other, with the rest at rest). And then the final is fixed. So there are as many groups as brackets.
:::

The same works with other primes. Then one needs other figures.

:::try nine
Nine people shall sit at three round tables with three places, and the three tables stand in a circle themselves. We only care who sits to the right of whom, and which table follows which. Show that there are $4480$ such seatings, and that every group of moves of the nine people with $3$, $9$, $27$ or $81$ elements leaves one of them the same.
+++ Ours
There are $9! = 362\,880$ ways to put the people on the places. Each table can be turned in $3$ ways, and the circle of tables can too. So $3^4 = 81$ ways are the same seating, and $362\,880 : 81 = 4480$. This number is not divisible by $3$, for its digits have the sum $16$. A group whose size is a power of $3$ divides the seatings into kinds with $1, 3, 9, \dots$ members. As $4480$ is not divisible by $3$, there is a kind with one member.
:::

For a general finite group $G$ there are no teams and no tables. But the theorem remains.

:::law Sylow
Let $G$ be a finite group with $p^k m$ elements, where $p$ is a prime number that does not divide $m$. Then $G$ has subgroups with $p^k$ elements. They are looks of each other, every subgroup whose size is a power of $p$ lies in one of them, and their number leaves the remainder $1$ on division by $p$.
:::

These subgroups are called the **Sylow subgroups** of $G$ for the prime $p$, after Ludvig Sylow, who found the theorem in 1872.

:::read R:dev.grp.sylow.existence.full-power-subgroup | Why is there a subgroup of the full power of $p$?
Here one has to find in every group something that plays the role of the brackets: many things, whose number is not divisible by $p$.
:::

:::read R:dev.grp.sylow.conjugacy.conjugate-and-counted | Why are they all conjugate?
If one of them is known, it can serve as a bracket for all the others.
:::

For eight teams and $p = 2$ the number is $315 = 2 \cdot 157 + 1$. For nine people and $p = 3$ it is $1120 = 3 \cdot 373 + 1$. These are fewer than the $4480$ seatings, for always exactly four seatings have the same symmetries. One can reverse all three tables at once, and also the order of the tables, and the symmetries remain the same. That makes four. There are no more, because one can read nearly everything off from the symmetries. Some of them move only three people. A symmetry that leads a table to another one moves all nine, so these three people sit at one table. So one knows the three tables. And some symmetry leads the tables round in a circle, and it carries the order in which people sit from each table to the next. So whoever reverses one table must reverse all three. There remain two choices for the tables and two for their order.

:::found
- $315$ brackets, an odd number
- Every group of $2$-power size keeps a bracket
- Each prime has its subgroups of full size
:::

# A move and its parts
@ How many elements belong to one prime?

A wheel has twelve teeth and is turned by one tooth. One can make the same turn from two others: turn it by three quarters of a full turn, that is by $9$ teeth, and then by a third, that is by $4$. Together that is $13$ teeth, and this is the same as one. The first part comes home after $4$ times, the second after $3$ times. The number $12$ has been divided into its primes, and the turn along with it.

:::piece split
:::

*Choose a move of twelve things, and look at its parts.* The arrows show the move itself, or only its part for one prime.

The **order** of an element $g$ of a finite group is the smallest number $r \geq 1$ with $g^r = 1$. We call $g$ a **$p$-element** if its order is a power of $p$. The element $1$ is one, for every $p$, since $1 = p^0$.

:::try parts
Let $p$ be a prime. Show that each element $g$ of a finite group can be written in exactly one way as $g = uv$, where $u$ is a $p$-element, the order of $v$ is not divisible by $p$, and $uv = vu$.
+++ A hint
Let $g$ have the order $p^a m$, where $p$ does not divide $m$. Look for $u$ and $v$ among the powers of $g$.
+++ Another hint
There is a number $s$ such that $s$ is divisible by $m$ and $s - 1$ by $p^a$.
+++ Ours
Since $p^a$ and $m$ have no common divisor except $1$, there is such an $s$. Let $u = g^s$ and $v = g^{1-s}$. Then $uv = vu = g$. As $s$ is divisible by $m$, $u^{p^a} = 1$. As $1 - s$ is divisible by $p^a$, $v^m = 1$.

Only one way: let $g = u'v'$ be another one. Let $p^b$ be a power of $p$, at least $p^a$, with $u'^{p^b} = 1$, and let $m'$ be a multiple of $m$, not divisible by $p$, with $v'^{m'} = 1$. Choose $t$ such that $t$ is divisible by $m'$ and $t - 1$ by $p^b$. As $u'$ and $v'$ commute, $g^t = u'^tv'^t = u'$. In the same way $g^t = u^tv^t = u$. So $u = u'$, and then $v = v'$.
:::

Now count, for a given group and a given prime, the $p$-elements. In the group of all moves of four things there are $16$ whose order is $1$, $2$ or $4$, and $9$ whose order is $1$ or $3$. For five things there are $56$, $21$ and $25$ for $p = 2, 3, 5$. For eight things there are $11\,264$ for $p = 2$. What do these numbers have in common?

:::law The number of $p$-elements
Let $G$ be a finite group with $p^km$ elements, where the prime $p$ does not divide $m$. Then the number of $p$-elements of $G$ is divisible by $p^k$.
:::

For five things, $120 = 8 \cdot 3 \cdot 5$, and $56 = 7 \cdot 8$, $21 = 7 \cdot 3$, $25 = 5 \cdot 5$. And $11\,264 = 88 \cdot 128$. The theorem is due to Georg Frobenius. We can prove it with parts, counting and one known theorem.

:::try frob
Prove it. Assume that it is already known for all groups with fewer elements than $G$.
+++ A hint
Sort the elements $g = uv$ of $G$ by their part $v$. For a given $v$, where must one look for $u$?
+++ Another hint
Let $C(v)$ be the subgroup of the elements that commute with $v$. The $u$ that fit $v$ are the $p$-elements of $C(v)$. How many looks $gvg^{-1}$ has $v$?
+++ Ours
Let $a(H)$ be the number of $p$-elements of a group $H$. Each $g$ in $G$ is $uv$ in exactly one way, where $v$ has an order that is not divisible by $p$, and $u$ is any $p$-element of $C(v)$. So the number of elements of $G$ is the sum of $a(C(v))$ over all these $v$.

First take the $v$ that do *not* commute with all of $G$. Put $v$ together with its looks $gvg^{-1}$. Their number is the index of $C(v)$, and for all of them $a(C(v))$ is the same. So together they contribute $[G : C(v)] \cdot a(C(v))$. The group $C(v)$ is smaller than $G$. So $a(C(v))$ is divisible by the full power of $p$ in the size of $C(v)$. Together with the index this gives a multiple of $p^k$.

Now take the $v$ that commute with everything. For each of them $C(v) = G$, so it contributes $a(G)$. Let there be $z$ of them. They form a subgroup $Z$: with $v$ and $v'$ also $vv'$ commutes with everything, and its order divides the product of the two orders. The number $z$ is not divisible by $p$. For if it were, $Z$ would have [an element of order $p$](A:grp.actions.cauchy), which it has not.

So $p^km = z \cdot a(G) + (\text{a multiple of } p^k)$. So $p^k$ divides $z \cdot a(G)$, and as $p$ does not divide $z$, it divides $a(G)$.
:::

It is worth looking at what happened. The whole group was divided among the elements whose order is not divisible by $p$. Each of them that does not commute with everything got a smaller group to look after, and there the theorem was known already. For the others the group did not become smaller. But their number $z$ is not divisible by $p$, and so what was left over for them had to be divisible as well.

:::try unique
Show that a finite group with $p^km$ elements as above has *only one* Sylow subgroup for $p$ exactly if it has exactly $p^k$ $p$-elements.
+++ A hint
In which Sylow subgroups do the $p$-elements lie?
+++ Ours
Every $p$-element $u$ lies in a Sylow subgroup, because its powers are a subgroup whose size is a power of $p$. And in a Sylow subgroup all $p^k$ elements are $p$-elements.

If there is only one, all $p$-elements lie in it, and there are $p^k$. If there are exactly $p^k$, every Sylow subgroup contains all of them, and so all Sylow subgroups are equal.
:::

If there are more $p$-elements, there are at least $2p^k$, by the theorem. So a group has either exactly $p^k$ of them, and then they form a subgroup, or at least twice as many. There is nothing between.

:::answer 1
**How much of a finite group can be read off at one prime?** You know now the subgroups that belong to a prime, and the elements. How do the two fit together, and what do the numbers say?
:::

:::found
- Every element is a product of parts, one for each prime
- The number of $p$-elements is divisible by the full power of $p$
- One Sylow subgroup, or at least $2p^k$ $p$-elements
:::

# Which numbers occur?
@ Is there a group with $22$ Sylow subgroups?

The number of Sylow subgroups for the prime $p$ leaves the remainder $1$ on division by $p$. For $p = 3$ it could be $1, 4, 7, 10, 13, 16, 19, 22, \dots$ Does each of these numbers occur in some group?

For $p = 2$ the answer is easy.

:::try polygon
Show that for every odd $n \geq 1$ there is a group with exactly $n$ Sylow subgroups for the prime $2$.
+++ A hint
For $n \geq 3$ take a polygon.
+++ Ours
For $n = 1$ take the group $\{1\}$. For $n \geq 3$ take the $2n$ symmetries of a regular polygon with $n$ corners. As $n$ is odd, the Sylow subgroups for $2$ have two elements, $1$ and a symmetry that gives $1$ if done twice. No turn except $1$ does this, since $n$ is odd. The $n$ reflections do. So there are $n$ of these subgroups, one for each axis.
:::

For other primes one can look for something like polygons. Take the remainders modulo $7$ and the maps $x \mapsto ax + b$, where $a$ is $1$, $2$ or $4$. They form a group with $21$ elements, because $2 \cdot 4 = 8 = 1$.

:::try seven
Show that this group has $7$ Sylow subgroups for $p = 3$. Then let $q$ be a prime that leaves the remainder $1$ on division by $p$, and find a group with exactly $q$ Sylow subgroups for $p$.
+++ A hint
A map $x \mapsto ax + b$ with $a \ne 1$ leaves exactly one $x$ alone.
+++ Another hint
Among the remainders modulo $q$ other than $0$ there is an $a \neq 1$ with $a^p = 1$, since $p$ divides $q - 1$.
+++ Ours
We do it for $q$. The remainders other than $0$ form a group with $q - 1$ elements under multiplication, and $p$ divides $q - 1$. So [there is an $a$](A:grp.actions.cauchy) with $a^p = 1$ and $a \neq 1$. Let $A$ be the set of its $p$ powers. The maps $x \mapsto cx + b$ with $c$ in $A$ form a group with $pq$ elements. A Sylow subgroup for $p$ has $p$ elements, and apart from $1$ these are maps with $c \neq 1$, for a shift $x \mapsto x + b$ with $b \ne 0$ has the order $q$.

Each map with $c \ne 1$ leaves exactly one $x$ alone, its centre. The powers of the map that are not $1$ have the same centre. The maps with the centre $x$, together with $1$, are $p$ maps and form a subgroup. So there is exactly one Sylow subgroup for each of the $q$ centres. With $p = 3$, $q = 7$, $a = 2$ this is the group above.
:::

So $7, 13, 19, 31, \dots$ occur for $p = 3$. And one can multiply.

:::try times
Let $G$ have $n$ Sylow subgroups for $p$, and let $G'$ have $n'$. Find a group with $nn'$.
+++ Ours
Take the pairs $(g, g')$ with $g$ in $G$ and $g'$ in $G'$, and calculate in each place separately. If $P$ and $P'$ are Sylow subgroups for $p$, the pairs with $g$ in $P$ and $g'$ in $P'$ are a subgroup. Its size is the product, and that is the full power of $p$ in the size of the new group. The looks of this subgroup are the pairs from a look of $P$ and a look of $P'$, and all Sylow subgroups are looks of one. So there are $nn'$.
:::

:::piece numbers
:::

*Choose the prime and press a number.* Those that come from our construction are marked, where instead of primes $q$ we also allow powers of primes with the remainder $1$, for instance $4$ for $p = 3$. (For $4$ take the even moves of four things. In general one replaces the remainders modulo $q$ by a field with $q^r$ elements. There a shift other than $1$ still has the order $q$, which is not $p$.)

For $p = 3$ the first number without a mark is $10$. For $p = 5$ it is $6$. Do they occur?

:::try icosa
The icosahedron has $20$ triangles as faces and $12$ corners, at each of which five faces meet. There are $60$ turns that lead it to itself. How many Sylow subgroups has this group for $p = 3$ and for $p = 5$?
+++ A hint
$60 = 4 \cdot 3 \cdot 5$. Which turns have the order $3$, and which the order $5$?
+++ Ours
A Sylow subgroup for $3$ has three elements: $1$ and two turns about the same axis. The axes go through the middles of opposite faces, and there are $20 : 2 = 10$ of them. (A turn of order $3$ about another axis is not possible, for each axis goes through a corner, the middle of an edge or the middle of a face, and around the corners the order is $5$, around the middle of an edge $2$.) So there are $10$ Sylow subgroups. For $5$ the axes go through opposite corners. There are $12 : 2 = 6$.
:::

So $10$ and $6$ do occur, but one needs a group that is not put together from such simple parts. Philip Hall saw in 1928 that a number without a mark can come only from a group that cannot be taken apart into steps in which the order does not matter. Marshall Hall showed in 1967 that [some numbers do not occur at all](https://arxiv.org/abs/1812.08988). There is no finite group with exactly $22$ Sylow subgroups for the prime $3$. His proof uses much more than Sylow's theorem.

How frequent are the numbers that occur? For $p = 2$ all odd numbers do. For every odd prime $p$ it is quite different: Andrea Lucchini and Pablo Spiga [have shown](https://arxiv.org/abs/2512.23390) that the share of the numbers up to $x$ that occur tends to $0$ as $x$ grows. So the condition "remainder $1$" is far from the whole truth.

:::found
- For $p = 2$ all odd numbers occur
- Products of primes with the remainder $1$ occur
- $10$ comes from the icosahedron, and $22$ from nowhere
:::

# From the outside and from within
@ What does a Sylow subgroup know about the group around it?

Two groups with six elements: the turns of a hexagon, and all moves of three things. For $p = 2$ both have Sylow subgroups with two elements, and for $p = 3$ both have one with three elements. If one takes out one Sylow subgroup for each prime and looks at it by itself, one sees no difference. And yet in the first group everything commutes and in the second not.

So the Sylow subgroups alone do not know how the group is put together. What a subgroup $P$ cannot know by itself is which of its elements are *looks of each other in* $G$. For this one has to go out into $G$, and come back.

But how far does one have to go out? Let $N(P)$ be the set of all $g$ in $G$ with $gPg^{-1} = P$. It is a subgroup that contains $P$, the nearest surroundings of $P$.

:::law Near $P$
Let $G$ be a finite group and $P$ a Sylow subgroup of $G$. Let all elements of $P$ commute with each other. If two elements $x$ and $y$ of $P$ are looks of each other in $G$, so $y = gxg^{-1}$ with $g$ in $G$, then already $y = nxn^{-1}$ with some $n$ in $N(P)$.
:::

:::try near
Prove it.
+++ A hint
Consider the group $C(y)$ of all elements that commute with $y$. It contains $P$. Which look of $P$ does it contain too?
+++ Another hint
Both are Sylow subgroups of $C(y)$.
+++ Ours
$P$ lies in $C(y)$, because $y$ is in $P$ and all of $P$ commutes. The look $gPg^{-1}$ lies in $C(y)$ as well: the elements of $P$ commute with $x$, so those of $gPg^{-1}$ commute with $gxg^{-1} = y$. Both have the full size $p^k$, and so they are Sylow subgroups of $C(y)$ too. So they are looks of each other *in* $C(y)$: there is a $c$ in $C(y)$ with $cgPg^{-1}c^{-1} = P$.

Let $n = cg$. Then $nPn^{-1} = P$, so $n$ is in $N(P)$. And $nxn^{-1} = cyc^{-1} = y$, because $c$ commutes with $y$.
:::

A short proof, in which Sylow's theorem is used for a group that one has not had in mind at the beginning. This is by [William Burnside](A:grp.extensions.burnside-fusion).

:::try fifteen
The icosahedron has $15$ half turns, about the axes through the middles of opposite edges, and all of them are looks of each other. Three axes that are perpendicular to each other give, with $1$, a Sylow subgroup $P$ with four elements, in which everything commutes. Show that there is a turn of the icosahedron that leads these three axes round in a circle.
+++ Ours
Let $x$ and $y$ be two of the half turns in $P$. They are looks of each other in the whole group. So there is an $n$ in $N(P)$ with $nxn^{-1} = y$. This $n$ moves the three half turns of $P$, and with them the three axes. As $x$ and $y$ were any two of the three, $N(P)$ can lead each axis to each other one. So the number of the ways in which $N(P)$ moves the axes is divisible by $3$. So there is among them [one of order $3$](A:grp.actions.cauchy), and it leads the three axes round.
:::

Without seeing the icosahedron we have found a turn, only from the fact that all half turns are alike. This is how one works with large groups that nobody can draw.

The condition that everything in $P$ commutes is needed.

:::try square4
Let $G$ be the group of all $24$ moves of four things, and $P$ the $8$ symmetries of a square whose corners are the four things. Let $x$ be the half turn of the square, and $y$ the reflection that exchanges the corners $1, 2$ and the corners $3, 4$, where $1, 2, 3, 4$ stand in this order around the square. Show that $x$ and $y$ are looks of each other in $G$, but not in $N(P)$.
+++ A hint
For the second part ask with which symmetries of the square $x$ commutes, and with which $y$ does.
+++ Ours
$x$ exchanges $1, 3$ and $2, 4$. So both exchange things in two couples, and a new name for the things leads from one to the other: if $g$ exchanges $2$ and $3$ and leaves $1$ and $4$ alone, then $gxg^{-1}$ exchanges $1, 2$ and $3, 4$, and that is $y$.

$x$ commutes with all elements of $P$, and $y$ does not, for it does not commute with the quarter turn. If $n$ is in $N(P)$, then $nxn^{-1}$ commutes with all elements of $nPn^{-1} = P$. So it cannot be $y$.
:::

In general one needs not only $N(P)$, but also the surroundings of smaller subgroups of $P$. How much the surroundings of $P$ know about $G$ is one of the great questions in the theory of finite groups. John McKay conjectured around 1970 that certain numbers belonging to $G$ and to $N(P)$ are equal, the numbers of the irreducible pictures by complex matrices whose size is not divisible by $p$. (Pictures that become one another by a change of basis are counted only once.) Marc Cabanes and Britta Späth [have proved it](https://annals.math.princeton.edu/2026/203-3/p05), half a century later.

## Almost everything is two

One can also ask how many finite groups there are that belong to only one prime. There are $49\,910\,531\,351$ groups with at most $2000$ elements, if one does not distinguish groups with the same table. Of these $49\,487\,367\,289$ have exactly $1024 = 2^{10}$ elements. That is more than $99$ in $100$.

For a long time one has suspected that this goes on: that almost all finite groups have a power of $2$ as their number of elements. In October 2026 [two](https://arxiv.org/abs/2610.11092) [manuscripts](https://arxiv.org/abs/2610.14509) appeared that prove it. (Both are new, and we do not know whether others have examined them.) If one takes by chance one of the groups with at most $x$ elements, the chance that it belongs to the prime $2$ tends to $1$.

So if somebody has built a table and has chosen its group by chance from a long list of groups, the blind waiter should not lose hope.

:::answer 2
**How much of a finite group can be read off at one prime?** What does one learn from $P$ alone, what from $P$ and its nearest surroundings, and what is invisible from there?
:::

:::found
- Two different groups whose Sylow subgroups for each prime look the same, taken by themselves
- If $P$ commutes, one need not go farther than $N(P)$
- Of the groups with at most $2000$ elements, more than $99$ in $100$ belong to the prime $2$
:::

# Your turn
@ Four problems, and what nobody knows.

## Four problems

:::try dials
**Three dials.** On a round table there are three dials, each with the positions $0, 1, 2$ in a circle. In each move the waiter can turn each dial by $0$, $1$ or $2$ steps. The bell rings when all three show the same. Find a list that is certain. How long is it?
+++ A hint
Calculate modulo $3$, with $Dx = Tx - x$. What is $D^3$?
+++ Another hint
Now a stair is three times as large as the one below it. So one needs $L_j, w, L_j, w, L_j$.
+++ Ours
$D^3x = T^3x - 3T^2x + 3Tx - x$, and modulo $3$ this is $T^3x - x = 0$. So there are the stairs $V_1 \subset V_2 \subset V_3$ with $3$, $9$ and $27$ patterns, and the dials show the same exactly in $V_1$. As before turning the table moves a pattern on a stair only by something that is lower.

If a pattern lies in $V_{j+1}$, it is $v$, $w + v$ or $2w + v$ with $v$ in $V_j$. So in $L_j, w, L_j, w, L_j$ one of the three $L_j$ is right. In $V_2$ one can take $w = (0, 1, 2)$, since $Tw = (2, 0, 1)$ and so $Dw = Tw - w = (2, 2, 2)$, modulo $3$. In $V_3$ one can take $u = (0, 0, 1)$. With $L_1$ empty we get $L_2 = w, w$ and $L_3 = w, w, u, w, w, u, w, w$. These are eight moves.
:::

:::try thirteen
**Thirteen teams.** How many elements has the largest group of moves of $13$ things whose size is a power of $2$? Describe one.
+++ A hint
$13 = 8 + 4 + 1$.
+++ Ours
We need the power of $2$ in $13!$. Among the numbers up to $13$ there are $6$ even ones, $3$ divisible by $4$ and $1$ divisible by $8$. So it is $2^{6 + 3 + 1} = 2^{10} = 1024$. By Sylow's theorem there is a subgroup of this size.

One finds it as follows. Divide the teams into a group of eight, a group of four and a single team, and make a bracket for the eight and one for the four. The first has $2^7$ symmetries, the second $2^3$, and together there are $2^{10}$.
:::

:::try strange
**Two stranger switches.** Two switches lie opposite each other on a table that can be turned by half. Each has six positions, the six orders $a$ of three things, and the waiter can apply to each of the two a move of the three things: from $a$ and $b$ they make $xa$ and $yb$, with $x$ and $y$ as they like. The bell rings when both show the same. Show that no list is certain, although the table belongs to the prime $2$.
+++ A hint
All that matters is the difference $d = ab^{-1}$, which must not be $1$. The host can put its inverse in its place. What does the move make of $d$?
+++ Another hint
Three of the six moves are exchanges of two things. The other three are $1$ and the two turns $r$ and $r^{-1}$. Show: after any number of moves $r$ and $r^{-1}$ and at least two of the exchanges are still possible differences.
+++ Ours
The move makes $xab^{-1}y^{-1} = xdy^{-1}$ from $d = ab^{-1}$. If the table is turned, $d$ is replaced by $ba^{-1} = d^{-1}$. We keep a list of the differences that are still possible without the bell having rung. The claim of the second hint is true at the beginning, for all differences except $1$ are possible.

Now the waiter makes a move. Different $d$ give different $xdy^{-1}$. If $x$ and $y$ are both exchanges, or neither is, exchanges are taken to exchanges, and so two of them remain. And $r$ and $r^{-1}$ are taken to two different ones among $1, r, r^{-1}$. One of the two is not $1$, and by turning the table the host can make its inverse from it. So $r$ and $r^{-1}$ are both possible again.

If exactly one of $x$ and $y$ is an exchange, the two kinds change places. $r$ and $r^{-1}$ become two different exchanges. The two exchanges become two different ones among $1, r, r^{-1}$, and as before both $r$ and $r^{-1}$ are possible afterwards.

So after any number of moves there is a beginning and a behaviour of the host for which the bell has not rung.
:::

:::try survive
**What dies out.** A ring has $n = 2^k m$ places with an odd $m$, and on it the pattern $x$ of zeros and ones. Again and again $x$ is replaced by $Dx = x + Tx$, modulo $2$. Show that one comes to zeros exactly if $x$ does not change when it is turned by $2^k$ places.
+++ A hint
If $D^jx = 0$, then also $D^{2^i}x = 0$ for every $2^i \geq j$. What does this say about turns?
+++ Ours
If $x$ is unchanged by the turn by $2^k$ places, $D^{2^k}x = x + T^{2^k}x = 2x = 0$.

Conversely let $D^jx = 0$, and choose $i \geq k$ with $2^i \geq j$. Then $0 = D^{2^i}x = x + T^{2^i}x$. So $x$ does not change if it is turned by $2^i$ places. It does not change by $n = 2^km$ places either. The largest common divisor of $2^i$ and $2^km$ is $2^k$, because $m$ is odd and $i \ge k$. So $2^k$ is a sum of multiples of $2^i$ and of $n$, and $x$ does not change if it is turned by $2^k$ places.

For $m = 1$ every pattern dies out. For $n = 6$ only the patterns do that repeat after two places.
:::

## Still open

**Stranger switches.** Let the positions of the switches be the elements of any finite group $S$ with more than one element, and let the waiter multiply by elements of $S$. If in $S$ the order does not matter, [one knows the answer](https://arxiv.org/abs/2210.09408): the waiter can win if and only if $S$ and the group of the table belong to the same prime, provided the table can be turned at all. (There the bell rings only if all switches show one prescribed position, and not any common one. Whether there is a certain list does not depend on this. For let a list for our bell be given. Before its first move and after each of its moves insert a walk: multiply all switches from the left by the same element, again and again, so that the product of these elements runs through all of $S$ and is $1$ at the end. Such a walk changes nothing in the end, whatever the host does, apart from the turns. But if all switches show the same before it, they come to the prescribed position on the way.) What if the order matters? The article of 2022 in which Peter Kagey asked this contains a list for our two stranger switches. It took three years until somebody noticed that it does not work. In November 2026 [a manuscript was announced](https://github.com/6/clank-lab/pull/220) which claims that the answer is the same for all $S$. It says itself that no expert has reviewed it yet.

**How many?** The groups with $1024$ elements have been counted. How many groups have $2048$ elements? [Nobody knows the exact number](https://www.math.auckland.ac.nz/~obrien/research/gnu.pdf). The authors of this article have counted those of one simple sort, and these alone are $1\,774\,274\,116\,992\,170$. That so many groups belong to the prime $2$ does not mean that we know them.

:::answer 3
**How much of a finite group can be read off at one prime?** Give your answer for the last time. What always exists, what can be counted, and what remains hidden?
:::

:::ours
**Our answer.** For each prime $p$ there is a subgroup that has the full power of $p$ as its size, and up to looks there is only one. Every element whose order is a power of $p$ lies in such a subgroup, and so does every subgroup whose size is a power of $p$. But different elements may need different ones. For eight teams and the prime $2$ one can see them. They are the symmetries of brackets.

Groups that belong to one prime have stairs, on which everything moves only by what is lower. That is why a blind waiter can win against them if the things on the table have $p$ positions. With glasses this is the prime $2$. Against other groups no list is certain.

Also numbers can be read off. The number of the Sylow subgroups leaves the remainder $1$, and the number of the elements that belong to $p$ is divisible by the full power. But if $p$ is odd, not every number with the remainder $1$ occurs.

What one cannot see from $P$ alone is how the primes work together. The turns of a hexagon and the moves of three things have Sylow subgroups that look the same, for each prime. To know which elements of $P$ are looks of each other in the group, one has to look at the surroundings of $P$. If everything in $P$ commutes, the nearest ones are enough.
:::

:::found
- Eight moves for three dials
- A group with $1024$ elements that moves $13$ teams
- Two strange switches for which no list is certain
- Groups that nobody has counted
:::
