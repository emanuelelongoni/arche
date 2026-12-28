title: Fifteen and sixteen
question: How many groups have a given number of elements?
design: small-groups
needs: remainders, prime numbers, proof by contradiction, functions, for one chapter sums of columns of 0 and 1
colour: #73480b
form: chapters

# One move for every season
@ Can one always give the same instruction?

A mattress lasts longer if one does not always sleep on the same part of it. It fits its bed in four positions, for either side can be on top, and either end at the head. So one turns it four times a year. And each time one stands in front of the bed and does not remember what one did three months ago.

What one would like is a note on the wall with *one* instruction, always the same, that takes the mattress through all four positions and then begins again.

:::piece mattress
:::

*Choose an instruction and let the seasons pass.* Then exchange the mattress for the square seat of a chair. It has only one good side, but it can be put on in four ways.

:::try golden
Show that there is no such note for the mattress, not even a complicated one. Why is there one for the seat?
+++ A hint
However long the instruction is, in the end the mattress lies in one of four positions. So how many instructions are there really?
+++ Ours
What counts is only where the mattress was and where it lies afterwards. There are four possibilities: it lies as before, it has been rolled over its long side, tipped over its short side, or turned flat by half a turn. Each of these, done twice, brings it back. So the same instruction, repeated, sees one position or two, and never four.

For the seat a quarter turn will do. After one, two and three of them it lies in the three other positions, and after four it is back.
:::

Four positions and four moves, both times. And yet the two are different, and not because the one is soft and the other is hard. The moves *go together* in another way.

Let us say what we are looking at. We have finitely many **moves**. Any two of them, done one after the other, are again one of them. One of them is to do nothing, and it is called $1$. Each can be undone by one of them. Such a collection is called a **group**, and its moves are its *elements*. We write $ab$ for the move "first $b$, then $a$", as with functions, and $a^{-1}$ for the move that undoes $a$. For $a$ done three times we write $a^3$. (Brackets do not matter: $(ab)c$ and $a(bc)$ both mean that one does $c$, then $b$, then $a$.)

Whether mattresses, numbers or cards are moved is of no importance to us. Two groups are of the same **kind** if one can rename the elements of the first so that they become the elements of the second, and each product becomes the right product. Mathematicians say that the groups are *isomorphic*.

So the mattress and the seat are two groups with four elements, of different kinds. Are there further ones? And how many kinds are there with five elements, with six, with a thousand?

First a tool. Take an element $x$ of a group with $n$ elements, and repeat it: $1, x, x^2, x^3, \dots$ As there are only finitely many elements, two of these are equal at some time, say $x^i = x^j$ with $i < j$. Undo $x$ on both sides $i$ times, and $1 = x^{j-i}$ is left. So one comes back to $1$. The number of steps until this happens for the first time is called the **order** of $x$. If the order is $n$, one passes through the whole group. Such an $x$ is the note on the wall. We call it a **golden** move.

:::law The order divides
In a group with $n$ elements the order of each element is a divisor of $n$. More generally, if some of the elements form a group by themselves, their number divides $n$.
:::

:::try rows
Prove it. Let $H$ be the smaller group. For each element $g$ look at the row $gH$ that consists of all products $gh$ with $h$ in $H$.
+++ A hint
How many elements does a row have? What happens if two rows have an element in common?
+++ Ours
A row has as many elements as $H$, because $gh = gh'$ gives $h = h'$ when $g$ is undone. Each $g$ lies in the row $gH$, because $1$ is in $H$. Suppose that two rows $gH$ and $kH$ have an element in common, $gh = kh'$. Then $g = kh'h^{-1}$, so each $gh''$ equals $k$ times something in $H$, and it lies in the row $kH$. In the same way everything in $kH$ lies in $gH$. So two rows are equal or have nothing in common. The group is cut into rows of the same length, and $n$ is a multiple of that length.

For an element $x$ of order $m$ take for $H$ the $m$ elements $1, x, \dots, x^{m-1}$. They form a group: products of them are powers of $x$, and $x^{m-i}$ undoes $x^i$.
:::

:::try prime
How many kinds of groups with five elements are there? With seven? With $1\,000\,003$, which is a prime number?
+++ Ours
One each. Let $n$ be a prime number, and take any element $x$ other than $1$. Its order divides $n$ and is not $1$, so it is $n$. So every element other than $1$ is golden. The group consists of $1, x, \dots, x^{n-1}$, and one multiplies by adding the exponents, where $n$ steps count as none. This is a clock with $n$ hours. Two groups of this sort are of the same kind: send the powers of the one golden element to the powers of the other.
:::

So a thing with seven positions, and with one move for each of them, never needs a second note. Whatever one does, as long as one does something, is golden. The clock with $n$ hours is a group for each $n$, and we call it $Z_n$. It is the only kind of group with $n$ elements in which there is a golden move.

:::try four
Show that every group with four elements is of the kind of the mattress or of the kind of the seat.
+++ A hint
What orders can the elements have if there is no golden one?
+++ Ours
The orders divide $4$. If an element has the order $4$, it is golden, and we have the seat, $Z_4$.

Otherwise the three elements $x, y, z$ other than $1$ all have the order $2$. What is $xy$? Not $1$, or $y$ would undo $x$, and $x$ does this itself. Not $x$, or $y = 1$, and not $y$, or $x = 1$. So $xy = z$. In the same way the product of any two different ones is the third. So the whole table is known. It is that of the mattress.
:::

So for $1, 2, 3, 4, 5$ elements there are $1, 1, 1, 2, 1$ kinds.

:::answer 0
Make a guess for $6$, for $15$, for $16$ and for $1024$, and say what it depends on. **How many groups have a given number of elements?**
:::

# Inside out
@ Does it matter what one does first?

In 1854 Arthur Cayley wrote the first paper on groups in this general sense. In 1878 he posed the problem of finding all groups with a given number of elements, and for six he counted three. For four elements we have seen that a pair of clocks can differ from a single one, for the mattress is nothing but two clocks with two hours: which side is up, and which end is at the head. Are there not also a clock with six hours, and a pair of clocks with two and with three hours?

:::try dials
Let two clocks with $p$ and $q$ hours stand side by side, and let each tick move both hands on by one. When does this tick pass through all $pq$ positions? Try $2$ and $3$, and then $2$ and $4$. Show that otherwise no move of the pair is golden.
+++ A hint
After how many ticks are both hands back at $0$ for the first time?
+++ Ours
After $k$ ticks both hands are back if $k$ is a multiple of $p$ and of $q$. If $p$ and $q$ have no common divisor except $1$, the smallest such $k > 0$ is $pq$, and the tick is golden. So the pair is a clock with $pq$ hours that somebody reads in two ways.

If $p$ and $q$ have a common divisor $d > 1$, then $\frac{pq}d$ is a multiple of both. After so many repetitions of *any* move both hands are back. So no move is golden.
:::

So these two are one and the same kind, and there are only two kinds with six elements. It seems that Cayley had counted one of them twice, in different clothes. (In 1854 he had it right.) We write $Z_2 \times Z_3$ for the pair, and call it by the same name as $Z_6$, if only the kind matters, while $Z_2 \times Z_2$ and $Z_4$ are different.

The other kind with six elements is really different. Put on your socks and then your shoes, and then try the other order. For many moves of daily life it matters what comes first. For the mattress it did not, nor for clocks. For a triangle it does. Cut an equilateral triangle out of cardboard. It fits its hole in six ways. Let $a$ be the turn by a third, and $b$ the flip over one fixed axis. First $a$ and then $b$ is not the same as first $b$ and then $a$.

What does one do if $ab$ and $ba$ are different? One measures *how* different they are. The key is an expression that we shall meet everywhere from now on:
$$b\,a\,b^{-1} .$$
Undo $b$, do $a$, do $b$ again. This is $a$, *as it looks to somebody who has been moved by $b$*. Turn a triangle by a third to the left, and let somebody watch from below the table. They see a turn to the right. Here $b$ is "go below the table", and $bab^{-1} = a^{-1}$.

If $a$ and $b$ can change places, $ab = ba$, then $bab^{-1} = a$, and all look the same. Otherwise $a$ has several looks.

:::law Looks
For a fixed $b$ the replacement of each $x$ by $bxb^{-1}$ respects all products, and so all orders. In a group with $n$ elements let $c$ be the number of those that can change places with $a$. Then $c$ divides $n$, and $a$ has exactly $\frac nc$ different looks $gag^{-1}$.
:::

:::try looks
Prove it.
+++ A hint
When do $g$ and $k$ show the same look of $a$?
+++ Ours
We have $(bxb^{-1})(byb^{-1}) = bxyb^{-1}$, since the $b^{-1}b$ in the middle does nothing. And $bxb^{-1} = byb^{-1}$ only if $x = y$. So it is a renaming of the group, and $x$ and $bxb^{-1}$ have the same order.

Let $C$ be the set of all elements that can change places with $a$. If two of them can, so can their product, and if one can, so can what undoes it. So $C$ is a group by itself, and its size $c$ divides $n$. Now $gag^{-1} = kak^{-1}$ means that $k^{-1}g$ can change places with $a$, so that $g$ lies in the row $kC$. So there are as many looks as there are rows of $C$, and these are $\frac nc$.
:::

Now let us find all groups with six, ten, fourteen elements, and with any other number $2p$ where $p$ is an odd prime. Two kinds we have. The first is the clock $Z_{2p}$. The second consists of the moves by which a regular polygon with $p$ corners fits its hole, $p$ turns and $p$ flips. It is called $D_p$.

:::try halfturn
Let a group with $2p$ elements have no golden move. Show that it has an element $a$ of order $p$.
+++ A hint
Which orders are left? Suppose that each element other than $1$ has the order $2$, and take two different ones, $x$ and $y$.
+++ Ours
The orders divide $2p$, so they are $1$, $2$ or $p$. Suppose that all elements other than $1$ have the order $2$. Take two different ones, $x$ and $y$. Then $xy$ is neither of them and not $1$, and it has the order $2$: from $xyxy = 1$ we get $xy = yx$ by undoing $x$ on the left and $y$ on the right. So $1, x, y, xy$ form a group of four elements. But $4$ does not divide $2p$.
:::

:::try twice
Finish the proof: show that the group is of the kind $D_p$. Take an element $b$ that is not a power of $a$. What is $b^2$, and what is $bab^{-1}$?
+++ A hint
The powers of $a$ are one half $A$ of the group. The other half is the row $bA$. It is also the set $Ab$ of all products $a^kb$. Why?
+++ Another hint
So $ba = a^tb$ for some $t$. Then $a$, looked at from $b$ twice, is $a^{t^2}$.
+++ Ours
Let $A$ be the set of the $p$ powers of $a$. Then $bA$ is the other half. The products $a^kb$ are $p$ different elements too, and none is in $A$, or $b$ would be. So they are the same half.

*The square.* If $b^2$ were in the half $bA$, then $b$ would be in $A$. So $b^2$ is in $A$. If $b^2 \ne 1$, it has the order $p$. Then the order of $b$ is not $2$, and not $p$ either: from $b^p = 1$ would follow $b = b^{p+1}$, a power of $b^2$ and so in $A$. So $b$ would be golden. So $b^2 = 1$.

*The look.* The product $ba$ is in $bA = Ab$, so $ba = a^tb$, that is $bab^{-1} = a^t$. Look a second time: $b^2ab^{-2} = b\,a^t\,b^{-1} = (a^t)^t = a^{t^2}$. As $b^2 = 1$, this is $a$. So $p$ divides $t^2 - 1 = (t-1)(t+1)$, and as $p$ is prime, it divides one of the factors. So $bab^{-1}$ is $a$ or $a^{-1}$.

If it is $a$, then $a$ and $b$ can change places, and $ab$ moves like the two hands of a pair of clocks with $p$ and $2$ hours. It is golden, which we have excluded. So $bab^{-1} = a^{-1}$.

Now everything is known. Each element is $a^k$ or $a^kb$, and the rules $a^p = 1$, $b^2 = 1$, $ba = a^{-1}b$ tell how two of them are multiplied. The polygon has two such elements, and so our group is of its kind.
:::

:::law Twice a prime
Let $p$ be an odd prime. There are exactly two kinds of groups with $2p$ elements, the clock $Z_{2p}$ and the moves $D_p$ of the regular polygon with $p$ corners.
:::

See how the proof went. There is a clock in the group, the powers of $a$. Somebody who stands outside it looks at it. And the only question was *what they see*. The look of $a$ is another power $a^t$, and the number $t$ tells the whole story. For two looks to cancel, $t^2$ must be $1$, and among the hours of a prime clock only $1$ and $-1$ do that.

:::read R:dev.grp.foundations.cayley-table-latin.each-once | Each once in each row
What one can see in the table of a group, and what one cannot.
:::

# Three rings
@ Why is there one kind with fifteen elements, and why are there two with twenty-one?

$15 = 3 \cdot 5$ and $21 = 3 \cdot 7$. Both are products of two odd primes. For both we have a clock, $Z_{15}$ and $Z_{21}$. Let us try to build something else, in the way that we have just learned. Take a clock with $q$ hours, moved by $a$, and somebody $b$ who looks at it, so that
$$bab^{-1} = a^t .$$
But now it is only the *third* look that brings everything back, $b^3 = 1$.

In the picture each point is an element. On the first ring lie the powers of $a$, on the second one the elements $a^kb$, on the third one $a^kb^2$. An arrow goes from each $g$ to $ga$. On the first ring it goes one hour further. On the second it goes $t$ hours further, because $a^kb\,a = a^{k+t}b$. On the third it goes $t \cdot t$ hours.

:::piece rings
:::

*Choose the number of hours and the number $t$.* The ring with the open points is the first one, met again after $b^3 = 1$. It has to have the same arrows, or the whole thing contradicts itself.

:::try closes
For which $t$ do the rings close with $5$ hours, and for which with $7$? What does the piece test?
+++ Ours
It tests whether $t^3$ leaves the remainder $1$ on division by $q$. For $q = 5$ the numbers $1, 2, 3, 4$ have the third powers $1, 8, 27, 64$, with the remainders $1, 3, 2, 4$. Only $t = 1$ closes, and then nobody sees anything special. For $q = 7$ the third powers of $1, \dots, 6$ leave $1, 1, 6, 1, 6, 6$. So besides $t = 1$ there are $t = 2$ and $t = 4$.
:::

So here lies the difference between $15$ and $21$. On a clock with seven hours one can double three times and be back, $1 \to 2 \to 4 \to 8 = 1$. With five hours, doubling takes four steps, and nothing takes three.

If the rings close, is there really a group? One needs $21$ moves. Here they are. Take the seven hours $0, 1, \dots, 6$ and move them by
$$x \mapsto 2^jx + k \pmod 7, \qquad j = 0, 1, 2, \quad k = 0, \dots, 6 .$$
Two such moves, one after the other, are one of the same form, because $8$ counts as $1$. Let $a$ be $x \mapsto x + 1$ and $b$ be $x \mapsto 2x$. Then $bab^{-1}$ sends $x$ to $2(\frac x2 + 1) = x + 2$. So it is $a^2$, as we wanted.

## Seven clubs

This group is not a curiosity. Seven friends want to found clubs of three members each, so that any two friends meet in exactly one club.

:::piece clubs
:::

*Choose three of the seven.* The other clubs are made by going round: each member is replaced by the next one on the circle, seven times.

:::try clubs
Which choices succeed? Why does multiplication by $2$ then carry clubs into clubs, for the choice $1, 2, 4$?
+++ A hint
Look at the distances between the three, in both directions round the circle.
+++ Ours
Two friends at the distance $d$ meet once for each pair of the chosen three that has the distance $d$. There are six distances $1, \dots, 6$, if one counts in both directions, and three members give $3 \cdot 2 = 6$ distances. So each must occur exactly once. For $1, 2, 4$ the differences are $1, 3, 2$ and $6, 4, 5$. This works. For $1, 2, 3$ the distance $1$ occurs twice and the distance $3$ not at all. In all, $14$ of the $35$ choices succeed, seven that come from $1, 2, 4$ and seven that come from their mirror images $6, 5, 3$.

Doubling sends $1, 2, 4$ to $2, 4, 8 = 1$, so this club to itself. And it sends the club $1 + k,\ 2 + k,\ 4 + k$ to $2 + 2k,\ 4 + 2k,\ 1 + 2k$, which is the club for $2k$.
:::

So the group with $21$ elements works in the background of every such plan. The number $2$ has the order $3$ among the hours of the clock, and that is the reason why a club of three can be left unchanged by a move that moves all its members.

## Any two primes

Now let $p < q$ be two primes, and let a group with $pq$ elements have no golden move. What can it look like? With $2p$ we had an easy way to an element of order $p$. Here one has to count looks.

:::try both
Show that the group has an element of order $q$ and one of order $p$.
+++ A hint
Suppose that all elements other than $1$ have the order $p$. How many looks does each of them have? The elements can be sorted into lots, each consisting of all the looks of one element.
+++ Another hint
For the number of looks one has to know who can change places with $x$. Suppose that somebody can who is not a power of $x$.
+++ Ours
The orders divide $pq$, and $pq$ is excluded. So each element other than $1$ has the order $p$ or $q$.

Let $x \neq 1$, and let $C$ be the group of all elements that can change places with $x$. *It consists of the powers of $x$ alone.* For let $y$ be in $C$ and not a power of $x$. If $x$ and $y$ have different orders, $p$ and $q$, then $xy$ is golden, like the tick of two clocks. If both have the order $p$, then the $p^2$ products $x^iy^j$ are all different: from $x^iy^j = x^ky^l$ with $j \ne l$ it would follow that a power $y^{j-l} \neq 1$ is a power of $x$, and then so is $y$, which is itself a power of $y^{j-l}$. They form a group, and $p^2$ would divide $pq$. In the same way for $q$.

So an element of order $p$ has $\frac{pq}p = q$ looks, which all have the order $p$. If all elements other than $1$ had the order $p$, they would fall into lots of $q$ elements each. (Two lots are equal or have nothing in common.) But $pq - 1$ is not a multiple of $q$. So there is an element of order $q$. With $p$ and $q$ exchanged one sees that there is one of order $p$.
:::

:::try seen
Let $a$ have the order $q$, the larger prime, and $b$ the order $p$. Show that $bab^{-1} = a^t$ for some $t$, and that $t^p$ leaves the remainder $1$ on division by $q$.
+++ A hint
Otherwise $a$ and $a' = bab^{-1}$ would make too many products.
+++ Ours
Suppose that $a' = bab^{-1}$ is not a power of $a$. It has the order $q$. As before, the $q^2$ products $a^ia'^j$ are all different, for otherwise some power of $a'$ other than $1$ would be a power of $a$, and $a'$ with it. But $q^2 > pq$. There is no room.

So $bab^{-1} = a^t$. After $p$ looks one sees $a^{t^p}$. But $b^p = 1$, and so this is $a$.
:::

:::law Two primes
Let $p < q$ be primes. If $p$ does not divide $q - 1$, there is only one kind of group with $pq$ elements, the clock $Z_{pq}$. If $p$ divides $q - 1$, there are exactly two.
:::

:::try pq
Finish the proof. The remainders $1, \dots, q-1$ form a group under multiplication. What does this say about $t^{q-1}$? In the second case one needs a $t \ne 1$ with $t^p = 1$, and one has to show that two different such $t$ give the same kind.
+++ A hint
If the $p$-th and the $(q-1)$-st power of $t$ are $1$, what is the order of $t$?
+++ Another hint
An equation of degree $m$ has at most $m$ solutions among the remainders modulo a prime. Use this twice, for $u^{(q-1)/p} = 1$ and for $t^p = 1$. And remember that nobody forces us to call $b$ by the name $b$, and not $b^2$.
+++ Ours
We calculate with remainders modulo $q$. The $q - 1$ remainders other than $0$ form a group: a product of two is not $0$, and since the products $tx$ of a fixed $t$ with all $x$ are different, one of them is $1$. So the order of $t$ divides $q - 1$. It also divides $p$, because $t^p = 1$.

*If $p$ does not divide $q-1$,* the order of $t$ is $1$, so $t = 1$. Then $a$ and $b$ can change places, and $ab$ is golden. So there was no group without a golden move.

*If $p$ divides $q - 1$,* let $m = \frac{q-1}p$. The equation $u^m = 1$ has at most $m$ solutions, and $m < q - 1$. So there is a $u$ with $t = u^m \ne 1$. And $t^p = u^{q-1} = 1$. The $pq$ moves $x \mapsto t^jx + k$ of the clock with $q$ hours form a group. In it $x + 1$ and $tx$ cannot change places, so it is not a clock.

*Only one.* In our group the $pq$ products $a^kb^j$ are all different, for no power of $b$ except $1$ is a power of $a$. So they are all elements, and the rules $a^q = 1$, $b^p = 1$, $ba = a^tb$ determine all products. Here $t \ne 1$, or $ab$ would be golden. The numbers $1, t, \dots, t^{p-1}$ are $p$ solutions of $t^p = 1$, and there are no more. So whoever has another solution has $t^j$. But $b^jab^{-j} = a^{t^j}$. So they have the same group, and have only given the name $b$ to the element $b^j$.
:::

Here is a first answer to our question. The number $21$ is hardly larger than $15$. It has more groups, because $3$ divides $7 - 1$ and does not divide $5 - 1$. Not the size counts, but whether the primes in a number *know something about each other*.

:::read R:dev.grp.sylow.order-pq.how-many-groups | How many groups have fifteen elements?
The same theorem from the counts of Sylow, and more examples of moves of the form $x \mapsto ux + k$.
:::

# Nothing but clocks
@ For which numbers can one be sure that there is a golden move?

Let somebody have a thing with $n$ positions and a group of $n$ moves, one for each position, and tell us nothing but the number. For which $n$ can we call out "there is one instruction for all seasons" without having seen the thing?

For primes we can, and for $15$, but not for $4$, $6$ or $21$. There are two ways to spoil it.

- If the square of a prime $p$ divides $n$, put a clock with $p$ hours beside one with $\frac np$ hours. They have the divisor $p$ in common, so no move is golden.
- If two primes $p$ and $q$ divide $n$ and $p$ divides $q - 1$, put the second group with $pq$ elements beside a clock with $\frac n{pq}$ hours. In a clock all elements can change places. Here some cannot.

Let us call $n$ **calm** if neither happens: $n$ is a product of different primes, and none of them divides another one minus $1$.

:::piece numbers
:::

*Press the numbers for which you expect only one kind.* The piece says what spoils the others.

:::try even
Which even numbers are calm? And which numbers below $100$ that are divisible by $3$?
+++ Ours
Among the even numbers only $2$. Each odd prime $q$ has an even $q - 1$, so $2$ and $q$ do not go together, and $4$ has a square.

A calm multiple of $3$ is $3$ times different primes that leave the remainder $2$ on division by $3$, other than $2$ itself: $5, 11, 17, 23, 29, \dots$ Below $100$ these are $3, 15, 33, 51, 69, 87$. The next product of three factors, $3 \cdot 5 \cdot 11 = 165$, is excluded, because $5$ divides $10$.
:::

:::law Only clocks
There is only one kind of group with $n$ elements exactly if $n$ is calm.
:::

One direction we have. For the other we must show that a group with $n$ elements has a golden move if $n$ is calm, whatever the group is. This seems hopeless. The number of primes may be anything, and we know nothing about the group. The trick is to look at a *smallest* failure. Suppose that there are groups with a calm number of elements and without a golden move. Take one, $G$, with as few elements as possible, $n$ of them. Everything smaller is in order. In particular, a divisor of a calm number is calm. So every group inside $G$, except $G$ itself, is a clock.

:::try centre
Show that in $G$ no element except $1$ can change places with all others.
+++ A hint
Suppose that $z$ can, and let its order be a prime $q$ (take a power of it). Look at the rows of the group $\{1, z, \dots, z^{q-1}\}$. Rows can be multiplied here.
+++ Another hint
There is an element $g$ whose powers meet all rows. What can its order be?
+++ Ours
Let $z \ne 1$ change places with everybody. A suitable power of $z$ has a prime order $q$, and we take it instead. Let $H$ be the group of its $q$ powers. If one multiplies an element of the row $xH$ with one of the row $yH$, the result lies in $xyH$, because the powers of $z$ can be moved to the end. So the rows are the elements of a group, with $\frac nq$ elements. This number is calm and smaller than $n$. So this group is a clock, and there is a golden row $gH$. Its order is $\frac nq$, so the powers of $g$ meet all rows.

The order of $g$ is a multiple of $\frac nq$. If it is $n$, then $g$ is golden. Otherwise it is $\frac nq$, and this number is not divisible by $q$, because $n$ contains no square. Then $g$ and $z$ can change places and have orders without a common divisor, so $gz$ has the order $n$. In both cases there is a golden element, against our assumption.
:::

Now look at the clocks inside $G$ that are as large as possible, those that are contained in no larger group except $G$. Each element $x \ne 1$ lies in one, for its powers are not yet all of $G$.

:::try apart
Show that two different largest clocks $M$ and $M'$ have only $1$ in common.
+++ Ours
Let $x$ be in both. All elements of the clock $M$ can change places with $x$, and all elements of $M'$ too. So the group of all elements that can change places with $x$ contains $M$ and more than $M$. As $M$ was as large as possible, it is $G$. By what we have shown, $x = 1$.
:::

So the largest clocks cut the group into pieces that share only $1$. Every other element lies in exactly one of them. Let us count. If $M$ is such a clock, then so is each of its looks $gMg^{-1}$.

:::try crowd
Show that at least one of the largest clocks looks the same from everywhere, $gMg^{-1} = M$ for all $g$.
+++ A hint
Suppose that no $M$ does so. How many looks does $M$ have then, and how many elements are in them together?
+++ Another hint
At least half of the group. And then there is still somebody left.
+++ Ours
The elements $g$ with $gMg^{-1} = M$ form a group that contains $M$. So it is $M$ or $G$. Suppose that it is $M$ for every largest clock. As with the looks of a single element, the clock $M$ with $m$ elements has $\frac nm$ looks. They share only $1$, so without $1$ they contain
$$\frac nm(m - 1) = n - \frac nm \ge \frac n2$$
elements. That is not everybody: of the $n - 1$ elements other than $1$ there are $\frac nm - 1 \ge 1$ left over. Take one of them. It lies in another largest clock $M'$, and none of the looks of $M'$ is a look of $M$. These looks contain at least $\frac n2$ further elements. Together that is at least $n$, and there are only $n - 1$.
:::

So there is a clock $M$ that everybody sees as itself. We are back where we were before.

:::try calm
Finish the proof. Let $a$ be golden in $M$, let $M$ have $m$ elements, and let $b$ be outside $M$. Show that $b$ can change places with $a$. Why is that a contradiction?
+++ A hint
Let $b^p$ be the first power of $b$ that lies in $M$. Show that $p$ is a prime, and that it divides $n$ but not $m$.
+++ Another hint
Now $bab^{-1} = a^t$ and $t^p$ leaves the remainder $1$ modulo $m$. Look at the primes $q$ that divide $m$, one at a time.
+++ Ours
Because everybody sees $M$ as itself, the elements $a^kb^j$ form a group. It contains $M$ and more, so it is $G$. Let $b^p$ be the first power of $b$ in $M$, with $p \geq 2$. Then the rows of $M$ are $M, bM, \dots, b^{p-1}M$, and $n = pm$. If $p = de$ with $d, e > 1$, then $M$ and the powers of $b^d$ would form a group between $M$ and $G$, and there is none. So $p$ is a prime. As $n$ contains no square, $p$ does not divide $m$.

We have $bab^{-1} = a^t$. The element $b^p$ lies in the clock $M$ and changes places with $a$. So $t^p$ leaves the remainder $1$ modulo $m$. Let $q$ be a prime that divides $m$. Modulo $q$ we have $t^p = 1$ and $t^{q-1} = 1$. As $n$ is calm, $p$ does not divide $q - 1$. So $t = 1$ modulo $q$. This holds for each prime factor $q$ of $m$, and they are all different. So $t = 1$ modulo $m$, and $b$ changes places with $a$.

But then $a$ changes places with everything of the form $a^kb^j$, so with all of $G$. We have seen that only $1$ does this, and $a \ne 1$. So there is no smallest failure, and so none at all.
:::

One knows nothing but a number, and one knows the whole group. The proof did not calculate anything. It counted a crowd that does not fit into the room.

:::try promise
A machine has $1105 = 5 \cdot 13 \cdot 17$ buttons with $1105$ different effects. Any two, pressed one after the other, have the effect of a single one, and what one does another one undoes. Is there a button that, pressed again and again, brings about every effect? And if there are $1155 = 3 \cdot 5 \cdot 7 \cdot 11$?
+++ Ours
The $1105$ effects form a group. We have $5 - 1 = 4$, $13 - 1 = 12$ and $17 - 1 = 16$, and none of $5, 13, 17$ divides one of these numbers. So $1105$ is calm, and there is such a button.

For $1155$ one cannot promise it. $3$ divides $7 - 1$, and $5$ divides $11 - 1$. There are machines without such a button.
:::

How many numbers are calm? Up to $100$ there are $37$, and up to a hundred million a little more than $28$ of a hundred. *On trust:* Paul Erdős proved in 1948 that their share tends to $0$. It does so very slowly, like $\frac{0.56}{\ln \ln \ln n}$. For numbers with a million digits this formula still gives one fifth.

:::answer 1
**How many groups have a given number of elements?** For which numbers do you know the answer now, and what decided?
:::

# Half a clock
@ What can two numbers say?

The first numbers that are not covered by what we know are $8$, $9$ and $12$. Here squares of primes come in, and with them something new.

Suppose that a group with $2m$ elements contains a clock with $m$ hours, moved by $a$. The clock is one half $A$ of the group. Let $b$ be in the other half. As with the polygons, $bA = Ab$ is the whole other half, and $b^2$ lies in $A$. So there are two numbers with
$$bab^{-1} = a^t, \qquad b^2 = a^c .$$
The number $t$ says what $b$ *sees*. The number $c$ says what is *left over* when $b$ is done twice. With the polygons nothing was left over. Must that be so?

:::piece half
:::

*Choose $m = 4$ and then $m = 6$, and try all $t$ and $c$.* Where the two numbers contradict each other, the piece says how. Otherwise it shows the orders of all elements.

:::law Two numbers
For a clock with $m$ hours and two of these hours $t$ and $c$ there is such a group exactly if $t^2 = 1$ and $tc = c$ modulo $m$.
:::

:::try tc
Why are the two conditions necessary? Then show that they are enough: let the elements be the pairs $(k, i)$, where $k$ is an hour and $i$ is $0$ or $1$, for $a^kb^i$. How must they be multiplied? Test the brackets.
+++ A hint
For the necessity look at $a$ from $b^2$, and at $b^2$ from $b$.
+++ Another hint
The product $a^kb^i \cdot a^lb^j$ is $a^{k + t^il}b^{i+j}$. If $i = j = 1$, then $b^2$ has to be replaced by $a^c$.
+++ Ours
*Necessary.* Looked at from $b^2 = a^c$ the element $a$ is $a$, and it is also $a^{t^2}$. So $t^2 = 1$. And $b$ sees $b^2$ as $b^2$. But it sees $a^c$ as $a^{tc}$. So $tc = c$.

*Enough.* The rule is
$$(k, i)(l, j) = \big(k + t^il + c \cdot u(i, j),\ i + j\big),$$
where $i + j$ is counted modulo $2$, and $u(i, j)$ is $1$ if $i = j = 1$, and otherwise $0$. Multiply three pairs $(k, i)$, $(l, j)$, $(r, h)$ with both ways to set brackets. Since $t^2 = 1$ and $tc = c$, one finds in both cases the hours $k + t^il + t^{i+j}r$, and in addition $c$, taken
$$u(i, j) + u(i + j,\ h) \quad\text{or}\quad u(j, h) + u(i,\ j + h)$$
times. Both numbers say how many full twos there are in $i + j + h$, so they are equal. The pair $(0, 0)$ does nothing. And each row and each column of the table contains all pairs, so everything can be undone.
:::

Now to work. When are two such groups of the same kind? One may take another element of the other half for $b$. Let us calculate its square:
$$(a^kb)^2 = a^k \cdot ba^kb^{-1} \cdot b^2 = a^{k + tk + c} .$$

:::try eight
Find all kinds of groups with $8$ elements.
+++ A hint
If there is no element of order $8$ and none of order $4$, each element other than $1$ has the order $2$. If there is one of order $4$, one is in the piece, with $m = 4$.
+++ Another hint
Modulo $4$ only $t = 1$ and $t = -1$ satisfy $t^2 = 1$. Which $c$ are allowed? What do the formulas for $(a^kb)^2$ say?
+++ Ours
*Each element other than $1$ has the order $2$.* Then all elements can change places, as we have seen with $xyxy = 1$. Take $x \ne 1$, then $y$ different from $1$ and $x$, then $z$ outside of $\{1, x, y, xy\}$. The eight products are all the elements, and one calculates as with three switches. This is $Z_2 \times Z_2 \times Z_2$.

*There is a golden element.* This is $Z_8$.

*Otherwise* there is an element $a$ of order $4$, and $m = 4$.

If $t = 1$, the square of $a^kb$ is $a^{c + 2k}$. If $c$ is odd, $b^2$ has the order $4$ and $b$ the order $8$, which is excluded here. If $c$ is even, one can choose $k$ so that the exponent is $0$. So we may assume $b^2 = 1$, and have $Z_4 \times Z_2$.

If $t = -1$, then $tc = c$ says that $2c = 0$, so $c$ is $0$ or $2$. The square of $a^kb$ is $a^c$, for *each* $k$. So here no other choice of $b$ helps. For $c = 0$ all four elements outside the clock have the order $2$. This is the square, $D_4$. For $c = 2$ all four have the order $4$, because their square is $a^2$. This is something new. We call it $Q_8$.

So there are five kinds. They are different, because the numbers of elements of order $2$ are $7$, $1$, $3$, $5$, $1$, and $Z_8$ has a golden element while $Q_8$ has none.
:::

In $Q_8$ there is a single element of order $2$, and it is the square of the six elements of order $4$. William Rowan Hamilton came upon it in October 1843, on a walk along a canal in Dublin, and carved the rules into the stone of a bridge. He called the element of order $2$ by the name $-1$, and wrote $i, j, k$ for three others:
$$i^2 = j^2 = k^2 = ijk = -1 .$$

You can have this group at home. Go back to the bed, and tie the mattress to the wall with a few loose straps. Now roll it over twice. It lies as before, but the straps are twisted. Roll it over twice more. They are twisted even more, by two full turns. But now one can get rid of the twist without moving the mattress, by leading the straps round it. One can try this with a book and two ribbons. A single full turn can never be undone in this way. For follow a strap from the wall to the mattress, and note at each place by which turn it is twisted there. Hamilton's numbers $a + bi + cj + dk$ describe all turns of space, and [each turn has two of them](A:grp.linear.su2-covers-so3) of the length $1$, a number $q$ and its opposite $-q$. The turn by the angle $\theta$ has a number with the real part $\cos\frac\theta2$. So begin at the wall with $1$, and go along the strap without a jump. After a full turn one arrives at $-1$, although the mattress lies as before. While somebody moves the strap, [the number at its end changes without a jump](A:top.coverings.homotopy-lifting), and it can only be $1$ or $-1$. So it stays $-1$. A strap without a twist would have $1$ there.

:::try straps
Count the positions of the mattress with straps, if two states of the straps that can be changed into each other are the same. Which group is it?
+++ A hint
Each of the three half turns, done twice, is a full turn.
+++ Ours
For each of the four positions the straps have two states, so there are eight elements. Let $u$ be the full turn, whose only effect is the twist. It has the order $2$. Each of the three half turns, done twice, gives a full turn, about its own axis, and every full turn leaves the same twist $u$. So the half turns have the order $4$, and so do the half turns together with $u$, for $u$ can change places with everything. So six elements have the order $4$ and one has the order $2$. In our list only $Q_8$ has these numbers.
:::

With the straps the mattress has a memory. The group with four elements is still visible, if one ignores the twist. But one cannot find it *inside* the larger one: there are not even three elements of order $2$.

## Who is in the box?

Here are eight buttons with meaningless names. One of the five groups is behind them. You may ask for products.

:::piece box
:::

*Press two buttons, and you learn what they do together.* As soon as you know who it is, say so.

:::try questions
How do you find out who it is? What helps more, products of two different elements or squares?
+++ Ours
Squares tell the orders of the elements, and we have seen that these are enough here. First find $1$: it is the one that is its own square. Then count how many squares are $1$. For eight elements the numbers are $8$ for $Z_2 \times Z_2 \times Z_2$, $6$ for $D_4$, $4$ for $Z_4 \times Z_2$, and $2$ for $Z_8$ and for $Q_8$. In the last case look at the other squares. In $Q_8$ there is only one besides $1$, and in $Z_8$ there are three.

One need not ask all squares. If it is $Z_8$, three questions can be enough: the square of $x$, the square of the square, and the square of that.
:::

## Twelve

With $12$ elements two numbers $t$ and $c$ give four kinds. $Z_{12}$ and $Z_6 \times Z_2$ come from $t = 1$, the hexagon $D_6$ from $t = -1$ and $c = 0$. The fourth has $t = -1$ and $c = 3$, and we call it $Q_{12}$. Outside of its clock all elements have the order $4$.

:::try twelve
Show that these four are all the groups with $12$ elements that have an element of order $6$.
+++ A hint
Modulo $6$ again only $1$ and $-1$ have the square $1$.
+++ Ours
Let $a$ have the order $6$, so $m = 6$. The squares modulo $6$ of $1, \dots, 5$ are $1, 4, 3, 4, 1$. So $t$ is $1$ or $-1$.

If $t = 1$, the square of $a^kb$ is $a^{c + 2k}$. If $c$ is even, we can choose $b$ so that $b^2 = 1$, and have $Z_6 \times Z_2$. If $c$ is odd, we can choose $b$ so that $b^2 = a$, and then $b$ has the order $12$.

If $t = -1$, then $2c = 0$ modulo $6$, so $c$ is $0$ or $3$, and each element outside has the square $a^c$. For $c = 0$ this is the hexagon. For $c = 3$ the six elements outside have the order $4$.

In the first there are $3$ elements of order $2$, in the second one, in the third $7$, in the fourth one. And the second is golden, the fourth is not.
:::

Is there a group with $12$ elements in which nobody has the order $6$? There is, and one can hold it in the hand. A tetrahedron fits its hole in $12$ ways. Eight of these are turns by a third, about an axis through a corner, and three are half turns about the axis through the middles of two opposite edges. Nobody has the order $6$.

:::try tetra
Show that there is no other. Let a group with $12$ elements have no element of order $6$. First find an element $a$ of order $3$. Then let the group move the four rows of $\{1, a, a^2\}$.
+++ A hint
For the first part count the triples $(x, y, z)$ with $xyz = 1$, and pass each one on to $(y, z, x)$.
+++ Another hint
Which elements leave each of the four rows in its place? If there are any besides $1$, find an element of order $6$.
+++ Ours
*An element of order $3$.* If $xyz = 1$, then $yzx = 1$, for $yz$ undoes $x$. There are $12 \cdot 12$ triples with $xyz = 1$, because $x$ and $y$ are free. Going from $(x, y, z)$ to $(y, z, x)$ puts them into circles of three, except those with $x = y = z$. So the number of $x$ with $x^3 = 1$ is a multiple of $3$. One such $x$ is $1$. So there are others, and they have the order $3$.

*Four rows.* Let $a$ be one, and $A = \{1, a, a^2\}$. Each $g$ moves the four rows by $xA \mapsto gxA$. Suppose that $g$ leaves all four in their place. Then it leaves $A$ itself in place, so it is in $A$. If it is not $1$, then $a$ leaves all rows in place too, being a power of $g$. This means that $x^{-1}ax$ is in $A$ for each $x$. So $a$ has at most two looks, $a$ and $a^2$. By the law of looks at least $6$ elements can change places with $a$, namely $6$ or $12$. A group with an even number of elements contains one of order $2$: put each element together with the one that undoes it, and $1$, which is alone, needs a companion who is alone as well. So some $z$ of order $2$ can change places with $a$, and $az$ has the order $6$. This is excluded.

*So different elements move the rows differently.* Our group is a group of $12$ among the $24$ ways to shuffle four things. It is one half $H$ of all shuffles. The square of any shuffle $s$ lies in $H$, for if $s$ is outside, $s^2$ is not in the row $sH$. A shuffle $s$ of order $3$ is a square, $s = (s^2)^2$. So all eight shuffles that move three things in a circle belong to $H$. The products of these eight form a group with at least nine elements, inside $H$. So it is $H$. So there is only one such half, and the tetrahedron, whose turns shuffle its four corners, is of the same kind.
:::

:::law Up to fifteen
There are five kinds with $8$ elements and five with $12$. For $1, 2, 3, \dots, 15$ elements the numbers are
$$1, 1, 1, 2, 1, 2, 1, 5, 2, 2, 1, 5, 1, 2, 1 .$$
:::

(For $9$ one needs to know that [all elements can change places](R:dev.grp.actions.class-equation.conjugating-itself). Then one argues as for four.) After $15$, with its single kind, comes $16$. It has $14$.

:::read R:dev.grp.classification.up-to-fifteen.twenty-eight-groups | What are the groups of order up to fifteen?
All twenty-eight in one table, with other ways to find them.
:::

# What is carried
@ When the parts are the same, where is the difference?

$Z_4$ and the mattress both consist of a clock with two hours on top of a clock with two hours. $Z_9$ and $Z_3 \times Z_3$ are both made of a three and a three. Nobody looks at anything in a strange way here, for all elements can change places, and $t = 1$. So where does the difference lie?

You know it from school. Count from $0$ to $99$, and begin again after that. This is a clock with $100$ hours. One writes its hours with two digits, a ten and a one, and each digit is an hour on a clock with ten. If one adds the ones and adds the tens, each for themselves, one gets a pair of clocks $Z_{10} \times Z_{10}$, in which ten times anything is $0$. This is wrong, as every child knows. One has forgotten to *carry*.

$$(\text{ten}, \text{one}) + (\text{ten}', \text{one}') = \big(\text{ten} + \text{ten}' + u(\text{one}, \text{one}'),\ \text{one} + \text{one}'\big)$$

Here $u(x, y)$ is $1$ if $x + y$ is ten or more, and otherwise $0$. The whole difference between the two groups is in the little table $u$.

:::try brackets
Somebody invents another table: for any two digits $x, y$ a carry $u(x, y)$, any of the ten digits, with $u(x, 0) = u(0, x) = 0$. Which condition must it satisfy so that $(a + b) + c = a + (b + c)$ holds? Why does the usual one satisfy it?
+++ Ours
Add three numbers with the ones $x, y, z$. The tens are the same up to the carries. With the one bracket we carry $u(x, y)$ and then $u(x + y, z)$, with the other $u(y, z)$ and then $u(x, y + z)$. So the condition is
$$u(x, y) + u(x + y,\ z) = u(y, z) + u(x,\ y + z)$$
for all $x, y, z$, where the sums of digits are taken without a carry. For the usual table both sides say how many full tens there are in $x + y + z$.
:::

Whoever adds a column of figures has used this equation all their life. It is the same one that we needed for $b^2 = a^c$. There $c$ was carried whenever two $b$ came together.

Is the carry necessary? It depends on the names. Instead of the digits $0, \dots, 9$ one could use others.

:::try digits
Take the digits $-4, -3, \dots, 4, 5$, so that for instance $17$ is written with two tens and $-3$. For how many of the $100$ pairs of digits does one have to carry now, and how many are there with the usual digits? Can one choose ten digits, one for each last figure, so that one never has to carry?
+++ A hint
For the last question: without a carry the ten digits would form a group by themselves, among the hours of the clock with $100$.
+++ Ours
With the usual digits one carries if $x + y \ge 10$. For $x = 1, \dots, 9$ there are $x$ such $y$, together $45$. With the new ones one carries if the sum is above $5$ or below $-4$. That is $1 + 2 + 3 + 4 + 5 = 15$ times and $1 + 2 + 3 + 4 = 10$ times, together $25$.

Never to carry would mean that the sum of two digits, counted on the clock with $100$ hours, is again a digit. As the digits are finitely many, they would be a group with ten elements, and ten times each of them would be $0$. But on this clock ten times $h$ is $0$ only if $h$ is a multiple of ten. So all digits would have the last figure $0$, and we need ten different last figures. It cannot be done.
:::

So a change of digits changes the carries, and it can make them rarer. Sometimes it removes them altogether. On a clock with six hours, made of a two on top of a three, one can use the digits $0$ and $3$, and $3 + 3 = 0$ carries nothing. This is why $Z_6$ and $Z_2 \times Z_3$ are the same. For $100$ the carry stays, and for $4$, and for $9$. *What cannot be removed by any choice of names* is the real difference between two groups with the same parts.

And now we understand how two parts are put together: by what the one *sees* of the other, and by what is *carried*. One can choose a look $t$ and a carry $u$, and if the brackets agree, there is a group.

## Switches and lamps

Let us use this freedom. Take the simplest parts, twos, and let everybody see the lamps as they are. Here are two switches $x$ and $y$ and one lamp. A state is given by which switches are up and whether the lamp is lit. Pressing a switch changes it. And it may change the lamp too, by a rule that you decide.

:::piece switches
:::

*Set the three parts of the rule, and press.* The rule says: does the lamp change when $x$ is pressed while it is already up? The same for $y$? And does it change when $x$ is pressed while $y$ is up?

So $x$ pressed twice may be a change of the lamp, a carry. And "first $x$, then $y$" may differ from "first $y$, then $x$" by the lamp. The buttons $x$ and $y$ and the lamp generate a group.

:::law Every rule is good
Let there be $r$ switches and $s$ lamps. Decide for each switch which lamps change when it is pressed while it is up. Decide for each pair of switches $i < j$ which lamps change when $i$ is pressed while $j$ is up. Then the moves that one can make by pressing switches and changing lamps form a group with $2^{r+s}$ elements, *whatever has been decided*.
:::

Let us say exactly how one calculates. An element is a pair $(v, w)$, where $v$ says which switches are up and $w$ which lamps are lit. Both are lists of $0$ and $1$, and lists are added place by place, with $1 + 1 = 0$. Two pairs are multiplied by
$$(v, w)(v', w') = \big(v + v',\ w + w' + u(v, v')\big) .$$
To multiply by $(v', w')$ means: beginning at the state $(v, w)$, press the switches of $v'$ in the order of their numbers, then change the lamps of $w'$. The carry $u(v, v')$ consists of the lamps that change by the rule while one does this.

:::try free
Prove the law. How does $u(v, v')$ depend on $v$, and how on $v'$?
+++ A hint
Each switch $i$ of $v'$ meets the switches that are up. Which of them matter, and were they up in $v$ already?
+++ Another hint
What is $u(v + v', v'')$, compared with $u(v, v'')$ and $u(v', v'')$?
+++ Ours
When the switch $i$ is pressed, only itself and those with a larger number matter. These have not been touched yet, so they stand as in $v$. So $u(v, v')$ is a sum of contributions: for each $i$ that is in $v$ and in $v'$ the lamps decided for $i$, and for each pair $i < j$ with $j$ in $v$ and $i$ in $v'$ the lamps decided for this pair. So the carry is *linear* in both places: $u(v + v', v'') = u(v, v'') + u(v', v'')$, because switches that are in $v$ and in $v'$ contribute twice on the right, which is nothing, and not at all on the left. In the same way $u(v, v' + v'') = u(v, v') + u(v, v'')$.

Now the condition for the brackets holds by itself. On both sides stands
$$u(v, v') + u(v, v'') + u(v', v'') .$$

The pair $(0, 0)$ does nothing, and $(v, w)$ is undone by $(v,\ w + u(v, v))$. There are $2^r \cdot 2^s$ pairs.
:::

So here one does not have to be careful. One may decide what one likes. There are eight rules for two switches and one lamp, and each gives a group with eight elements.

:::try eightrules
Which groups belong to the eight rules? Which of the five kinds is missing, and why?
+++ A hint
Let $p$, $q$, $c$ be the three decisions, $0$ or $1$ each. What are $x^2$, $y^2$ and $(xy)^2$?
+++ Ours
We have $x^2 = p$, $y^2 = q$ and $(xy)^2 = p + q + c$, where $1$ means a change of the lamp. The other elements are these, together with a change of the lamp, which makes no difference to the square.

If $c = 0$, all elements can change places. For $p = q = 0$ each element other than $1$ has the order $2$, and we have $Z_2 \times Z_2 \times Z_2$. In the other three cases exactly one of $x, y, xy$ has the order $2$, and we have $Z_4 \times Z_2$.

If $c = 1$, then $x$ and $y$ cannot change places. For $p = q = 1$ all three squares are $1$, and we have $Q_8$. In the other three cases two of the squares are $0$ and one is $1$, and we have $D_4$.

$Z_8$ is missing. Every square changes at most the lamp, so four times anything is nothing. In $Z_8$ this is not so.
:::

With $16$ elements one can take three switches and one lamp, or two switches and two lamps, or four switches and no lamp. This gives $4 + 3 + 1 = 8$ of the $14$ kinds. The others need longer staircases of parts, on which one carries more than once. But already here one sees something begin. The rules were free, and there will soon be very many of them.

:::read R:dev.grp.extensions.group-from-cocycle.one-equation-is-enough | Which tables of errors come from a group?
The condition for the brackets when the look is not trivial, with an example that fails.
:::

:::answer 2
**How many groups have a given number of elements?** You know two sources of variety now. Which one is stronger?
:::

# Forty-seven billion
@ How can a small number have so many groups?

With $1023 = 3 \cdot 11 \cdot 31$ elements there are two kinds of groups, and with $1025 = 5 \cdot 5 \cdot 41$ there are four. Between them stands $1024 = 2^{10}$. How many does it have? One can count them nearly all by hand, with switches and lamps.

Take six switches and four lamps. That is $2^{10}$ states. A rule decides for each of the $6$ switches and for each of the $15$ pairs which of the four lamps change. These are $21$ decisions with $2^4 = 16$ possibilities each, so there are
$$16^{21} = 2^{84} = 19\,342\,813\,113\,834\,066\,795\,298\,816$$
rules. Each of them gives a group with $1024$ elements.

Of course many of them are of the same kind. For two switches and one lamp the eight rules gave four kinds. One can call the switches by other names. One can also take the pair "$x$ and $y$" for a new switch. In how many ways can the same group be described? This is the only question. If the answer is not too large, very many kinds must be left.

First we have to make sure that one can recognise the lamps in the group when all names are gone. If some lamp never changes by the rule, nobody can say that it is a lamp and not a switch. So call a rule **full** if every pattern of the four lamps can be obtained by adding some of the $21$ patterns that were decided.

:::try inside
Let the rule be full. Show that the $16$ elements that only change lamps are exactly the products of squares. (So whoever knows nothing but the table of the group can find them.)
+++ A hint
What is the square of $(v, w)$? What is $(x_ix_j)^2$?
+++ Ours
The square of $(v, w)$ is $(0, u(v, v))$. It only changes lamps, and so does every product of squares.

Conversely, let $q_i$ be the pattern for the switch $x_i$ and $c_{ij}$ the pattern for a pair. Then $x_i^2 = q_i$ and $(x_ix_j)^2 = q_i + q_j + c_{ij}$. So the product of $(x_ix_j)^2$, $x_i^2$ and $x_j^2$ is $c_{ij}$. So all $21$ patterns are products of squares, and as the rule is full, so are all $16$.
:::

:::try names
Let $G$ be a group that comes from a full rule. Show that at most
$$(63 \cdot 62 \cdot 60 \cdot 56 \cdot 48 \cdot 32) \cdot (15 \cdot 14 \cdot 12 \cdot 8)$$
full rules lead to a group of the same kind as $G$.
+++ A hint
Such a rule means that one can choose six elements of $G$ that play the switches, and four that play the lamps. When does another choice give the same rule?
+++ Another hint
If one multiplies a switch by something that only changes lamps, neither its square nor its behaviour towards the others changes. So count only up to that.
+++ Ours
Let $W$ be the group of the $16$ products of squares in $G$. Suppose that some full rule gives a group of the kind of $G$. After the renaming its switches and lamps are elements $x_1, \dots, x_6$ and $l_1, \dots, l_4$ of $G$, and the $l$ are in $W$ by the last task. The rule can be read off from them: it only says how $x_i^2$ and $x_jx_i(x_ix_j)^{-1}$ are written as products of lamps.

If one replaces $x_i$ by $x_iw$ with $w$ in $W$, all this remains the same, because the elements of $W$ can change places with everything and have the square $1$. So only the rows $x_iW$ matter. There are $\frac{1024}{16} = 64$ rows, and they are multiplied like the positions of six switches. For $x_1W$ there are $63$ possibilities, all except $W$. For $x_2W$ there are $62$, all except the two that are made of $W$ and $x_1W$. For the third there are $64 - 4$, then $64 - 8$, $64 - 16$ and $64 - 32$. The lamps are chosen among the $16$ elements of $W$ in the same way, with $15 \cdot 14 \cdot 12 \cdot 8$ possibilities.
:::

This product is
$$20\,158\,709\,760 \cdot 20\,160 = 406\,399\,588\,761\,600 .$$
That is a large number, and it is small in comparison with $2^{84}$. It remains to count the full rules.

:::try full
Write a rule as four lists, one for each lamp. Each list has $21$ places, which say in which of the $21$ decisions this lamp changes. When is the rule full? How many full rules are there?
+++ A hint
If the patterns do not give everything, there is a selection of lamps of which an even number changes every time. What does this mean for the lists?
+++ Ours
The rule is full exactly if no selection of the four lists adds up to nothing (except the empty one). For patterns that can be added and do not give all $16$ satisfy some equation, such as "of the first and the third lamp both change or neither does", and this means that the first and the third list add up to $0$. If there is no such equation, they give all.

So choose the first list, not $0$: $2^{21} - 1$ possibilities. The second must not be a sum of the first ones, which excludes $0$ and the first, then four, then eight. The number of full rules is
$$(2^{21} - 1)(2^{21} - 2)(2^{21} - 4)(2^{21} - 8) .$$
This is nearly all of the $2^{84}$ rules.
:::

:::law Forty-seven billion
There are more than $47\,595\,212\,000$ kinds of groups with $1024$ elements.
:::

*Proof.* Each kind is described by at most $406\,399\,588\,761\,600$ full rules. So divide the number of full rules by this number.

:::piece billions
:::

*Choose how the $n$ twos are divided into switches and lamps.* The piece does the same calculation for $2^n$ elements.

A counted answer exists too. In 2021 David Burrell corrected an earlier count and found $49\,487\,367\,289$ kinds. So the simple rules with six switches and four lamps already make up more than ninety-six of a hundred. For all other numbers below $2048$ together there are fewer than half a billion. If one collects all kinds of groups with fewer than $2048$ elements in a big bag and draws one without looking, it has $1024$ elements, with a chance of more than $99$ in $100$. And with a chance of more than $95$ in $100$ everything in it, done four times, is nothing, as with our lamps.

:::try split
Why is six and four the best division of ten, and not five and five? How should one divide a large $n$, and how fast does the number of kinds grow?
+++ A hint
Count only the powers of $2$. With $r$ switches and $s$ lamps there are $s \cdot \frac{r(r+1)}2$ yes-or-no decisions, and fewer than $2^{r^2 + s^2}$ names.
+++ Ours
The exponent is about $\frac{sr(r+1)}2 - r^2 - s^2$. For $6 + 4$ it is $84 - 52 = 32$, for $5 + 5$ it is $75 - 50 = 25$, and for $7 + 3$ it is $84 - 58 = 26$.

For large $n$ the product $\frac{sr^2}2$ matters most. With $r + s = n$ it is largest when $r$ is two thirds of $n$: for fixed sum the product of $\frac r2, \frac r2, s$ is largest when the three are equal. For $n = 3m$ with $r = 2m$ and $s = m$ the exponent is
$$m \cdot m(2m + 1) - 5m^2 = 2m^3 - 4m^2 = \frac2{27}n^3 - \frac49n^2 .$$
The full rules are at least half of all rules, if there are more decisions for each lamp than lamps. So for $2^{30}$ elements, a billion, there are more than $2^{1599}$ kinds, a number with $482$ digits.
:::

And a bound from the other side? Here is a simple one.

:::try atmost
Show that a group with $N$ elements consists of the products of at most $\log_2N$ of its elements and their repetitions. Conclude that there are at most $(N!)^{\log_2N}$ kinds.
+++ A hint
Take one element after the other, always one that cannot be made yet.
+++ Ours
Let $H$ be the group of everything that can be made of the elements chosen so far, at the beginning only $1$. If $H$ is not all, choose an $x$ outside. Then the row $xH$ is new, so what one can make now has at least twice as many elements. So after at most $\log_2N$ steps one has everything.

Write the numbers $1, \dots, N$ on the elements, and note for each chosen $x$ the shuffle $g \mapsto xg$ of these numbers. These shuffles, one after the other, give the shuffles that belong to all elements, and the group of these shuffles is of the kind of the group. So the kind is determined by at most $\log_2N$ shuffles, and there are $N!$ shuffles. (If fewer are needed, repeat one.)
:::

This is much too large. The truth is near the lower bound. [Graham Higman and Charles Sims showed in the sixties](https://en.wikipedia.org/wiki/P-group) that the number of kinds with $p^n$ elements, for a fixed prime $p$, is $p$ to the power $\frac2{27}n^3$, up to an error in the exponent that is small in comparison with $n^3$. So the switches and lamps, this most careless of all constructions, are the main part of the truth.

## What the numbers do not say

With up to fifteen elements one can recognise a kind by the orders of its elements, and with this one wins the game with the box. Does it go on like this?

:::try sixteen
Take $Z_4 \times Z_4$ and $Z_2 \times Q_8$. Show that in both groups there are three elements of order $2$ and twelve of order $4$, and that they are of different kinds.
+++ Ours
In $Z_4 \times Z_4$ twice $(x, y)$ is $0$ exactly if $x$ and $y$ are both $0$ or $2$. These are four elements, and one of them is $0$. In $Z_2 \times Q_8$ the square of $(e, g)$ is $1$ exactly if $g$ is $1$ or $-1$. These are four elements too. In both groups four times everything is nothing. So the remaining twelve have the order $4$.

But in the first group all elements can change places. In $Q_8$, and so in the second one, they cannot.
:::

So the orders say everything up to fifteen, and at sixteen this ends. One can ask for more: how many pairs can change places, how many squares there are, and so on. For every such list of questions with fixed answers there will be groups that slip through, if the list is short in comparison with the number of kinds. With forty-nine billion kinds, a list on which each of ten questions has ten possible answers cannot tell all apart. There is not enough room on it.

:::read R:dev.grp.classification.order-statistics.counting-orders | Which numbers tell two groups apart?
More on the orders of the elements, and on what an agreement of numbers proves.
:::

# Your turn
@ What can one say about a group if one knows only a number?

## Four problems

:::try halfgroup
**A half.** A group has $2m$ elements, and $m$ is odd. Show that $m$ of its elements form a group.
+++ A hint
Let each $g$ shuffle the elements of the group, by $x \mapsto gx$. A shuffle is even or odd.
+++ Another hint
There is an element of order $2$. What does its shuffle look like?
+++ Ours
As with the tetrahedron, there is an element $z$ of order $2$, because the number of elements is even. Its shuffle $x \mapsto zx$ leaves nothing in its place and exchanges $x$ with $zx$. So it consists of $m$ exchanges, and since $m$ is odd, it is odd.

The elements with even shuffles form a group $H$. The row $zH$ consists of all elements with odd shuffles: if $g$ is odd, then $zg$ is even, and $g = z \cdot zg$. So $H$ is one half.
:::

:::try thirty
**Thirty.** How many kinds of groups are there with $30$ elements, and how many with $510 = 2 \cdot 3 \cdot 5 \cdot 17$?
+++ A hint
By the last problem there is a half. The numbers $15$ and $255$ are calm.
+++ Another hint
Then $bab^{-1} = a^t$ with $t^2 = 1$. How many such $t$ are there modulo $15$?
+++ Ours
Let $2m$ be the number of elements, $m = 15$ or $m = 255$. Both are calm: $3$ does not divide $4$ or $16$, and $5$ does not divide $16$. So there is a half, and it is a clock with a golden $a$.

Take an element $b$ of order $2$. It is not in the half, because $2$ does not divide $m$. So $c = 0$, and $t^2 = 1$ modulo $m$. For each prime factor $q$ of $m$ this means $t = 1$ or $t = -1$ modulo $q$, and one can choose freely for each $q$, because a remainder modulo $m$ is determined by its remainders modulo the different primes, and all combinations occur. This gives $4$ numbers $t$ for $m = 15$ and $8$ for $m = 255$. For each there is a group, by the law of the two numbers.

They are of different kinds. The elements of order $q$ are powers of $a$, and one can see from the group itself whether they change places with all others or not. The first happens for $t = 1$ modulo $q$, and the second for $t = -1$. So there are $4$ kinds with $30$ elements and $8$ with $510$.
:::

:::try fiveeighths
**Five eighths.** Choose two elements of a group at random, independently of each other, and see whether they can change places. In a group where this is not always so, how large can the chance be?
+++ A hint
How many elements can change places with everybody? Compare this number with that for a single $x$ that cannot.
+++ Another hint
At most a quarter of all. And everybody else can change places with at most half of all.
+++ Ours
Let the group have $n$ elements, and let $Z$ be the group of those that can change places with everybody. Take an $x$ outside $Z$, and let $C$ be the group of those that can change places with $x$. Then $C$ contains $Z$, and also $x$, so it is larger, and it is not everything. So $|C|$ is at least $2|Z|$, and $n$ is at least $2|C|$. So $|Z| \le \frac n4$.

If the first element is in $Z$, the chance is $1$. If it is not, the chance is at most $\frac12$. Let $z \leq \frac14$ be the share of $Z$. The total chance is at most $z + \frac12(1 - z) = \frac12 + \frac z2 \le \frac58$.

In $D_4$ and in $Q_8$ it is exactly $\frac58$. There $Z$ has two elements, and each of the other six can change places with four. So if more than $62.5\%$ of all pairs can change places, all can.
:::

:::try threetimes
**Three times nothing.** If every element, done twice, is nothing, all elements can change places. Is the same true if every element, done *three times*, is nothing?
+++ A hint
Build it, with two switches and a lamp that have three positions each. Which carry does not depend on the order of brackets?
+++ Another hint
Take a carry that is linear in both places, for instance $u = xy'$.
+++ Ours
No. Take triples $(x, y, w)$ of remainders modulo $3$, with
$$(x, y, w)(x', y', w') = (x + x',\ y + y',\ w + w' + xy') .$$
The carry $xy'$ is linear in both places, so the brackets agree, as before. There are $27$ elements. The square of $(x, y, w)$ is $(2x, 2y, 2w + xy)$. Multiplied once more by $(x, y, w)$ this is $(3x, 3y, 3w + xy + 2xy)$, and all three are $0$. So everything, done three times, is nothing. But $(1, 0, 0)(0, 1, 0) = (1, 1, 1)$ and $(0, 1, 0)(1, 0, 0) = (1, 1, 0)$.

So this group and $Z_3 \times Z_3 \times Z_3$ cannot be told apart by the orders of their elements. With twos the same carry gives $D_4$, in which not every square is $1$, because there $xy$ remains and not $3xy$.
:::

:::answer 3
**How many groups have a given number of elements?** Look at your first guesses for $6$, $15$, $16$ and $1024$. What would you tell somebody who believes that larger numbers have more groups?
:::

:::ours
**Our answer.** It depends on how the number is made of primes, and hardly on its size. If the primes in it are all different and none of them divides another one minus $1$, there is one group, the clock, and there is always a move that passes through everything. If one prime divides another one minus $1$, a clock with the hours of the one can look at the clock of the other and see it differently. That gives further kinds, two in all for $21$ and eight for $510$. The richest source is a prime that occurs many times. Then almost nothing forces the parts to fit together in one way only: what is carried from one to the next can be decided almost freely, and after one has taken away the names, an enormous number of different groups is left.

So $15$ has one group, $16$ has fourteen, $1023$ has two, and $1024$ has more than forty-nine billion. No table of the numbers alone shows a rule. One has to look at how the number is composed.
:::

## Still open

- Is every number the number of groups for some $n$? John Conway, Heiko Dietrich and Eamonn O'Brien conjecture this. $3$ occurs for the first time at $75$, and $7$ at $375$.
- How many kinds have $2048$ elements? The same three authors write that the number is larger than $1\,774\,274\,116\,992\,170$, and that the exact value is not known. Switches and lamps alone give more than $1\,773\,000\,000\,000\,000$.
- Do almost all finite groups have $2^n$ elements? In the bag of all groups with fewer than $2048$ elements it is so. Nobody has proved that the share tends to $1$ when the bag grows.
