title: Equally often
question: Why is something counted the same number of times over every point?
design: fibres
needs: remainders, chances of simple events, averages; the length of a curve in the seventh chapter
colour: #0d5f8c
form: chapters

# Two dice
@ Can a crooked die be made fair?

Throw two dice and add. Seven comes more often than any other total, and two and twelve are rare. Everybody who plays with dice knows it.

Now throw the same two dice and keep less. Take the total, and if it is more than six, take away six; from twelve that leaves six. So the result is again a number from one to six, as if there had been one die.

:::piece dice
:::

*Make the second die as crooked as you like.* The first one stays honest. The bars of the total lean to one side or grow a hump. The six bars below do not care. They stay equally high, whatever you do.

One would expect a crooked die to spoil things a little. It spoils nothing. If a die shows five every time, there is not even any chance left in it, and the result is still fair.

:::answer 0
A first answer, however rough. **Why does each of the six results come equally often?** And why is this not so for the total?
:::

## One is enough

Think of the numbers from one to six as the hours of a small clock. To add means to go on. The honest die sends the hand to one of the six hours, each with the chance $\frac16$. Then the crooked die moves it on.

:::try crooked
Prove that the result is fair, whatever chances the second die has. The two dice know nothing of each other.
+++ A hint
Suppose somebody tells you that the second die shows four. What can you then say about the result?
+++ Ours
Let the second die show $b$. For each result $r$ there is exactly one hour from which $b$ steps lead to $r$. The first die has shown that hour with the chance $\frac16$, since it knows nothing of the second. So for *this* $b$ each result has the chance $\frac16$. The same is true for every other $b$. So it is true altogether, however likely the different $b$ are.
:::

:::law One fair die is enough
Let a clock have $n$ hours. Let $X$ take each hour with the chance $\frac1n$, and let $Y$ be an hour that is chosen in any way at all, but without knowing $X$ and without $X$ depending on it. Then $X + Y$ takes each hour with the chance $\frac1n$. And whoever is told only $X + Y$ has learned nothing about $Y$.
:::

*Proof.* The first half is the task, with $n$ in place of $6$. For the second half, look at the proof once more. For every $b$ the chances of $X + Y$ are the same. So a result $r$ speaks for no $b$ more than for any other. $\square$

:::try envelope
Four people want to draw lots, by letter, who of them has to do an unpleasant job. They have no die that all of them trust. Each trusts only himself or herself. Find a way that nobody can influence alone, and not even three of them together.
+++ A hint
Each of them can throw a die at home, or can cheat at home.
+++ Another hint
What must not happen between the first letter and the last?
+++ Ours
Give the four people the numbers $0, 1, 2, 3$. Each writes one of these numbers on a sheet and puts it into a closed envelope. When all four envelopes lie on the table, they are opened. Add the numbers, and take the remainder on division by $4$. This person does the job.

If you have drawn your own number honestly, each of the four results has the chance $\frac14$, whatever the others have written and even if they have agreed on it. So everybody can protect himself or herself, and needs no trust in anybody.

But the envelopes must be closed. If the last one could see the other three numbers, that person would decide the result. In the law it says "without knowing $X$", and here one sees why.
:::

:::try twounfair
Now the other way round. Can two dice that are *both* unfair, thrown independently, give a fair result on the clock of six hours? And two unfair coins on a clock of two hours? (Head counts $1$ and tail $0$, and one looks whether the sum is even or odd.)
+++ A hint
For the dice: let the first show only two of the numbers. Which numbers should the second one fill in?
+++ Another hint
For the coins: let $p$ and $q$ be the chances of head. Calculate the chance of "even" minus the chance of "odd".
+++ Ours
*The dice can.* Let the first show $3$ or $6$, each with the chance $\frac12$, and the second show $1$, $2$ or $3$, each with the chance $\frac13$. Then the six pairs are equally likely, and they give $4, 5, 6$ and $7, 8, 9$, that is $4, 5, 6, 1, 2, 3$. Each result comes from exactly one pair.

*The coins cannot.* Even minus odd is
$$pq + (1-p)(1-q) - p(1-q) - (1-p)q = (1 - 2p)(1 - 2q) .$$
If this is $0$, one of the factors is $0$, and one of the coins was fair.
:::

So one fair die is enough, but not always necessary. The pair of the last task does its work in another way. No fair die carried the hand round. Instead the six pairs were *laid out* so that each result was met once. We shall need to keep both in mind.

# Where the results come from
@ What makes the piles equal?

Write each of the $36$ throws of two honest dice on a card, and sort the cards by the result. For the total one gets eleven piles, of $1, 2, 3, 4, 5, 6, 5, 4, 3, 2$ and $1$ cards. For the clock one gets six piles of six.

We shall look at such piles in general. There is a finite set $X$, and a rule $f$ that gives each $x$ in $X$ a result $f(x)$. The *pile over $y$* consists of all $x$ with $f(x) = y$. (The usual word is *fibre*.) The size of the pile says how often $y$ comes.

Why are the six piles equal? One can count them, but counting is not a reason. Here is one. Take any card and turn its first die one hour further, from six to one. The result goes one hour further too. So the pile over $2$ is carried into the pile over $3$. And the step can be taken back. So no card is lost and none is met twice, and the two piles have the same size.

:::law Carried piles
Let $f: X \to Y$ be a map between finite sets, and let $m$ be a way to move the elements of $X$ that can be undone. If $m$ carries the pile over $y$ into the pile over $y'$, and its undoing carries the pile over $y'$ into the pile over $y$, then the two piles are equally large.
:::

There is nothing to prove, and that is the point. *Do not count the piles. Carry one onto the other.* For the total there is no such step. If the first die goes from six to one, the total falls by five.

:::try squares
Take the numbers from $1$ to $12$ and calculate with their remainders on division by $13$. Square each of them. How often does each result come? Then replace squares by cubes. Explain what you see without counting.
+++ A hint
The squares are $1, 4, 9, 3, 12, 10, 10, 12, 3, 9, 4, 1$. If $a^2 = y$, what does multiplying by $a$ do to the numbers whose square is $1$?
+++ Another hint
Every one of these numbers can be divided by, modulo $13$. So multiplying by $a$ can be undone.
+++ Ours
Six results come twice each, and the other six do not come at all. For the cubes one gets $1, 8, 12, 5$, each three times.

*Why.* Let $a^2 = y$. If $x^2 = 1$, then $(ax)^2 = a^2x^2 = y$. So multiplying by $a$ carries the pile over $1$ into the pile over $y$. Dividing by $a$ carries it back. So every pile that is not empty is as large as the pile over $1$. For squares this pile is $\{1, 12\}$, and for cubes it is $\{1, 3, 9\}$.

For this one needs only $(ax)^2 = a^2x^2$, and the same with cubes.
:::

The reason is worth a law of its own. Let $G$ and $H$ be groups: sets in which one can multiply, with $(xy)z = x(yz)$, with an element $1$ that changes nothing, and in which every multiplication can be undone.

:::law Rules that respect products
Let $G$ and $H$ be groups, $G$ finite, and let $f: G \to H$ satisfy $f(ab) = f(a)f(b)$ for all $a$ and $b$. Then every element of $H$ that is reached at all is reached equally often, namely as often as $1$.
:::

*Proof.* If $f(a) = y$, then multiplying by $a$ from the left carries the pile over $1$ into the pile over $y$, because $f(ax) = f(a)f(x) = y$. Multiplying by the inverse of $a$ carries it back. $\square$

Notice the words "that is reached". Over a number that is not a square the pile is empty. No step can carry something onto nothing.

:::read R:dev.grp.actions.orbit-map.fibres-are-cosets | Why are the fibres of an orbit map cosets?
The same reason for every group that moves things. If you know one way from here to there, you know all of them.
:::

## The one that stands apart

Fill a table of two rows and two columns with remainders modulo a prime $p$, each of the $p^4$ tables once, and calculate $ad - bc$, where $a, b$ is the first row and $c, d$ the second.

:::try tables
For $p = 2$ write down all $16$ tables, or as many as you need. How often does $1$ come, and how often $0$? For a general $p$, show that all results *other than $0$* come equally often, and find out how often.
+++ A hint
What happens to $ad - bc$ if one multiplies the first row by a number $t$ that is not $0$?
+++ Another hint
Count the tables with $ad - bc \ne 0$ all together. The first row must not be $0, 0$. How many second rows are then forbidden?
+++ Ours
For $p = 2$ the result $1$ comes $6$ times and $0$ comes $10$ times.

Multiplying the first row by $t \neq 0$ multiplies the result by $t$, and it can be undone. So it carries the pile over $1$ onto the pile over $t$. All piles over $1, 2, \dots, p - 1$ are equal.

Together they contain $(p^2 - 1)(p^2 - p)$ tables. The first row is any but $0, 0$, and the second must not be one of the $p$ multiples of the first. (For $ad = bc$ with, say, $a \neq 0$ gives $d = \frac ca\,b$, so the second row is $\frac ca$ times the first.) So each of these $p - 1$ piles has $\frac{(p^2-1)(p^2-p)}{p - 1} = p^3 - p$ tables. For the pile over $0$ there remain $p^4 - (p-1)(p^3-p) = p^3 + p^2 - p$.
:::

Zero is special here because every step that we have leaves it where it is. Multiplying does not move zero. When all results but one come equally often, one should look at the odd one out and ask what holds it.

:::piece circles
:::

Here the points with whole coordinates modulo $p$ are the set $X$, and $f(x, y) = x^2 + y^2$, again modulo $p$. The lit points are the pile over $c$. One might call it the circle with the "radius" $c$, though it does not look like one. *Change $c$ and watch the number of points.*

:::try circle
Show that for a prime $p$ other than $2$ the piles over $1, 2, \dots, p-1$ all have the same size.
+++ A hint
We need a step that multiplies $x^2 + y^2$. There is an old formula for this:
$$(a^2 + b^2)(x^2 + y^2) = (ax - by)^2 + (bx + ay)^2 .$$
+++ Another hint
For it to work, there must be for each $c \ne 0$ some $a, b$ with $a^2 + b^2 = c$. How many different values has $a^2$? How many has $c - b^2$?
+++ Ours
*Each $c$ is reached.* The number $0$ is a square, and the other $p - 1$ numbers give $\frac{p-1}2$ squares, as each comes twice. So $a^2$ takes $\frac{p+1}2$ values, and $c - b^2$ takes as many. Together that is $p + 1$, and there are only $p$ remainders. So some value occurs in both lists, $a^2 = c - b^2$.

*The step.* With such $a$ and $b$ send $(x, y)$ to $(ax - by, bx + ay)$. By the formula this multiplies $x^2 + y^2$ by $c$, so it carries the pile over $1$ into the pile over $c$. It can be undone: apply the step with $a, -b$ and one gets $(cx, cy)$, and one may divide by $c$. So the two piles are equal.
:::

And how large are they? Again the pile over $0$ decides. If $x^2 + y^2 = 0$ with $y \ne 0$, then $\frac xy$ is a number whose square is $-1$. If there is no such number modulo $p$, only the point $(0, 0)$ lies over $0$, and the others share $p^2 - 1$ points: $p + 1$ for each. If there is one, there are two, $i$ and $-i$, and over $0$ lie the $2p - 1$ points of the two lines $x = iy$ and $x = -iy$. For the others there remain $p^2 - 2p + 1$ points, and each gets $p - 1$. The picture shows which primes are of which kind.

:::try morethanhalf
Choose seven of the twelve hours of a clock. Show that *every* hour is a sum of two of the chosen hours, where one may take the same hour twice. What does this say for a group with $n$ elements, if more than $\frac n2$ are chosen?
+++ A hint
Fix the hour $r$. How many pairs $(x, y)$ with $x + y = r$ are there, and what does one know if one knows $x$?
+++ Ours
Over $r$ there lie exactly $12$ pairs $(x, y)$, one for each $x$. In seven of them $x$ is chosen, and in seven of them $y$ is chosen. As $7 + 7 > 12$, there is one in which both are.

In a group with $n$ elements it is the same. For each $x$ there is exactly one $y$ with $xy = r$, and different $x$ have different $y$. If more than half of the elements are chosen, two chosen ones have the product $r$. (With exactly half it can fail: the even hours never give an odd one.)
:::

:::answer 1
**Why is something counted the same number of times over every point?** Write it down for somebody who has seen the dice and not the rest. Say also when a point may be an exception.
:::

# It cannot come out even
@ Can chance be shared out by a method?

You have a coin, and it is honest. Three friends want to decide which of them washes up, each with the chance $\frac13$.

:::try three
Find a way with the coin. Then show that there is no way that is *certain* to be finished after ten tosses, or after a million.
+++ A hint
Two tosses have four results, one more than you need.
+++ Another hint
Suppose that one is always done after at most $k$ tosses. Let the coin be tossed $k$ times in any case.
+++ Ours
*A way.* Toss twice. Head and head: the first. Head and tail: the second. Tail and head: the third. Tail and tail: begin again. By symmetry none of the three is preferred. One needs $\frac83$ tosses on average, since on average one begins $\frac43$ times. But nobody can promise an end.

*No way with a promise.* If one is certainly done after $k$ tosses, then each of the $2^k$ rows of $k$ tosses belongs to one of the three friends, and all rows are equally likely. The three piles would have to be equal, so $3$ would divide $2^k$. It does not.
:::

Here the piles say no. Before, we had reasons why piles are equal. This is what follows if they are.

:::law What equal piles demand
If a map from a finite set $X$ onto a set $Y$ has piles of equal size, then the size of $Y$ divides the size of $X$.
:::

It is a small law, but it decides more than the washing up.

## A shuffle that is wrong

A program is to shuffle cards. It has a source of honest random numbers. Somebody writes: *for each place, from the first to the last, exchange its card with the card in a place chosen at random among all places.* Every card is moved, and each time all places are equally likely. It looks as fair as one can wish.

:::piece shuffle
:::

:::try naive
With three cards this program makes three choices among three places. Why can it not be fair? Show that it is unfair for every number of cards above two.
+++ A hint
How many runs of the program are there, and onto how many orders do they fall?
+++ Another hint
If $n!$ divided $n^n$, then $n - 1$ would divide $n^n$ too. What have $n - 1$ and $n$ in common?
+++ Ours
There are $27$ runs, all equally likely, and $6$ orders. $27$ is not divisible by $6$, so the piles are not equal. In fact three orders come from $5$ runs and three from $4$.

With $n$ cards there are $n^n$ runs and $n!$ orders. If the piles were equal, $n!$ would divide $n^n$. Then so would $n - 1$, which is one of the factors of $n!$. But a prime that divides $n - 1$ does not divide $n$, and so does not divide $n^n$. For $n > 2$ there is such a prime. This is a contradiction.
:::

The mistake is easily made, and nobody sees it in a shuffled pack. With a small change the program is right.

:::try right
Change one thing: for the place $i$ choose at random only among the places $i, i + 1, \dots, n$. Show that now every order comes from exactly one run.
+++ A hint
Look at the finished order. Which card lies on the first place? When was it put there, and what does that say about the first choice?
+++ Ours
After the first exchange the first place is never touched again. So the card that lies there in the end tells what the first choice was. Take this exchange back. Now the second place tells the second choice, and so on. So an order determines the run that leads to it, and different runs give different orders. There are $n \cdot (n-1) \cdots 1 = n!$ runs and just as many orders. So each order comes exactly once, and the shuffle is fair.
:::

One run for each order: the piles are equal because each of them is a single card. It is the most careful way to be fair, and it wastes nothing.

## A crooked coin

And if the coin itself is crooked, and nobody knows how much? Then the rows of tosses are no longer equally likely. Yet one can use it to decide fairly between two people. John von Neumann described how: *toss twice; if the tosses differ, the first of them decides; if they are equal, begin again.*

:::try vonneumann
Why is this fair? The coin shows head with the chance $p$, where $0 < p < 1$, each time independently. Which step carries one pile onto the other? Then find a way in which one can use *three* tosses to choose fairly among three people, or begin again.
+++ A hint
Which rows of tosses have the same chance, whatever $p$ is?
+++ Ours
Exchange the two tosses with each other. This carries "head, tail" to "tail, head", and both have the chance $p(1-p)$. What is carried here is not only a row but also its *weight*.

In the same way all rows with equally many heads have equal chances. Among the rows of three tosses, three have exactly one head, and the head stands first, second or third. Each has the chance $p(1-p)^2$. So let its place decide. The three rows with exactly two heads can be used as well, by the place of the tail. If all three tosses are equal, one begins again.
:::

The coin was not fair, but *time* was. It made no difference which toss came first, and this was enough. To find equal piles one looks for something that can be exchanged without anybody noticing.

# Everybody comes everywhere
@ What does one learn by turning a thing round?

Until now the piles were what we wanted to know. Now we know that they are equal, and use it.

:::piece discs
:::

Two rings with twelve fields each. Half of the outer fields are dark. The inner ring you paint as you like. Then turn it, and count in how many places a field meets one of its own colour.

:::try discs
Try to paint the inner ring so badly that *no* position has six matches or more. When you have given up, show that it is impossible.
+++ A hint
Do not look at one position. Look at one field of the inner ring, during a whole round.
+++ Ours
A field of the inner ring visits each of the twelve outer fields exactly once. Six of them have its colour. So in the course of a whole round it has six matches. The twelve inner fields together have $12 \cdot 6 = 72$. There are $12$ positions, so on average a position has $6$ matches. Not all positions can be below the average.

(And if none is above it, all have exactly six. Paint dark and light in turn on the inside, with six dark ones side by side on the outside, and you see it.)
:::

Nobody has said which position is good. One knows only that the average is six. But the average could be *calculated*, though the inner ring was painted by somebody else and could be anything. That is the use of equal piles.

:::law The average of a moved set
Let a finite group $G$ move the points of a finite set $X$, and let each point be carried to each other point by some element of $G$. Let $A$ and $B$ be two sets of points. Then the number of points that $gA$ and $B$ have in common is, on average over all $g$ in $G$,
$$\frac{|A| \cdot |B|}{|X|} .$$
:::

*Proof.* Take one point $a$ of $A$, and sort the $g$ by the point $ga$. If $h$ carries $x$ to $x'$, then $g \mapsto hg$ carries the pile over $x$ onto the pile over $x'$. So all piles are equal, and $ga$ is equally often each of the points of $X$. So it lies in $B$ for the share $\frac{|B|}{|X|}$ of all $g$. Add this up over the points of $A$. $\square$

## No sums

Here is a result of Paul Erdős from 1965 that can be proved in this way. It is about *any* finite list of whole numbers.

Call a set of numbers *free of sums* if it never contains $a$, $b$ and $a + b$, where $a$ and $b$ may be equal. The odd numbers are free of sums. So are the numbers from $51$ to $100$. The set $\{1, 2, 3, 4, 5, 6\}$ is not, but one can keep three of them, for example $1, 3, 5$.

Now somebody gives you a list of a thousand numbers, different from each other and from $0$, chosen with malice. How many of them can you always keep, so that what you keep is free of sums?

:::piece third
:::

:::try middle
Take a prime of the form $p = 3k + 2$ and a clock with $p$ hours. Show that the hours from $k + 1$ to $2k + 1$ are free of sums on the clock.
+++ Ours
Add two of them, without the clock at first. The sum lies between $2k + 2$ and $4k + 2$. If it is less than $p = 3k + 2$, it lies between $2k + 2$ and $3k + 1$, beyond the middle. If not, one takes away $3k + 2$ and gets something between $0$ and $k$, before the middle. So a sum of two of them is never one of them.
:::

So the middle third of such a clock is a good place. If many numbers of the list happened to lie there, we would keep them, and be done: if $a + b = c$ held for the numbers, it would hold on the clock too. But they need not lie there.

:::try sumfree
Choose $p$ larger than all the numbers of the list, with or without their signs. What can one do to bring many of them into the middle? Show that one can always keep more than a third.
+++ A hint
Multiply the whole list by the same number $t$, on the clock. What does this do to a sum? Where does one single number of the list go when $t$ runs through $1, 2, \dots, p - 1$?
+++ Another hint
The middle has $k + 1$ hours, and there are $3k + 1$ hours other than $0$.
+++ Ours
Multiply all numbers by $t$ on the clock. If $a + b = c$, then $ta + tb = tc$. So if those numbers are kept for which $ta$ lies in the middle, there is no sum among them.

Let $a$ be a number of the list. It is not a multiple of $p$, since it is not $0$ and $p$ is larger. So when $t$ runs through $1, \dots, p - 1$, the product $ta$ takes *each* hour other than $0$ exactly once: multiplying by $a$ can be undone. So $a$ lies in the middle for $k + 1$ of the $3k + 1$ values of $t$, and that is more than a third of them.

This holds for each number of the list. So on average over $t$ more than a third of the list lies in the middle. So for some $t$ more than a third does.

There are primes $3k + 2$ beyond every bound, so a suitable $p$ exists.
:::

(The last sentence can be shown in a few lines, as Euclid would have done. If $q_1, \dots, q_r$ are odd primes of this kind, look at $3q_1 \cdots q_r + 2$. It is odd and leaves $2$ on division by $3$, so not all of its prime factors can leave $1$. And it is divisible by none of the $q_i$, nor by $3$.)

:::law Sets without sums
From every list of $n \ge 1$ different whole numbers, none of them $0$, one can choose more than $\frac n3$ so that no two of the chosen ones, equal or not, have a sum that is chosen.
:::

The numbers were chosen with malice, but the malice does not help. Whatever number somebody writes down, under the multiplications *it goes everywhere, equally often*. A thing that visits all places equally often has no secret place left.

# Sixteen coins
@ Can piles be equal if nobody carries them?

You and a friend are in the hands of a jailer who likes puzzles. In a room there is a board with $16$ squares, and on each lies a coin, head or tail up, as the jailer wishes. You are led in alone. He shows you one square and says: here is the key. You must turn over exactly one coin, whichever you like. Then you are led out, and your friend comes in, looks at the board, and has to point to the square with the key.

You may agree on a plan beforehand. The jailer hears it.

:::piece key
:::

*Begin with two coins, and then take four.* The plan that the board follows is not told. You can see what it makes your friend read, and guess.

:::try two
Find a plan for two squares.
+++ Ours
Look only at the second coin. Tail means the first square, head means the second. If the second coin already says the right thing, turn over the first coin, which nobody looks at. If not, turn over the second.
:::

:::try four
Find a plan for four squares, and then for sixteen.
+++ A hint
Number the squares $0, 1, 2, 3$. Let two questions be answered by the board, each with yes or no. For two squares there was one question, and a coin that did not count.
+++ Another hint
The first question: is the number of heads among the squares $1$ and $3$ odd? The second: is it odd among the squares $2$ and $3$? Which coin changes which answers?
+++ Ours
Number the squares from $0$, and write the numbers with the digits $0$ and $1$: for four squares $00, 01, 10, 11$. Your friend writes down the numbers of all squares that show head, and adds them *without carrying*, so that $1 + 1 = 0$ in each place. The result is the number of the square with the key.

What can you do? If you turn over the coin on the square $j$, the number $j$ is added to the result, or taken away, and without carrying this is the same. So see what the board says before your move, say $s$. The key is on the square $k$. Turn over the coin on the square $s + k$, added without carrying. Then the board says $s + s + k = k$. And if $s = k$ already, it is the coin on the square $0$, which changes nothing.

This works for $4$, $8$, $16$ and $64$ squares alike, because the sums of the numbers below $2^m$, without carrying, are again below $2^m$.
:::

And for three squares? One could think that it is easier than for four. *Try a while before you go on.*

:::try impossible
Show that there is no plan for three squares. For which numbers of squares can there be one?
+++ A hint
A plan is a rule that assigns to each of the $2^n$ boards a square. So it makes $n$ piles of boards. Take a single board. By one move you can reach $n$ others. In which piles must they lie?
+++ Another hint
Now fix a pile. Count in two ways the pairs of a board and a neighbour of it in that pile.
+++ Ours
Two boards are neighbours if they differ in one coin. Each board has $n$ neighbours. From each board you must be able to reach each of the $n$ piles, because the key can be anywhere. So among the $n$ neighbours *exactly one* lies in each pile.

Take one pile and let it have $m$ boards. Count the pairs of a board and a neighbour of it that lies in this pile. Each of the $2^n$ boards has exactly one such neighbour, so there are $2^n$ pairs. Each of the $m$ boards of the pile is a neighbour of $n$ boards, so there are $m \cdot n$ pairs. So $m = \frac{2^n}n$.

So all piles are equal, and $n$ divides $2^n$. So $n$ is a power of $2$. For three squares, $8$ boards would have to be shared among three piles.
:::

:::law The jailer's board
A plan for $n$ squares exists exactly if $n$ is a power of $2$. And in every plan each square is announced by the same number of boards, $\frac{2^n}n$.
:::

Nobody has moved anything here. For the plan with the sums there is a step that carries one pile onto another: turn over a fixed coin. But the proof does not know which plan it is speaking of. It speaks of *all* plans, also of ugly ones without any symmetry, and forces equal piles upon each. It has counted the same pairs from two sides.

:::try dancing
At a party every man has danced with exactly three women, and every woman with exactly three men. What follows? And what if every man has danced with four women and every woman with three men?
+++ Ours
Count the couples that danced. With $M$ men and $W$ women there are $3M$ and also $3W$ of them, so $M = W$. In the second case $4M = 3W$. So the number of men is a multiple of $3$ and that of women a multiple of $4$, in the same proportion.

If in a net each point has equally many neighbours, more than none, and each line joins a black point to a white one, then there are as many black points as white ones. This is the same argument.
:::

So there are two reasons for equal piles. Something carries one onto the other. Or everything has *the same number of neighbours in each*. The second is weaker, for it does not tell you which card corresponds to which. It can be had where no symmetry is in sight.

:::answer 2
Carrying, exchanging, laying out, counting from two sides. **Why is something counted the same number of times over every point?** What do these have in common, and what did we gain each time by knowing it?
:::

# Caught
@ How often must one look, to catch a mistake?

Two tables of a thousand rows and a thousand columns have been multiplied, by somebody whom you do not quite trust. You get the tables $A$ and $B$, and a table $C$ that is said to be the product. Multiplying them yourself in the usual way takes a thousand million multiplications. Can you check it with less work than doing it again?

You cannot simply look at some entries. If a single one of the million is wrong, you will hardly meet it.

:::try check
Toss a coin a thousand times and write the results, $0$ or $1$, in a column $x$. How much work is it to calculate $A(Bx)$ and $Cx$? What do you learn if they differ, and what if they do not?
+++ Ours
A table times a column takes a million steps. So $Bx$, then $A(Bx)$, and $Cx$ together take three million, instead of a thousand million. If $C = AB$, both are the same, because $A(Bx) = (AB)x$. If they differ, $C$ is wrong, and this is certain. If they do not differ, you have learned something too, but how much?
:::

:::try half
Let $C$ be wrong. Show that the coins catch it with a chance of at least $\frac12$, wherever the mistakes are and however few there are.
+++ A hint
Let $D = AB - C$. In some row $i$ and some column $j$ there is an entry that is not $0$. The mistake is missed only if $Dx = 0$. Which other column belongs to $x$?
+++ Ours
Let the entry of $D$ in row $i$ and column $j$ not be $0$. Put the $x$ into pairs: $x$ and $x'$ are partners if they differ only in the place $j$. Then the entries of $Dx$ and $Dx'$ in the row $i$ differ by exactly this entry, so they are not both $0$. So in each pair at most one misses the mistake. All $x$ are equally likely, so the chance to miss it is at most $\frac12$.
:::

Toss again and check again, twenty times. A wrong table passes with a chance of less than one in a million, and the work is still less than a tenth. Nobody has to look for the mistake. Rūsiņš Freivalds found this in the 1970s.

The number $\frac12$ comes from a pair, and the pair is again a step that can be undone: turn over the coin $j$. Whoever passes undetected is carried to somebody who does not. The same is true in every group.

:::law At most half
Let $H$ be a subgroup of a finite group $G$, that is, a set that contains with any two elements their product, and also $1$ and all inverses. If $H$ is not all of $G$, it contains at most half of the elements.
:::

*Proof.* Take $g$ outside $H$. Multiplying by $g$ carries $H$ to a set of the same size. It has nothing in common with $H$, because $gh = h'$ would give $g = h'h^{-1}$, an element of $H$. $\square$

So if a law holds for more than half of all elements, and those for which it holds form a subgroup, *it holds for all*.

:::try commute
In a finite group more than half of the elements commute with $a$, that is, $xa = ax$. Show that all do. Then show: if more than three quarters of all elements satisfy $x^2 = 1$, the group is commutative.
+++ A hint
For the second part take one element $a$ with $a^2 = 1$. For how many $x$ do $x$, $a$ and $ax$ all have the square $1$? What does $(ax)^2 = 1$ say then?
+++ Ours
The elements that commute with $a$ form a subgroup: if $x$ and $y$ do, then $xya = xay = axy$, and from $xa = ax$ one gets $ax^{-1} = x^{-1}a$. With more than half it is the whole group.

Let $S$ be the set of all $x$ with $x^2 = 1$, more than three quarters of the group, and let $a$ be in $S$. The $x$ for which $x$ is in $S$ are more than three quarters, and those for which $ax$ is in $S$ are as many, because $x \mapsto ax$ can be undone. Less than a quarter is missing from each. So for more than half of all $x$ both hold. For these $axax = 1$, so $ax = x^{-1}a^{-1} = xa$. By the first part $a$ commutes with everything. So everything commutes with each $a$ in $S$. So for each $b$ the elements that commute with $b$ include all of $S$, more than half, and so $b$ commutes with everything.
:::

The bound three quarters is exact. In the group of the eight symmetries of a square, six satisfy $x^2 = 1$, and it is not commutative.

## Round a corner

Now the calculator itself is broken. It is meant to multiply by $37$ on a clock of $100$ hours: $f(x) = 37x$. For some $x$ it gives wrong answers. It lies always at the same places, and you do not know where. You need $f(44)$.

:::piece broken
:::

*Ask directly, and then ask round a corner.*

:::try corner
What does the second way do? Suppose that the calculator lies for one in ten of the $100$ hours. How likely is a wrong answer round a corner, for *any* $x$ whatever? What can you do to make it still less likely?
+++ A hint
$f(x) = f(x + r) - f(r)$ for every $r$. If $r$ is chosen at random, what do you know of $x + r$?
+++ Ours
Choose $r$ at random, ask for $f(x + r)$ and for $f(r)$, and take the difference. If both answers are right, so is the result.

The number $r$ is any hour with the same chance. But so is $x + r$, by the law of the fair die. So each of the two questions meets a lie with the chance $\frac1{10}$, and one of the two is a lie with a chance of at most $\frac15$. This holds for each $x$, even for one at which the calculator always lies.

Now do it several times with new $r$, and take the answer that comes most often. With nine times, a false answer can win only if at least five of the nine results are false (the right answers all agree). The chance of this is at most $2\%$.
:::

The two questions are not independent of each other. That does not matter. One only adds two chances. Each single question looks to the calculator like *any* question. It cannot lie more often where it hurts, because it does not see where it hurts.

But how does one know that the calculator is right in nine cases out of ten? Test whether $f(r) + f(s) = f(r + s)$ for random $r$ and $s$. A calculator that passes almost always is almost always equal to some rule that respects sums. For a clock of two hours, or rows of such clocks, [this is proved exactly](A:comb.boolean.linearity): if it passes with the chance $1 - \varepsilon$, then it differs from such a rule in at most the share $\varepsilon$ of all places. Which rule it is, the test does not say. Whoever multiplies by $38$ everywhere passes it too.

# Without counting
@ What does "equally often" mean if there are infinitely many?

Choose a whole number at random, all with the same chance. It cannot be done.

:::try whole
Why not?
+++ Ours
Let each whole number have the same chance $c$. If $c > 0$, take more than $\frac1c$ numbers, and their chances together exceed $1$. If $c = 0$, all the chances together give $0$, and not $1$.
:::

The clock can be turned, and each turn is as good as any other. The row of all whole numbers can be shifted too, but it is too long to be shared out fairly. One can say that half of all numbers are even, but only as a limit, by looking at longer and longer stretches.

On a circle or on a floor there are infinitely many points as well, and yet one can throw a dart. There a point has the chance $0$, and what has a chance is a *piece*. Counting is gone. What is left of "equally often"? Just what we used all the time: that something can be moved without making a difference.

## Straws

In 1889 Joseph Bertrand asked how likely it is that a chord of a circle, drawn at random, is longer than the side of the triangle with equal sides that fits into the circle. He gave three answers.

:::piece chords
:::

- Choose the two ends at random on the circle. Then it is $\frac13$: when one end is fixed at a corner of the triangle, the other must lie on the opposite third.
- Choose a direction at random, and then the distance from the centre, evenly between $0$ and the radius. Then it is $\frac12$: the chord is long if it passes nearer than half the radius.
- Choose the middle of the chord at random in the disc. Then it is $\frac14$: the middle must lie in the disc of half the radius, which has a quarter of the area.

Each of these is a fair choice, of something. Bertrand meant to show that the question has no answer as long as one does not say how one chooses. That is true. But one can say more. Throw long straws on a large floor on which a circle is drawn, and look only at those that cross it. The person who throws does not see the circle. *So the chances must not depend on where the circle lies.*

*Pull the small circle about.* It sees some of the same lines. For which of the three rules do they look to the small circle as they do to the large one, wherever it lies?

:::try straws
A line is known if one knows the direction $\theta$ of its perpendicular and its distance $p$ from a fixed point $O$, counted with a sign: it consists of all $(x, y)$ with $x\cos\theta + y\sin\theta = p$. So lines are the points of a strip, $0 \le \theta < \pi$, with $p$ any number. Show: if one measures sets of lines by their area in this strip, then nothing changes if one turns or shifts the plane.
+++ A hint
How do $\theta$ and $p$ change if the plane is shifted by $(a, b)$?
+++ Ours
*Turning about $O$* by the angle $\alpha$ changes $\theta$ to $\theta + \alpha$ and leaves $p$ alone. That shifts the strip along itself. (What goes beyond $\pi$ comes in again at $0$, with $-p$ in place of $p$, since $(\theta + \pi, -p)$ is the same line. This does not change areas.)

*Shifting* by $(a, b)$ carries the line $(\theta, p)$ to $(\theta, p + a\cos\theta + b\sin\theta)$. For each $\theta$ the $p$ are moved by the same amount. So each column of the strip is pushed up or down as a whole, and such a movement leaves areas as they are. It is like pushing a pack of cards out of the vertical.
:::

The lines that meet a circle of radius $r$ round $O$ are those with $|p| \le r$, and all their $p$ are equally good. That is the second rule. So if the straws are to know nothing of the circle, the chance is $\frac12$. And [no other way of measuring lines](A:geo.integral.line-measure), apart from another unit, has this property.

## The bent stick

:::try stick
A floor consists of boards of width $1$. A straight stick of length $L$ is thrown on it. Let $E(L)$ be the number of cracks that it crosses, on average. Show that $E(L) = cL$ with some number $c$ that is the same for all lengths. What happens if the stick is bent or broken, but still in one piece?
+++ A hint
Paint one part of the stick red and the rest blue. How is the red part lying on the floor?
+++ Another hint
Averages of sums are sums of averages, even if the two parts know of each other.
+++ Ours
A stick is thrown well if its angle is equally likely to be any angle, and if some point of it falls equally often on each place across a board, whatever the angle is. If this holds for one point of the stick, it holds for every other. For, once the angle is given, the other point is shifted by a fixed amount, and a fair place that is shifted by a fixed amount stays fair. (This is the fair die, on a clock with infinitely many hours.)

So each part of a thrown stick is a thrown stick. The crossings of the whole are those of the red part plus those of the blue part, so $E(L + M) = E(L) + E(M)$. So $E$ is known for all fractions as soon as it is known for $1$, and as it never falls when $L$ grows, $E(L) = cL$ for all $L$ with $c = E(1)$.

If the stick is broken at some places and the parts are welded together at any angles, each part is still a thrown stick. So the average is again $c$ times the *whole length*. The form does not matter.
:::

Now we only need to know $c$. It is enough to understand a single thing that one can throw. Choose it well.

:::try ring
Which bent wire crosses the cracks *always* the same number of times? Find $c$ with it.
+++ A hint
What crosses the cracks twice, however it falls?
+++ Ours
A ring with the diameter $1$. As the boards have the width $1$, it always has exactly two points in common with the cracks, except in the case with the chance $0$ that it touches two of them. Its length is $\pi$. So $c\pi = 2$ and $c = \frac2\pi$.

(The ring is not made of straight parts. But a polygon with its corners on the ring crosses at most twice, and one whose sides touch the ring from outside at least twice, except in cases of the chance $0$. So $c$ times the one length is at most $2$ and $c$ times the other at least $2$, and both lengths come as near to $\pi$ as one likes.)
:::

:::law Buffon's stick
A wire of length $L$, bent in any way, is thrown on boards of width $1$. On average it crosses $\frac{2L}\pi$ cracks. A straight stick of length $L \le 1$ crosses at most one, so it crosses a crack with the chance $\frac{2L}\pi$.
:::

The Comte de Buffon asked about the straight stick in the eighteenth century. The way with the bent wire is due to Joseph-Émile Barbier, in 1860. Nobody had to add up angles. The number $\pi$ came in with a ring that we threw ourselves.

:::piece width
:::

:::try barbier
There are figures that are not round and yet have the same width $1$ in every direction. One of them is made of three arcs, each with its centre in the opposite corner. A lid of this shape does not fall into its hole, just like a round one. How long is its border? And how long is the border of *any* figure without dents that has the width $1$ everywhere?
+++ Ours
It also crosses the cracks exactly twice whenever it falls, except in cases of the chance $0$, because in the direction across the boards it is exactly one board wide. By the law it crosses $\frac{2L}\pi$ times on average. So $\frac{2L}\pi = 2$ and $L = \pi$. *All such figures have the same length of border*, that of the circle.

For the three arcs one can check it: each is a sixth of a circle with the radius $1$, so together they have the length $3 \cdot \frac{2\pi}6 = \pi$.
:::

# Your turn
@ What may be exchanged without anybody noticing?

It is always the same search. A question is asked about how often something comes. Before counting, one looks for what does not matter.

## Four problems

:::try seat
**The last seat.** A hundred people board an aeroplane with a hundred seats. The first has lost the boarding pass and takes any seat at random. Each of the others takes the seat on their pass, if it is free, and otherwise a random free one. How likely is it that the last one sits on the right seat?
+++ A hint
When the last person comes in, only one seat is free. Which seats can it be?
+++ Another hint
Two seats play the same part until one of them is taken.
+++ Ours
Call the seat on the lost pass $1$ and that of the last person $100$. The last free seat is one of these two. For the seat of the person number $k$, with $1 < k < 100$, is certainly taken once this person has sat down.

Until one of the two is taken, nothing distinguishes them. Nobody who chooses knows whose seats they are, and whoever chooses takes each free seat with the same chance. So exchanging the names of the two seats carries each course of events in which seat $1$ is left to one, equally likely, in which seat $100$ is left. The chance is $\frac12$, for a hundred people as for two.
:::

:::try sums
**Sums of some.** Let $p$ be a prime and $0 < k < p$. Choose $k$ of the numbers $0, 1, \dots, p - 1$, in all possible ways, and take the remainder of their sum on division by $p$. Show that each remainder comes equally often. Is it also true for $6$ in place of $p$, and $k = 2$?
+++ A hint
Move each of the chosen numbers one hour further on the clock. What happens to the sum?
+++ Ours
If each of the $k$ chosen numbers goes one hour further, one gets again $k$ different hours, and the sum goes $k$ hours further. This can be undone. So the pile over $r$ is as large as the pile over $r + k$, and that as large as the pile over $r + 2k$, and so on. As $p$ is a prime and $0 < k < p$, one reaches every remainder in this way. So all piles are equal, and each has $\frac1p\binom pk$ elements.

For $6$ and $k = 2$ the steps have the length $2$, so one can only say that all even remainders come equally often, and all odd ones. There are $15$ pairs, and $15$ is not divisible by $6$. In fact the even remainders come twice each and the odd ones three times.
:::

:::try cycle
**Never in debt.** In a ring stand $n + 1$ cards with $+1$ and $n$ cards with $-1$, in any order. Begin at some card and go round once, adding. Show that there is exactly one place to begin so that the sum is positive after *every* card. Then find out how many rows of $n$ cards $+1$ and $n$ cards $-1$ never go below zero.
+++ A hint
Let the walk go round for ever. It climbs by $1$ in each round. When is it at its lowest for the last time?
+++ Another hint
Put a card $+1$ in front of a row that never goes below zero.
+++ Ours
Walk round and round for ever, and write down the height. After each round it is higher by $1$, so it goes to infinity, and backwards in time to minus infinity. A beginning is good if afterwards the height is always above that at the beginning. (If it is so during one round, it is so for ever, because the next round lies one higher.) For each height there is a *last* moment at which the walk is there, and the good beginnings are exactly these last moments, one for each height. In one round the height grows by $1$, so there is one good beginning in each round.

Now take all rows of these $2n + 1$ cards. There are $\binom{2n+1}n$. Turning a row round as a ring sorts them into lots. The $2n + 1$ rows of a lot are all different, because exactly one of its $2n + 1$ beginnings is good. So the good rows are the share $\frac1{2n+1}$ of all. A good row begins with $+1$, and the rest never goes below zero, and every such rest arises. So their number is
$$\frac1{2n+1}\binom{2n+1}n .$$
For $n = 1, 2, 3, 4$ this is $1, 2, 5, 14$.
:::

:::try orange
**The orange.** Cut an orange that is an exact ball into ten slices of the same thickness, by parallel cuts. The slices at the ends are small. Which slice has the most peel?
+++ A hint
Take a very thin slice at the height $z$ over the centre. How long is the round of its rim? How broad is its strip of peel, measured on the ball, if the slice has the thickness $h$?
+++ Ours
All have the same. Let the ball have the radius $1$. At the height $z$ the rim has the radius $\sqrt{1 - z^2}$. The surface stands oblique there. The radius to a point of the rim makes with the axis an angle whose cosine is $z$, so a strip that rises by $h$ has the breadth $\frac h{\sqrt{1 - z^2}}$, up to an error that is small even compared with $h$. The rim becomes shorter towards the end by just the factor by which the strip becomes broader. The peel of the thin slice is $2\pi h$, whatever $z$ is. A thick slice is made of thin ones.

So the *height* of a random point on a ball is fair: each height from $-1$ to $1$ is as good as any other. If you want to choose a point of the globe at random, choose the longitude fairly, and not the latitude but its sine.
:::

## Still open

From every list of $n$ numbers one can keep more than a third without sums. Is a third the best? It is known that no larger *share* will do: Sean Eberhard, Ben Green and Freddie Manners [showed it in 2014](https://arxiv.org/abs/1301.4579). For every share above $\frac13$ there are lists from which one cannot keep so many. But perhaps one can always keep $\frac n3$ and a little more, and the little grows with $n$. In February 2025 Benjamin Bedert [published a preprint](https://arxiv.org/abs/2502.08624) that proves this. The surplus that he finds grows extremely slowly, like the logarithm of the logarithm of $n$. How large it really is, nobody knows.

The second question is about laying out. For the two crooked dice we chose $\{0, 3\}$ and $\{1, 2, 3\}$, so that on a clock of six hours each hour is a sum in exactly one way. Which finite sets of whole numbers have this gift, that shifted copies of them cover all whole numbers without overlapping? In 1998 Ethan Coven and Aaron Meyerowitz [stated two conditions](https://arxiv.org/abs/math/9802122) that together are enough. The first is necessary. Whether the second is necessary too is not known in general.

:::answer 3
**Why is something counted the same number of times over every point?** Give your answer for the last time. A good one names the reasons, says what one gains by them, and says what is left of them where one cannot count.
:::

:::ours
**Our answer.** Because something can be moved and nobody notices. A step that can be undone carries what lies over one point onto what lies over another. So neither can be the larger one. In a group such steps are at hand: every multiplication is one. That is why rules that respect products reach everything equally often that they reach at all, and why a fair die outweighs every crooked one.

It is not the only reason. The piles can be equal because each result was laid out once, as in the good shuffle, or because every place has equally many neighbours in each of them, as on the jailer's board. Then one counts the same pairs from two sides, and needs no symmetry.

The equality is seldom what one wants in the end. It is what one works with. If a number visits all places equally often, its average is known, though nothing else is: so there is a good position, a third without sums, a chance of one half to catch a mistake. And where nothing can be counted, on a floor or a ball, one turns it round. "Equally often" then *means* that the measure does not change when things are moved.

If one point stands apart, like zero, look for what holds it. And if the numbers do not divide, stop: no method will come out even.
:::

:::found
- One fair die makes any sum on a clock fair, and hides the other one
- Rules that respect products have equal piles over all that is reached
- No bounded number of coin tosses is fair to three, and the wrong shuffle is wrong for every number of cards above two
- From $n \ge 1$ different numbers, none of them $0$, more than a third without sums
- The jailer's puzzle can be solved exactly for the powers of $2$
- A wrong product is caught with a chance of at least one half in each test, and a broken calculator can be repaired if it is seldom wrong
- The measure of lines that no movement changes, Buffon's stick, and Barbier's theorem
- The number of rows that never go below zero
:::
