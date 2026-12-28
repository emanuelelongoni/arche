title: Four numbers in a circle
question: What may go wrong when one adds and multiplies?
design: first-rings
needs: school algebra with letters, remainders on division; the derivative of a polynomial from the fourth chapter on
colour: #1d5fa8
form: chapters

# Nothing remains
@ Why does a calculation come to an end?

Write four whole numbers in a circle. Between two neighbours write their difference, the larger minus the smaller. Rub out the old numbers. There are four numbers in a circle again, so do it once more. And again.

:::piece circle
:::

*Press "Step" until something happens. Then begin with other numbers.* Press a number to raise it.

With four numbers one always ends at $0, 0, 0, 0$, and one is astonished how soon. Nobody has asked for that. Taking differences seemed to be a harmless thing to do, and it uses up whatever one begins with.

:::try watch
Now try it with $3$ numbers, with $5$, $6$, $7$ and $8$. With which of them do you always come to nothing? Guess a rule.
+++ A hint
With three numbers begin with $1, 0, 0$. With eight numbers have patience.
+++ Ours
With $4$ and $8$ numbers every trial ends at nothing. With $3$, $5$, $6$ and $7$ most trials do not end: the numbers become small, and then the same few circles come back again and again. From $1, 0, 0$ one gets $1, 0, 1$ or a turned form of it, always two ones and a nought.

$4$ and $8$. One thinks of the powers of $2$. But why should a circle of numbers care whether its size is a power of $2$?
:::

## Only odd and even

A difference is odd if one of the two numbers is odd and the other is even. Otherwise it is even. So one can say which of the *new* numbers are odd if one knows only which of the *old* ones were. For this question the difference is as good as the sum.

Let us forget everything about the numbers except whether they are odd. Write $1$ for odd and $0$ for even. Then one adds like this:
$$0 + 0 = 0, \qquad 0 + 1 = 1, \qquad 1 + 1 = 0 .$$
A step replaces each number of the circle by the sum of itself and its neighbour. Call the place between two neighbours by the name of the second one, going round. Then the new number at a place is *the old number at this place plus the old number one place before*.

:::try letters
We want to calculate with whole circles. Let $1$ stand for the circle that has a $1$ at the first place and $0$ elsewhere, let $x$ stand for the circle with a $1$ at the second place only, and let $x^2, x^3$ mean the third and the fourth. So $1 + x^2$ has its ones at the first and the third place. What does the step do to $1$, to $x$, to $1 + x^2$? Say in one word what the step is.
+++ A hint
The step makes from the circle $1$ the circle with ones at the first and the second place.
+++ Another hint
What should $x \cdot x^3$ be if one goes round a circle with four places?
+++ Ours
$1$ becomes $1 + x$, and $x$ becomes $x + x^2$. The circle $1 + x^2$ becomes $1 + x + x^2 + x^3$. In each case the circle has been *multiplied by* $1 + x$. For in $(1 + x)a = a + xa$ the part $xa$ is the circle $a$, turned by one place. At the end of the circle one comes back to the beginning. So one calculates with $x^4 = 1$, and $x \cdot x^3 = 1$.
:::

So a step is a multiplication. This is the thought that does all the work. Four steps are a multiplication by $(1 + x)^4$, and that can be calculated.

:::try power
Calculate $(1+x)^2$ and $(1 + x)^4$, with $1 + 1 = 0$ and $x^4 = 1$.
+++ Ours
$(1 + x)^2 = 1 + x + x + x^2 = 1 + x^2$, because $x + x = 0$. So
$$(1 + x)^4 = (1 + x^2)^2 = 1 + x^2 + x^2 + x^4 = 1 + x^4 = 1 + 1 = 0 .$$
:::

That is why. *Whatever the four numbers are, after four steps they are all even.* A multiplication by $0$ leaves nothing of the pattern of odd numbers.

:::try end
All even is not yet all $0$. Finish the proof: from any four whole numbers one comes to $0, 0, 0, 0$.
+++ A hint
Halve them all. What does the game do to the halves?
+++ Another hint
Can the largest number of the circle ever grow?
+++ Ours
If one halves all numbers, the differences are halved too. So the halves play the same game, and after four more steps they are all even. So after eight steps the numbers are divisible by $4$, after twelve by $8$, and after $4k$ steps by $2^k$.

After the first step no number is negative, and the difference of two such numbers is never larger than the larger of them. So from then on the largest number never grows. Let it be $m$. After $4k$ more steps, where $2^k > m$, all numbers are divisible by $2^k$ and lie between $0$ and $m$. So they are $0$.
:::

For $8$ places the same calculation goes one line further: $(1 + x)^8 = 1 + x^8 = 0$. So it works for every power of $2$.

:::try never
Now the other sizes. Show that for a circle with an odd number $n \ge 3$ of places there is a start that never ends. And what about $6$, or $12$?
+++ A hint
How many ones can a circle have after a step? Which circles become $0$ in one step?
+++ Another hint
For $6$ use what you know about $3$.
+++ Ours
Calculate with odd and even only. In the new circle each old number is counted twice. So the sum of the new numbers is $0$: *after a step the number of ones is even.* And a step leads to $0$ only if each number is equal to its neighbour, so only from the circle with noughts everywhere or the one with ones everywhere.

If $n$ is odd, a circle of ones everywhere has an odd number of ones. So no step leads there. Begin with two ones side by side and noughts elsewhere. This is not $0$, and it has an even number of ones, and so has everything that comes after it. So one never comes to $0$ in the pattern of odd and even, and all the less in the numbers.

If $n = 2^r \cdot m$ with an odd $m \ge 3$, write a start for $m$ places round the circle $2^r$ times. It behaves as if it stood on the small circle, so it never ends.
:::

:::law The game of differences
Let $n \ge 2$. In a circle of $n$ whole numbers replace each number by its difference from the number before it, the larger minus the smaller, all at the same time, and go on. Every start comes to $0, \dots, 0$ if and only if $n$ is a power of $2$.
:::

The game is known by the name of Enrico Ducci. [In 1937 C. Ciamberlini and A. Marengoni wrote about it](https://mathworld.wolfram.com/DucciSequence.html) and named him as the one who had found it.

## Something times something

What has happened here? We have calculated as one always does. One may add in any order, there is a $0$ and a $1$, one can subtract, and one multiplies out brackets as usual. A world in which this is allowed is called a *ring*. The whole numbers form one, and so do the circles of noughts and ones. But in our circles with four places
$$(1 + x) \cdot (1 + x)^3 = 0, \qquad 1 + x \ne 0, \qquad (1 + x)^3 = 1 + x + x^2 + x^3 \neq 0 .$$
*Something times something is nothing.* Among the numbers of school this cannot happen, and at school one uses it all the time: from $(x - 2)(x - 3) = 0$ one concludes that one of the brackets is $0$. Here the conclusion would be false.

Neither of the two factors is $0$. We have made no mistake. And nothing in the laws of calculation forbids it.

:::answer 0
A first answer, however rough. **What may go wrong when one adds and multiplies?**
:::

# What a step forgets
@ What can one find out about the circle before?

Somebody shows you a circle of five noughts and ones and says that a step has just been made. What was there before?

:::try before
Show that there are two possibilities or none. When is there none?
+++ A hint
Suppose you knew the first number of the old circle. What are the others?
+++ Ours
If the first old number is $a$, the second is $a$ plus the new number between them, and so one goes round. So at most two old circles are possible, one for $a = 0$ and one for $a = 1$, and they differ at every place. When one comes back to the beginning, everything must fit. It fits exactly if the sum of the new numbers is $0$. So if the number of ones is odd, nobody can have made a step. If it is even, there are two old circles.
:::

So two things have gone wrong at once. The step *forgets* something: two different circles become the same. And the step *does not reach* everything: some circles never come out. Of the $32$ circles it reaches $16$, and each of them from $2$ sides. $2 \cdot 16 = 32$. That is no accident.

Take any ring, choose an element $a$, and look at what multiplying by $a$ does to all elements. It is a machine that takes $r$ in and gives $ar$ out. We know one thing about it, and only one: $a(r + s) = ar + as$. It respects sums.

What does it forget? If $ar = as$, then $a(r - s) = 0$. So everything hangs on the elements that become $0$. Call them *the forgotten ones*. $0$ is always among them.

:::try fibres
A machine takes the elements of a finite ring in, gives elements of the same ring out, and respects sums. Let $f$ be the number of elements that become $0$, and let $w$ be the number of different elements that come out. Show that $f \cdot w$ is the number of elements of the ring.
+++ A hint
Take something that comes out, and one $r$ from which it comes. From which others does it come?
+++ Ours
Let $b$ come out from $r$. Then it comes from $s$ exactly if $s - r$ becomes $0$, that is, if $s = r + t$ with a forgotten $t$. So each element that comes out comes from exactly $f$ elements. The elements of the ring are shared out among the $w$ results, $f$ to each.
:::

:::law What is forgotten and what is reached
Let $a$ be an element of a finite ring. The number of $r$ with $ar = 0$, multiplied by the number of different elements $ar$, is the number of elements of the ring. So multiplying by $a$ forgets nothing if and only if it reaches everything.
:::

The simplest finite rings are the clocks. On the clock with $m$ hours one counts $m = 0$, so only remainders are left.

:::piece clockwork
:::

*For the clock with twelve hours find all multipliers that forget nothing. Then look for a clock on which only $0$ forgets anything.* The upper row shows what goes in and the lower row what comes out.

If multiplying by $a$ forgets nothing, one says that $a$ can be *cancelled*: from $ar = as$ follows $r = s$. If it reaches everything, it reaches $1$ too, so there is a $b$ with $ab = 1$, and one can *divide* by $a$. These are two different wishes. That they come to the same thing in a finite ring is a theorem, and it has been proved by counting.

:::read R:dev.ring.cancel.few-divisors.nine-at-most | What does a finite ring know by counting?
Counting goes much further. If you are told only that a ring has exactly two elements, other than $0$, that forget something, you know that it has at most nine elements.
:::

## Go back by going on

Suppose that $a$ forgets nothing in a finite ring. How does one *find* the way back? One can go through all elements. But there is a more beautiful way: go on.

:::try goon
Show that some power $a^k$ with $k \ge 1$ is $1$. So the way back is $a^{k-1}$, a few more steps forward.
+++ A hint
The powers $a, a^2, a^3, \dots$ cannot all be different.
+++ Ours
The ring is finite, so $a^i = a^j$ for some $1 \le i < j$. So $a^i \cdot 1 = a^i \cdot a^{j - i}$. As $a$ can be cancelled, cancel it $i$ times. This gives $1 = a^{j-i}$. So $k = j - i$, and $a \cdot a^{k-1} = a^{k-1} \cdot a = 1$.
:::

In our game $1 + x$ cannot be cancelled. But let the circle have five places, and look only at circles with an even number of ones. Among these a step forgets nothing, as we have seen, since the circle of ones has five of them. So one may hope to go back.

:::try return
Show that for five places every circle with an even number of ones comes back after $15$ steps. So one finds the circle *before* it with $14$ steps forward. How is it with seven places?
+++ A hint
Calculate $(1 + x)^{16}$, with $x^5 = 1$. Squaring is easy here.
+++ Ours
Squaring four times gives $(1+x)^{16} = 1 + x^{16} = 1 + x$, since $x^{15} = 1$. So $16$ steps do the same as one. A circle with an even number of ones has, as we saw, a circle $b$ before it. So let $c = (1 + x)b$. Then $(1 + x)^{15}c = (1 + x)^{16}b = (1 + x)b = c$.

With seven places $x^8 = x$, so $(1 + x)^8 = 1 + x$, and one is back after $7$ steps.
:::

The trick in all these calculations was that squares behave so well: $(a + b)^2 = a^2 + b^2$. It is the formula that costs a mark at school. Here it is right, because $ab + ba = ab + ab = 0$ when $1 + 1 = 0$ and the order does not matter.

:::read R:dev.ring.cancel.power-additive.a-lost-mark | When is the power of a sum the sum of the powers?
For which exponents, and in which rings, is the wrong formula right? The answer is a list without exceptions.
:::

:::try eightlamps
Eight lamps stand in a circle. There are eight buttons. The button at a place changes three lamps, the one at this place, the next one, and the one two places after that. Show that from any pattern one can put out all lamps, and in only one way, if no button is used twice. Which buttons put out a single lamp?
+++ A hint
Pressing the buttons $b$ multiplies: the lamps that change are $(1 + x + x^3)\,b$, with $x^8 = 1$ and $1 + 1 = 0$. Square it twice.
+++ Ours
Let $a = 1 + x + x^3$. Then $a^2 = 1 + x^2 + x^6$ and $a^4 = 1 + x^4 + x^{12} = 1 + x^4 + x^4 = 1$. So one can divide by $a$, and the inverse is $a^3 = a \cdot a^2$. Multiplied out:
$$a^3 = 1 + x^2 + x^5 + x^6 + x^7 .$$
So for each pattern there is exactly one set of buttons. For the single lamp at the first place one presses the buttons $1, 3, 6, 7, 8$.

More is true. With eight places the eighth power of any circle $a$ is $1$ if the number of its ones is odd, and $0$ if it is even. For $a^8$ is the sum of the eighth powers of its terms, and each of them is $x^{8k} = 1$. So three lamps for each button are good, and so are five or seven, whichever they are. Two, four or six are always bad.
:::

# Rows without end
@ Does a machine that forgets nothing reach everything?

Cut the circle open, and let the row go on for ever on both sides. At each place there is a $0$ or a $1$. The step is the same: each number is replaced by the sum of itself and the number before it. We write a row with powers of $x$ again, and now $x^k$ stands for the place $k$, for all whole numbers $k$, also negative ones. A row that has only finitely many ones is called *short*.

:::try two
Compare two worlds: the short rows only, and all rows. In which of them does the step forget something? In which does it reach everything?
+++ A hint
Look at the leftmost $1$ of a short row. And for the reaching, look at the row with a single $1$.
+++ Ours
*Short rows.* The step forgets nothing. For the leftmost $1$ of a row stays where it is, because the number before it is $0$. So a row that is not $0$ does not become $0$. But the step does not reach everything. After a step a short row has an even number of ones, as in the circle. So a single $1$ never comes out.

*All rows.* The step forgets: the row with ones everywhere becomes $0$. But it reaches everything. Given a row, choose the number at place $0$ of the old row as you like. Then the old number at place $1$ is forced, and so on to the right, and in the same way to the left.
:::

In the finite circle the two failures came together. Here each of them comes alone. In one world a machine forgets nothing and does not reach everything. In the other it reaches everything and forgets. *What held the two together was only the counting.*

:::piece past
:::

*Choose a rule and a row below, and see the rows from which it can come.* The lamps with a gold ring are free. Try to find a past that has only finitely many ones.

The short rows form a ring: they can be added and multiplied, and the product of two short rows is short. All rows together do not form a ring in this way, as two endless rows would have to be multiplied with endless sums. But a short row can be multiplied by any row. So the elements of the ring are machines in both worlds.

:::try free
Let the rule be any short row $a = x^r + \dots + x^{r + d}$, whose first $1$ is at the place $r$ and whose last is at $r + d$. How many pasts has a given row, in the world of all rows?
+++ A hint
Choose $d$ numbers side by side. How does one find the next one?
+++ Ours
Exactly $2^d$. Choose $d$ neighbouring numbers of the old row as you like. The equation for a suitable place of the new row contains these $d$ numbers and the next one on the right, which stands there with the factor $1$. So this one is forced, and then the next one. In the same way one goes to the left. Each equation is used exactly once, so in the end all of them hold.
:::

:::law Forgetting here, reaching there
Let $a \neq 0$ be a short row of noughts and ones, with the first $1$ at the place $r$ and the last one at the place $r + d$.
1. Among the short rows multiplying by $a$ forgets nothing. It reaches everything only if $d = 0$.
2. Among all rows it reaches everything, and each row comes from exactly $2^d$ rows. So it forgets nothing only if $d = 0$.
:::

*Proof.* The second part is the last task. For the first, the leftmost $1$ of $ab$ is at the sum of the places of the leftmost ones of $a$ and $b$, and the rightmost one in the same way. So $ab$ is not $0$ if $b$ is not. And if $ab = 1$, then $a$ and $b$ have the same place for their first $1$ and their last, so $d = 0$. $\square$

:::try chessboard
On an endless sheet of squared paper each field carries a $0$ or a $1$. In a step each field gets the sum of its four neighbours, above, below, left and right. Show that no pattern with finitely many ones, and at least one, becomes $0$ in a step.
+++ A hint
Which $1$ is the "first" in the plane? You may choose an order.
+++ Ours
Among the ones in the highest row that has any, take the leftmost. Look at the field directly above it. Its neighbour above and its neighbours at the left and the right lie in rows that have no ones. Its neighbour below is our $1$. So the sum is $1$. (Here the highest row was enough.)
:::

## A pattern without a past

There is a word for a pattern to which no step leads. John Tukey called it a *Garden of Eden*: it can stand only at the beginning. We have just seen why the rule "add your neighbour" has no such row, if endless rows are allowed. Which rules have one? The rule need not have anything to do with sums.

The best known rule is John Conway's *Life*. Each field of an endless sheet is alive or dead, and it has eight neighbours. A dead field with exactly three living neighbours comes to life. A living one with two or three living neighbours stays alive. All others are dead in the next step.

:::try eden
Show that Life has a Garden of Eden. In fact, there is a pattern on some finite square that cannot come out of a step, whatever stands around.
+++ A hint
Life forgets. Take a square of $5 \times 5$ fields, all dead, and another one in which only the middle one is alive. Can one see the difference one step later?
+++ Another hint
Cut a large square of $5n \times 5n$ fields into $n^2$ blocks. How many really different beginnings are there at most? How many ends are thinkable on the inner fields?
+++ Ours
In the two blocks the middle field is dead one step later, since a single living field dies. The eight fields round it see one living field or none, so they are dead too. The outer fields of the block do not see the middle one at all. So *one may exchange the two blocks, and nobody will ever notice*.

So for what comes out each block has at most $2^{25} - 1$ really different forms, and not $2^{25}$. In a square with side $5n$ there are $n^2$ blocks. After one step the inner $(5n - 2)^2$ fields are determined by the square. So at most $(2^{25} - 1)^{n^2}$ patterns come out there. But $2^{(5n-2)^2} = 2^{25n^2 - 20n + 4}$ patterns are thinkable. Now
$$\frac{(2^{25} - 1)^{n^2}}{2^{25n^2}} = \left(1 - 2^{-25}\right)^{n^2},$$
and this falls below $2^{-20n + 4}$ when $n$ is large, since the exponent $n^2$ grows faster than $20n$. So some pattern never comes out. By this count $n = 500$ million is enough. [Far smaller ones have been found by searching](https://en.wikipedia.org/wiki/Garden_of_Eden_(cellular_automaton)).
:::

The circle taught us that forgetting and not reaching go together when there are finitely many things. Here there are infinitely many, and still a little of it is left. *A rule that forgets something within a finite region does not reach everything.* Edward Moore proved this in 1962, and the proof is the one you have just seen. A year later John Myhill proved the converse. What the count needs is that a large square has few fields on its border, compared with those inside.

:::answer 1
You have seen a product that is nothing, and machines that forget or do not reach. **What may go wrong when one adds and multiplies?** Say it again. What does each failure depend on?
:::

# A sum that stops
@ What is a machine good for that uses everything up?

Among the short rows one cannot divide by $1 + x$. But one is tempted to try it, as at school: $\frac1{1 + x} = 1 + x + x^2 + x^3 + \cdots$. (With $1 + 1 = 0$ there is no difference between plus and minus.) The right side is not short. If only it stopped!

In our game with four numbers something stopped. $(1 + x)^4$ was $0$. There it looked like a loss. Let us now find out what one gains by it.

## The numbers under the numbers

Oranges are piled up in square layers. A pile with $n$ layers has $1 + 4 + 9 + \dots + n^2$ of them. Write down the first piles, beginning with the empty one, and under them the differences, now always the right one minus the left one:
$$\begin{array}{ccccccccc} 0 & & 1 & & 5 & & 14 & & 30 \\ & 1 & & 4 & & 9 & & 16 & \\ & & 3 & & 5 & & 7 & & \\ & & & 2 & & 2 & & & \\ & & & & 0 & & & & \end{array}$$
The differences come to nothing again. This time it is not a circle, but the same thing happens for another reason.

:::try degree
Let $p(n)$ be a polynomial, for example $n^3$, and let $\Delta p$ be the polynomial $p(n + 1) - p(n)$. Show that $\Delta p$ has a lower degree than $p$, or is $0$. So $\Delta$ comes to nothing on each polynomial, after enough steps. After how many?
+++ Ours
$(n + 1)^k - n^k = kn^{k-1} + \cdots$, where all other terms have still lower degrees. So each term loses at least one degree. On a polynomial of degree $d$ the step $\Delta$, done $d + 1$ times, gives $0$. Done $d$ times it does not yet: from $n^d$ it makes $d(d-1)\cdots 1$.
:::

:::piece misprint
:::

*In each table there is one misprint. Find it.* The first row should consist of the values of a polynomial of degree three.

:::try spread
What does one wrong number do to the rows below? Why do the signs change, and why does the row of the fourth differences say where the mistake is and how large?
+++ A hint
Taking differences respects sums. So look at the table of the mistake alone, $0, 0, 0, 1, 0, 0, 0, \dots$
+++ Ours
The table with the mistake is the sum of the right table and the table of the mistake. The right one has only noughts in the fourth row of differences. So there one sees the mistake alone. From a single $1$ one gets $1, -1$, then $1, -2, 1$, then $1, -3, 3, -1$ and $1, -4, 6, -4, 1$. The numbers are those of Pascal's triangle, with changing signs. The largest one stands exactly under the wrong number, and it is six times the mistake. (If the mistake is near the edge, one sees only a part of the pattern.)
:::

Tables of logarithms and sines were once calculated by people, and used by sailors. Such rows of differences were a way to make them, since one has only to add. Machines for this were planned, [by Johann Helfrich Müller in the 1780s and then by Charles Babbage](https://en.wikipedia.org/wiki/Difference_engine).

## The first numbers say it all

In the table of the oranges the slanting row at the left is $0, 1, 3, 2, 0, 0, \dots$ From it one can fill in the whole table by adding. So these few numbers know the whole sequence. How does one hear them say the formula?

Let $E$ be the machine that goes one place on: $(Ep)(n) = p(n + 1)$. Then $\Delta = E - 1$, where $1$ is the machine that does nothing. So $E = 1 + \Delta$. Machines like these can be added, and to multiply two means to do one after the other. They respect sums, so one may multiply out brackets. *The machines form a ring.*

:::try newton
Go $k$ places on from $0$. That is $E^k = (1 + \Delta)^k$. Multiply out. Which formula do you get for $p(k)$, and what does it say about the oranges?
+++ A hint
$(1 + \Delta)^k = 1 + k\Delta + \frac{k(k-1)}2\Delta^2 + \cdots$, as for numbers. Why is that allowed here?
+++ Ours
It is allowed because $1$ and $\Delta$ commute. So
$$p(k) = p(0) + k\,(\Delta p)(0) + \frac{k(k-1)}{1 \cdot 2}(\Delta^2p)(0) + \frac{k(k-1)(k-2)}{1 \cdot 2 \cdot 3}(\Delta^3p)(0) + \cdots$$
The sum stops, because $\Delta$ uses up every polynomial. For the oranges we read off $0, 1, 3, 2$:
$$k + 3 \cdot \frac{k(k-1)}2 + 2 \cdot \frac{k(k-1)(k-2)}6 = \frac{k(k+1)(2k+1)}6 .$$
We have not yet proved that the piles are given by a polynomial. But the polynomial on the right is $0$ at $k = 0$, and its difference is $\frac{(k+1)\left((k+2)(2k+3) - k(2k+1)\right)}6 = (k + 1)^2$, as for the piles. So the two agree everywhere.
:::

## Divide by it after all

Now for division. If $N$ is an element of a ring and $N^k = 0$, then
$$(1 - N)(1 + N + N^2 + \dots + N^{k-1}) = 1 - N^k = 1 ,$$
and the same in the other order. So one *can* divide by $1 - N$, and the quotient is a sum that stops.

:::law The sum that stops
Let $N$ be an element of a ring with $N^k = 0$ for some $k \ge 1$. Then $1 - N$ has an inverse, and it is $1 + N + N^2 + \dots + N^{k-1}$.
:::

:::try equation
Find a polynomial $f$ with $f + f' = x^3$, where $f'$ is the derivative of $f$. Is there only one?
+++ A hint
Let $D$ be the machine that takes the derivative. The equation says $(1 + D)f = x^3$.
+++ Ours
On the polynomials of degree at most $3$ we have $D^4 = 0$. So $1 + D = 1 - (-D)$ has the inverse $1 - D + D^2 - D^3$, and
$$f = x^3 - 3x^2 + 6x - 6 .$$
On these polynomials there is only one, since $1 + D$ has an inverse. A polynomial of a higher degree $d$ is no solution either, because $f + f'$ has the degree $d$ too.
:::

Nobody had to guess, and nobody had to integrate.

:::read R:dev.ring.cancel.paths.a-sum-that-stops | When does $1 + a + a^2 + \cdots$ have a meaning?
The same sum counts the ways through a network that has no circle, and it can have a meaning even if it does not stop.
:::

## What does one place on have to do with slopes?

We have two machines that use up the polynomials, $\Delta$ and $D$. The one compares places at the distance $1$, the other compares places that are as near as one likes. There must be a bridge. The binomial formula shows it. From $x^n$ the machine $E$ makes
$$(x + 1)^n = x^n + nx^{n-1} + \frac{n(n-1)}{2}x^{n-2} + \cdots,$$
and that is $x^n + Dx^n + \frac1{2}D^2x^n + \frac16D^3x^n + \cdots$. So on the polynomials
$$E = 1 + D + \frac{D^2}{2!} + \frac{D^3}{3!} + \cdots$$
On each single polynomial the sum stops, so there is no question whether it converges. One recognises the series of the exponential function. *One place on is $e$ to the power of the derivative.*

And now we can do something that looks impossible. We want a formula for $0^k + 1^k + \dots + (n-1)^k$. This is a polynomial $S$ with $\Delta S = n^k$ and $S(0) = 0$, if there is one. So we would have to divide by $\Delta$. But one cannot divide by $\Delta$, as it forgets the constants.

:::try sums
From $\Delta = D + \frac{D^2}2 + \frac{D^3}6 + \cdots = D\left(1 + \frac D2 + \frac{D^2}6 + \cdots\right)$ one sees that only the factor $D$ is to blame. It forgets the constants, but it reaches everything: integrate. The bracket has an inverse. Calculate its first terms, and find the sum of the squares.
+++ A hint
The bracket is $1 - N$ with $N = -\frac D2 - \frac{D^2}6 - \cdots$. On the polynomials up to a given degree a power of $N$ is $0$. You need $1 + N + N^2$ only up to $D^2$.
+++ Ours
Up to $D^2$ we have $N = -\frac D2 - \frac{D^2}6$ and $N^2 = \frac{D^2}4$. So the inverse begins with
$$1 - \frac D2 - \frac{D^2}6 + \frac{D^2}4 = 1 - \frac D2 + \frac{D^2}{12} .$$
Now let $J$ integrate from $0$. For $p = n^2$ we have $Jp = \frac{n^3}3$, and so
$$S = \frac{n^3}3 - \frac{n^2}2 + \frac{2n}{12} = \frac{n^3}3 - \frac{n^2}2 + \frac n6 .$$
Indeed $\Delta S = D(1 + \dots)S = DJp = p$, and $S(0) = 0$. So $S(n) = 0 + 1 + 4 + \dots + (n - 1)^2$. For $n = 4$ it is $\frac{64}3 - 8 + \frac23 = 14$.
:::

The next terms of the inverse are $0 \cdot D^3$ and $-\frac{D^4}{720}$. They are the same for all exponents. Once one has them, the sum of the fourth powers is a line: $\frac{n^5}5 - \frac{n^4}2 + \frac{n^3}3 - \frac n{30}$. The numbers $1, -\frac12, \frac1{12}, 0, -\frac1{720}, \dots$, multiplied by $1, 1, 2, 6, 24, \dots$, are the [Bernoulli numbers](A:ana.gamma.bernoulli). With them Jacob Bernoulli calculated the sum of the tenth powers of the first thousand numbers. It is
$$91\,409\,924\,241\,424\,243\,424\,241\,924\,242\,500 .$$

A machine that uses everything up seemed to be the worst that can happen. It is what makes this kind of calculation possible.

# First this, then that
@ What if the order matters?

In the last formulas we let $E$, $D$ and $\Delta$ change places as we liked. It was allowed, since all of them are sums of powers of $D$. Now take another harmless machine: *multiply by $x$*. We call it $x$, like the letter.

:::try leibniz
Compare two machines on the polynomials: first multiply by $x$, then take the derivative, and the same in the other order. We write what is done first at the right, as in $f(g(t))$. So compare $Dx$ with $xD$.
+++ Ours
$Dx$ makes $(xf)' = f + xf'$ from $f$, and $xD$ makes $xf'$. The difference is $f$ itself:
$$Dx - xD = 1 .$$
:::

So the order matters, and what one loses by exchanging is exactly $1$. A ring in which $ab$ and $ba$ may differ is still a ring. One can calculate in it, if one is careful with the order.

:::piece words
:::

*Press on a place where $D$ stands directly before $x$.* There $Dx$ is replaced by $xD + 1$, so one word becomes two. Go on until no $D$ stands before an $x$. Does the result depend on where you begin?

:::try sorted
Why does the sorting always end, and why does the order of your steps not matter for the result?
+++ A hint
For the end: how many pairs are there in which a $D$ stands somewhere before an $x$? For the result: what does the finished sum do to the polynomials $1, x, x^2, \dots$?
+++ Ours
A step replaces a word by two. In the first the number of pairs "a $D$ somewhere before an $x$" is smaller by one, and the second is shorter by two letters and has fewer such pairs too. So one cannot go on for ever.

At the end we have a sum of terms $c_{ij}\,x^iD^j$. All steps kept the machine the same. So we have to show that the machine determines the numbers $c_{ij}$. Apply it to $1$: only the terms with $j = 0$ remain, and one can read off all $c_{i0}$. Then apply it to $x$. The terms with $j = 0$ are known, and those with $j \ge 2$ give $0$. So one reads off the $c_{i1}$. Then to $x^2$, and so on. Two different finished sums are different machines.
:::

:::try groups
Sort $(xD)^2$, $(xD)^3$ and $(xD)^4$. The numbers that come out are $1, 1$, then $1, 3, 1$ and $1, 7, 6, 1$. What do they count?
+++ A hint
Suppose you know $(xD)^n$ as a sum of terms $x^kD^k$. What is $xD \cdot x^kD^k$?
+++ Another hint
Three children can be divided into two groups in three ways.
+++ Ours
$D$ applied to a product with $x^k$ gives $Dx^k = x^kD + kx^{k-1}$, since $(x^kf)' = x^kf' + kx^{k-1}f$. So
$$xD \cdot x^kD^k = x^{k+1}D^{k+1} + k\,x^kD^k .$$
Let $s(n, k)$ be the number before $x^kD^k$ in $(xD)^n$. Then $s(n + 1, k) = s(n, k - 1) + k\,s(n, k)$. The number of ways to divide $n$ things into $k$ groups, none of them empty, follows the same rule: a new thing either forms a group of its own, or it joins one of the $k$ groups that are there. Both begin with $1$ for $n = k = 1$. So $s(n, k)$ *counts the ways to divide $n$ things into $k$ groups*.
:::

## Can tables do it?

Is $ab - ba = 1$ a speciality of derivatives? Let us look for the smallest ring in which it happens. For ordinary numbers $ab - ba = 0$. The next simplest things with a product that depends on the order are square tables of numbers, matrices. Can there be two $n \times n$ tables with $AB - BA = 1$, where $1$ is the table with ones on the diagonal and noughts elsewhere?

:::try trace
Add up the numbers on the diagonal, first of $AB$ and then of $BA$. What follows?
+++ A hint
The number in row $i$ and column $i$ of $AB$ is the sum of all $a_{ij}b_{ji}$.
+++ Ours
The sum of the diagonal of $AB$ is the sum of $a_{ij}b_{ji}$ over all $i$ and $j$. For $BA$ it is the sum of $b_{ij}a_{ji}$ over all $i$ and $j$. These are the same products, named differently. So the diagonal of $AB - BA$ has the sum $0$. The diagonal of the table $1$ has the sum $1 + 1 + \dots + 1$, that is $n$. So it is impossible, if $n \neq 0$.
:::

*If $n \neq 0$.* You have met a world where $1 + 1 = 0$.

:::try modp
Find two $2 \times 2$ tables with entries $0$ and $1$ and with $AB - BA = 1$, where $1 + 1 = 0$. Then find two $p \times p$ tables, for a prime $p$, on the clock with $p$ hours.
+++ A hint
$D$ and $x$ do it, but they work on infinitely many powers $1, x, x^2, \dots$ One would like to cut this list off. When does $D$ respect the rule $x^p = 0$?
+++ Ours
Take polynomials whose coefficients are hours of the clock with $p$ hours, and declare $x^p = 0$. So one keeps only $1, x, \dots, x^{p-1}$ and drops all higher powers. Multiplying by $x$ respects this. The derivative does too, and here is the point: it makes $p\,x^{p-1}$ from $x^p$, and that is $0$ on this clock. So $D$ and $x$ are machines on the rows of $p$ coefficients, that is, $p \times p$ tables, and $Dx - xD = 1$ still holds.

For $p = 2$ these are
$$D = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \quad x = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}, \quad Dx + xD = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} + \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} = 1 .$$
:::

:::law When a table is a difference of products
Let $p$ be a prime and $n \ge 1$. Among the $n \times n$ tables whose entries are hours of the clock with $p$ hours there are $A$ and $B$ with $AB - BA = 1$ if and only if $p$ divides $n$. Among the $n \times n$ tables of real numbers there are none.
:::

*Proof.* By the diagonal, $n$ must be $0$ on the clock, so $p$ divides $n$. Conversely, if $n = pm$, put the two $p \times p$ tables $m$ times along the diagonal, and noughts elsewhere. $\square$

So the question *how often must one add $1$ to itself to get $0$?* decides whether an equation can be solved that says nothing about addition. This number is called the *characteristic* of the ring, and it is called $0$ if one never gets $0$.

:::read R:dev.ring.cancel.divisible.the-half-turn | What does the number one know about addition?
Why nobody has ever multiplied two angles, and why there is only one ring with ten elements.
:::

## Not even with endless tables

In the physics of small things the place and the momentum of a particle are described by two machines $Q$ and $P$, and the law is $PQ - QP = c \cdot 1$ with a number $c \neq 0$. Divide $P$ by $c$, and this is our equation. So no finite tables will do. Perhaps infinite ones, but at least such that no machine makes anything longer than by some fixed factor?

:::try wielandt
In a ring with more than one element suppose that $ab - ba = 1$. Show first that $a^nb - ba^n = n\,a^{n-1}$ for $n \ge 1$. Then suppose that each machine $u$ has a size $|u| \ge 0$ with $|u + v| \le |u| + |v|$, $|{-u}| = |u|$, $|nu| = n|u|$ and $|uv| \le |u||v|$, and that only $0$ has the size $0$. Show that this is impossible.
+++ A hint
$a^{n+1}b - ba^{n+1} = a(a^nb - ba^n) + (ab - ba)a^n$.
+++ Another hint
Compare the sizes of the two sides. The factor $n$ grows without end.
+++ Ours
For $n = 1$ it is the assumption. The formula in the hint gives $a \cdot n\,a^{n-1} + a^n = (n + 1)a^n$, and so it goes on.

Now $n\,|a^{n-1}| = |a^nb - ba^n| \le 2\,|a^n|\,|b| \le 2\,|a^{n-1}|\,|a|\,|b|$. If $a^{n-1} \neq 0$, divide by its size: $n \le 2|a||b|$. This is false for large $n$. So some power of $a$ is $0$. Take the smallest $n \ge 1$ with $a^n = 0$. Then $n\,a^{n-1} = 0$, and by the rule for $|nu|$ also $a^{n-1} = 0$. That contradicts the choice of $n$, unless $n = 1$ and $1 = a^0 = 0$. But then there is nothing but $0$ in the ring.
:::

This is [a theorem](A:ring.lie.wintner) with [a proof by Helmut Wielandt](https://en.wikipedia.org/wiki/Canonical_commutation_relation). Place and momentum cannot both have a bounded size. The derivative really is such a case: it makes $n\,x^{n-1}$ from $x^n$, with a factor as large as you like.

:::answer 2
Now the order has come in, and the number of times that one can add $1$. **What may go wrong when one adds and multiplies?** And what of it has turned out to be useful?
:::

# Numbers for space
@ Where is there room for a multiplication that loses nothing?

One can multiply the points of a line: these are the numbers. One can multiply the points of a plane. That is what the numbers $a + bi$ do, with $i^2 = -1$. In both cases something times something is never nothing. The next question is plain. We live in space. *Can one multiply triples?*

William Rowan Hamilton worked on it for years. [As he wrote to his son later](https://en.wikipedia.org/wiki/History_of_quaternions), in October 1843 the children asked him every morning at breakfast: "Well, Papa, can you multiply triples?" And he had to answer, with a sad shake of the head, that he could only add and subtract them.

Let us help him. We do not ask for much. The product $uv$ of two triples shall be a triple, and it shall respect sums and real factors on both sides: $u(v + w) = uv + uw$, $(u + v)w = uw + vw$, and $(tu)v = u(tv) = t(uv)$ for real numbers $t$. We do not ask that $uv = vu$. We do not even ask for $u(vw) = (uv)w$, nor for a $1$. Only this: if $uv$ is the nought $(0, 0, 0)$, then $u$ or $v$ is.

There are many such products to try. It is enough to say what the products of the three unit triples are, nine triples in all.

:::piece space
:::

*Choose a product, and move $t$ until the box is flat.* The box is what the first factor makes of the unit cube. When it is flat, some $v \ne 0$ is sent to $0$.

:::try cubic
However one chooses the nine products, there are two triples other than nought whose product is nought. Prove it.
+++ A hint
Fix a triple $u$. The machine $v \mapsto uv$ is a $3 \times 3$ table $M_u$. It forgets something exactly if its determinant is $0$.
+++ Another hint
Take two triples $u$ and $w$ that do not lie on a line through the origin, and look at $\det M_{u + tw}$ as a function of the real number $t$. What kind of function is it?
+++ Ours
Let $u$ and $w$ be two triples such that neither is a multiple of the other. If $\det M_w = 0$, then $w$ kills some $v \ne 0$, and we are done. Otherwise consider
$$\det M_{u + tw} = \det(M_u + tM_w) .$$
It is a polynomial in $t$ of degree three, and before $t^3$ stands $\det M_w \neq 0$. For large $t$ of one sign it is positive, for the other sign negative. So it is $0$ for some $t$. For this $t$ the triple $u + tw$ kills some $v \neq 0$. And $u + tw$ is not nought, since $u$ is not a multiple of $w$.
:::

Hamilton's search was hopeless, and nobody told him. The reason is that three is odd. A polynomial of odd degree must cross zero.

:::law No room in odd dimensions
Let $n \ge 3$ be odd. For every product of $n$-tuples of real numbers that respects sums and real factors on both sides there are $u \neq 0$ and $v \neq 0$ with $uv = 0$.
:::

## Four

On 16 October 1843 Hamilton saw, on a walk along the canal in Dublin, that it can be done with *four* numbers $a + bi + cj + dk$, if one lets go of something. The rules are
$$i^2 = j^2 = k^2 = -1, \qquad ij = k, \quad jk = i, \quad ki = j, \qquad ji = -k, \quad kj = -i, \quad ik = -j .$$

:::try quaternion
Show that here a product is $0$ only if a factor is. You may use that $u(vw) = (uv)w$, which one can test on $i$, $j$, $k$.
+++ A hint
For $u = a + bi + cj + dk$ let $\bar u = a - bi - cj - dk$. Calculate $\bar uu$.
+++ Ours
In $\bar uu$ the products of different units cancel, for example $-bc\,ij - cb\,ji = 0$, and so do the terms like $ab\,i - ba\,i$. What remains is $a^2 + b^2 + c^2 + d^2$. If $u \neq 0$, this is a positive number $s$. From $uv = 0$ follows $0 = \bar u(uv) = (\bar uu)v = s\,v$, so $v = 0$.
:::

What was let go is $uv = vu$. Was that necessary?

:::try commute
Let a ring contain the real numbers, and let its elements be $n$-tuples of real numbers, with a product as above. Suppose that $uv = vu$ and $u(vw) = (uv)w$ always hold, and that no product of two elements other than $0$ is $0$. Show that $n$ is $1$ or $2$.
+++ A hint
Take an element $u$ that is not a real number. Among $1, u, u^2, \dots, u^n$ there is a relation with real factors, since there are too many of them. So $u$ solves a polynomial equation. Split the polynomial.
+++ Another hint
You find an element $i$ with $i^2 = -1$. How many of them can there be?
+++ Ours
The $n + 1$ elements $1, u, \dots, u^n$ satisfy a relation, so $f(u) = 0$ for some real polynomial $f \neq 0$. Every polynomial [splits into factors of degree one with complex numbers](A:ana.complex.fundamental-algebra), and for a real polynomial the zeros that are not real come in pairs $z, \bar z$. So it is a constant times real factors of degree one and two. As no product of elements other than $0$ is $0$, one of the factors is $0$ at $u$. It cannot have degree one, because $u$ is not a real number. So $u^2 + bu + c = 0$ with real $b$ and $c$, and the polynomial has no real zero, for otherwise it would split. That is $\left(u + \frac b2\right)^2 = \frac{b^2}4 - c < 0$. Divide $u + \frac b2$ by the root of the positive number $c - \frac{b^2}4$, and you have an $i$ with $i^2 = -1$.

So each element $u$ that is not real can be written as $r + si$ with real $r$ and $s$, where $i^2 = -1$. For another such element let $j$ be the root of $-1$ that belongs to it. As $ij = ji$, we have $(i - j)(i + j) = i^2 - j^2 = 0$. So $j = i$ or $j = -i$. So all elements are $r + si$ with one and the same $i$, and $n \le 2$.
:::

Look at the last step. At school one learns that an equation $x^2 = c$ has at most two solutions. The proof needs both that nothing times nothing is the only way to get nothing, and that the order does not matter. Among Hamilton's numbers the second fails, and $x^2 = -1$ has infinitely many solutions.

:::try sphere
Find them all.
+++ Ours
Let $u = a + v$ with $v = bi + cj + dk$. The mixed products cancel, so $v^2 = -(b^2 + c^2 + d^2)$ and $u^2 = a^2 - (b^2 + c^2 + d^2) + 2av$. For this to be $-1$, one needs $2av = 0$. If $v = 0$, then $a^2 = -1$, which is impossible. So $a = 0$ and $b^2 + c^2 + d^2 = 1$. The solutions are the points of a sphere.
:::

If one keeps $u(vw) = (uv)w$, then [there are only the three, in the dimensions $1$, $2$ and $4$](A:ring.noncomm.frobenius). If one gives that up as well, there is one more dimension, $8$. That there are no others was proved [by Michel Kervaire and John Milnor in 1958](https://en.wikipedia.org/wiki/Division_algebra), and their tools come from topology.

## Triples after all

:::try sevenpowers
On the clock with two hours one *can* multiply triples without loss. Take the polynomials $a + bx + cx^2$ with coefficients $0$ and $1$, and the rules $1 + 1 = 0$ and $x^3 = x + 1$. Show that no product of two of them is $0$, unless a factor is. Which step in the proof that it is impossible fails here?
+++ A hint
There are seven elements other than $0$. Calculate the powers $x, x^2, x^3, \dots$
+++ Ours
One finds $x^3 = x + 1$, $x^4 = x^2 + x$, $x^5 = x^2 + x + 1$, $x^6 = x^2 + 1$ and $x^7 = 1$.
So the powers $x, x^2, \dots, x^7$ are all seven elements other than $0$. The product of two of them is $x^r \cdot x^s = x^{r + s}$, again a power, and not $0$.

In the proof we said that a polynomial of odd degree has a zero, because it goes from negative to positive. On a clock nothing is positive. Here $t^3 + t + 1$ is $1$ for $t = 0$ and $1$ for $t = 1$.
:::

So whether something times something can be nothing depends on what one calculates with. In the real numbers it is a matter of continuity, on a clock it is a matter of counting.

# Your turn
@ Which machine, and in which ring?

In each of these problems something respects sums. Find the machine. Open the hints late.

## Four problems

:::try fourreal
**Four numbers that never end.** In the game with four numbers let the numbers be real, not only whole. Now there is a start that never comes to $0, 0, 0, 0$. Find one.
+++ A hint
Look for a start that becomes a multiple of itself, perhaps turned.
+++ Another hint
Try $1, q, q^2, q^3$ with $q > 1$.
+++ Ours
The differences of $1, q, q^2, q^3$ are $q - 1$, $q(q - 1)$, $q^2(q-1)$ and, going round, $q^3 - 1 = (q - 1)(q^2 + q + 1)$. So if $q^3 = q^2 + q + 1$, the new circle is $q - 1$ times the old one, perhaps turned by a place. The polynomial $q^3 - q^2 - q - 1$ is $-2$ at $q = 1$ and $1$ at $q = 2$. So it is $0$ somewhere between, at $q = 1.839\dots$ Here $q - 1 > 0$, and after $n$ steps the circle is the old one times $(q - 1)^n$, turned. This is never $0$. (As $q - 1$ is less than $1$, the numbers become as small as one likes.)

The proof for whole numbers used that one can divide by $2$ only finitely often. Real numbers can be halved for ever.
:::

:::try alternate
**Neighbours whose sum is a square.** Find a polynomial $f$ with $f(n) + f(n+1) = n^2$ for all $n$. What does it say about $100 - 81 + 64 - 49 + 36 - 25 + 16 - 9 + 4 - 1$?
+++ A hint
$1 + E = 2 + \Delta$. Which sum that stops is its inverse?
+++ Ours
$2 + \Delta = 2\left(1 + \frac\Delta2\right)$ has the inverse $\frac12\left(1 - \frac\Delta2 + \frac{\Delta^2}4\right)$ on the polynomials of degree at most two. With $\Delta n^2 = 2n + 1$ and $\Delta^2n^2 = 2$ this gives
$$f = \frac12\left(n^2 - n - \frac12 + \frac12\right) = \frac{n^2 - n}2 .$$
Now $n^2 = f(n) + f(n + 1)$, and in $100 - 81 + 64 - \dots$ everything in the middle cancels: it is $f(11) + f(10) - f(10) - f(9) + \dots - f(2) - f(1) = f(11) - f(1) = 55$. That is also $1 + 2 + \dots + 10$.
:::

:::try hundred
**A single lamp.** On the endless row begin with a single $1$, and make $100$ steps, with $1 + 1 = 0$. How many ones are there then?
+++ A hint
You need $(1 + x)^{100}$. Write $100$ as a sum of powers of $2$.
+++ Ours
$100 = 64 + 32 + 4$. So $(1 + x)^{100} = (1 + x)^{64}(1 + x)^{32}(1 + x)^4 = (1 + x^{64})(1 + x^{32})(1 + x^4)$. Multiplied out, this has $8$ terms with different exponents, since each number is a sum of different powers of $2$ in one way only. So there are $8$ ones.

In general there are $2^s$ ones after $n$ steps, where $s$ is the number of ones in $n$, written with noughts and ones. So this is also the number of odd numbers in the row $n$ of Pascal's triangle.
:::

:::try cayley
**All triples at once.** Let $n \ge 3$ be odd, and let some product of $n$-tuples of real numbers be given that respects sums and real factors on both sides. Show that every plane through the origin contains a $u \neq 0$ that kills something, and find a product of triples where *every* $u$ does.
+++ A hint
The first part is in the proof above. For the second you know a product of arrows in space.
+++ Ours
Let $u$ and $w$ span the plane. If $w$ kills something, take it. Otherwise some $u + tw$ does, and it lies in the plane.

For the second part, take the vector product of three-dimensional space. There $u \times u = 0$ for every $u$. (The product that is always nought would do as well. But the vector product reaches every triple.)
:::

:::answer 3
**What may go wrong when one adds and multiplies?** Answer for the last time. Say what one can ask of a single element, and on what the answer depends.
:::

:::ours
**Our answer.** Multiplying by an element $a$ is a machine that respects sums. Two things may go wrong with it. It may forget: then $ar = 0$ for some $r \neq 0$, and one cannot cancel $a$. Or it may not reach everything: then one cannot divide by $a$. The laws of calculation forbid neither.

How much goes wrong depends on the room. In a finite ring both happen or neither, since what is forgotten and what is reached multiply to a fixed number. In an endless one each can happen alone, and only a large finite region with a small border still ties them together a little. For tuples of real numbers a dimension that is odd and larger than one forces a loss, because a polynomial of odd degree has a zero.

Two more things belong to the ring and not to $a$ alone. One is the order: $ab - ba$ can even be $1$. The other is how often one must add $1$ to itself to get $0$. It decides whether tables can do that.

And a machine that uses everything up is no misfortune. If $N^k = 0$, one can divide by $1 - N$, and the quotient is a sum that stops.
:::

## Still open

In a finite ring it cannot happen that $ab = 1$ and $ba \neq 1$, for what reaches everything forgets nothing. [Among the machines on the polynomials it does happen](R:dev.ring.cancel.one-shift.the-lost-constant). Now think of rows whose places are not the whole numbers but the elements of some infinite group, where the product of the places $g$ and $h$ is the place $gh$. The short rows, with entries on a clock or in any field, form a ring as before. Can $ab = 1$ and $ba \neq 1$ happen there? Irving Kaplansky proved that it cannot, for every group, if the entries are rational, real or complex numbers. He expected the same for every field.

In October 2026 this was refuted. OpenAI published a construction, found by a machine, of a group and two short rows of noughts and ones with $ab = 1$ and $ba \neq 1$. [Andrei Jaikin-Zapirain has written it out for human readers](https://arxiv.org/abs/2611.08268), and he extends it to every clock with a prime number of hours. So on such a group there is a rule of the kind "add up some of your neighbours" that forgets nothing and does not reach everything, in the world of all rows. In the row and in the plane that is impossible.

The other question of Kaplansky was the one with which we began. Can something times something be nothing? If the group contains an element $g \neq 1$ with $g^n = 1$, then yes: $(1 - g)(1 + g + \dots + g^{n-1}) = 0$. That is our circle. Suppose now that there is no such $g$. For entries on a clock with a prime number of hours, the same autumn brought groups in which it happens all the same, [first for two hours and then for every other prime](https://arxiv.org/abs/2610.17662). For rational, real or complex entries nobody knows.
