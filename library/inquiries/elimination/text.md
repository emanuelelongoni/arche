title: One unknown less
question: What does elimination decide?
design: elimination
needs: equations with several unknowns, prime numbers, a little probability
colour: #8b3a00
form: chapters

# Make a square
@ How do you choose some numbers so that their product is a square?

Here are seven numbers: $21$, $22$, $60$, $65$, $77$, $78$, $90$. Choose some of them whose product is a square, that is, $1, 4, 9, 16, \dots$ At least one must be chosen.

:::piece square
:::

*Press the numbers.* Below, the primes appear in the product with their exponents. A whole number is a square exactly if all these exponents are even.

There are $127$ choices, and only one of them works. If you have found it, ask yourself whether you tried or whether you followed a plan.

:::try parity
All seven numbers contain only the primes $2, 3, 5, 7, 11, 13$. Find a plan that surely leads to a choice, and with little work.
+++ A hint
Only odd and even matters. Look at the largest prime. In which numbers does $13$ occur with an odd exponent?
+++ Another hint
Suppose that several numbers contain a prime an odd number of times. Take one of them, and multiply it into each of the others. Then this prime is settled in the others, and the first number is no longer needed.
+++ Ours
Take the prime $13$. It is in $65$ and in $78$. Multiply $65$ into the other one: $65 \cdot 78 = 2 \cdot 3 \cdot 5 \cdot 13^2$. Now $13$ is settled everywhere except in $65$ alone, and $65$ alone can no longer be used. So we put it aside. Six numbers remain, namely $21$, $22$, $60$, $77$, $90$ and $65 \cdot 78$, and only five primes to care about.

The prime $11$ is in $22$ and $77$. We replace $77$ by $22 \cdot 77 = 2 \cdot 7 \cdot 11^2$ and put $22$ aside. Now $7$ is in $21$ and in $22 \cdot 77$. We replace the second by $21 \cdot 22 \cdot 77$, in which only $2$ and $3$ are odd, and put $21$ aside. Four numbers remain:
$$\begin{aligned} &60 && \text{with } 3, 5 \text{ odd},\\ &90 && \text{with } 2, 5 \text{ odd},\\ &21 \cdot 22 \cdot 77 && \text{with } 2, 3 \text{ odd},\\ &65 \cdot 78 && \text{with } 2, 3, 5 \text{ odd}. \end{aligned}$$
Settle the $5$ with $60$: we get $60 \cdot 90$ with $2, 3$ odd, and $60 \cdot 65 \cdot 78$ with $2$ odd. And now $60 \cdot 90$ and $21 \cdot 22 \cdot 77$ have the same odd primes. So
$$21 \cdot 22 \cdot 60 \cdot 77 \cdot 90 = 13860^2 .$$
:::

:::try always
Let $n \ge 1$ primes be given, and more than $n$ positive whole numbers that contain no other primes. Show that one can choose some of the numbers, at least one, whose product is a square. Are $n$ numbers enough?
+++ Ours
By the plan. In each step one prime is settled, and at most one number is put aside. (If a prime occurs everywhere with an even exponent, no number is put aside.) After $n$ steps at least one number is left, and all primes in it have even exponents. It is a product of some of the given numbers, each taken once or not at all. For if a number is multiplied in twice, one can leave it out both times without changing what is odd. And it contains at least one, because the numbers that have been put aside are all different from the one with which this product began.

With $n$ numbers it can fail. The $n$ primes themselves are an example.
:::

This is called *elimination*. One does not look for the solution. One makes the question smaller, by one prime and one number, and is careful that nothing is lost. After a few steps the question is so small that it answers itself.

:::try howmany
Let $m$ numbers be given that contain only $n$ primes. How many choices with a square as product are there, if the empty choice counts as well, with the product $1$? Show that it is always a power of two, and at least $2^{m-n}$.
+++ A hint
At the end some numbers have been put aside, and the others have become squares. What can one do with these squares?
+++ Another hint
Can a product of numbers that were put aside be a square? Look at the one that was put aside *first*, and at its prime.
+++ Ours
Let $r$ numbers have been put aside. Then $r \leq n$. The other $m - r$ have become squares $Q_1, \dots, Q_{m-r}$. Each $Q$ is made of its own original number and some numbers that have been put aside. Any product of different $Q$ is a square, and it belongs to a choice: leave out what occurs an even number of times. Different products give different choices, since one can see from the original numbers which $Q$ are in it. These are $2^{m-r}$ choices.

There are no others. Suppose that a choice has a square as its product. If the original number of $Q_i$ is in it, multiply it by $Q_i$. This changes nothing about being a square, and at the end only numbers that were put aside are left, each in the form that it had when it was put aside. Among these take the one that was put aside first. Its prime is in it with an odd exponent, and in all that were put aside later with an even one. So the product is no square, unless there is nothing left. Then the choice was a product of the $Q_i$.

As $r \leq n$, there are at least $2^{m-n}$.
:::

With seven numbers and six primes this promises only one good choice beside the empty one, and there was exactly one. With twenty numbers and six primes there are at least $16383$.

## What it is good for

:::try split
Calculate the remainders of $41^2$, $42^2$ and $43^2$ on division by $1649$. Choose some of the three so that the product of the remainders is a square. Conclude that $1649$ is not a prime, and find a divisor.
+++ A hint
The remainders are $32$, $115$ and $200$.
+++ Another hint
If $x^2$ and $y^2$ have the same remainder, then $1649$ divides $(x - y)(x + y)$.
+++ Ours
We have $32 \cdot 200 = 6400 = 80^2$. So $(41 \cdot 43)^2$ and $80^2$ have the same remainder. As $41 \cdot 43 = 1763$ has the remainder $114$, the number $1649$ divides $114^2 - 80^2 = 34 \cdot 194$. But it divides neither $34$ nor $194$, since both are smaller. If it were a prime, it would have to divide one of them. So it has a common divisor with each: $34 = 2 \cdot 17$, $194 = 2 \cdot 97$, and $1649 = 17 \cdot 97$.
:::

In this way one splits numbers that are far too large for trying. One produces very many remainders that contain only small primes, and then looks for a choice whose product is a square. For the second part one needs elimination and nothing else. When a number with $250$ digits was split in 2020, there were about four hundred million of these exponent lists. The security of many locks in the internet depends on how long this takes.

:::answer 0
A first answer, however rough. **What does elimination decide?**
:::

# One unknown less
@ What can happen at the end?

With equations it is the same. From three equations with three unknowns make two with two, and then one with one. In a Chinese book that is about two thousand years old, the "Nine Chapters", it is done like this, with rods on a counting board, for sheaves of rice.

:::piece rows
:::

*Each row is an equation: three numbers in front of $x$, $y$, $z$, and then the right side.* You may add a row to another one, or take it away, as often as you like. Make ones on the diagonal and zeros everywhere else on the left. Then the solution stands on the right.

:::try nothinglost
If one adds a multiple of one equation to *another* one, no solution is lost and none is gained. Why? And what would happen if one replaced both equations by their sum?
+++ Ours
Whoever satisfies the old equations satisfies the new ones too. And one can take the multiple away again, so whoever satisfies the new ones satisfies the old ones. If one keeps only the sum, one cannot go back. The solutions of $x = 1$, $y = 1$ satisfy $x + y = 2$, but $x = 0$, $y = 2$ does too.
:::

So elimination decides because each step can be undone. At the end there are three possibilities. Somewhere there may be an equation $0 = 1$, or $0 = 5$. Then there is no solution, and it is not that one was too clumsy to find it. Or each unknown is determined. Or some unknowns were never settled. Then one can choose them freely, and the others follow.

:::read R:dev.lin.systems.how-many-solutions | How many solutions does a system of linear equations have?
Open it if you want to practise reading the number of solutions from the last table.
:::

:::try chemist
**A chemist counts atoms.** Hydrogen peroxide $\mathrm{H_2O_2}$, permanganate $\mathrm{KMnO_4}$ and sulphuric acid $\mathrm{H_2SO_4}$ become manganese sulphate $\mathrm{MnSO_4}$, potassium sulphate $\mathrm{K_2SO_4}$, oxygen $\mathrm{O_2}$ and water $\mathrm{H_2O}$. How many molecules of each does one need so that no atom is lost? Take two molecules of permanganate. Is the answer determined?
+++ A hint
Let $a$ and $c$ be the numbers for the peroxide and the acid, and $d, e, f, g$ those for the four substances at the end, in this order. Begin with $\mathrm{Mn}$ and $\mathrm K$.
+++ Ours
Two atoms of $\mathrm{Mn}$ give $d = 2$, and two of $\mathrm K$ give $e = 1$. The sulphur gives $c = d + e = 3$. The hydrogen gives $2a + 2c = 2g$, so $g = a + 3$. At last the oxygen: $2a + 8 + 12 = 8 + 4 + 2f + g$, so $a + 5 = 2f$.

Now all five kinds of atoms have been used, and one unknown is still free. $a = 1$, $f = 3$ is possible, $a = 3$, $f = 4$ too, and $a = 5$, $f = 5$. In each case no atom is lost. So counting atoms is not enough to say what happens. The missing equation comes from chemistry: the gas $\mathrm{O_2}$ is formed from the peroxide only, one molecule from one, so $f = a$. Then $a = 5$, and this is what one measures.
:::

Elimination does not only find solutions. It also says honestly when a question has not yet been asked completely, and how many equations are missing.

## Two people, one result

Two people eliminate in the same table, in a different order and with different multiples. Do they end with the same table? The *final form* shall look like this. Rows with nothing but zeros stand at the bottom. In every other row the first number that is not $0$ is a $1$, called a *pivot*. The pivots move to the right from row to row. And in the column of a pivot everything else is $0$.

:::try samefinal
Show that the final form depends only on the table with which one begins.
+++ A hint
Look at the columns, not at the rows. If the third column is twice the first one plus the second, does this remain so when one changes the rows?
+++ Another hint
Call a column *new* if it is not a combination of the columns to the left of it. Which columns are the new ones in the final form?
+++ Ours
A relation between the columns, such as $s_3 = 2s_1 + s_2$, means that every row satisfies it, and this survives if one adds rows, exchanges them or multiplies them by a number other than $0$. As one can also go back, exactly the same relations hold at the beginning and at the end.

In the final form a column with a pivot is new, since the columns to the left of it have a $0$ in the row of the pivot. A column without a pivot is not new: it has nothing but zeros in the rows of the later pivots and in the zero rows, so it is a combination of the pivot columns to the left. And the numbers in it are just the numbers of this combination.

So the pivots stand in the new columns of the *original* table. The first new column has become $e_1$, the second $e_2$, and so on. And each other column contains the numbers with which it is combined from the new columns to its left. In the original table there is only one such combination, because the new columns are independent. So nothing in the final form is a matter of taste.
:::

:::law One end for all ways
Whatever steps one takes, the final form of a table is always the same. Its pivots stand in the columns that are not combinations of the columns to their left.
:::

So the result says nothing about the one who has calculated. It says something about the table. Elimination makes something visible that was there before.

:::read R:dev.lin.pivot.unique.same-form | Why does every road lead to the same reduced matrix?
There you find another proof, and what one can read from the form about the rows.
:::

:::try work
How many multiplications does one need for $n$ equations with $n$ unknowns, for large $n$? With a hundred unknowns and with a million?
+++ A hint
To remove the first unknown one changes a table with about $n$ rows and $n$ columns. How large is the next one?
+++ Ours
The first unknown costs about $n^2$ multiplications, the second about $(n-1)^2$, and so on. The sum is about $\frac{n^3}3$. For $n = 100$ this is about three hundred thousand, nothing for a machine. For $n = 10^6$ it is about $3 \cdot 10^{17}$. A machine with a thousand million multiplications in a second needs ten years for this.
:::

And yet systems with millions of unknowns are solved every day, for the weather, for bridges and for electric networks. This is possible because most of the numbers in them are $0$. But one must be careful that it stays like that.

# A film in the rain
@ What if you catch only some of the drops?

Somebody sends a film to a million people at once. It is divided into packets, and on the way some get lost, different ones for everybody. If each receiver asked for the missing ones, the sender would never be finished.

There is a better plan. The sender does not send the packets themselves but *sums*. Each time some packets are chosen at random, with a coin for each, and they are added place by place, with $1 + 1 = 0$. The sum is sent, together with the list of the chosen ones. These are the drops. The sender lets it rain, and whoever has caught enough drops goes home. It does not matter *which* ones.

:::piece rain
:::

*A film of eight packets.* Each drop is an equation with eight unknowns, and the piece eliminates at once. Below you see what is left of the new drop after the older ones have been used. If nothing is left, the drop was superfluous. How many drops does one need? Let it rain for thirty films.

:::try newdrop
From $r$ drops, all of which were useful, one can calculate exactly $2^r$ sums. With which probability is the next drop useful, if the film has $n$ packets? When is it most likely that something is superfluous?
+++ Ours
There are $2^n$ choices of packets, and all are equally likely. The drop is superfluous if its choice is one of the $2^r$ sums that one has already. So it is useful with the probability $1 - 2^{r-n}$. At the beginning it is nearly always useful. Only for the very last packet, $r = n - 1$, is the probability $\frac12$, and for the last but one it is $\frac34$.
:::

So nearly nothing is wasted. The losses come at the end, and there they do not depend on how long the film is.

:::try extra
Show: with $n + k$ drops one can calculate the whole film with a probability greater than $1 - 2^{-k}$, for each $n \ge 1$ and $k \geq 0$.
+++ A hint
If one cannot calculate the film, there are two different films that fit all the drops. What does their difference satisfy?
+++ Another hint
Take one fixed choice $d$ of packets, not empty. With which probability does a random choice have an *even* number of packets in common with it?
+++ Ours
If the film cannot be calculated, the equations have two solutions. Their difference $d$ is a list of zeros and ones, not only zeros, that gives $0$ in every drop. This means that each drop has an even number of packets in common with the places at which $d$ has a $1$.

For a fixed $d$ this happens in one drop with the probability $\frac12$: whatever the other coins say, the coin for one packet in $d$ decides whether the number is even. In all $n + k$ drops it happens with the probability $2^{-(n+k)}$. There are $2^n - 1$ possible $d$. So the probability that one of them survives is at most $(2^n - 1)\,2^{-(n+k)}$, and this is less than $2^{-k}$.
:::

:::try collector
Compare this with a sender who is not so clever, and sends in each drop one single packet, chosen at random. How many drops does one need on average for a film of $n$ packets? And how many with sums?
+++ A hint
If something happens with probability $p > 0$ at each attempt, one has to wait $\frac1p$ attempts on average.
+++ Ours
If $r$ packets are there already, the next single packet is new with the probability $\frac{n-r}n$. So one waits $\frac n{n-r}$ drops on average, and together
$$n\left(1 + \frac12 + \frac13 + \cdots + \frac1n\right) .$$
For a thousand packets this is about $7485$. The last packet alone costs a thousand drops on average.

With sums the waiting time for the next useful drop is $\frac1{1 - 2^{r-n}}$. This is at most $1 + 2 \cdot 2^{r-n}$, because $\frac1{1-x} \leq 1 + 2x$ for $0 \leq x \leq \frac12$. The sum over $r = 0, \dots, n-1$ is less than $n + 2$. So for a thousand packets one needs fewer than $1002$ drops on average.
:::

With ten drops more than packets it fails in fewer than one case in a thousand, whether the film has eight packets or eight million. (With eight million unknowns, though, the elimination would be too slow. In practice one lets it rain drops that are made of only a few packets, and chooses the numbers of packets so cleverly that the elimination nearly runs by itself.)

:::law As many equations as unknowns, modulo two
A system of $n \geq 1$ equations with $n$ unknowns in which each number in front is chosen by the toss of a fair coin, modulo $2$, has exactly one solution with the probability
$$\left(1 - \tfrac12\right)\left(1 - \tfrac14\right)\cdots\left(1 - \tfrac1{2^n}\right) .$$
For large $n$ this comes close to $0.2888$.
:::

This follows from the task before the last: all $n$ drops must be useful. With real numbers that are chosen at random it is different. There a square system nearly always has exactly one solution, since the exceptions are as rare as three points on a line. Modulo $2$ the world is small, and accidents happen in it.

:::answer 1
**What does elimination decide?** You have eliminated primes, unknowns and packets. What has to be true so that it works, and what does one know at the end?
:::

# New lines
@ Does it matter in which order one eliminates?

For the result it does not. For the work it matters enormously.

Think of a metal plate, divided into small cells. In each equation there occur only one cell and its neighbours, because heat goes only from neighbour to neighbour. Draw a point for each unknown, and a line between two unknowns that occur together in an equation. Now remove an unknown $x$. Its equation says how $x$ is made of its neighbours. If one puts this in everywhere, the neighbours of $x$ suddenly occur together. *Whoever goes leaves behind lines between all of the neighbours.*

:::piece order
:::

*Press the points one after the other, until all are gone.* New lines are golden. Each means numbers other than $0$ in places where there had been zeros, and so more work. With how few new lines can one get by?

:::try wheel
One point in the middle is joined to $n$ others, which are not joined to each other. How many new lines arise if the middle is removed first, and how many if it is removed last?
+++ Ours
If it goes first, all $n$ neighbours are joined to each other. These are $\frac{n(n-1)}2$ new lines, and from now on one has to calculate with a full table. If the outer points go first, each has only one neighbour, and no line arises at all.
:::

So with a thousand unknowns the one order needs half a million new numbers and the other needs none. The result is the same.

:::try chords
When is there an order without any new line? Show: if there is one, then every loop with four or more points has a *chord*, a line between two points of the loop that are not neighbours in it.
+++ A hint
Which point of the loop is removed first?
+++ Ours
Let the order make no new line, and take a loop with at least four points. Consider the point $x$ of the loop that is removed first. At this moment its two neighbours in the loop are still there. After $x$ has gone they are joined. As no new line arises, they were joined before, and since all lines are old, from the beginning. As the loop has at least four points, these two are not neighbours in the loop. So this line is a chord.
:::

:::try polygon
Now let the net be a single loop with $n \geq 3$ points. How many new lines arise at least, and how many at most? Draw the loop as a polygon, and look at the new lines.
+++ A hint
Remove one point. What is left?
+++ Ours
If the loop has at least four points, then the two neighbours of the removed point are not joined yet. So one new line arises, and what is left is a loop with one point less. This goes on until three points are left. They are all joined to each other, and nothing new arises any more. So there are always exactly $n - 3$ new lines, in *every* order.

If one draws the polygon, each step cuts off a triangle at a corner by a diagonal, and the diagonals do not cross each other. At the end the polygon has been divided into triangles. Every order of elimination gives such a division. So a polygon is cut into $n - 2$ triangles by $n - 3$ diagonals, and we have found this while we wanted to solve equations.
:::

:::law Orders without new lines
There is an order in which no new line arises exactly if every loop with at least four points has a chord.
:::

[The other direction](A:comb.minors.chordal) needs more thought: in such a net there is always a point whose neighbours are all joined to each other already. This one is removed, and then one looks for the next.

A net like that of the plate has many loops without a chord, namely each small square. So new lines cannot be avoided, but one can be thrifty. A good plan is this: choose a row of points that cuts the net into two halves, and remove it *last*. As long as it stands, no line can arise between the left and the right half. Then do the same in each half. Good programs for bridges and electric networks think for a while about the order before they begin to calculate, and this thinking pays.

To find the best order in every case is another matter. For large nets nobody knows a quick method that always finds it.

# Shadows
@ What is left of a body if one forgets a direction?

In place of equations let there be *inequalities*. We need numbers $x$ and $y$ with
$$\begin{aligned} y &\geq 1 - x, & y &\geq \tfrac x2 - 1, & y &\geq 0,\\ y &\leq x + 1, & y &\leq 5 - x, & y &\leq 3 . \end{aligned}$$
Which $x$ are possible? One would like to eliminate $y$. But one cannot subtract inequalities from each other as one can equations. From $a \geq b$ and $c \geq d$ one gets $a + c \geq b + d$, and nothing for the differences.

The picture helps. The points $(x, y)$ that satisfy everything form a region. The possible $x$ are the shadow that it throws on the ground if the light comes from above.

:::piece shadow
:::

*Choose one of the three lines below and one of the three above.* The region between them has a shadow too. All shadows that you have collected are laid over each other, and what they have in common is drawn below. Which pairs are needed until only the true shadow is left?

:::try pairs
Let some lower bounds $y \geq l_1, \dots, y \geq l_p$ and some upper bounds $y \leq u_1, \dots, y \leq u_q$ be given, where the $l_i$ and $u_j$ do not contain $y$, and $p, q \geq 1$. Show that there is a suitable $y$ exactly if $l_i \leq u_j$ holds for *all* pairs.
+++ Ours
If there is such a $y$, then $l_i \leq y \leq u_j$ for each pair.

Conversely, among finitely many numbers there is a largest $l_i$ and a smallest $u_j$. By assumption this $l_i$ is at most this $u_j$. So $y = l_i$ is suitable: it is at least as large as all lower bounds and at most as large as all upper ones.
:::

If only lower bounds or only upper ones are there, some $y$ always fits. Inequalities in which $y$ does not occur are kept. That is the whole method. It was found by Joseph Fourier and again, a hundred years later, by Theodore Motzkin.

:::law The shadow of inequalities
Let a finite system of linear inequalities with $n \geq 1$ unknowns be given. The values of the first $n - 1$ unknowns for which there is a suitable last one are again described by finitely many linear inequalities.
:::

So the shadow of a body with flat sides again has flat sides. One can go on until no unknown is left. Then there are only sentences such as $0 \leq 3$ and $0 \le -1$, and one sees whether they are true.

:::try contradiction
Show: if a finite system of inequalities $a \cdot x \leq b$ (with several unknowns $x = (x_1, \dots, x_n)$) has no solution, one can prove this by multiplying the inequalities by suitable numbers that are not negative and adding them up. The result is $0 \leq -1$.
+++ A hint
How do the new inequalities arise from the old ones if one eliminates $y$?
+++ Ours
A lower bound is an inequality in which $y$ has a negative number in front, an upper bound one with a positive number. To write $y \geq l$ and $y \leq u$ one divides by the size of this number. The new inequality $l \leq u$ is then the sum of the two. So each new inequality is a sum of old ones, multiplied by numbers that are not negative. This remains so if one goes on.

After all unknowns have been eliminated, each inequality is of the form $0 \leq c$. If all these were true, one could go back and find a value for the unknowns one after the other, by what has been proved for the pairs. So if there is no solution, there is one with $c < 0$. Divide it by $|c|$.
:::

The price is high. From $\frac n2$ lower and $\frac n2$ upper bounds there arise $\frac{n^2}4$ new ones, and so on in each step. For large systems one uses other methods. But as a *thought* the method is unbeatable, because it can do more than one expects.

:::try everyx
For which numbers $a$ is the following true? "For every $x$ with $0 \leq x \leq 1$ there is a $y$ with $y \geq 2x$ and $y \leq a - x$." Find an answer that contains neither $x$ nor $y$.
+++ A hint
First eliminate "there is a $y$". Then say "for every $x$" as "there is no $x$ for which not".
+++ Ours
There is a $y$ exactly if $2x \leq a - x$, that is $3x \leq a$. So the question is whether $3x \leq a$ holds for all $x$ between $0$ and $1$. It fails if there is an $x$ with $x \geq 0$, $x \leq 1$ and $x > \frac a3$. By the method there is one exactly if $\frac a3 < 1$. So the sentence is true exactly for $a \geq 3$.
:::

This works with every sentence that is made of linear inequalities with fractions in front, of "and", "or", "not", and of "there is a number" and "for every number". One removes the innermost of these phrases, then the next one. Since a finite calculation always comes to an end, *there is a machine that decides every such sentence about the real numbers.* In mathematics that is a rare piece of luck.

# Leave out a town
@ What do shortest ways have to do with equations?

A map with towns and roads, and on each road stands its length. You want to go from $A$ to $B$ and look for the shortest way. Do not look for the way. Leave out a town.

:::piece towns
:::

*Press a town between $A$ and $B$, and it disappears.* Before it goes, it says to each pair of its neighbours how far it is by way of it, and if this is shorter than what they knew, they write it down. At the end only $A$ and $B$ are left. Try it in different orders.

:::try leaveout
Show that leaving out a town does not change the shortest distance between any two of the others. (All lengths are positive.)
+++ Ours
Let $k$ be the town that is left out, and let the new length between $i$ and $j$ be the smaller of the two numbers "direct road from $i$ to $j$" and "from $i$ to $k$ and on to $j$", as far as there are such roads.

A shortest way passes each town at most once. If it passes $k$, it does so in a piece $i, k, j$, and this can be replaced by the new road from $i$ to $j$, which is not longer. So the new distance is at most the old one. Conversely, each new road stands for a road or a way in the old map. So the new distance is not smaller either.
:::

In formulas: if $d_{ij}$ is the length of the road from $i$ to $j$ (or $\infty$ if there is none), then
$$d'_{ij} = \min\bigl(d_{ij},\; d_{ik} + d_{kj}\bigr) .$$
Now compare it with equations. Let the unknown number $i$ be given by $x_i = \sum_j a_{ij}x_j + b_i$. Leave out $x_k$, and assume at first that $x_k$ does not occur in its own equation. Then in front of $x_j$ in the equation number $i$ there stands
$$a'_{ij} = a_{ij} + a_{ik}a_{kj} .$$
It is the same formula. Only "plus" has become "the smaller one", and "times" has become "plus". The proof did not notice.

:::try selfloop
And if $x_k$ does occur in its own equation, $x_k = l\,x_k + \sum_{j \neq k}a_{kj}x_j + b_k$, with $l \neq 1$? Find the new formula, and say what it has to do with $1 + l + l^2 + l^3 + \cdots$ Think of a traveller who may go round a loop at the town $k$.
+++ Ours
From the equation we get $x_k = \frac1{1-l}\bigl(\sum_{j \neq k} a_{kj}x_j + b_k\bigr)$. So
$$a'_{ij} = a_{ij} + a_{ik}\,\frac1{1-l}\,a_{kj} .$$
For $|l| < 1$ we have $\frac1{1-l} = 1 + l + l^2 + \cdots$ If $a_{ij}$ is the probability of going from $i$ to $j$ in one step, this says: from $i$ to $j$ one goes directly, or by way of $k$, and there one may go round the loop not at all, once, twice, or as often as one likes.
:::

:::law Leaving out a town
A town is left out by the rule
$$\text{new} = \text{direct} + \text{in} \cdot \text{(round the loop as often as you like)} \cdot \text{out} .$$
It gives the solution of equations, the lengths of shortest ways, the probabilities of arriving somewhere, and the number of ways, depending on what one means by "plus" and "times".
:::

## A timetable

Shortest ways and inequalities also have to do with each other, and in a surprising way.

:::try timetable
Some events are to take place at the times $x_1, \dots, x_n$, with $n \geq 1$. There are conditions of the form $x_j - x_i \leq d_{ij}$ for some pairs with $i \neq j$: "$j$ takes place at most $d_{ij}$ hours after $i$". The number $d_{ij}$ may also be negative, and then $j$ must take place at least $|d_{ij}|$ hours *before* $i$. Think of each condition as a road from $i$ to $j$ in this direction only, with the "length" $d_{ij}$. Show that there is a timetable exactly if no round trip has a negative total length.
+++ A hint
Suppose that there is a timetable, and add up the conditions along a round trip.
+++ Another hint
For the converse eliminate $x_k$. What does one get from $x_k - x_i \leq d_{ik}$ and $x_j - x_k \leq d_{kj}$?
+++ Ours
If there is a timetable, add up the conditions along a round trip. On the left each time occurs once with plus and once with minus, so $0$ stands there. On the right stands the length of the round trip. So it is not negative.

Conversely let no round trip be negative. With a single event there is nothing to do. Otherwise eliminate $x_k$. The upper bounds are $x_k \leq x_i + d_{ik}$ and the lower ones $x_k \geq x_j - d_{kj}$. Each pair gives $x_j - x_i \leq d_{ik} + d_{kj}$. For $i \neq j$ this is a road from $i$ to $j$ by way of $k$. For $i = j$ it says $0 \leq d_{ik} + d_{ki}$, and this is true, since it is a round trip. If there are now two roads from $i$ to $j$, keep the shorter one. Each round trip in the new map comes from one in the old map with the same length, so none is negative. By and by one arrives at one event. Then go back and choose a time for each event that was left out, which is possible by what we know about pairs.
:::

So the same step can be read in two ways: as the elimination of an unknown from inequalities, and as leaving out a town. And one learns what is wrong with a timetable that does not work. There is a round trip that gives a contradiction, and one can show it to the people who have made the conditions.

## Counting by leaving out

One can also count. Let the letter $t$ stand for one step. Then $t^n$ stands for $n$ steps, and a sum such as $1 + 2t + 3t^2$ says that there is one way with no step, two with one step and three with two steps.

:::try twowords
How many words of length $n$ consist of the letters $a$ and $b$ and never have two $b$ next to each other? Let $S$ be the sum over all these words, each written as $t^{\text{length}}$. Find an equation for $S$ by leaving out a town.
+++ A hint
Two towns: in the town $S$ any letter may come next, in the town $T$ (after a $b$) only an $a$. What does one get after the first letter?
+++ Ours
A word that begins in $S$ is empty, or it is an $a$ and then a word from $S$, or a $b$ and then a word from $T$. A word from $T$ is empty, or an $a$ and then a word from $S$. So
$$S = 1 + tS + tT, \qquad T = 1 + tS .$$
Leave out $T$: $S = 1 + t + (t + t^2)S$, that is $S = \frac{1 + t}{1 - t - t^2}$. Written differently, $S = 1 + t + tS + t^2S$. If $s_n$ is the number of words of length $n$, this says $s_0 = 1$, $s_1 = 2$ and $s_n = s_{n-1} + s_{n-2}$ for $n \geq 2$. These are $1, 2, 3, 5, 8, 13, \dots$, the Fibonacci numbers.
:::

In 1956 Stephen Kleene published a theorem that one can prove with the same rule: whatever a machine with finitely many states can recognise can be written with "or", "and then" and "as often as you like". So the equations for sheaves of rice, the quickest way home and the search for patterns in a text are one and the same calculation.

:::answer 2
**What does elimination decide?** Something is left out each time: an unknown, a direction, a town. What must one write down before it goes, so that nobody misses it?
:::

# Where the shadow has holes
@ What if the equations are crooked, or the numbers are not exact?

The equation $xy = 1$ has the shadow $x \neq 0$. For every $x$ except $0$ there is a suitable $y$. So the shadow of a curve that is given by an equation is no longer given by an equation. It has a hole. And the shadow of the circle $x^2 + y^2 = 1$ is the interval $-1 \leq x \leq 1$. For this one needs an *inequality*, although none was there before.

So with polynomials elimination is no longer innocent. Something new must be allowed to appear. But in return one gets a lot.

:::try common
When do the two equations $y^2 + ay + b = 0$ and $y^2 + cy + d = 0$ have a common solution? Find a condition in which $y$ does not occur.
+++ A hint
Subtract one from the other. Then $y$ occurs only simply.
+++ Ours
Subtracting gives $(a - c)\,y = d - b$.

If $a \neq c$, then $y = \frac{d - b}{a - c}$, and this must satisfy the first equation. Multiplied by $(a-c)^2$ this is
$$(d - b)^2 + a(d - b)(a - c) + b(a - c)^2 = 0 .$$
Conversely, if this holds, this $y$ satisfies the first equation, and by the subtraction the second one too.

If $a = c$, one needs $b = d$, and then the equations are the same. In this case the condition also says $(d - b)^2 = 0$. The two equations then have the same solutions, among the complex numbers there is always one. So over the *complex* numbers the one condition is right in all cases. Over the real numbers it can deceive: $y^2 + 1 = 0$ and $y^2 + 1 = 0$ satisfy it, and there is no real solution at all.
:::

:::try hiddentime
A point is at the place $x = t^2$, $y = t^3 - t$ at the time $t$. Eliminate the time.
+++ A hint
Write $y = t\,(t^2 - 1)$.
+++ Ours
We have $y = t(x - 1)$. So $y^2 = t^2(x-1)^2 = x(x-1)^2$. Every point of the path satisfies this equation.

Conversely let $y^2 = x(x-1)^2$ with real $x, y$. If $x \neq 1$, put $t = \frac y{x-1}$. Then $t^2 = x$ and $t^3 - t = t(x - 1) = y$. If $x = 1$, then $y = 0$, and this point belongs to $t = 1$ and to $t = -1$. So the equation describes exactly the path. The point $(1, 0)$ is visited twice, and there the curve crosses itself.
:::

:::try rootsum
Find an equation with whole coefficients that $x = \sqrt2 + \sqrt[3]3$ satisfies.
+++ A hint
There is an unknown $y$ with $y^2 = 2$ and $(x - y)^3 = 3$. Eliminate it.
+++ Ours
Multiply out: $x^3 - 3x^2y + 3xy^2 - y^3 = 3$. Replace $y^2$ by $2$, so $y^3$ becomes $2y$:
$$x^3 + 6x - 3 = (3x^2 + 2)\,y .$$
Now $y$ occurs only simply. Square both sides, and $y$ is gone:
$$(x^3 + 6x - 3)^2 = 2\,(3x^2 + 2)^2 .$$
In the same way one finds an equation for the sum and the product of any two numbers that satisfy equations with whole coefficients. One need not know the numbers. One eliminates them.
:::

:::try forevery
For which real numbers $p, q$ is $x^2 + px + q \geq 0$ for *every* real $x$? And for which is there an $x$ with $x > 0$ and $x^2 + px + q = 0$? The answers may contain only $p$ and $q$.
+++ A hint
$x^2 + px + q = \left(x + \frac p2\right)^2 + q - \frac{p^2}4$.
+++ Ours
The smallest value is $q - \frac{p^2}4$, at $x = -\frac p2$. So the first is true exactly for $p^2 \leq 4q$.

*A positive solution.* If $q < 0$, the value at $x = 0$ is negative and for large $x$ positive, so there is a positive solution. If $q = 0$, the solutions are $0$ and $-p$, so one needs $p < 0$. If $q > 0$, one needs real solutions, $p^2 \geq 4q$. Their product $q$ is positive, so they have the same sign, and their sum is $-p$. So one needs $p < 0$. Altogether:
$$q < 0 \quad\text{or}\quad \bigl(p < 0 \text{ and } p^2 \geq 4q\bigr) .$$
:::

Can one eliminate *always*? Alfred Tarski proved that one can.

:::law Every shadow can be described
Take a finite description of real numbers by polynomial equations and inequalities with whole coefficients, joined by "and", "or" and "not". If one demands "there is a real number $y$ for which it is true", one can find a description of the same kind without $y$.
:::

So a machine can decide every question of school geometry. For a question about points and distances is a sentence about real numbers with "for every" and "there is", and one can [eliminate one after the other](A:logic.real.elimination). It is more a theorem for the mind than for the machine, because the number of steps grows terribly. And it depends on the real numbers. With *whole* numbers the same is impossible. There every list that a machine can print, however wild, is [the shadow of a single polynomial equation](A:logic.diagonal.mrdp), and no machine can decide every such sentence.

## Almost zero

There is another trap, and one falls into it with the simplest equations.

:::piece round
:::

*A machine calculates with only a few digits.* It rounds each result. The two equations have nearly the solution $x = 1$, $y = 1$. Let the machine remove $x$ with the help of the first equation, and look at what it finds. Then let it use the second one.

:::try smallpivot
What happens with three digits and the first equation? Why does it help to take the second one, although both ways are the same according to the law about the one end?
+++ Ours
To remove $x$ from the second equation one takes away $10000$ times the first. In front of $y$ there arises $1 - 10000 = -9999$, and on the right side $2 - 10000 = -9998$. With three digits both become $-10000$. So $y = 1$. The information that there was a $1$ and a $2$ in the second equation is lost. From $0.0001\,x + y = 1$ then follows $x = 0$, and this is totally wrong.

If one uses the second equation, one takes away $0.0001$ times it from the first. That changes $1$ into $0.9999$ and $1$ into $0.9998$. With three digits both are $1$. So $y = 1$, and from $x + y = 2$ follows $x = 1$. The error is as small as the rounding.

The law about the one end holds for exact numbers. Here one divided by a number that is almost zero, and thereby a small error has become a large one.
:::

So the question "is this number zero?", which was so simple in our plan, is the most delicate one of all. For exact numbers it has an answer. For measured ones it has none, and a good program chooses the largest number in the column as a pivot, in order not to have to answer it.

# Your turn
@ What would you leave out first?

## Four problems

:::try heron
**The area without the height.** A triangle has the sides $a$, $b$, $c$ and the area $F$. Find an equation between $a, b, c$ and $F$ in which nothing else occurs.
+++ A hint
Put the side $c$ on the $x$-axis, from $(0, 0)$ to $(c, 0)$. The third corner is $(x, y)$. Which three equations are there, and which two unknowns have to go?
+++ Ours
The equations are $x^2 + y^2 = b^2$, $\;(x - c)^2 + y^2 = a^2$ and $4F^2 = c^2y^2$. Subtract the second one from the first: $2cx - c^2 = b^2 - a^2$, so $2cx = b^2 + c^2 - a^2$. Multiply the first by $4c^2$ and put in $2cx$ and $4c^2y^2 = 16F^2$:
$$16F^2 = 4b^2c^2 - (b^2 + c^2 - a^2)^2 .$$
The right side is a difference of two squares, twice over:
$$16F^2 = (a+b+c)(-a+b+c)(a-b+c)(a+b-c) .$$
This is the formula of Heron.
:::

:::try waiting
**Waiting for a pattern.** A fair coin is tossed until heads has come twice in a row. How many tosses does one need on average? And how many until heads has come and directly after it tails?
+++ A hint
Let $E$ be the average number from the beginning, and $H$ the average number of further tosses if the last toss was heads and one is not finished. (You may use that both are finite.) Leave out the town $H$.
+++ Ours
*Twice heads.* After one toss one is with probability $\frac12$ in the town $H$ and otherwise at the beginning. So $E = 1 + \frac12H + \frac12E$. From $H$ one is finished or back at the beginning: $H = 1 + \frac12E$. Leave out $H$: $E = \frac32 + \frac34E$, so $E = 6$.

*Heads, then tails.* Again $E = 1 + \frac12H + \frac12E$. But now, if tails does not come in $H$, heads has come, and one is still in $H$: $H = 1 + \frac12H$. So $H = 2$, and $E = 4$.

Both patterns have the same probability of $\frac14$ in any two tosses. But whoever waits for heads twice is thrown back to the beginning by a failure, and the other one is not.
:::

:::try othersize
**The other size.** Let $A$ be a table with $m$ rows and $n$ columns and $B$ one with $n$ rows and $m$ columns, $m, n \geq 1$. So $AB$ has $m$ rows and $BA$ has $n$. Suppose that $1 - AB$ has an inverse $C$. Show that $1 - BA$ has one too, and find it.
+++ A hint
Consider the two equations $x - Ay = u$ and $y - Bx = v$, where $x, u$ have $m$ entries and $y, v$ have $n$. Leave out $y$, or leave out $x$.
+++ Another hint
To solve $(1 - BA)\,y = v$, put $x = Ay$.
+++ Ours
We look for $y$ with $y - BAy = v$. Put $x = Ay$. Then $y = v + Bx$, and leaving out $y$ gives $x = Av + ABx$, that is $(1 - AB)\,x = Av$ and $x = CAv$. So $y = v + BCAv$. Therefore the inverse should be $1 + BCA$.

Check it, using $C - ABC = 1$ and $C - CAB = 1$:
$$\begin{aligned} (1 - BA)(1 + BCA) &= 1 - BA + B(C - ABC)A\\ &= 1 - BA + BA = 1, \end{aligned}$$
and in the same way for the other order. So a question about a table with a million rows can be the same as one about a table with three.
:::

:::try rooks
**Rooks.** In a square table with an inverse one may add a multiple of a row to a row *further down*, and a multiple of a column to a column *further to the right*. Nothing else is allowed. Show that one can always reach a table with exactly one number other than $0$ in each row and in each column. And show that the *places* of these numbers do not depend on how one has done it.
+++ A hint
Begin with the first row. Which number in it can be used?
+++ Another hint
For the second part consider the corner that consists of the first $i$ rows and the first $j$ columns, and the number of independent rows in it.
+++ Ours
*Reaching it.* The first row is not zero, as the table has an inverse. Take the first number in it that is not $0$, in the column $j$. With this column clear the first row to the right of it, and with the first row the column $j$ below it. Then the row $1$ and the column $j$ contain only this one number. Go to the second row. It is not zero, for the table still has an inverse, and it has a $0$ in the column $j$. Take the first number in it that is not $0$, and clear to the right and below. This does not spoil anything that has been finished, because the first row has a $0$ in the new column, and the second row has a $0$ in the old one. Go on like this. At the end each row has exactly one number other than $0$, and they stand in different columns.

*The places.* Let $r(i, j)$ be the number of independent rows in the corner of the first $i$ rows and $j$ columns. If one adds a row to a lower one, then in this corner either a row of the corner is changed by another row of the corner, or the corner does not change at all. For columns it is the same. So $r(i, j)$ never changes. In the final table $r(i, j)$ is the number of the entries other than $0$ in the corner. So there is one at the place $(i, j)$ exactly if $r(i,j) - r(i-1,j) - r(i,j-1) + r(i-1,j-1) = 1$, where $r$ with a $0$ counts as $0$. This depends only on the first table.
:::

So each invertible table has a hidden pattern of rooks, none of which can take another. One can find it only by calculating, but it was there from the beginning.

## Still open

**How fast can it be done?** Elimination needs about $n^3$ steps for $n$ unknowns. For a long time everybody thought that one could not do it with essentially fewer. In 1969 Volker Strassen showed that one can, with about $n^{2.81}$, since multiplying tables is not harder than eliminating, and not easier. Since then the exponent has become smaller and smaller. In 2024 it was $2.3714$. In October 2026 OpenAI published a proof for $\frac94$. Less than $2$ is impossible, because one has to look at all $n^2$ numbers. Whether one comes as close to $2$ as one likes, nobody knows.

**Splitting numbers.** Elimination finds the square if one has enough suitable remainders. But to get these takes long. Is there a method on ordinary computers for splitting a number with $n$ digits whose time grows only like a power of $n$? Nobody has found one, and nobody has proved that there is none.

:::answer 3
**What does elimination decide?** Answer for the last time. Say why nothing is lost, what one can read at the end, and in which worlds one can leave out something and in which one cannot.
:::

:::ours
**Our answer.** Elimination decides whether there is something, without looking for it. In each step one unknown disappears, and what it knew about the others is written down before. As one can go back from every step, there is a solution at the end exactly if there was one at the beginning. And the end is so simple that one sees it. Either there stands $0 = 1$, or one can go back and find a solution.

What is left at the end does not depend on the one who calculates. It belongs to the table. But the work depends very much on the order: whoever goes leaves behind lines between all neighbours, and a bad beginning can fill everything. And with rounded numbers a bad pivot can spoil the result.

The same rule, "directly, or by way of the one who goes", solves equations, finds shortest ways, counts words and calculates waiting times. With inequalities one compares each lower bound with each upper bound, and then one can decide every sentence with "for every" and "there is" about linear inequalities. With polynomials and real numbers this works too, but the shadows have holes and edges, and one has to allow inequalities. With whole numbers there is no method that decides all such sentences. So what elimination can decide depends on the numbers in which one looks for the solution.
:::

:::found
- How one chooses numbers whose product is a square, and how one splits $1649$ in this way
- Why the final form of a table is always the same, and where its pivots stand
- Why with $n + k$ random drops one nearly always has the whole film, no matter how long it is
- That the order decides how much work there is, when no new line arises, and that a loop gives the same number in every order
- How inequalities are eliminated, and that a system without a solution contradicts itself in a sum
- One rule for equations, shortest ways, timetables, words and waiting times
- Why a number that is almost zero is a bad pivot
- That $1 - AB$ has an inverse exactly if $1 - BA$ has one
:::
