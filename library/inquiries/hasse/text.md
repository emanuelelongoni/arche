title: Nobody objects
question: When does an equation of degree two have a rational solution?
design: hasse
needs: fractions; whole numbers, primes, greatest common divisor; remainders modulo a number, and that one may divide modulo a prime; half of the remainders other than zero modulo an odd prime are squares; the fifth chapter needs perpendicular directions in space and the cross product; the law of quadratic reciprocity is used in the fourth and the seventh chapter
colour: #5e2129
form: chapters

# Panes of glass
@ Which two numbers go together?

A glazier sells square panes of every whole size: one foot by one foot, two by two, three by three, and so on. Somebody buys two equal panes and seven equal panes, and says: "Together they cover exactly as much as a single large one." Is that possible?

It is easy. Two panes with the side $1$ and seven panes with the side $1$ cover $9$, and this is a pane with the side $3$. Now try it with *three* equal panes and *five* equal panes. Let $x$ be the side of the three, $y$ the side of the five, and $z$ the side of the large one. So we look for whole numbers with
$$z^2 = 3x^2 + 5y^2 .$$
One of the numbers $x$ and $y$ may be $0$, but not all three.

:::try threefive
Look for a solution for a while. Then show that there is none.
+++ A hint
What remainders can a square leave on division by $3$?
+++ Another hint
If there is a solution, there is one in which $x$, $y$ and $z$ have no common factor.
+++ Ours
Take a solution without a common factor. Modulo $3$ it says $z^2 \equiv 2y^2$. A square leaves $0$ or $1$ on division by $3$, so $2y^2$ leaves $0$ or $2$. Both sides agree only if $3$ divides $y$ and $z$. Then $9$ divides $z^2 - 5y^2 = 3x^2$, so $3$ divides $x$ too. That is a common factor, against what we have chosen.
:::

We say that $a$ and $b$ *go together* if there are whole numbers $x, y, z$, not all $0$, with $z^2 = ax^2 + by^2$. So $2$ and $7$ go together, and $3$ and $5$ do not.

:::piece table
:::

*Choose $a$ and $b$.* A cell is filled if the two numbers go together, and the line below the sliders shows a solution with small numbers. Look at the table for a while. Is there a pattern?

:::try rules
Explain three things that one sees. The table is the same if rows and columns are exchanged. The rows of $1$, $4$ and $9$ are full. The rows of $2$ and $8$ are the same.
+++ Ours
In $z^2 = ax^2 + by^2$ one can exchange $a$ with $b$ and $x$ with $y$.

If $a = m^2$, then $x = 1$, $y = 0$, $z = m$ is a solution for every $b$.

From $z^2 = 8x^2 + by^2 = 2(2x)^2 + by^2$ one gets a solution for $2$. In the other direction let $z^2 = 2x^2 + by^2$. Double all three numbers: $(2z)^2 = 8x^2 + b(2y)^2$. So a square factor in $a$ or $b$ makes no difference.
:::

There is a rule that one does not see so easily. In the row of $2$ the cells $2$, $7$ and $14$ are filled. In the row of $6$ it is $3$, $10$, and, beyond the edge, $30$. In the row of $3$ it is $6$, $13$, and $78$.

:::law Two yeses make a yes
Let $a$ and $b$ go together, and let $a$ and $c$ go together. Then $a$ and $bc$ go together. If $a$ and $b$ go together and $a$ and $c$ do not, then $a$ and $bc$ do not.
:::

:::try product
Prove it. Write the two equations as $z^2 - ax^2 = by^2$ and $w^2 - au^2 = cv^2$, and multiply.
+++ A hint
The product $(z^2 - ax^2)(w^2 - au^2)$ has the form $(\dots)^2 - a(\dots)^2$ again. What do you get from $(z + x\sqrt a)(w + u\sqrt a)$?
+++ Another hint
For the second sentence multiply $b$ by $bc$.
+++ Ours
If $a$ is a square, it goes together with everything, and nothing is left to prove. Let $a$ be no square. Then $\sqrt a$ is irrational, so $y \ne 0$ and $v \neq 0$, for otherwise $z^2 = ax^2$ with numbers that are not both $0$. Multiplying out gives
$$(z^2 - ax^2)(w^2 - au^2) = (zw + axu)^2 - a(zu + xw)^2 .$$
So $(zw + axu)^2 = a(zu + xw)^2 + bc(yv)^2$, and $yv \neq 0$. This is a solution for $a$ and $bc$.

Now let $a$ go together with $b$, and suppose that it goes together with $bc$. Then also with $b \cdot bc = b^2c$, and so with $c$, as a square factor makes no difference.
:::

Yes times yes is yes, and yes times no is no. That is how signs behave. If $a$ goes together with $b$, write $+1$, and otherwise $-1$. Only one thing is missing.

:::try nono
Are two noes a yes? In the row of $3$ the cells $5$ and $2$ are empty. What about $10$? And in the row of $2$ the cells $3$ and $5$ are empty. What about $15$? Look for a row in which two noes do give a yes.
+++ Ours
No, $3$ and $10$ do not go together, and neither do $2$ and $15$. In the row of $2$ the cells $3$ and $6$ are empty, and $18$ is $2 \cdot 9$, which goes together with $2$ like $2$ itself. So there two noes make a yes.
:::

Sometimes they do, and sometimes not. So there seem to be different *kinds* of no. When are two noes of the same kind?

:::answer 0
A first answer, however rough. **When does an equation of degree two have a rational solution?** For $3$ and $5$ there was a reason why not. Could it be that there is always such a reason, if there is no solution?
:::

:::found
- $a$ and $b$ go together if $z^2 = ax^2 + by^2$ has a solution in whole numbers other than three zeros
- In each row yes times yes is yes, and yes times no is no
- There are noes of different kinds
:::

# How a prime says no
@ Who can object, and for what reason?

The prime $3$ has forbidden the equation $z^2 = 3x^2 + 5y^2$. Let us say that it *objects*. To be exact: a prime $p$ objects to an equation if there is a power $p^e$ such that $p^e$ divides the difference of both sides only when $p$ divides $x$, $y$ and $z$. Then there is no solution, since one could divide a solution by $p$ again and again. There is one more who can object: the *size*. For $z^2 = -3x^2 - 5y^2$ one need not ask any prime.

To treat all three numbers alike, write
$$ax^2 + by^2 = cz^2 ,$$
with $a$ panes, $b$ panes and $c$ panes, all positive.

:::try tidy
Show that one may assume that $a$, $b$ and $c$ contain no prime twice, and that no two of them have a common factor. Bring $z^2 = 6x^2 + 10y^2$ into this form.
+++ A hint
If $p$ divides $a$ and $b$, what follows for $cz^2$?
+++ Ours
A square factor can be moved into $x$, $y$ or $z$, as with $8$ and $2$. If a prime divides all three numbers, cancel it. If $p$ divides $a$ and $b$, but not $c$, then it divides $z$. With $a = pa^\prime$, $b = pb^\prime$ and $z = pz^\prime$ one gets $a^\prime x^2 + b^\prime y^2 = pc\,z^{\prime2}$. The product of the three numbers has become smaller by the factor $p$, so this ends at some time. In each step solutions become solutions, in both directions, if one allows multiplying them by a number.

For $6$ and $10$ it is $z = 2z^\prime$ and $3x^2 + 5y^2 = 2z^{\prime2}$. One sees the solution $x = y = 1$, $z^\prime = 2$. So $z = 4$, and indeed $16 = 6 + 10$.
:::

Call such a trio *tidy*. To a tidy equation an odd prime $p$ can object in one way only, and only if it divides one of the three numbers.

:::law Where a prime can object
Let $a, b, c$ be a tidy trio and $p$ an odd prime. If $p$ divides $a$, then it objects exactly if $bc$ is not a square modulo $p$. For $b$ and $c$ it is the same with $ac$ and with $-ab$. If $p$ divides none of the three numbers, it does not object.
:::

:::try why
Let $p$ divide $a$. Show that $bc$ is a square modulo $p$ if there is a solution without a common factor.
+++ A hint
Look at the equation modulo $p$, and multiply it by $c$.
+++ Ours
Modulo $p$ the equation is $by^2 \equiv cz^2$, and so $bcy^2 \equiv (cz)^2$. If $p$ does not divide $y$, one can divide by $y$, and $bc \equiv \left(\frac{cz}y\right)^2$ is a square. If $p$ divided $y$, it would divide $cz^2$, and so $z$, as $p$ does not divide $c$. Then $p^2$ would divide $ax^2$. Since $p$ divides $a$ only once, it would divide $x$, and the three numbers would have a common factor.
:::

The argument uses only the remainders modulo $p$ and $p^2$. So it shows that $p$ objects if $bc$ is not a square. That it does not object otherwise is clear modulo $p$: if $bc \equiv m^2$, then $y = c$ and $z = m$ satisfy $by^2 \equiv cz^2$. From there one can climb to $p^2$, $p^3$ and so on, as [a simple root can be improved digit by digit](A:nt.padic.simple-root).

And if $p$ divides none of the numbers? Then there is a pretty reason for its silence. It has nothing to do with the special numbers.

:::try count
Let $p$ be an odd prime that divides none of $a$, $b$, $c$. Show that there are $x$ and $y$ with $ax^2 + by^2 \equiv c$ modulo $p$.
+++ A hint
How many different remainders has $ax^2$, and how many has $c - by^2$?
+++ Ours
Besides $0$ there are $\frac{p - 1}2$ squares modulo $p$. So $ax^2$ takes $\frac{p + 1}2$ different remainders, and $c - by^2$ takes just as many. Together that is $p + 1$, more than there are remainders. So one of them occurs in both lists. Then $ax^2 \equiv c - by^2$.
:::

With $z = 1$ this is a solution modulo $p$, and $x$ or $y$ is not $0$. So again one can climb to all powers of $p$.

So for a given equation only the primes in $a$, $b$ and $c$ have to be asked, the prime $2$, and the size. Each answer is a question about a square modulo a prime. This is where signs come from.

:::piece squares
:::

*Choose a prime and a factor.* Above are the remainders, and the filled ones are squares. Below each of them is multiplied by the factor.

:::try cosets
What does the piece show? Show: modulo an odd prime the product of two remainders that are *not* squares is a square.
+++ A hint
Multiply all squares by a fixed remainder $m$ that is not a square. What kind of remainders come out, and how many?
+++ Ours
If $m$ is a square, squares go to squares. If $m$ is not a square, then $ms^2$ is never a square for $s \neq 0$, since otherwise $m$ would be one. The $\frac{p - 1}2$ squares have different products, and there are just $\frac{p - 1}2$ remainders that are no squares. So these are all used up by the squares. So the others have to go to squares.
:::

Here two noes do make a yes. Fix $a$, and let $p$ be an odd prime that does not divide $a$. If $a$ is not a square modulo $p$, then $p$ objects to $z^2 = ax^2 + by^2$ exactly if it occurs in $b$ an odd number of times. If $p$ objects to $b$ and to $c$, then it is in $bc$ an even number of times, and it does not object. So for a *single* prime the rule of signs holds completely. Two noes were not always a yes in the table because $2$ and $3$ fail to go together for one reason, and $2$ and $5$ for another.

:::try kinds
Who objects to $2$ and $3$, and who to $2$ and $5$? Who objects to $2$ and $15$? Leave the prime $2$ out.
+++ Ours
To $2$ and $3$ the prime $3$ objects, since $2$ is not a square modulo $3$. To $2$ and $5$ the prime $5$ objects, since modulo $5$ only $1$ and $4$ are squares. To $2$ and $15$ both object.
:::

:::read R:dev.nt.quadratic.formulas.every-second-number | When does such an equation fail at a prime?
There the signs are calculated for all primes, with $2$ included, and the rule of products is proved for each of them.
:::

:::found
- A prime objects if some power of it forbids all solutions without a common factor
- After tidying up only the primes in the three numbers, the prime $2$ and the size can object
- For a single prime two noes make a yes, as with signs
:::

# Two in one drawer
@ If nobody objects, is there a solution?

Let $a, b, c$ be a tidy trio of positive numbers, and suppose that no odd prime objects. We know then that there are solutions modulo every odd prime, and modulo every power of it. They need not fit together. For one prime it is this $x$, for another prime it is that one. Nothing so far has produced a single solution in whole numbers.

And there is always one. It can be had by counting. Take $z^2 = 3x^2 + 13y^2$ as an example. The prime $3$ does not object, as $13$ is a square modulo $3$. The prime $13$ does not, as $3 \equiv 4^2$ modulo $13$.

:::try drawers
Show: if $z \equiv y$ modulo $3$ and $z \equiv 4x$ modulo $13$, then $39$ divides $z^2 - 3x^2 - 13y^2$. Then find two different triples $(x, y, z)$ with $0 \le x \le 3$, $0 \le y \le 1$ and $0 \le z \le 6$ for which $z - y$ leaves the same remainder modulo $3$, and $z - 4x$ the same modulo $13$. Why must there be two?
+++ A hint
How many triples are there? How many pairs of remainders?
+++ Ours
Modulo $3$ the number $z^2 - 3x^2 - 13y^2$ is $z^2 - y^2 \equiv 0$. Modulo $13$ it is $z^2 - 3x^2 \equiv 16x^2 - 3x^2 = 13x^2 \equiv 0$. So $3$ and $13$ divide it, and $39$ does.

There are $4 \cdot 2 \cdot 7 = 56$ triples and only $39$ pairs of remainders. So two triples have to share a pair. For example $(0, 0, 0)$ and $(1, 1, 4)$ do: here $4 - 1 = 3$ and $4 - 4 = 0$. And $4^2 = 3 + 13$.
:::

:::piece boxes
:::

*Open the drawers one after the other.* Each triple of the box lies in the drawer with its two remainders. Two triples in one drawer have a difference, and the piece puts it into the equation.

The differences of two triples in the same drawer satisfy the two conditions, and they are small. So $z^2 - 3x^2 - 13y^2$ is a multiple of $39$ and at the same time small. That leaves hardly anything but $0$.

:::law Nobody objects
Let $a, b, c$ be a tidy trio of positive whole numbers. If no odd prime objects to $ax^2 + by^2 = cz^2$, then there is a solution in whole numbers, not all $0$, with $|z| < 2ab$.
:::

:::try condition
Let $p$ be a prime that divides $abc$. Show that there is *one* condition of the kind "$y \equiv mz$", "$z \equiv mx$" or "$x \equiv my$" modulo $p$ that guarantees that $p$ divides $ax^2 + by^2 - cz^2$. What about $p = 2$?
+++ Ours
Let $p$ divide $a$. If $p$ is odd, it does not object, so $bc \equiv k^2$. Let $m$ be $\frac kb$ modulo $p$. From $y \equiv mz$ follows $by^2 \equiv \frac{k^2}bz^2 \equiv cz^2$. For $b$ and $c$ it is the same. If $p = 2$, then $b$ and $c$ are odd, and $y \equiv z$ is enough.
:::

:::try counting
Take one such condition for each prime in $abc$. Consider all triples of whole numbers with $0 \le x < \sqrt{bc}$, $0 \le y < \sqrt{ac}$ and $0 \le z < \sqrt{ab}$. Show that two of them give a difference $(x, y, z) \ne (0, 0, 0)$ that satisfies all conditions, unless $a = b = c = 1$. What are the possible values of $V = ax^2 + by^2 - cz^2$ for it?
+++ A hint
How many drawers are there? And how many whole numbers $x$ satisfy $0 \le x < \sqrt{bc}$?
+++ Another hint
Each of the three terms in $V$ is smaller than $abc$.
+++ Ours
For each prime $p$ in $abc$ sort the triples by the remainder of $y - mz$, or of $z - mx$, or of $x - my$. Since no prime occurs twice, there are $abc$ drawers in all.

There are at least $\sqrt{bc}$ whole numbers $x$ with $0 \le x < \sqrt{bc}$, and more if the root is not whole. So there are at least $\sqrt{bc}\sqrt{ac}\sqrt{ab} = abc$ triples, and equality would need three whole roots. But $bc$ contains no prime twice, so it is a square only if $b = c = 1$. So there are more triples than drawers, unless $a = b = c = 1$.

For the difference we have $|x| < \sqrt{bc}$, $|y| < \sqrt{ac}$ and $|z| < \sqrt{ab}$. So $ax^2$, $by^2$ and $cz^2$ are all less than $abc$, and $V$ lies between $-abc$ and $2abc$, without the ends. By the conditions $V$ is a multiple of every prime in $abc$, and so of $abc$. So $V = 0$ or $V = abc$.
:::

If $V = 0$, we have a solution. The other case looks like bad luck. But it is rescued by a formula that one can only admire:
$$a(xz + by)^2 + b(yz - ax)^2 = (z^2 + ab)(ax^2 + by^2) .$$

:::try rescue
Check it. Then finish the proof.
+++ A hint
What is $ax^2 + by^2$ if $V = abc$?
+++ Ours
The left side is $ax^2z^2 + 2abxyz + ab^2y^2 + by^2z^2 - 2abxyz + a^2bx^2$. The middle terms cancel, and what remains is $z^2(ax^2 + by^2) + ab(by^2 + ax^2)$. That is the right side.

If $V = abc$, then $ax^2 + by^2 = c(z^2 + ab)$. So the right side is $c(z^2 + ab)^2$. So $(xz + by,\ yz - ax,\ z^2 + ab)$ is a solution, and its last number is not $0$. It is less than $2ab$, since $z^2 < ab$. In the case $V = 0$ we have $|z| < \sqrt{ab} \le 2ab$. And for $a = b = c = 1$ there is the solution $1, 0, 1$, with $z < 2$.
:::

The formula is a relative of the one behind the law "two yeses make a yes". This theorem was found by Adrien-Marie Legendre. In the library it stands [with another proof](A:nt.quadratic.ternary), which goes down step by step to smaller numbers.

Something remarkable has happened. Each prime looks only at its own remainders and knows nothing of the others. None of them has seen a solution. All that they say is: "I have no objection." From this silence the solution follows.

:::try stop
A search for a solution of $z^2 = 46x^2 + 61y^2$ finds nothing. When may it stop, and why? Could you have known the result without a search?
+++ A hint
Ask the prime $23$.
+++ Ours
The numbers are tidy, with $c = 1$. If nobody objected, there would be a solution with $z < 2 \cdot 46 \cdot 61 = 5612$. So if the search has reached this size, it may stop. And without a search: $23$ divides $46$, and $61 \equiv 15$ modulo $23$. The squares modulo $23$ are $1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18$. The number $15$ is not among them. So $23$ objects.
:::

So this question can be answered by a machine in every case, and quickly, if one can take numbers apart into primes.

## How full is the table?

In the table up to $15$ about half of the cells are filled, $112$ of $225$. Up to $100$ it is $3529$ of $10000$, and up to $1000$ it is $209354$ of a million. So the share gets smaller. Does it stop somewhere?

Ask a single odd prime $p$. How often does it object? It certainly does if $p$ is contained exactly once in $a$, and $b$ is not a square modulo $p$. In the long run the first happens for a share of $\frac1p\left(1 - \frac1p\right)$ of all $a$, and the second for a share of $\frac12\left(1 - \frac1p\right)$ of all $b$. The same can happen with $a$ and $b$ exchanged, and never both at once. So $p$ empties at least the share
$$\tfrac1p\left(1 - \tfrac1p\right)^2$$
of the cells. For $p = 3$ this is $\frac4{27}$.

:::law An emptier and emptier table
For every share $\varepsilon > 0$ there is a size $N$ such that in all tables larger than that fewer than $\varepsilon$ of the cells are filled.
:::

:::try empty
Prove it. You may use that [the sum of $\frac1p$ over all primes grows beyond every bound](A:nt.primes.reciprocals).
+++ A hint
Whether $p$ objects for the reason above can be seen from the remainders of $a$ and $b$ modulo $p^2$. What do the remainders modulo $3^2$ know of those modulo $5^2$?
+++ Another hint
The share of cells to which none of finitely many primes objects is at most a product. Compare $1 - t$ with $\frac1{1 + t}$.
+++ Ours
Take the odd primes up to some bound. The remainders modulo their squares are independent of each other, by the [Chinese remainder theorem](A:grp.products.crt-congruences): each combination occurs equally often in a square block whose side is the product of all $p^2$. So in such a block the share of the cells to which none of these primes objects for our reason is the product of the numbers $1 - t_p$, where $t_p = \frac1p\left(1 - \frac1p\right)^2$. A very large table consists of such blocks and a narrow rest, so there the share is as close to this product as we like, or smaller.

Now $1 - t \le \frac1{1 + t}$, and $t_p \ge \frac4{9p}$ for $p \ge 3$. The product of the numbers $1 + t_p$ is at least $1 + \sum t_p$, and so at least $1 + \frac49\sum\frac1p$. This grows beyond every bound if we take more and more primes. So the product of the $1 - t_p$ becomes as small as we like.
:::

Every single prime is mild and objects seldom. But there are many of them, and each has a veto. So a yes is a rare thing in large tables, and still there is no cell that is empty without a reason.

:::answer 1
**When does an equation of degree two have a rational solution?** You have now a complete answer for three unknowns. Say it in your own words. What did the proof *not* ask?
:::

:::found
- If no odd prime objects to a tidy trio of positive numbers, there is a solution
- The proof puts more triples than drawers, and uses that a small multiple of $abc$ is $0$ or $abc$
- It also gives a bound, so that every search can stop
- In larger and larger tables the share of filled cells goes to zero
:::

# Never just one
@ Can a single prime object while all others are content?

In the last proof the prime $2$ was not asked. It had no vote. But it can object. Take $z^2 = 3x^2 + 7y^2$. On division by $4$ this says $z^2 \equiv -x^2 - y^2$, so $x^2 + y^2 + z^2$ is a multiple of $4$. Since squares leave $0$ or $1$, all three numbers are even.

:::try silent
Suppose that no odd prime objects to a tidy trio of positive numbers. Why can $2$ not object either?
+++ Ours
By the last law there is a solution. To an equation that has a solution nobody can object.
:::

That is strange. The odd primes know what $2$ thinks. If all others are content, $2$ is too. So $2$ never objects *alone*. What about the others? Is there an equation to which only $3$ objects?

:::piece objectors
:::

*Choose $a$ and $b$, negative numbers included.* The marks show who objects to $z^2 = ax^2 + by^2$. The sign $\infty$ stands for the size. Collect some examples before you read on, and try to make $3$ the only one.

:::try collect
What do you find?
+++ Ours
To $3$ and $5$ the primes $3$ and $5$ object. To $2$ and $3$ it is $2$ and $3$, to $3$ and $7$ it is $2$ and $7$, to $-1$ and $-1$ it is the size and $2$. To $6$ and $10$ nobody objects, and to $-6$ and $-10$ it is the size and $3$. It is never one alone. The number of those who object is always even.
:::

:::law Objections come in pairs
Let $a$ and $b$ be whole numbers other than $0$. The number of those who object to $z^2 = ax^2 + by^2$, primes and size together, is even.
:::

This is a theorem of [David Hilbert](A:nt.quadratic.product). So whoever asks everybody except one knows what the last one would say. That makes work easier: one never has to ask the prime $2$, whose rules are a little more complicated. And it shows that the objections are not independent of each other. But how can $3$ know what $5$ thinks?

:::try derive
Let $p$ and $q$ be two different odd primes. Who can object to $z^2 = px^2 + qy^2$? Show that $2$ objects exactly if $p$ and $q$ both leave $3$ on division by $4$. What does the law say then about $p$ and $q$?
+++ A hint
If $2$ does not divide the coefficients, look at the equation modulo $4$. When can one find numbers that are not all even?
+++ Another hint
If $p$ leaves $1$ on division by $4$, look at $z^2 - qy^2$ for $y = 0$ and $y = 2$, modulo $8$. Odd squares leave $1$ modulo $8$, and [such numbers are squares modulo every power of $2$](A:nt.padic.squares).
+++ Ours
Only $p$, $q$ and $2$ can object. The size does not, and other primes do not divide the coefficients. The prime $p$ objects if $q$ is not a square modulo $p$, and $q$ objects if $p$ is not a square modulo $q$.

If both leave $3$ on division by $4$, then as above $x^2 + y^2 + z^2$ is divisible by $4$, and all three numbers are even. So $2$ objects. Otherwise let $p$ leave $1$ on division by $4$, so $1$ or $5$ modulo $8$. If it is $1$, then $p$ is a square modulo every power of $2$, and $z$ with $z^2 \equiv p$ is a solution with $x = 1$, $y = 0$. If it is $5$, then $p + 4q \equiv 5 + 4 \equiv 1$ modulo $8$, and $x = 1$, $y = 2$ gives one. So $2$ does not object.

Since the number of objections is even: if one of the primes leaves $1$ on division by $4$, either both $p$ and $q$ object or neither does. So $p$ is a square modulo $q$ exactly if $q$ is one modulo $p$. If both leave $3$, exactly one of the two objects. That is the law of quadratic reciprocity.
:::

So [Gauss's law of reciprocity](A:nt.reciprocity.reciprocity) says just this, for two primes: objections come in pairs. In the other direction the law about pairs follows from reciprocity, together with the rules for $-1$ and $2$. One only needs the rule of signs, because with it every $a$ and $b$ can be taken apart into primes.

There is a part of it that one can have for nothing.

:::try half
Use only the law "Nobody objects" and the calculation modulo $4$. Show that two different primes $p$ and $q$ that both leave $3$ on division by $4$ cannot *both* be squares modulo each other.
+++ Ours
If each were a square modulo the other, no odd prime would object to $z^2 = px^2 + qy^2$. So there would be a solution in whole numbers, not all $0$, and then also one without a common factor. But modulo $4$ all three numbers have to be even.
:::

Here the existence of a solution has been used to prove that something is impossible. A solution is an object that everybody can look at, and so the primes cannot contradict each other about it.

:::try build
Find an equation $z^2 = ax^2 + by^2$ to which exactly $5$ and $7$ object, and one to which exactly the size and $3$ object.
+++ A hint
For the second try $a = -1$ or $a = -3$.
+++ Ours
For $5$ and $7$ take $a = 5$ and $b = 7$: modulo $5$ the number $7 \equiv 2$ is no square, and modulo $7$ neither is $5$. By the law about pairs $2$ has to be silent.

For the size both numbers must be negative. Take $a = -3$ and $b = -1$. Modulo $3$ the number $-1$ is no square, so $3$ objects. By the law $2$ is silent. Another one is $a = -3$, $b = -7$. Here $-3 \equiv 4$ is a square modulo $7$, and $-7 \equiv 2$ is none modulo $3$.
:::

One can show that there is no further law. [For every finite set with an even number of members](A:nt.places.even-sets), chosen from the primes and the size, there is an equation to which exactly these object.

:::found
- The number of objections to $z^2 = ax^2 + by^2$ is always even
- For two primes this is the law of quadratic reciprocity
- So one never has to ask the prime $2$
:::

# Paper in space
@ Which formats fit on the dots?

Ordinary writing paper in most countries has the format $1 : \sqrt2$. Cut it in halves, and the halves have the same format. On dotted paper, where the dots are the points with two whole coordinates, one cannot draw such a rectangle with all its corners on dots.

:::try plane
Why not? For which whole numbers $k \ge 1$ can one draw a rectangle with sides in the ratio $1 : \sqrt k$ on dotted paper?
+++ A hint
A side leads $p$ steps to the right and $q$ steps up. Which directions are perpendicular to it?
+++ Ours
The other side is perpendicular to $(p, q)$, so it is a multiple $t \cdot (-q, p)$. Here $t$ is a fraction, as the corners have whole coordinates. So the ratio of the sides is the fraction $|t|$. If it is $\sqrt k$, then $k$ is a square. And each square occurs.
:::

Now let the dots fill the space, one at each point with three whole coordinates. Then there is more room. The vectors $(1, -1, 0)$ and $(0, 0, 2)$ are perpendicular, and their lengths are $\sqrt2$ and $2$. So here is a sheet of writing paper with its corners on the dots.

:::piece space
:::

*Choose three whole numbers, and turn the picture.* A rectangle appears with its corners on the dots. What has its format to do with the three numbers?

:::try formats
Find the formats $1 : \sqrt3$, $1 : \sqrt5$ and $1 : \sqrt6$ in space. Which $k$ up to $12$ resists?
+++ A hint
The piece makes the format $1 : \sqrt{p^2 + q^2 + r^2}$.
+++ Ours
With $3 = 1 + 1 + 1$, $5 = 4 + 1 + 0$ and $6 = 4 + 1 + 1$ the piece shows them. Of the numbers up to $12$ only $7$ is not a sum of three squares: with $4$ one would need $3 = 1 + 1 + 1$ with only two squares, and without $4$ one gets at most $3$.
:::

What the piece does is simple. Let $u = (p, q, r)$ be any vector with whole coordinates, and let $v$ be one that is perpendicular to it. Then the cross product $w = u \times v$ is perpendicular to both, its coordinates are whole, and its length is the product of the lengths of $u$ and $v$. So the rectangle with the sides $v$ and $w$ has the format $1 : \sqrt{p^2 + q^2 + r^2}$.

:::try backwards
Now let any rectangle with the format $1 : \sqrt k$ and with its corners on the dots be given. Show that $kn^2$ is a sum of three squares for some whole number $n \ge 1$.
+++ A hint
Use the cross product once more.
+++ Ours
Let the sides be $v$ and $w$, perpendicular, with $|w|^2 = k|v|^2$. Then $v \times w$ has whole coordinates, and $|v \times w|^2 = |v|^2|w|^2 = k\left(|v|^2\right)^2$. So $n = |v|^2$ will do.
:::

So the question about paper is a question about an equation of degree two with four unknowns:
$$x^2 + y^2 + z^2 = k\,n^2 .$$
Who objects if $k = 7$?

:::try seven
Show that $2$ objects if $k$ leaves $7$ on division by $8$. Does anybody else object to $x^2 + y^2 + z^2 = 7n^2$?
+++ A hint
Which remainders do squares leave modulo $8$? Distinguish whether $n$ is odd or even.
+++ Ours
Squares leave $0$, $1$ or $4$ modulo $8$. If $n$ is odd, $kn^2$ leaves $7$. But three of the numbers $0, 1, 4$ never add up to $7$ or $15$, as one checks. If $n$ is even, $x^2 + y^2 + z^2$ is divisible by $4$, and then all of $x, y, z$ are even. So there is always a common factor $2$, and $2$ objects.

Nobody else does. The size does not. For an odd prime $p$ there are $x$ and $y$ with $x^2 + y^2 \equiv -1$ modulo $p$, by counting as before. So $x, y, 1, 0$ is a solution modulo $p$, and one can climb from it.
:::

Here is an equation to which one prime objects, all alone. So with four unknowns objections no longer come in pairs.

:::law Paper in space
There is a rectangle with sides in the ratio $1 : \sqrt k$ and with its corners on the dots of space exactly if $k$ is a sum of three squares. These are all whole numbers $k \ge 1$ except those of the form $4^m(8b + 7)$.
:::

:::try finish
Finish the proof. You may use the [theorem of Gauss](A:nt.quadratic.three-squares) that a positive whole number is a sum of three squares exactly if it does not have the form $4^m(8b + 7)$.
+++ Ours
If $k$ is a sum of three squares, the cross product makes the rectangle. For this one needs a vector $v$ perpendicular to $u$, and there always is one: $(q, -p, 0)$, or $(1, 0, 0)$ if $p = q = 0$.

If $k = 4^m(8b + 7)$ and there were such a rectangle, then $kn^2 = (8b + 7)(2^mn)^2$ would be a sum of three squares. But to this equation $2$ objects. So there is none.
:::

Perhaps a fourth direction helps? Let the dots have four whole coordinates.

:::try fourth
Show that the formats in four dimensions are the same as in three. In five dimensions all formats $1 : \sqrt k$ exist.
+++ A hint
For the product of two sums of four squares there is [a formula of Euler](A:nt.squares.euler-four). One of the four terms can be made the scalar product.
+++ Another hint
In five dimensions let $v$ be as simple as possible.
+++ Ours
Let $v$ and $w$ be perpendicular in four dimensions with $|w|^2 = k|v|^2$. Put $a = v$ and $b = (w_1, -w_2, -w_3, -w_4)$ into Euler's formula. The first term is $v_1w_1 + v_2w_2 + v_3w_3 + v_4w_4 = 0$. So $|v|^2|w|^2 = k\left(|v|^2\right)^2$ is a sum of the three other squares. So $k$ is not of the form $4^m(8b + 7)$, as above. And the formats from three dimensions are still there.

In five dimensions let $v = (1, 0, 0, 0, 0)$ and $w = (0, x_1, x_2, x_3, x_4)$ with $x_1^2 + x_2^2 + x_3^2 + x_4^2 = k$. [Every whole number is a sum of four squares.](A:nt.squares.four-squares)
:::

:::answer 2
**When does an equation of degree two have a rational solution?** With four unknowns, who can object? And is silence still enough?
:::

:::found
- A rectangle $1 : \sqrt k$ fits on the dots of space exactly if $k$ is a sum of three squares
- The only one who ever objects is the prime $2$, and it can do so alone
- The fourth direction gives nothing new, and the fifth gives everything
:::

# One more unknown
@ Does it become easier or harder with more unknowns?

With more unknowns there is more freedom to find a solution, and it is harder for a prime to object. At five unknowns something changes completely.

:::law No odd prime forbids five
Let $a_1, \dots, a_5$ be whole numbers, none of them $0$. No odd prime objects to
$$a_1x_1^2 + a_2x_2^2 + a_3x_3^2 + a_4x_4^2 + a_5x_5^2 = 0 .$$
:::

:::try five
Prove it. You may assume that no prime is contained twice in a coefficient.
+++ A hint
Some of the coefficients are divisible by $p$, and some are not. One of the two groups has at least three members.
+++ Another hint
If three coefficients are divisible by $p$, put the other unknowns equal to $0$, and divide by $p$.
+++ Ours
If at least three coefficients are not divisible by $p$, put the other two unknowns equal to $0$. To $ax^2 + by^2 + cz^2 = 0$ with $p$ in none of the coefficients $p$ does not object, as we have counted before (with $-c$ for $c$). If at least three are divisible by $p$, put the others equal to $0$ and divide the equation by $p$. No prime is contained twice, so now three coefficients without $p$ are left, and it is the same.
:::

It is true for $2$ as well, though one has to look more closely. So with five unknowns only the size can object, when all coefficients have the same sign. With four unknowns a prime can still object, but not so easily.

:::try onlythree
Show that $3$ objects to $x^2 + y^2 = 3z^2 + 21w^2$. Show that $7$ does not. So is this an equation to which $3$ objects alone?
+++ A hint
If $3$ divides $x^2 + y^2$, it divides $x$ and $y$. What remains after dividing by $3$?
+++ Ours
Suppose $9$ divides $x^2 + y^2 - 3z^2 - 21w^2$. Then $3$ divides $x^2 + y^2$, and so $x$ and $y$. So $9$ divides $3z^2 + 21w^2$, and $3$ divides $z^2 + 7w^2$, which is $z^2 + w^2$ modulo $3$. So $3$ divides $z$ and $w$ as well, and $3$ objects.

For $7$ put $w = 0$. Then $7$ is in none of the coefficients of $x^2 + y^2 = 3z^2$, and it does not object. For $2$ put $z = 0$ and $w = 1$, and $y = 2$. Then $x^2 \equiv 21 - 4 = 17$, and $17$ leaves $1$ modulo $8$, so it is a square modulo every power of $2$. Other primes do not occur, and the size is content. So $3$ objects alone.
:::

And if nobody objects?

:::law Silence is enough
Let an equation be given in which a sum of terms $a_ix_i^2$ with whole numbers $a_i \neq 0$ is to be $0$, with two or more unknowns. If no prime and not the size object, it has a solution in whole numbers, not all $0$.
:::

This is [the theorem of Hermann Minkowski and Helmut Hasse](A:nt.quadratic.hasse-minkowski). Every equation in which all terms have degree two can be brought into this form, if one completes the squares. For three unknowns we have proved it here, as the prime $2$ did not have to be asked. For four the proof has one more idea. One cuts the equation in the middle.

:::try cut
Let $ax^2 + by^2 = cz^2 + dw^2$ be an equation with four unknowns. Show: if some number $t \neq 0$ has both the forms $ax^2 + by^2$ and $cz^2 + dw^2$, with whole numbers, then there is a solution. Find one in this way for $x^2 + 10y^2 = 3z^2 + 11w^2$.
+++ A hint
Write down some values of both sides, for small numbers.
+++ Ours
The first sentence is clear: the two sides are equal to $t$, and as $t \neq 0$ not all numbers are $0$. On the left one has the values $1, 4, 9, 10, 11, 14, 16, 19, \dots$, and on the right $3, 11, 12, 14, 23, \dots$ So $11 = 1 + 10 = 0 + 11$, and $14 = 4 + 10 = 3 + 11$. This gives $(1, 1, 0, 1)$ and $(2, 1, 1, 1)$.
:::

So an equation with four unknowns becomes two with three: $ax^2 + by^2 = t$ and $cz^2 + dw^2 = t$, in fractions. What is new is that one has to *choose* $t$. Each prime in $2abcd$ has a wish about it. These wishes can be fulfilled by a single number $t$, except that $t$ may have to contain one further prime, which nobody has asked. Could this stranger object? All others are content by the choice of $t$. And objections come in pairs. So the stranger cannot object alone. That is where the law about pairs is needed, and this is why silence is enough with four unknowns.

:::try one
What about one unknown? Show: if a whole number $a \neq 0$ leaves, for every power of every prime, the same remainder as some square, then it is a square.
+++ A hint
Let $p$ be contained in $a$ an odd number of times.
+++ Another hint
Who excludes $a = -m^2$?
+++ Ours
Suppose that $p$ is contained in $a$ exactly $e$ times, with $e$ odd. Let $x^2 \equiv a$ modulo $p^{e+1}$. Then $x^2$ contains $p$ exactly $e$ times as well. But in a square every prime is contained an even number of times. So all exponents are even, and $a = m^2$ or $a = -m^2$.

If $a = -m^2$, take a prime $p$ that leaves $3$ on division by $4$ and does not divide $m$. Then $-m^2$ is not a square modulo $p$, since [$-1$ is none](A:nt.reciprocity.minus-one). There are such primes, because there are infinitely many that leave $3$ on division by $4$.
:::

:::found
- With five unknowns no odd prime can object, and with four one prime can do it alone
- For all equations of this kind silence is enough
- From three unknowns to four one goes by cutting in the middle, and the law about pairs takes care of the one prime that is left over
:::

# An objection that nobody makes
@ Is silence enough for other equations?

Now leave degree two. Here is an equation with one unknown:
$$(x^2 - 2)(x^2 - 17)(x^2 - 34) = 0 .$$
Its solutions are $\pm\sqrt2$, $\pm\sqrt{17}$ and $\pm\sqrt{34}$, and none of them is a fraction.

:::piece every
:::

*Choose a number $n$.* The piece looks for an $x$ for which $n$ divides $(x^2 - 2)(x^2 - 17)(x^2 - 34)$, and says which factor helps.

:::try everyone
Show that every number $n$ has such an $x$.
+++ A hint
It is enough to do it for powers of primes. What did you learn about the product of two remainders that are not squares?
+++ Another hint
Look at $2$ and at $17$ separately.
+++ Ours
Let $p$ be a prime other than $2$ and $17$. If $2$ and $17$ are both no squares modulo $p$, then their product $34$ is one. So one of the three numbers is a square modulo $p$, and not $0$, and it is then one modulo every power of $p$. For $p = 17$ it is $2$, since $6^2 = 36 \equiv 2$. And $17$ leaves $1$ modulo $8$, so it is a square modulo every power of $2$.

For a number $n$ with several primes take for each of them an $x$, and then [one number with all these remainders](A:grp.products.crt-congruences).
:::

So nobody objects, and there is no solution. The size does not object either. The reason is easy to see. Everybody can point to a root, but they point to different ones. Each factor alone is refused by somebody. In the product they hide behind each other.

One would like to say that this is cheating, because the polynomial falls apart. But it happens without factors too. In the 1940s Carl-Erik Lind and Hans Reichardt found the equation
$$2y^2 = x^4 - 17z^4 .$$
[Nobody objects to it.](A:nt.places.quartic) Put $z = 0$ and ask for a square root of $2$: that works for the size, for $17$, and for every prime modulo which $2$ is a square. The others need more care. And yet:

:::try quartic
Show that there are no whole numbers $x, y, z$, not all $0$, with $2y^2 = x^4 - 17z^4$. Begin with a solution in which $x$ and $z$ have no common factor, and $y > 0$. Let $p$ be an odd prime that divides $y$. Is $17$ a square modulo $p$? Is $p$ one modulo $17$?
+++ A hint
Use the law of reciprocity. What follows for $y$ itself, modulo $17$?
+++ Another hint
Modulo $17$ the equation is $2y^2 \equiv x^4$. The fourth powers modulo $17$ are $0, 1, 4, 13, 16$.
+++ Ours
If $p$ divides $x$ and $z$, then $p^4$ divides $2y^2$, so $p^2$ divides $y$, and one can divide $x$ and $z$ by $p$ and $y$ by $p^2$. So we may assume that $x$ and $z$ have no common factor. And $y \neq 0$, since $\sqrt{17}$ is irrational.

Let $p$ be an odd prime in $y$. Then $x^4 \equiv 17z^4$ modulo $p$. If $p$ divided $z$, it would divide $x$. So $17 \equiv \left(\frac{x^2}{z^2}\right)^2$. If $p$ were $17$, then $17$ would divide $x$, so $17^2$ would divide $2y^2 - x^4 = -17z^4$, and $17$ would divide $z$. So $p \neq 17$, and $17$ is a square modulo $p$ and not $0$. As $17$ leaves $1$ on division by $4$, $p$ is then a square modulo $17$. Also $2 \equiv 6^2$ is one. So $y$, as a product of such primes, is a square modulo $17$, say $y \equiv s^2$, and $s \not\equiv 0$.

So $2s^4 \equiv x^4$ modulo $17$, and $2 \equiv \left(\frac xs\right)^4$. But $2$ is not a fourth power modulo $17$.
:::

Who has said no here? Not $17$: taken alone it is quite content, if $y$ is not a square modulo $17$. Not the primes in $y$: each of them says only that it is itself a square modulo $17$. Every single statement can be fulfilled. All together they cannot. It is an objection of the whole assembly that no member has made. The law of reciprocity connects the members, and it works behind the back of the equation.

:::try between
Where exactly would the proof break down if one allowed numbers that are solutions for $17$ only, that is, modulo a high power of $17$?
+++ Ours
There one may take a $y$ that is no square modulo $17$. For example $x = 1$, $z = 0$ and $y$ with $2y^2 \equiv 1$: since $2 \equiv 6^2$, this is $y \equiv \frac16 \equiv 3$, and $3$ is no square modulo $17$. The sentence "$y$ is a product of primes that are squares modulo $17$" needs the whole number $y$ and all its primes. No power of $17$ can see it.
:::

## Coins that are not there

Such hidden objections still surprise people who know a great deal. Take three circles that touch one another, and fill every gap with a further circle that touches its three neighbours, for ever. If one chooses the first circles well, all the curvatures, one over the radius, are whole numbers. They leave only certain remainders on division by $24$. It was believed for some twenty years that apart from this nobody objects: every *large* number with an allowed remainder should occur. In 2023 Summer Haag, Clyde Kertzer, James Rickards and Katherine Stange [found](https://arxiv.org/abs/2307.02749) that this is false. In the picture that begins with the curvatures $-3, 5, 8, 8$ there is no circle whose curvature is a square. No remainder forbids the squares. But if two touching circles have the curvatures $a$ and $b$ without a common factor, the law of reciprocity connects them, and the connection runs through the whole picture from circle to circle.

:::found
- The equation $(x^2 - 2)(x^2 - 17)(x^2 - 34) = 0$ has solutions modulo every number and none among the fractions
- To $2y^2 = x^4 - 17z^4$ nobody objects, and it has no solution
- An objection can lie in the connection between the primes, and then no single one makes it
:::

# Your turn
@ Whom do you ask?

For each of these problems it helps to make a list of those who could object, before one asks anybody.

## Four problems

:::try neighbours
**Two neighbours.** Does $z^2 = 46x^2 + 59y^2$ have a solution in whole numbers, not all $0$? Who objects to $z^2 = 46x^2 + 61y^2$, and who would be the last one, whom you need not ask?
+++ A hint
For the first equation ask $23$ and $59$.
+++ Another hint
$46 \equiv -13$ modulo $59$. Is $46$ a square modulo $59$? Try $x^2 = 46 + 59k$ for small $k$.
+++ Ours
Modulo $23$ we have $59 \equiv 13 \equiv 6^2$. Modulo $59$ we have $46 + 5 \cdot 59 = 341$ and $46 + 6 \cdot 59 = 400 = 20^2$. So neither objects, and there is a solution: $39^2 = 1521 = 46 + 59 \cdot 25$.

For $46$ and $61$ the prime $23$ objects, as we have seen. Further $46 + 15 \cdot 61 = 961 = 31^2$. So $61$ does not object. The size does not either. The number of objections is even, so $2$ must object too.
:::

:::try triangular
**Another paper.** Let the dots form a net of triangles with equal sides, in the plane. Which formats $1 : \sqrt k$ have a rectangle with its corners on these dots?
+++ A hint
Write a dot as $me + nf$, where $e$ and $f$ have the length $1$ and make an angle of $60$ degrees. Find one vector that is perpendicular to $me + nf$.
+++ Ours
Turn the vector $v = me + nf$ by $60$ degrees and by $120$ degrees. The sum of the two results is perpendicular to $v$, has its end on a dot, and is $\sqrt3$ times as long as $v$. Every other dot vector $w$ perpendicular to $v$ is a multiple of it, and the factor is a fraction, since the coordinates $m$ and $n$ are whole. So the ratio of the sides is $\sqrt3\,t$ with a fraction $t$. So $k = 3t^2$, and $k$ is three times a square. All these occur. A square is not among the rectangles on this paper.
:::

:::try sphere
**A sphere with no fractions.** Show that the sphere $x^2 + y^2 + z^2 = 7$ has no point with three rational coordinates. Then show that on the ellipsoid $x^2 + y^2 + 7z^2 = 7$ there are infinitely many.
+++ A hint
For the second one point is easy to see. Lay lines through it.
+++ Ours
With a common denominator $n$ a rational point on the sphere would give $x^2 + y^2 + z^2 = 7n^2$, and to this $2$ objects.

On the ellipsoid lies the point $(0, 0, 1)$. Take the line through it with the direction $(r, s, -1)$, where $r$ and $s$ are fractions: $(tr, ts, 1 - t)$. Put it in: $t^2r^2 + t^2s^2 + 7(1 - t)^2 = 7$, so $t\,(r^2 + s^2 + 7) = 14$ or $t = 0$. So $t = \frac{14}{r^2 + s^2 + 7}$ is a fraction other than $0$, and the point has rational coordinates. Different directions give different points.
:::

:::try row
**A row of the table.** Let $p$ be an odd prime that leaves $1$ on division by $4$. Show that $p$ goes together with a prime $q \neq p$ exactly if $q$ is a square modulo $p$. Which primes $q$ below $30$ are filled in the row of $5$?
+++ A hint
Who can object? For odd $q$ use pairs. For $q = 2$ there are only two who can object.
+++ Ours
To $z^2 = px^2 + qy^2$ only $p$, $q$ and $2$ can object.

Let $q$ be odd. We have seen that $2$ does not object if $p$ leaves $1$ on division by $4$. So $p$ and $q$ object together or not at all. For $q = 2$ only $p$ and $2$ are left, and they too object together or not at all. So in both cases it is enough to ask $p$. And $p$ objects if $q$ is no square modulo $p$. If nobody objects, there is a solution.

Modulo $5$ the squares are $1$ and $4$. So it is $q = 11, 19, 29$. For example $4^2 = 5 + 11$, $8^2 = 9 \cdot 5 + 19$ and $7^2 = 4 \cdot 5 + 29$.
:::

## Still open

- **All circles but these.** In pictures of touching circles some squares, or numbers such as $2n^2$, or fourth powers, are missing because of reciprocity. The four who found this ask whether these are now *all* hidden reasons: are there, apart from them, only finitely many numbers that are missing in each picture? They have calculated all curvatures up to ten thousand million, and for some pictures up to a hundred times as far, and the further missing numbers seem to stop. [Nobody has a proof](https://arxiv.org/abs/2307.02749).
- **Cubes with four unknowns.** For equations such as $ax^3 + by^3 + cz^3 + dw^3 = 0$ silence is not enough. Jean-Louis Colliot-Thélène and Jean-Jacques Sansuc have conjectured that the objections which come from a law like that of reciprocity are the only further ones, for all smooth surfaces of degree three. [This is open](https://arxiv.org/abs/2111.03546).

:::answer 3
Without looking at what you wrote before: **When does an equation of degree two have a rational solution?** And why does the same answer fail for other equations?
:::

:::ours
An equation in which all terms have degree two has a solution in whole numbers, not all $0$, *exactly if nobody objects*. Nobody means: no prime, through the remainders modulo its powers, and not the size. Only finitely many have to be asked, those primes that divide the coefficients, the prime $2$ and the size, and each gives its answer after a short calculation.

One direction is clear, since a solution refutes every objection. The other direction is the surprise. For three unknowns it comes from counting: there are so many small triples that two of them agree for all primes at once, and their difference is so small that it must fit exactly.

Those who can object are not independent. With three unknowns their objections come in pairs, and for two primes this is the law of reciprocity. In degree two this connection helps. It lets one pass from three unknowns to four. In higher degree the same connection can forbid a solution although no single one objects. Then silence is not enough, because the question was never put to all of them together.
:::

:::found
- To decide about an equation of degree two, ask finitely many primes and the size
- A solution follows from silence, by counting
- Objections to equations with three unknowns come in pairs
- Beyond degree two the primes can forbid together what none of them forbids alone
:::
