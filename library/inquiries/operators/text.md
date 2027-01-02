title: How bad can it get?
question: What is a space whose points are maps?
design: operators
needs: linear maps and tables of numbers (matrices), their product; geometric series and convergence; least upper bounds; the integral of a continuous function; polynomials; complex numbers of size one, and roots of unity by name, for one chapter; R:dev.ana.operators.bounded.hairs-breadth; R:dev.ana.operators.dual-norm.stick-in-the-dark; R:dev.ana.operators.exponential.carousel
colour: #7a0f4f
form: chapters

# The worst case
@ How much can a rule spoil?

You measure something once a day, and want to know what it will be tomorrow. The simplest rule says: go on as before. If it was $x_1$ yesterday and $x_2$ today, it will be $2x_2 - x_1$ tomorrow. A finer rule draws a curve through three days. One can go on like this, and through $n$ days there is exactly one curve that belongs to a polynomial of degree less than $n$.

Each measurement may be wrong by a little, by at most $1$, say. By how much is the forecast wrong?

:::piece forecast
:::

*Press the points to push them up or down.* The true values are all $0$ here. So everything you see is error.

:::try enemy
An enemy may choose all errors, each between $-1$ and $1$. How bad can the forecast from two days get? How bad from three days, from four?
+++ A hint
The rules are $2x_2 - x_1$, then $3x_3 - 3x_2 + x_1$, then $4x_4 - 6x_3 + 4x_2 - x_1$.
+++ Ours
The enemy looks at the sign of each factor, and chooses the error $1$ or $-1$ with the same sign. Then nothing cancels, and the sizes of the factors add up: $2 + 1 = 3$, then $3 + 3 + 1 = 7$, then $4 + 6 + 4 + 1 = 15$. More is not possible, since no part can be larger than the size of its factor.

For $n$ days it is $2^n - 1$. From ten days, with errors of one millimetre, the forecast can be wrong by one metre. A curve through *all* points believes every error.
:::

The enemy is not a bad mood. He is a way to ask a question whose answer does not depend on luck. A rule takes a list $x$ of numbers and makes one number or a new list $Tx$ of them, and it is linear: it takes sums to sums and multiples to multiples. Fix how the size $\|x\|$ of a list is measured. Now ask how large $Tx$ can be if $x$ has at most the size $1$.

:::law The norm of a rule
Let $T$ be a linear map between spaces in which sizes are measured. If the sizes $\|Tx\|$ for all $x$ with $\|x\| \le 1$ have a bound, their least upper bound is called the *norm* $\|T\|$. Then $\|Tx\| \le \|T\|\cdot\|x\|$ for all $x$, and no smaller number does this.
:::

:::try rows
A rule is given by a table: the number $y_i$ is the sum of the $a_{ij}x_j$ over all $j$. As the size of a list take its largest entry, without the signs. Find the norm. What if the size of a list is the *sum* of the sizes of its entries?
+++ A hint
For the second question ask what the table does with a list that has a single $1$, and $0$ elsewhere.
+++ Ours
For the largest entry: each $y_i$ is at most the sum of the sizes in the row $i$, and the enemy can reach this for one row that he likes. So the norm is the *largest row sum* of the sizes.

For the sum of the sizes: a list with a single $1$ at the place $j$ goes to the column $j$, so the norm is at least the largest column sum. Every list is made of such lists with factors $x_j$. So the size of $Tx$ is at most the sum of the $|x_j|$, each times the size of its column. This is at most the largest column sum times $\|x\|$. So the norm is the *largest column sum*.
:::

The same table, and two different answers. The norm belongs to the rule *and* to what we are afraid of: one large error, or many small ones.

## Rules as points

Now something happens that is easy to overlook. Two rules $S$ and $T$ of the same kind have a difference, $S - T$, and this is again a rule. Its norm says by how much the two can disagree at worst. So it is a distance. *Each rule has become a point*, near to some rules and far from others. One can add points, multiply them by numbers, and look for the nearest one. [All this is a space with a length again](A:ana.operators.space).

But these points can do something that the points of the plane cannot. One can use two rules one after the other.

:::try chain
Show that $\|S + T\| \le \|S\| + \|T\|$ and $\|ST\| \le \|S\|\cdot\|T\|$, where $ST$ means: first $T$, then $S$. Find two rules, not $0$, whose product is $0$.
+++ Ours
For $\|x\| \le 1$ we have $\|Sx + Tx\| \le \|Sx\| + \|Tx\| \le \|S\| + \|T\|$. And $\|S(Tx)\| \le \|S\|\cdot\|Tx\| \le \|S\|\cdot\|T\|$.

Let $T$ keep only the first number of a pair, and $S$ only the second one. Then $ST = 0$. The worst case of $S$ is a list that $T$ never produces. So the norm of a product can be much smaller than the product of the norms.
:::

That one inequality for products is the whole engine of what follows.

Does each linear map have a norm? For lists of finitely many numbers, yes. For functions the slope is a linear rule too, and there the enemy wins without limit: he adds a wave that is low and very steep.

:::read R:dev.ana.operators.bounded.hairs-breadth | Which linear maps are continuous?
Three instruments read a curve that somebody has changed by a hair's breadth. Two of them hardly notice it. Exactly the maps with a norm are continuous.
:::

:::answer 0
A first answer, however rough. **What is a space whose points are maps?**
:::

# Light in a room
@ When does an echo come to an end?

A lamp shines in a room. The walls throw back a part of the light. It falls on other walls, and they throw back a part of the part. How bright is each piece of the wall in the end?

Divide the walls into $n$ pieces. Let $E_i$ be the light that the piece $i$ throws into the room coming directly from the lamp, and $B_i$ all the light that it throws in the end. Of all the light that falls on it, it gives back the share $\rho_i$. And what falls on it is a mean of the lights of the other pieces, weighted by how large they look from here. So

$$B = E + RB, \qquad (RB)_i = \rho_i\sum_jF_{ij}B_j ,$$

where the $F_{ij}$ are not negative, and $\sum_jF_{ij} = 1$ for each $i$.

:::piece room
:::

*Add one reflection after the other. Then make the walls lighter.* Here all walls give back the same share $\rho$. The room is seen from above.

:::try bounces
$B$ stands on both sides. How can one get it? What do the pictures with $0$, $1$, $2$ reflections show? For which walls does it come to an end?
+++ A hint
Put the right side into itself.
+++ Ours
If we replace $B$ on the right side by $E + RB$, we get $B = E + RE + R^2B$, and so on: $B = E + RE + R^2E + \dots$ The term $R^kE$ is the light after $k$ reflections.

The row sums of $R$ are the shares $\rho_i$. So if each piece gives back at most the share $\rho$, then $\|R\| \le \rho$ and $\|R^k\| \le \rho^k$. If $\rho < 1$, the terms become small like those of a geometric series. With $\rho = 0.9$ the light after $50$ reflections is less than one percent of the brightest $E_i$.
:::

:::law The echo
Let $R$ be a linear map of a complete space to itself, with $\|R\| < 1$. Then $1 - R$ can be undone, and
$$(1 - R)^{-1} = 1 + R + R^2 + R^3 + \dots, \qquad \left\|(1 - R)^{-1}\right\| \le \frac1{1 - \|R\|} .$$
:::

Here $1$ is the rule that changes nothing. *Complete* means that [a series converges if the sizes of its terms have a finite sum](A:ana.near.absolute-series). All spaces of finite dimension are complete, and so is the space of the continuous functions on $[0, 1]$ with the largest value as size.

:::try undone
Prove it.
+++ A hint
Let $S_n = 1 + R + \dots + R^n$. What is $(1 - R)S_n$?
+++ Ours
For each $x$ the terms $R^kx$ have at most the sizes $\|R\|^k\,\|x\|$, and these have the sum $\frac{\|x\|}{1 - \|R\|}$. So the series converges to some $Sx$, with $\|Sx\| \le \frac{\|x\|}{1 - \|R\|}$, and $S$ is linear.

We have $(1 - R)S_nx = S_n(1 - R)x = x - R^{n+1}x$. The right side tends to $x$. As $R$ is continuous, $(1 - R)Sx = x$, and also $S(1 - R)x = x$.
:::

It is the oldest formula about series, $\frac1{1 - q} = 1 + q + q^2 + \dots$, with rules in the place of numbers. The proof did not mind. It never exchanged two different rules.

## Round every rule that can be undone

Let $A$ be a rule that can be undone, and let $B$ be another one, not far from it. Is there a way back from $B$, too?

:::try near
Write $B = A\left(1 - A^{-1}(A - B)\right)$. How near must $B$ be, so that the theorem on the echo helps?
+++ Ours
It helps if $\left\|A^{-1}(A - B)\right\| < 1$, and this is so if $\|A - B\| < \frac1{\|A^{-1}\|}$. Then the bracket can be undone, so $B$ can be undone as well.
:::

So round each rule with a way back there is a ball full of rules with a way back. [The rules with a way back form an open set](A:ana.contract.perturbation), and small errors in the table do no harm. How small? The radius $\frac1{\|A^{-1}\|}$ is not only a careful guess.

:::law The nearest rule without a way back
Let $V \ne 0$ be a space of finite dimension with a norm, and let $A: V \to V$ be a linear map that can be undone. The smallest distance from $A$ to a linear map that cannot be undone is $\frac1{\|A^{-1}\|}$.
:::

:::try disaster
Find a map at this distance that takes some $y \ne 0$ to $0$.
+++ A hint
Let $x$ be the vector with $\|x\| = 1$ that $A^{-1}$ makes as long as possible, and $y = A^{-1}x$. Change $A$ as little as possible so that $y$ goes to $0$ and not to $x$. You may use that [there is a linear map $f$ from $V$ to the numbers](A:ana.operators.dual-norm) with $\|f\| = 1$ and $f(y) = \|y\|$.
+++ Ours
In a space of finite dimension there is a longest image, so $\|y\| = \|A^{-1}\|$. Let $Cv = \frac{f(v)}{\|y\|}\,x$. Then $Cy = x$, and $\|C\| = \frac{\|f\|\cdot\|x\|}{\|y\|} = \frac1{\|A^{-1}\|}$. The map $A - C$ takes $y$ to $x - x = 0$. So it cannot be undone, and its distance from $A$ is $\|C\|$. By the last problem no map without a way back is nearer.
:::

If $A^{-1}$ has the norm $1000$, then a change of the table by one thousandth is enough to destroy the way back. Whoever solves equations with a computer wants to know this number.

## Two countries

So the rules with a way back form an open region in the space of rules. What does this region look like? In the plane one can see it. A linear map of the plane multiplies all areas by the same number, and this number gets the sign minus if the map turns left into right. This is its determinant. The map can be undone exactly if its determinant is not $0$.

:::try mirror
Can one get from the rule $1$ to the mirror $(x, y) \mapsto (x, -y)$ by changing the rule continuously, so that on the whole journey it can be undone? What if one wants to get from $1$ to $-1$?
+++ A hint
The determinant is $ad - bc$. How does it change on the journey?
+++ Ours
Not to the mirror. The determinant is a continuous function of the entries. It begins with $1$ and ends with $-1$, so somewhere it is $0$. There the plane is pressed onto a line or a point, and there is no way back.

To $-1$ one can go: turn the plane slowly by $180$ degrees. Each rule on the way is a turning.
:::

So the region consists of at least two countries, and the maps that press the plane flat are the border between them. The border is thin: whatever map of the plane one has, a tiny change gives a map with a way back. For $A + t\cdot1$ has a determinant of the form $t^2 + \dots$, and this is $0$ for two numbers $t$ at most.

With infinitely many dimensions this is no longer so.

:::try shift
Take the bounded lists, with the least upper bound of the $|x_k|$ as size. Let $S(x_1, x_2, \dots) = (0, x_1, x_2, \dots)$ push each list one place to the right. Show that no rule $B$ with $\|B - S\| < 1$ can be undone.
+++ A hint
Let $R$ take away the first entry. Then $RS = 1$. What is $RB$?
+++ Another hint
If $B$ could be undone, what would follow for $R$?
+++ Ours
We have $RB = RS - R(S - B) = 1 - R(S - B)$, and $\|R(S - B)\| \le \|S - B\| < 1$, for $\|R\| = 1$. The space is complete, so by the theorem on the echo $RB$ can be undone.

If $B$ could be undone too, then $R = (RB)B^{-1}$ could be undone. But $R$ takes $(1, 0, 0, \dots)$ to $0$. So it cannot, and neither can $B$.
:::

Pushing to the right loses nothing, and still there is no way back, because no list with a $1$ at the first place is ever reached. And this defect is stable. It has a whole ball round it, and no small repair helps.

## The white wall

:::try white
Back to the room. One straight wall is a perfect mirror for brightness: it gives back all the light, $\rho_i = 1$. All other pieces give back at most the share $\rho < 1$. Then $\|R\|$ may be $1$, and the theorem does not help. Does the light still come to an end?
+++ A hint
From a piece of a straight wall one does not see the other pieces of the same wall.
+++ Ours
Yes. The light that a piece of the white wall gives back comes from a piece that is not on this wall. So of two reflections one after the other at least one has a share of at most $\rho$. So $\|R^2\| \le \rho$, and $\|R^{2k}\| \le \rho^k$. The sizes of the terms have a finite sum again, and the proof goes through.
:::

The norm of $R$ said "perhaps not", and the norm of $R^2$ said "yes". So one should look at the powers.

# The hundredth time
@ How large does a rule become when it is repeated?

Take a function on the interval $[0, 1]$, and let $Jf$ be its running total,
$$(Jf)(t) = \int_0^tf(s)\,ds .$$
As size take the largest value, without the sign. If $|f| \le 1$ everywhere, then $|Jf| \le 1$, and for $f = 1$ the value at $t = 1$ is $1$. So $\|J\| = 1$. What about $J^2$, $J^3$, and $J^{100}$?

:::try factorial
Find the norm of $J^n$.
+++ A hint
What becomes of the function $1$?
+++ Ours
The function $1$ becomes $t$, then $\frac{t^2}2$, then $\frac{t^3}{3!}$, and after $n$ steps $\frac{t^n}{n!}$. At $t = 1$ this is $\frac1{n!}$. If $-1 \le f \le 1$, the running totals of $f$ stay between those of $-1$ and $1$. So nothing is worse than the function $1$, and $\|J^n\| = \frac1{n!}$.
:::

So a hundred running totals one after the other make everything unbelievably small, though each single one can leave the size as it is. For the equation $f = g + cJf$ this means: *for every* continuous $g$ and every number $c$, however large, there is exactly one solution. The echo $g + cJg + c^2J^2g + \dots$ has terms of the size $\frac{|c|^n}{n!}\,\|g\|$ at most. This is why growth at a fixed rate can always be calculated in advance.

:::read R:dev.ana.operators.exponential.carousel | What is e to the power of a rule?
The same series with a rule in the place of $c$. It solves equations of motion, and it is careful about the order of factors.
:::

## The long rate

A rule may also begin badly. Let $T(x, y) = \left(4y, \frac x{16}\right)$, with the larger entry as size. Then $\|T\| = 4$. But $T^2(x, y) = \left(\frac x4, \frac y4\right)$. After a hundred steps everything is $4^{50}$ times as small. The norm sees only the next step. To see far ahead we ask for the factor *per step*, $\sqrt[n]{\|T^n\|}$.

:::law The long rate
Let $T$ be a linear map of a space to itself that has a norm. The numbers $\sqrt[n]{\|T^n\|}$ converge, and their limit $r(T)$ is their greatest lower bound.
:::

:::try fekete
Prove it. One good power is enough for all later ones.
+++ A hint
Let $\sqrt[m]{\|T^m\|} < s$ for one $m$. Write a large $n$ as $qm + k$ with $0 \le k < m$.
+++ Ours
Let $g$ be the greatest lower bound, and $s > g$. There is an $m$ with $\|T^m\| < s^m$. For $n = qm + k$ with $0 \le k < m$ we have
$$\|T^n\| \le \|T^m\|^q\,\|T^k\| \le s^{qm}\,\|T^k\| \le C\,s^n ,$$
where $C$ is the largest of the numbers $\|T^k\|\,s^{-k}$ with $0 \le k < m$. So $\sqrt[n]{\|T^n\|} \le \sqrt[n]C\,s$, and for large $n$ this is below every number that is larger than $s$ (if $C = 0$, it is $0$). And it is never below $g$. As $s$ was any number above $g$, the limit is $g$.
:::

If $r(T) < 1$, the powers of $T$ go to $0$ like those of a number, and the echo $1 + T + T^2 + \dots$ converges. For the running total the long rate is $0$. And for a table of numbers? If $Tv = \lambda v$ with $v \ne 0$, then $T^nv = \lambda^nv$, so $r(T) \ge |\lambda|$. [The long rate is the largest $|\lambda|$](A:ana.banach-algebras.spectrum), if one allows complex numbers. Here the size and the algebra of a rule meet.

## Two machines that settle

A heating has two settings, and a computer switches between them. With each setting alone, every disturbance dies out. Then surely it does so under any switching?

:::piece switching
:::

*Press A and B in any order.* The point shows the disturbance. With A alone it goes to $0$, and with B alone too.

Here $A(x, y) = \left(\frac x2 + 2y, \frac y2\right)$ and $B(x, y) = \left(\frac x2, 2x + \frac y2\right)$.

:::try switch
Show that $A^n \to 0$ and $B^n \to 0$. Then find an order that drives the point away from $0$ without limit.
+++ A hint
$A$ is half of the rule $(x, y) \mapsto (x + 4y, y)$. What is its $n$th power?
+++ Ours
We get $A^n(x, y) = 2^{-n}(x + 4ny, y)$, and $n2^{-n} \to 0$. For $B$ exchange the coordinates.

In turn they are bad. First $B$, then $A$ gives $AB(x, y) = \left(\frac{17}4x + y, x + \frac y4\right)$. If $x > 0$ and $y \ge 0$, the first coordinate becomes more than $4$ times as large, and the second one stays positive.
:::

Each rule turns the disturbance into the direction in which the other one is weak. This happens in earnest, when the control of an engine or an aeroplane switches between modes.

:::try worst
How fast can it grow at worst? Measure the size of a point by its distance from the origin, $\sqrt{x^2 + y^2}$. Show that no order of $n$ switches is faster than $q^n$ with $q = \|A\| = \|B\| = 2.118\dots$, and that switching in turn reaches this rate.
+++ A hint
The table of $B$ is that of $A$ with rows and columns exchanged. So $Au\cdot v = u\cdot Bv$ for all $u$ and $v$. What does this say about $|Bv|^2$?
+++ Ours
Each product of $n$ of them has at most the norm $q^n$.

Now $|Bv|^2 = Bv\cdot Bv = v\cdot ABv$. The table of $AB$ is symmetric and in two perpendicular directions it only multiplies, by $\lambda = 4.486\dots$ and by $0.013\dots$, the solutions of $\lambda^2 - \frac92\lambda + \frac1{16} = 0$. So $|Bv|^2$ is at most $\lambda|v|^2$, and equal to it for the direction $v$ with $ABv = \lambda v$. So $q^2 = \lambda$. And $(AB)^nv = \lambda^nv = q^{2n}v$. So $2n$ switches in turn make this $v$ exactly $q^{2n}$ times as long.
:::

Here everything came out neatly. In general it does not. Give me two tables with fractions as entries. Do all products, in all orders, stay below a common bound? Vincent Blondel and John Tsitsiklis showed in 2000 that [no computer program can answer this for all pairs](https://en.wikipedia.org/wiki/Joint_spectral_radius). One rule is an open book, and two rules can hide anything.

:::answer 1
**What is a space whose points are maps?** One can add its points, measure them, and multiply them. What has the multiplication added?
:::

# An equation without a solution
@ Which two rules cannot both have a norm?

In 1925 physicists found that in the world of atoms the place $Q$ and the momentum $P$ of a particle behave like rules that cannot be exchanged. Up to a factor, their law is
$$PQ - QP = 1 .$$
Can we find two such rules?

:::try slope
Look for them among the rules that act on polynomials $f(x)$. Then show that no two tables with $n$ rows and $n$ columns do it.
+++ A hint
What does the slope do with $x\cdot f(x)$? For the tables, add up the diagonal of $PQ$ and that of $QP$.
+++ Ours
Let $Pf = f'$ be the slope, and $(Qf)(x) = x\,f(x)$. Then $PQf = (xf)' = f + xf'$ and $QPf = xf'$. The difference is $f$.

For tables the sum of the diagonal of $PQ$ is the sum of all $p_{ij}q_{ji}$, and for $QP$ it is the sum of all $q_{ji}p_{ij}$, the same. So the diagonal of $PQ - QP$ has the sum $0$, while for the rule $1$ it is $n$.
:::

One may still try to come close. Take the rules slope and multiplication, but only for polynomials of degree less than $n$, and drop the highest power when it becomes too high.

:::piece corner
:::

*Make the tables larger.* The square shows $PQ - QP$. Everything is right except one corner, and this corner pays for all the others.

So with infinitely many dimensions there is room for the law. But is there also a way to measure sizes so that both rules have a norm?

:::law No solution with norms (Wintner, Wielandt)
Let $V \ne 0$ be a space with a norm, of any dimension. There are no two linear maps $P$ and $Q$ of $V$ to itself that both have a finite norm, with $PQ - QP = 1$.
:::

:::try wielandt
Prove it. Look at the powers of $Q$.
+++ A hint
Calculate $PQ^2 - Q^2P$. Then guess $PQ^n - Q^nP$.
+++ Another hint
If $PQ^n - Q^nP = nQ^{n-1}$, what do the norms say for large $n$?
+++ Ours
We have $PQ^{n+1} - Q^{n+1}P = (PQ^n - Q^nP)Q + Q^n(PQ - QP)$. If the first bracket is $nQ^{n-1}$, this is $nQ^n + Q^n = (n + 1)Q^n$. So by induction $PQ^n - Q^nP = nQ^{n-1}$ for all $n \ge 1$, with $Q^0 = 1$.

Take norms: $n\,\|Q^{n-1}\| \le 2\,\|P\|\,\|Q^n\| \le 2\,\|P\|\,\|Q\|\,\|Q^{n-1}\|$. If $\|Q^{n-1}\| \ne 0$ for all $n$, we may divide, and $n \le 2\,\|P\|\,\|Q\|$ for all $n$. That is impossible.

And if some $Q^{n-1}$ were $0$, take the smallest such $n$, so $n - 1 \ge 1$. Then $PQ^{n-1} - Q^{n-1}P = (n - 1)Q^{n-2}$ is $0$ as well, so $Q^{n-2} = 0$, against the choice of $n$.
:::

This proof of Helmut Wielandt fits into three lines and forbids something in every space that anybody will ever invent. For polynomials it says: *however* you measure their sizes, the slope or the multiplication by $x$ has no norm. Choose the sizes so that one of them is tamed, and the other one goes wild.

:::try doubt
Where place and momentum live, sizes come from an inner product $f\cdot g$. Let $Q$ and $P$ be linear maps with $Qf\cdot g = f\cdot Qg$ and $Pf\cdot g = -f\cdot Pg$, and $PQf - QPf = f$ for some $f$. Show that $|Pf|\cdot|Qf| \ge \frac12|f|^2$.
+++ A hint
Calculate $f\cdot f$, and use that $|u\cdot v| \le |u|\,|v|$.
+++ Ours
We have $f\cdot f = f\cdot PQf - f\cdot QPf = -Pf\cdot Qf - Qf\cdot Pf = -2\,Pf\cdot Qf$. So $|f|^2 \le 2\,|Pf|\,|Qf|$.
:::

If $f$ is short in one of the two senses, it is long in the other one. [This is the uncertainty of quantum mechanics](A:ana.hilbert.uncertainty), and the enemy has become a law of nature.

# Rules that respect limits
@ When does taking means do no harm?

The list $1, 0, 1, 0, \dots$ has no limit, but its means tend to $\frac12$. So taking means is a rule that gives a limit to more lists than before. There are many such rules. Each line of an endless table gives one number of the new list:
$$y_n = m_{n1}x_1 + m_{n2}x_2 + m_{n3}x_3 + \dots$$
Let us suppose that in each line only finitely many numbers $m_{nk}$ are different from $0$.

A rule for repairing lists should not spoil those that are fine. *If $x_k \to \ell$, then $y_n \to \ell$.* Which tables do this?

:::piece weights
:::

*Choose a rule and a list.* Below you see the list $x$, above the new list $y$. The last button makes a list for the chosen rule only.

:::law Rules that keep limits (Toeplitz)
Let each line of the table $m_{nk}$ have only finitely many entries that are not $0$. The rule keeps every limit if and only if three things are true:

- in each column the entries tend to $0$ from line to line,
- the sums of the lines tend to $1$,
- there is a number $M$ such that in each line the *sizes* of the entries add up to at most $M$.
:::

:::try enough
Show that the three things are enough.
+++ A hint
As the sums of the lines tend to $1$, one may subtract the limit from the list. So let $x_k \to 0$. From some place on, all $|x_k|$ are small. What about those before?
+++ Ours
Write $x_k = \ell + z_k$ with $z_k \to 0$. The part with $\ell$ gives $\ell$ times the sum of the line, and this tends to $\ell$.

Let $\varepsilon > 0$, and choose $K$ so that $|z_k| \le \varepsilon$ for $k > K$. These entries give together at most $M\varepsilon$. The first $K$ entries are fixed numbers $z_1, \dots, z_K$, and their factors tend to $0$ by the first condition. So from some line on they give at most $\varepsilon$ together. So the part with $z$ is at most $(M + 1)\varepsilon$ from there on.
:::

The first two conditions are clearly needed: test the lists $0, \dots, 0, 1, 0, 0, \dots$ and $1, 1, 1, \dots$ The third one is the interesting one. It says that the norms of all the lines have a common bound. Why should this be necessary? For each single list one only asks that *its* $y_n$ converge.

:::try hump
Suppose that the first condition holds, and that the sums of the sizes in the lines have no bound. Build a list with $x_k \to 0$ for which the $y_n$ have no bound.
+++ A hint
Serve the bad lines one after the other. Each gets a block of the list for itself, and there the enemy chooses the signs. But the entries must become small from block to block.
+++ Another hint
In the block for the $j$th bad line take entries of the size $\frac1j$. How bad must this line be, so that $y_n$ is still at least $j - 1$?
+++ Ours
Suppose that the list is chosen up to the place $K$, with all sizes at most $1$. By the first condition the sizes of the first $K$ entries of a line add up to at most $1$ from some line on. Among these lines choose one, the line $n$, whose sizes add up to at least $j^2 + 1$. Let it end at the place $K'$. For $K < k \le K'$ choose $x_k = \frac1j$ or $-\frac1j$, with the sign of $m_{nk}$.

The part up to $K$ gives at least $-1$. The new block gives at least $\frac{(j^2 + 1) - 1}j = j$. So $y_n \ge j - 1$. What comes later does not matter for this line, because it has ended. Go on with $j + 1$ from the place $K'$. The list tends to $0$, and $y$ has no bound.
:::

A block that wanders to the right and becomes lower: this is called the *gliding hump*. It shows something general. For each bad line there is an enemy, and one would think that these enemies are all different. But one single list can do the work of all of them, if it has room for it.

:::law One for all
Let $V$ be a complete space, and let $T_1, T_2, \dots$ be linear maps from $V$ to spaces with norms, each with a finite norm. If the numbers $\|T_1x\|, \|T_2x\|, \dots$ have a bound for each single $x$, then $\|T_1\|, \|T_2\|, \dots$ have a bound.
:::

[This is the principle of uniform boundedness](A:ana.fourier.uniform-boundedness). Read it backwards: if the worst cases become worse without end, then there is one fixed $x$ that suffers without end. Nobody has to find a new enemy each day.

:::try empty
Without room it is false. Let $V$ be the space of the lists that have only finitely many entries different from $0$, with the largest entry as size. Find rules $T_n$ on it that have a bound for each single list, but no common bound for the norms.
+++ Ours
Let $T_nx = n\,x_n$. For each list in $V$ this is $0$ from some $n$ on. So the numbers $|T_nx|$ have a bound. But $\|T_n\| = n$. The enemy of all of them would be a list like $1, \frac1{\sqrt2}, \frac1{\sqrt3}, \dots$ It is not in $V$, though it can be approached from $V$. The space is not complete.
:::

# One direction at a time
@ Can one measure what has no measure?

Every list that converges has a limit. The rule that takes such a list to its limit is linear, and its norm is $1$. Can it be continued to *all* bounded lists, also to those that jump about forever?

Let us ask it for any measurement. Let $V$ be a space with a norm, $U$ a part of it that contains all sums and multiples of its elements, and $f$ a linear map from $U$ to the real numbers, with $|f(u)| \le \|u\|$ for all $u$ in $U$. Now let $v$ be one more vector. We want to give it a value $c$. Then the vectors $u + tv$ get the values $f(u) + tc$, and we have no other choice. But the new measurement must still be honest, $|f(u) + tc| \le \|u + tv\|$.

:::law One more direction
In this situation, for $v$ outside of $U$, there is always at least one real number $c$ with $|f(u) + tc| \le \|u + tv\|$ for all $u$ in $U$ and all real $t$.
:::

:::try gap
Prove it. Every $u$ in $U$ forbids something for $c$. Do two of them ever contradict each other?
+++ A hint
It is enough to look at $t = 1$ and $t = -1$. From $u + v$ comes an upper bound for $c$, from $w - v$ a lower one.
+++ Ours
For $t \ne 0$ divide by $|t|$. So we need only $f(u) + c \le \|u + v\|$ and $f(w) - c \le \|w - v\|$ for all $u$ and $w$ in $U$. (The other sides follow, if one replaces $u$ by $-u$ and $w$ by $-w$.) So we look for a $c$ with
$$f(w) - \|w - v\| \le c \le \|u + v\| - f(u) .$$
No left side is larger than a right side, because
$$f(w) + f(u) = f(w + u) \le \|w + u\| \le \|w - v\| + \|v + u\| .$$
So the left sides have an upper bound, and their least upper bound is a possible $c$.
:::

There is a gap between what is demanded from below and from above, and it is never negative. That is all. The next vector gets its value in the same way, then the next. If it takes infinitely many steps, even more than one can count, a principle of set theory leads to the end. [So each honest measurement on a part can be continued to the whole space](A:ana.duality.extension). Eduard Helly, Hans Hahn and Stefan Banach found this in the years from 1912 to 1929.

:::read R:dev.ana.operators.dual-norm.stick-in-the-dark | How long is a stick that one can only measure?
Every vector has a measurement that sees its full length. So the measurements know everything about the space.
:::

## A limit for everything

[There is a rule $L$](A:ana.duality.banach-limit) that gives a number to every bounded list of real numbers, with these properties: it is linear, $L(1, 1, 1, \dots) = 1$, it is not negative for lists without negative entries, and it does not notice if the first entry is taken away, $L(x_1, x_2, \dots) = L(x_2, x_3, \dots)$. It is called a *Banach limit*.

:::try half
Show: if $x_k \to \ell$, then $L(x) = \ell$. What is $L(1, 0, 1, 0, \dots)$? What can you say about $L(x\cdot y)$, where the lists are multiplied entry by entry?
+++ Ours
If all entries lie between $a$ and $b$, then $L(x)$ lies between $a$ and $b$, because $L$ is not negative for $x - a$ and for $b - x$. The beginning does not matter. So if from some place on all entries lie between $\ell - \varepsilon$ and $\ell + \varepsilon$, then $L(x)$ does so too, for each $\varepsilon > 0$.

Let $x = (1, 0, 1, 0, \dots)$ and $y = (0, 1, 0, 1, \dots)$. The second list is the first one without its first entry. So $L(x) = L(y)$, and $L(x) + L(y) = L(1, 1, \dots) = 1$. So $L(x) = \frac12$.

And $L(x\cdot y) = L(0, 0, \dots) = 0$, but $L(x)\,L(y) = \frac14$. So $L$ cannot respect products. The ordinary limit does.
:::

There are many Banach limits, and the proof gives no formula for any of them. But on some lists they all agree. On which?

:::piece windows
:::

*Choose a list, and make the window longer.* The piece takes the means over all windows of this length, wherever they stand, and shows the smallest and the largest one that it finds.

:::law Where all of them agree (Lorentz)
Let $x$ be a bounded list. If the means over windows of the length $n$ tend to $a$ as $n \to \infty$, equally well for all positions of the window, then $L(x) = a$ for every Banach limit $L$.
:::

:::try window
Prove it.
+++ A hint
The means of all windows of the length $n$ form a list themselves. Which value has $L$ on it?
+++ Ours
Let $y_k = \frac1n(x_k + x_{k+1} + \dots + x_{k+n-1})$. This list is the mean of $n$ lists: of $x$, of $x$ without its first entry, and so on. Each of them has the value $L(x)$, so $L(y) = L(x)$. By assumption all $y_k$ lie between $a - \varepsilon$ and $a + \varepsilon$ if $n$ is large enough. So $L(x)$ does too.
:::

George Lorentz proved in 1948 that this goes in both directions: [if all Banach limits agree on a list, then its windows settle in this way](https://en.wikipedia.org/wiki/Almost_convergent_sequence).

:::try blocks
Let $x_k = 1$ if $k$ is one of the numbers $j^3, j^3 + 1, \dots, j^3 + j$ for some $j \ge 1$, and $x_k = 0$ otherwise. Show that the means of the first $n$ entries tend to $0$. Then find a Banach limit with $L(x) = 1$.
+++ A hint
For the second part, use some Banach limit $L$, and let it look only at the blocks.
+++ Ours
Up to $n$ there are at most $\sqrt[3]n$ blocks, and each has at most $\sqrt[3]n + 1$ ones. So the mean is at most $\frac{\sqrt[3]n\,(\sqrt[3]n + 1)}n$, and this tends to $0$.

For a bounded list $y$ let $z_j$ be the mean of $y$ over the $j$th block, and $L'(y) = L(z_1, z_2, \dots)$. This is linear, not negative for $y \ge 0$, and $1$ for the list of ones. If one takes away the first entry of $y$, the block moves by one, and $z_j$ changes by at most $\frac{2\|y\|}{j + 1}$. This tends to $0$, so $L'$ does not notice it. So $L'$ is a Banach limit. And $L'(x) = L(1, 1, \dots) = 1$.
:::

Two honest judges, and one says $0$ and the other one $1$. (A judge that looks at the empty stretches between the blocks gives $0$.) Where a measurement is continued, the new values are partly a matter of choice, and the theorem says only that *some* choice is always possible.

:::answer 2
**What is a space whose points are maps?** You have seen all lines of a table at once, one list for all enemies, and measurements that were continued. When is a statement about each single $x$ a statement about the rules themselves?
:::

# A calm machine in a turning house
@ What does one number tell about all polynomials?

From now on let the length be the ordinary one, $|x|^2 = |x_1|^2 + \dots + |x_n|^2$, and let the entries be complex numbers. Let $T$ be a linear map with $\|T\| \le 1$: a calm machine, which makes nothing longer.

What can we say about $1 + T - T^2$? By the triangle rule its norm is at most $3$. But it is always at most $\sqrt5 = 2.236\dots$ Where does this number come from?

:::piece polynomial
:::

*Choose a polynomial, and change the machine.* It shrinks one direction of the plane by a factor, and then turns the plane by an angle. The curve shows the values $p(z)$ for all complex numbers $z$ with $|z| = 1$. The thin circle round $0$ goes through the farthest of them. The full circle has the norm of $p(T)$ as radius.

:::law Von Neumann's inequality
Let $T$ be a linear map of a space of finite dimension with the ordinary length, with $\|T\| \le 1$, and let $p$ be a polynomial with complex coefficients. Then
$$\|p(T)\| \le \max_{|z| = 1}|p(z)| .$$
:::

:::try sqrt
Find the maximum for $p(z) = 1 + z - z^2$.
+++ A hint
Divide by $z$. This does not change the size.
+++ Ours
For $|z| = 1$ we have $\left|1 + z - z^2\right| = \left|\frac1z + 1 - z\right|$. As $\frac1z$ is the conjugate of $z$, the difference $\frac1z - z$ is $-2i\sin\theta$, if $z$ has the angle $\theta$. So the size is $\sqrt{1 + 4\sin^2\theta}$. The largest value is $\sqrt5$.
:::

If $T$ is a number $z$ with $|z| = 1$, the inequality is clear. If $T$ is a turning of the space, then in suitable coordinates it multiplies each coordinate by such a number, and it is clear again. But $T$ may shrink some directions, and not others, and turn them into each other.

John von Neumann proved the inequality in 1951. Here is an idea of Béla Szőkefalvi-Nagy, which makes it visible: *nothing is ever lost, it goes to the cellar.*

If $T$ makes $x$ shorter, then $|x|^2 - |Tx|^2$ is the loss. It is a quadratic expression in the coordinates and never negative. Such an expression is a sum of squares: one completes one square after the other. So there is a linear map $D$ to some space of finite dimension with
$$|Tx|^2 + |Dx|^2 = |x|^2 \qquad\text{for all } x .$$
Now build a house. On the ground floor lives a vector $x_0$, and in the cellars below lie $x_1, x_2, x_3, \dots$, only finitely many of them not $0$. In each step the ground floor gets $Tx_0$. What is lost, $Dx_0$, goes to the first cellar. And everything in the cellars goes one floor down:
$$V(x_0, x_1, x_2, \dots) = (Tx_0, Dx_0, x_1, x_2, \dots) .$$

:::try cellar
Show that $V$ keeps all lengths. What is on the ground floor after $k$ steps, if one begins with $(x, 0, 0, \dots)$? Conclude that $|p(T)x| \le |p(V)(x, 0, 0, \dots)|$.
+++ Ours
The square of the length of the image is $|Tx_0|^2 + |Dx_0|^2 + |x_1|^2 + \dots = |x_0|^2 + |x_1|^2 + \dots$

Nothing ever comes up from the cellar. So after $k$ steps $T^kx$ is on the ground floor. So on the ground floor of $p(V)(x, 0, \dots)$ there is $p(T)x$, and the whole is at least as long as this part of it.
:::

So the machine that loses is a part of a larger machine that loses nothing. It is enough to prove the inequality for $V$. A map that keeps all lengths is nearly a turning. Let $h$ be a vector in the house, $h_m = V^mh$ for $0 \le m < N$, and $h_m = 0$ for all other whole numbers $m$. All $h_m$ with $0 \le m < N$ have the same length.

:::try waves
Let $p(z) = a_0 + a_1z + \dots + a_dz^d$, and let $M$ be the largest $|p(z)|$ for $|z| = 1$. Show that
$$\sum_m\left|a_0h_m + a_1h_{m-1} + \dots + a_dh_{m-d}\right|^2 \le M^2\sum_m|h_m|^2 .$$
+++ A hint
Let $w$ run through the $K$ complex numbers with $w^K = 1$, where $K = N + d$. For each of them form $H(w) = \sum_mh_mw^m$. What does one get from the vectors on the left side in this way?
+++ Ours
Let $g_m$ be the vector between the bars on the left side, and $G(w) = \sum_mg_mw^m$. Collect the powers: $G(w) = p(w)H(w)$. So $|G(w)| \le M\,|H(w)|$ for each of the $K$ numbers $w$.

Now the sum of $|H(w)|^2$ over all $w$ is $K\sum_m|h_m|^2$. For if one multiplies out, there stand $h_m\cdot h_l$ with the factor $\sum_ww^{m-l}$. This is $K$ for $m = l$. It is $0$ for $m \ne l$, because $m$ and $l$ lie between $0$ and $K - 1$. The same holds for $G$, for its numbers $m$ also lie between $0$ and $N - 1 + d = K - 1$. Divide by $K$.
:::

:::try finish
Finish the proof: $|p(V)h| \le M\,|h|$.
+++ A hint
For $d \le m < N$ all terms on the left side are there. How long is the vector? The polynomial comes out backwards. Does this matter?
+++ Ours
For $d \le m < N$ the vector on the left side is $V^{m-d}\left(a_0V^dh + a_1V^{d-1}h + \dots + a_dh\right)$, and $V^{m-d}$ keeps its length. So it has the length $|\tilde p(V)h|$ with $\tilde p(z) = a_d + a_{d-1}z + \dots + a_0z^d$. There are $N - d$ such $m$. The right side is $M^2N\,|h|^2$. So
$$|\tilde p(V)h|^2 \le \frac N{N - d}\,M^2\,|h|^2 .$$
This holds for every $N > d$, so $|\tilde p(V)h| \le M|h|$.

For $|z| = 1$ we have $\tilde p(z) = z^d\,p\left(\frac1z\right)$. So $\tilde p$ has the same maximum $M$ as $p$. Use what we have shown for $\tilde p$ in the place of $p$. Then the polynomial that comes out backwards is $p$.
:::

So the inequality is proved, also [for all spaces with an inner product, whatever their dimension](A:ana.hilbert.von-neumann). One number, $\|T\| \le 1$, controls infinitely many others. It works because a machine that loses is *one floor of a machine that turns*.

## Two machines, three machines

Let now $T_1$ and $T_2$ be two calm machines with $T_1T_2 = T_2T_1$, and $p(z_1, z_2)$ a polynomial in two variables. Tsuyoshi Andô proved in 1963 that the inequality is still true, with the maximum over all $z_1$ and $z_2$ of size $1$. And for three machines? This question waited eleven years for its answer.

:::try three
Take the space with five coordinates and the vectors $e_1, \dots, e_5$ with a single $1$. For $j = 1, 2, 3$ let $T_j$ take $e_1$ to $e_{1+j}$ and $e_5$ to $0$. Let $T_j$ take $e_{1+i}$ to $\frac1{\sqrt3}e_5$ if $i = j$, and to $-\frac1{\sqrt3}e_5$ if $i \ne j$, for $i = 1, 2, 3$. Show that the $T_j$ are calm and can be exchanged. Then calculate $p(T_1, T_2, T_3)\,e_1$ for
$$p = z_1^2 + z_2^2 + z_3^2 - 2z_1z_2 - 2z_1z_3 - 2z_2z_3 .$$
+++ Ours
$T_j$ takes the coordinate of $e_1$ to that of $e_{1+j}$. And from the three coordinates in the middle it makes $\frac1{\sqrt3}(\pm x_2 \pm x_3 \pm x_4)$, which has at most the size $\sqrt{|x_2|^2 + |x_3|^2 + |x_4|^2}$. The two images are perpendicular. So nothing becomes longer.

$T_iT_j$ is different from $0$ only on $e_1$, and there it gives $\frac1{\sqrt3}e_5$ for $i = j$ and $-\frac1{\sqrt3}e_5$ for $i \ne j$. This does not depend on the order.

So $p(T_1, T_2, T_3)\,e_1 = \frac1{\sqrt3}(1 + 1 + 1 + 2 + 2 + 2)\,e_5 = \frac9{\sqrt3}\,e_5$. So the norm is at least $3\sqrt3 = 5.196\dots$
:::

:::try five
Show that $|p(z_1, z_2, z_3)| \le 5$ if all three numbers have the size $1$.
+++ A hint
Let $s = |z_1 + z_2 + z_3|$, and $R$ the real part of $\frac{(z_1 + z_2 + z_3)^3}{z_1z_2z_3}$. Then $|p|^2 = s^4 + 16s^2 - 8R$. Multiply out: $|z_1 - z_2|^2\,|z_2 - z_3|^2\,|z_3 - z_1|^2 = 27 - 18s^2 - s^4 + 8R$.
+++ Ours
Let $e = z_1 + z_2 + z_3$ and $g = z_1z_2z_3$. As $\frac1{z_i} = \bar z_i$, we have $z_1z_2 + z_1z_3 + z_2z_3 = g\,\bar e$. So $p = e^2 - 4g\bar e$, and $|p|^2 = s^4 + 16s^2 - 8R$.

The second formula of the hint says $-8R \le 27 - 18s^2 - s^4$, because its left side is not negative. So $|p|^2 \le 27 - 2s^2$. If $s \ge 1$, this is at most $25$.

If $s \le 1$, use $-R \le s^3$. Then $|p|^2 \le s^4 + 8s^3 + 16s^2 \le 25$.
:::

So $5.196 > 5$, and for three machines the inequality is wrong. Nicholas Varopoulos and Sten Kaijser found such examples in 1974. Three calm machines that can be exchanged do not always fit into one house in which everything turns.

# Your turn
@ What is the worst case, and who reaches it?

:::try careful
**A careful forecast.** You know that something grows along a straight line, and you have readings $x_1, \dots, x_n$ of the days $1$ to $n$, with $n \ge 2$, each wrong by at most $1$. Look for rules $a_1x_1 + \dots + a_nx_n$ that give the exact value for the day $n + 1$ if the readings are exact. Which rule has the smallest worst case?
+++ A hint
What does the rule that uses only the first day and the last one do?
+++ Another hint
To see that no rule is better, invent readings between $-1$ and $1$ that lie exactly on a line.
+++ Ours
Go through the first and the last reading: $x_n + \frac{x_n - x_1}{n - 1}$. The worst case is $1 + \frac2{n - 1}$.

No rule is better. Take the straight line that is $-1$ on the day $1$ and $1$ on the day $n$. On the day $n + 1$ it is $1 + \frac2{n - 1}$. Every rule that is exact for lines must give this number here, and all readings have at most the size $1$. So the norm of each such rule is at least as large.

For $n = 2$ we are back at $3$, and for large $n$ the worst case is hardly worse than a single error.
:::

:::try stay
**Always nearly nothing.** Let $T$ be a linear map of a space to itself, and let $q < 1$ be a number with $\|T^n - 1\| \le q$ for all $n = 1, 2, 3, \dots$ Show that $T = 1$.
+++ A hint
Compare $T^{2n} - 1$ with $T^n - 1$.
+++ Ours
Let $D_n = T^n - 1$. Then $T^{2n} = (1 + D_n)^2$, so $D_{2n} = 2D_n + D_n^2$. So $2\,\|D_n\| \le \|D_{2n}\| + \|D_n\|^2$.

Let $s$ be the least upper bound of all $\|D_n\|$, so $s \le q < 1$. Then $2\,\|D_n\| \le s + s\,\|D_n\|$ for all $n$, so $2s \le s + s^2$, and $s \le s^2$. With $s < 1$ this gives $s = 0$. So $T - 1 = 0$.
:::

:::try slowpast
**The past at half speed.** A quantity grows at each time $t \ge 0$ at the rate of its own value at the time $\frac t2$: $f'(t) = f\left(\frac t2\right)$, and $f(0) = 1$. Find $f$ as an echo. How many solutions are there?
+++ A hint
Let $(Rf)(t) = \int_0^tf\left(\frac s2\right)ds$. Then $f = 1 + Rf$.
+++ Ours
The echo is $1 + R1 + R^21 + \dots$ One gets $R1 = t$, then $\frac{t^2}{2\cdot2}$, and by induction
$$R^n1 = \frac{t^n}{n!\;2^{n(n-1)/2}} .$$
On the interval $[0, c]$, with the largest value as size, $\|R^n\| \le \frac{c^n}{n!}$, because $\frac s2 \le s$, and so the value is at most that of the ordinary running total. So the series converges, for every $c$, and its sum solves the equation.

If $f$ and $g$ are two solutions, then $f - g = R(f - g) = R^n(f - g)$ for all $n$. This tends to $0$, so $f = g$. There is exactly one solution. It grows more slowly than $e^t$, but faster than each power of $t$.
:::

:::try back
**Halfway to the mean.** Let $a_n$ be the mean of $x_1, \dots, x_n$, and $y_n = \frac12(x_n + a_n)$. If $x_n \to \ell$, then $y_n \to \ell$. Show that here one can go back: if $y_n \to \ell$, then $x_n \to \ell$.
+++ A hint
Express $x_n$ by $a_n$ and $a_{n-1}$. Then find a formula for $n(n + 1)a_n - (n - 1)n\,a_{n-1}$.
+++ Ours
We have $x_n = na_n - (n - 1)a_{n-1}$. So $2y_n = (n + 1)a_n - (n - 1)a_{n-1}$, and multiplied by $n$ this is $2ny_n = n(n + 1)a_n - (n - 1)n\,a_{n-1}$. Add up:
$$a_n = \frac{2(y_1 + 2y_2 + \dots + ny_n)}{n(n + 1)} .$$
This is a rule in the sense of Toeplitz. The entries of a column tend to $0$, they are not negative, and each line has the sum $1$. So $a_n \to \ell$, and $x_n = 2y_n - a_n \to 2\ell - \ell = \ell$.
:::

## Still open

**Two switches.** For two tables of fractions no program can decide in all cases whether all products stay below a common bound. A small change of the question is said to be open: do all products of $n$ factors tend to $0$ as $n \to \infty$, whatever the order? One can try all products of the length $n$, and if all norms are below $1$ for some $n$, the answer is yes. So a "yes" is always found in the end. [Nobody knows a sure way to notice a "no"](https://arxiv.org/abs/1502.01506).

**Three machines.** How wrong can the inequality of von Neumann be for three calm machines that can be exchanged? Is there a number $C$, perhaps a large one, with $\|p(T_1, T_2, T_3)\| \le C\max|p|$ for all of them and for all polynomials? This was open for fifty years. In December 2026 [a manuscript](https://arxiv.org/abs/2612.33651) appeared that claims to prove that there is no such number. It is a few weeks old, and others have to read it first.

:::answer 3
**What is a space whose points are maps?** Answer for the last time. What is the distance of two points, and what can these points do that others cannot? What can one learn about a rule from its neighbours, from its powers, and from a larger space in which it lives?
:::

:::ours
**Our answer.** It is a space in which each point does something. The size of a point is the worst that it can do to a vector of size at most $1$, and the distance of two points is the most by which they can disagree. So a statement about the distance is a statement about all vectors at once.

One can also multiply the points, and the size of a product is at most the product of the sizes. From this one line come the echo, which undoes $1 - R$ if $R$ is small, and the ball of rules with a way back round each such rule. From it comes also that some equations have no solution among the rules with a norm.

The size of a rule says what happens in the next step, and the sizes of its powers say what happens in the long run. For two rules in changing order even this can be hidden.

In a complete space one vector can suffer from infinitely many rules at once. So if no vector does, the sizes have a common bound. And a rule on a part of a space can be continued, or be a part of a better rule on a larger space. In both cases one learns something about the rule by leaving its home.
:::

:::found
- The worst case of a rule, for two ways to measure errors
- When light that is thrown back again and again comes to an end
- How far it is from a rule with a way back to the nearest one without, and a rule that no small change can repair
- The rate per step in the long run, and two machines that settle alone and explode in turn
- That $PQ - QP = 1$ has no solution among rules with a finite norm
- Which averaging rules keep limits, and the list that serves all enemies
- How a measurement is continued by one direction, and which lists have the same value for all Banach limits
- Why one bound for a machine gives a bound for all its polynomials, and that three machines can break it
:::
