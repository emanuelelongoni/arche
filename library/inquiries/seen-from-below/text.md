title: Only so much room
question: What is a larger field, seen from a smaller one?
design: seen-from-below
needs: calculating with roots and fractions; independence, basis and dimension of a space (dev.lin.bases.basis.one-name, dev.lin.dimension.equal.two-for-one); that a linear map of a finite-dimensional space to itself reaches everything if it loses nothing; polynomials and their roots; fields; in the sixth chapter calculating modulo $5$ and finite fields; the readings of this design go further
colour: #2b4f81
form: chapters

# The same to ten digits
@ Can a calculation prove that two numbers are equal?

One of these two sentences is true, and the other is false.
$$\sqrt{10} + \sqrt{51} + \sqrt{65} = \sqrt{20} + \sqrt{28} + \sqrt{74}$$
$$\sqrt3 + \sqrt7 = \sqrt{10 + \sqrt{84}}$$
A calculator that shows ten digits is happy with both. In the first line it finds $18.36596384$ on both sides, and in the second $4.377802119$.

:::piece digits
:::

*Ask for more digits.* The left and the right side are written under each other, and the piece marks the first place where they differ.

:::try which
Which sentence is true? You have seen where the false one breaks. But how do you know that the other will not break too, after a million digits? Prove it.
+++ A hint
Both sides are positive. For positive numbers there is something simpler to compare than the numbers themselves.
+++ Ours
Compare the squares. $(\sqrt3 + \sqrt7)^2 = 3 + 7 + 2\sqrt{21} = 10 + \sqrt{84}$, since $2\sqrt{21} = \sqrt{4 \cdot 21}$. Two positive numbers with the same square are equal. So the second sentence is true, in all its digits. The first is false: the eighth digits after the point are already different.
:::

Digits can show that two numbers are different. They can never show that two numbers are equal. The program behind a computer drawing, or a proof by computer, must decide such questions all the time: do these three lines meet in one point, or do they only seem to? How can a machine that calculates with fractions know?

## A machine that keeps the roots in a drawer

Here is an idea. The machine does not calculate $\sqrt2$ and $\sqrt3$ at all. It stores the number
$$w + x\sqrt2 + y\sqrt3 + z\sqrt6$$
as a list of four fractions $(w, x, y, z)$. To add, it adds the lists. To multiply, it uses $\sqrt2\sqrt3 = \sqrt6$, $\sqrt2\sqrt6 = 2\sqrt3$, $\sqrt3\sqrt6 = 3\sqrt2$, and that $2$, $3$ and $6$ are the squares. Every step is exact. And two numbers are equal if their lists are equal.

:::try lists
Two things are missing. Suppose that two lists are *different*. May the machine say that the numbers are different? And how can it divide?
+++ A hint
Subtract the lists. What would it mean that a list that is not $(0, 0, 0, 0)$ stands for the number $0$?
+++ Ours
If different lists always stand for different numbers, the machine is right. If not, it will make mistakes. Subtracting shows that everything depends on one question: is there a list other than $(0,0,0,0)$ that stands for $0$? In other words, can the four numbers $1, \sqrt2, \sqrt3, \sqrt6$ *cancel* each other, with fractions in front? One would not expect it. But nobody would expect $\sqrt{10} + \sqrt{51} + \sqrt{65}$ to come so near to $\sqrt{20} + \sqrt{28} + \sqrt{74}$ either.

For the division there is a trick at school for $\frac{1}{1 + \sqrt2}$, and it is not clear how to continue it. Think of it as an equation instead. To divide $1$ by $u$ means to find a list $v$ with $uv = 1$. These are four equations of the first degree for four unknown fractions.
:::

What have we done? Of all numbers we allowed only the fractions as coefficients. *Seen from the fractions*, the number $w + x\sqrt2 + y\sqrt3 + z\sqrt6$ is a point in a space with four directions. A larger world of numbers has become a room, and we ask how large the room is.

:::answer 0
A first answer, however rough. **What is a larger field, seen from a smaller one?** Think of the real numbers, or of the numbers $a + b\sqrt2$, from the point of view of someone who knows only fractions. What can they see of the new numbers? What can they not tell apart?
:::

## Enough room to divide

A *field* is a set of numbers in which one can add, subtract, multiply, and divide by everything except $0$. Let $K$ be a field, and let $R$ be a set of numbers in some larger field. We say that $R$ is a *finite room* over $K$ if it contains $K$, if sums and products of its numbers stay in it, and if there are finitely many numbers $b_1, \ldots, b_n$ in it such that everything in $R$ has the form
$$c_1 b_1 + \cdots + c_n b_n \qquad (c_1, \ldots, c_n \text{ in } K) .$$
If no $b_i$ can be left out, they are independent, and $n$ is the *size* of the room. It is its dimension over $K$. The list $(c_1, \ldots, c_n)$ is then determined by the number.

:::law Enough room to divide
Let $R$ be a finite room of size $n$ over $K$. Then $R$ is a field. And every number $u$ in $R$ satisfies an equation $u^m + c_{m-1}u^{m-1} + \cdots + c_0 = 0$ with coefficients in $K$ and $1 \leq m \leq n$.
:::

:::try divide
Prove both halves. For the first, look at the map that sends each $v$ in $R$ to $uv$. For the second, look at the numbers $1, u, u^2, \ldots, u^n$.
+++ A hint
If $u \neq 0$, can two different $v$ have the same product $uv$? And what do you know about a linear map from a finite space to itself that never sends two vectors to the same place?
+++ Another hint
There are $n + 1$ powers in a room of size $n$.
+++ Ours
Let $u \ne 0$ be in $R$. The map $v \mapsto uv$ goes from $R$ to $R$ and is linear over $K$. If $uv = uv'$, then $u(v - v') = 0$, and in a field this forces $v = v'$. So the map loses nothing. A linear map from a space of finite dimension to itself that loses nothing [reaches everything](A:lin.dimension.injective-iff-surjective). In particular it reaches $1$. So some $v$ in $R$ has $uv = 1$.

The $n + 1$ numbers $1, u, \ldots, u^n$ lie in a space of dimension $n$, so they are not independent. There are $c_0, \ldots, c_n$ in $K$, not all $0$, with $c_0 + c_1u + \cdots + c_nu^n = 0$. Let $c_m$ be the last one that is not $0$. Then $m \geq 1$, for otherwise $c_0 = 0$ too. Divide by $c_m$.
:::

Neither half gives a formula. The reason is only that there is not enough room: not enough for a multiplication to miss something, and not enough for the powers of a number to go in ever new directions.

:::read R:dev.fld.extensions.finite-domain.room-to-divide | What does a small field see in a larger one?
There the division is carried out, and you see what one direction too many or too few would change.
:::

:::found
- Digits can prove that two numbers differ, never that they are equal
- Exact calculation needs a finite room, and to know that different lists stand for different numbers
- In a finite room one can divide, and every number has an equation
:::

# Nothing cancels
@ Can different square roots make up for each other?

You walk on squared paper from crossing to crossing. A straight step has the length $1$, a diagonal step $\sqrt2$, and a step like a knight in chess, two along and one across, $\sqrt5$. A friend walks another way with the same kinds of steps. In the end you find that both ways have *exactly* the same length. Did you make the same number of diagonal steps?

It would be strange if not. But $\sqrt2$ and $\sqrt5$ have infinitely many digits, and perhaps many steps of one kind can make up for some of another kind and a few straight ones.

:::piece cancel
:::

*Choose whole numbers $x$, $y$ and $z$, not all $0$, and bring $x + y\sqrt2 + z\sqrt5$ as near to $0$ as you can.* Negative numbers are allowed: they stand for the steps of your friend.

:::try three
Show that $x + y\sqrt2 + z\sqrt5 = 0$ with fractions $x, y, z$ is only possible for $x = y = z = 0$.
+++ A hint
Bring $x$ to the other side and square. What is left that is not a fraction?
+++ Ours
From $y\sqrt2 + z\sqrt5 = -x$ follows $2y^2 + 5z^2 + 2yz\sqrt{10} = x^2$. Since $\sqrt{10}$ is not a fraction, $yz = 0$. If $z = 0$, then $x + y\sqrt2 = 0$, and as $\sqrt2$ is not a fraction, $y = 0$ and $x = 0$. If $y = 0$, the same works with $\sqrt5$.
:::

So on the two ways there were equally many steps of each kind. But this trick with squares gets out of hand when more roots take part. For $\sqrt2 + \sqrt3 + \sqrt5 + \sqrt7$ one would square again and again, with more and more mixed terms. We need a better reason, and there is one.

## Turning the sign of a root

Some roots do cancel: $\sqrt{50} = 5\sqrt2$, so $\sqrt{50} - 5\sqrt2 = 0$. Therefore we first pull out all squares. A whole number $d \geq 1$ is called *squarefree* if no square except $1$ divides it. Every root of a whole number $n \geq 1$ is $m\sqrt d$ with a whole number $m$ and a squarefree $d$, and there is only one way to do this. The number $\sqrt1 = 1$ belongs to them.

:::law Nothing cancels
Let $d_1, \ldots, d_n$ be different squarefree numbers, and let $c_1, \ldots, c_n$ be fractions. If $c_1\sqrt{d_1} + \cdots + c_n\sqrt{d_n} = 0$, then all $c_i$ are $0$.
:::

We prove it by letting in one prime after another. Let $F$ be the set of all sums $\sum c_d\sqrt d$ in which only certain finitely many primes occur in the squarefree numbers $d$. Suppose that in $F$ nothing cancels: every number of $F$ has only one list. At the beginning no prime is allowed at all, $F$ consists of the fractions, and this is clear. $F$ is a finite room, so it is a field.

Take a prime $q$ that is allowed. *Turn its sign*: replace $\sqrt d$ by $-\sqrt d$ whenever $q$ divides $d$, and leave the other roots as they are. This gives a map $t_q$ from $F$ to $F$. It has a meaning, because each number has only one list.

:::try turn
Show that $t_q$ respects sums and products: $t_q(u + v) = t_q(u) + t_q(v)$ and $t_q(uv) = t_q(u)\,t_q(v)$.
+++ A hint
For products it is enough to look at $\sqrt d\sqrt e$. Which squarefree number belongs to it?
+++ Ours
Sums are clear. Let $g$ be the greatest common divisor of $d$ and $e$. Then $\sqrt d\sqrt e = g\sqrt{f}$ with $f = \frac dg \cdot \frac eg$, and $f$ is squarefree. The prime $q$ divides $f$ exactly if it divides one of the numbers $d$ and $e$ and not the other. So the sign of $\sqrt f$ turns exactly if one of the signs of $\sqrt d$ and $\sqrt e$ turns and the other does not. That is what the product of the signs does.
:::

:::try newprime
Now let $p$ be a prime that was not allowed yet. Show that $\sqrt p$ is not in $F$. Then finish the proof of the law.
+++ A hint
Suppose $\sqrt p = \sum c_d\sqrt d$. What is the square of $t_q(\sqrt p)$?
+++ Another hint
So $t_q(\sqrt p)$ is $\sqrt p$ or $-\sqrt p$. What does this say about the numbers $d$ that occur in the sum, for each $q$?
+++ Ours
A turn does not move fractions. So $t_q(\sqrt p)^2 = t_q(p) = p$, and $t_q(\sqrt p) = \pm\sqrt p$. Let $D$ be the set of all $d$ with $c_d \neq 0$. If the sign is plus, then $q$ divides no $d$ in $D$. If it is minus, $q$ divides every $d$ in $D$. This is so for each $q$. So all numbers in $D$ have the same prime divisors, and as they are squarefree, there is only one of them. Hence $\sqrt p = c\sqrt d$ and $p = c^2d$. But the prime $p$ occurs in $c^2$ an even number of times, perhaps negative, and in $d$ not at all. On the left it occurs once. This is impossible.

Now allow $p$ too. Every new sum has the form $A + B\sqrt p$ with $A$ and $B$ in $F$, because $\sqrt{pd} = \sqrt p\sqrt d$. If $A + B\sqrt p = 0$ and $B \neq 0$, then $\sqrt p = -\frac AB$ would lie in the field $F$. So $B = 0$ and then $A = 0$, and in $F$ nothing cancels. So nothing cancels in the larger set, and we can go on to the next prime. Any finite list of squarefree numbers is reached after finitely many steps.
:::

The machine with its drawer is safe, for any number of roots. With the primes up to $7$ its lists have $16$ entries, one for each squarefree number built from $2, 3, 5, 7$. In general $k$ primes give a room of size $2^k$.

:::try ways
Two ways on squared paper lead from crossing to crossing, in straight pieces of any kind. Show: if the total length of a way is a whole number, then *each* of its pieces has a whole number as its length.
+++ A hint
A piece that goes $a$ along and $b$ across has the length $\sqrt{a^2 + b^2} = m\sqrt d$. No length is negative.
+++ Ours
Write each length as $m\sqrt d$ and collect the pieces with the same $d$. The sum of the $m$ for one $d > 1$ is the coefficient of $\sqrt d$. As the total is a whole number, this coefficient is $0$. But all $m$ are positive. So no piece has a $d > 1$.
:::

## One equation for a sum

Let $s = \sqrt2 + \sqrt3 + \sqrt5$. It lies in a room of size $8$. So it has an equation of degree at most $8$. Now we can say more.

:::try eight
Turn the signs of $\sqrt2$, $\sqrt3$ and $\sqrt5$ in all ways. How many different numbers do you get from $s$? Why must every equation for $s$ with fractions as coefficients be true for all of them? What is the smallest degree?
+++ A hint
If $f(s) = 0$, apply $t_2$ to both sides.
+++ Ours
We get the eight numbers $\pm\sqrt2 \pm\sqrt3 \pm\sqrt5$. They are different, because their lists are. If $f(s) = 0$, then $f(t(s)) = t(f(s)) = 0$ for each turn $t$ and each chain of turns, because turns respect sums and products and do not move the coefficients. So an equation for $s$ has eight solutions, and its degree is at least $8$. The equation of degree $8$ is
$$s^8 - 40s^6 + 352s^4 - 960s^2 + 576 = 0 .$$
One gets it by multiplying the eight factors $(x \mp\sqrt2 \mp\sqrt3 \mp\sqrt5)$.
:::

:::read R:dev.fld.extensions.algebraic-elements.sum-of-two-roots | Why does the sum of two roots satisfy an equation too?
For roots of any equations, where there are no signs to turn, the room alone gives the answer.
:::

:::found
- Roots of different squarefree numbers never make up for each other, whatever fractions stand in front
- The reason is that one may turn the sign of a single root, and no calculation notices
- What is true for a number is true for all numbers that one gets by such turns
:::

# How close without being equal?
@ How many digits must one compare?

Now we can decide whether two sums of roots are equal. For $\sqrt{10} + \sqrt{51} + \sqrt{65}$ and $\sqrt{20} + \sqrt{28} + \sqrt{74}$ one simplifies the roots and compares the lists, and sees that they are different. But which one is *larger*? The lists do not know that. One has to calculate digits after all. How many?

:::piece scales
:::

*Choose four numbers, two for each side of the scales.* Look for two sides that are very close and not equal. Look also for two sides that are equal, though the numbers on them are different. The last line multiplies the difference by its relatives, the numbers that one gets by turning signs.

:::try balance
When is $\sqrt a + \sqrt b = \sqrt c + \sqrt d$, with whole numbers $a, b, c, d \geq 1$? Find all possibilities.
+++ A hint
Pull out the squares, and use that nothing cancels.
+++ Ours
Write $\sqrt a = m\sqrt e$ and $\sqrt b = n\sqrt f$ with squarefree $e$ and $f$.

If $e \neq f$, then the right side must contain the same two roots with the same coefficients. So $c$ and $d$ are the numbers $a$ and $b$ again, in some order. If $e = f$, the left side is $(m + n)\sqrt e$. Then both roots on the right are multiples of $\sqrt e$ as well, $m'\sqrt e$ and $n'\sqrt e$ with $m' + n' = m + n$. For example $\sqrt2 + \sqrt{32} = \sqrt8 + \sqrt{18}$, where $1 + 4 = 2 + 3$.
:::

## All relatives together

Take $v = \sqrt{10} + \sqrt{11} - \sqrt5 - \sqrt{18}$. The difference is small, about $0.0002$. The primes in the drawer are $2$, $5$ and $11$. Turning their signs in all ways gives eight numbers:
$$\pm\sqrt{10} \pm \sqrt{11} \pm\sqrt5 \pm\sqrt{18},$$
but not with all signs. Since $\sqrt{10} = \sqrt2\sqrt5$ and $\sqrt{18} = 3\sqrt2$, the sign of $\sqrt{10}$ turns exactly if one of the signs of $\sqrt5$ and $\sqrt{18}$ turns and the other does not. Multiply the eight numbers. What comes out?

:::try product
Show, without multiplying, that the product is a whole number and not $0$.
+++ A hint
What happens to the product if one turns one more sign?
+++ Another hint
In every step of the multiplication only whole numbers stand in front of the roots. Which list belongs to a number that no turn can change?
+++ Ours
If one turns the sign of $\sqrt2$, the eight factors change places, and the product stays the same. The same holds for $\sqrt5$ and $\sqrt{11}$. The product has a list, with whole numbers in it, since products like $\sqrt{10}\sqrt5 = 5\sqrt2$ only make whole numbers. A number that is not changed by any turn has no root in its list: a root $\sqrt d$ with $d > 1$ contains some prime, and turning it would change that coefficient into its negative. So only the entry in front of $1$ is left, a whole number.

It is not $0$, because no factor is $0$. The list of $v$ is not empty, and turning signs does not empty a list.
:::

The product is $16$. Now think backwards. Seven of the factors are at most $\sqrt{10} + \sqrt{11} + \sqrt5 + \sqrt{18} < 13$. If the first factor were tiny, the product could not be $16$. *A number whose relatives are all of moderate size cannot come arbitrarily close to $0$.*

:::law A gap
Let $a_1, \ldots, a_k$ be whole numbers from $1$ to $N$, and let $v = \pm\sqrt{a_1} \pm \cdots \pm\sqrt{a_k}$ with some choice of signs. If $v \neq 0$, then
$$|v| \geq \frac1{(k\sqrt N)^{2^k - 1}} .$$
:::

:::try gap
Prove it.
+++ A hint
Several chains of turns may do the same to all the roots $\sqrt{a_1}, \ldots, \sqrt{a_k}$. Count each pattern of signs only once. How many patterns are there at most?
+++ Ours
Each chain of turns gives a pattern of signs for $\sqrt{a_1}, \ldots, \sqrt{a_k}$. There are at most $2^k$ patterns. Take one number for each pattern that occurs, and multiply them. One more turn exchanges the patterns among each other. So, as in our example, the product $P$ is a whole number, and it is not $0$. Hence $|P| \geq 1$.

The number $v$ is one of the factors. Each factor is at most $k\sqrt N$, and $k\sqrt N \geq 1$. There are at most $2^k - 1$ factors besides $v$. So $1 \leq |P| \leq |v| \cdot (k\sqrt N)^{2^k - 1}$.
:::

So the machine can decide which of two sums is larger. It calculates so many digits that the error is smaller than half of the gap. For the six roots at the beginning, with numbers up to $74$, it needs about $110$ digits after the point to be safe. In truth nine were enough.

This difference between $9$ and $110$ is a serious matter. The exponent $2^k - 1$ doubles with every new root. For ways with a hundred pieces nobody could calculate so many digits. Are they ever needed? In all examples that people have found, a small number of digits is enough. But [nobody can prove it](https://arxiv.org/abs/2312.02057), and so it is not known whether a computer can always tell quickly which of two ways on squared paper is shorter.

:::answer 1
You have looked at sums of roots from below, with fractions only. **What is a larger field, seen from a smaller one?** What does one see from there, and what does one not see?
:::

:::found
- Whether two sums of roots are equal is a question for the lists, and which is larger is a question for the digits
- A number and its relatives have a whole number as their product, so the number cannot be too close to nothing
- How close it can really come is an open question
:::

# Roots under roots
@ When does a nested root come apart?

The number $\sqrt{10 + \sqrt{84}}$ turned out to be $\sqrt3 + \sqrt7$. The root under the root has disappeared. Is this always possible? Try $\sqrt{3 + \sqrt5}$, and then $\sqrt{3 + \sqrt2}$.

If $\sqrt x + \sqrt y = \sqrt{a + \sqrt b}$ is to hold, one can square: $x + y + 2\sqrt{xy} = a + \sqrt b$. It is enough that
$$x + y = a \quad\text{and}\quad 4xy = b .$$
That is a question about a rectangle. Its sides $x$ and $y$ have the sum $a$, and its area is $\frac b4$.

:::piece nested
:::

*Move $a$ and $b$.* The piece draws the rectangle. For some $a$ and $b$ its sides are fractions, and the nested root comes apart. What do these pairs have in common?

:::try sides
Calculate the sides $x$ and $y$ from $a$ and $b$. When are they fractions? Take $\sqrt{3 + \sqrt5}$ apart.
+++ A hint
$(x - y)^2 = (x + y)^2 - 4xy$.
+++ Ours
$(x - y)^2 = a^2 - b$. So $x$ and $y$ are $\frac{a \pm \sqrt{a^2 - b}}2$. They are fractions exactly if $a^2 - b$ is the square of a fraction. For $a = 3$ and $b = 5$ we get $a^2 - b = 4$, so $x = \frac52$ and $y = \frac12$:
$$\sqrt{3 + \sqrt5} = \sqrt{\tfrac52} + \sqrt{\tfrac12} = \frac{\sqrt{10} + \sqrt2}2 .$$
For $\sqrt{3 + \sqrt2}$ we get $a^2 - b = 7$, which is not a square.
:::

So this way fails for $\sqrt{3 + \sqrt2}$. But perhaps another way works? The number might be a sum of three roots, or of ten, with fractions in front. Here it helps that we know the whole room of all such sums, and how to turn signs in it.

:::law Roots under roots
Let $a$ and $b$ be positive fractions with $a^2 > b$, and let $\sqrt b$ not be a fraction. The number $\sqrt{a + \sqrt b}$ is a sum of finitely many terms $c\sqrt d$, with fractions $c$ and whole numbers $d \geq 1$, exactly if $a^2 - b$ is the square of a fraction.
:::

We have seen one half. For the other, let $s = \sqrt{a + \sqrt b}$ be such a sum. Write $\sqrt b = \beta\sqrt e$ with a fraction $\beta > 0$ and a squarefree $e > 1$. Let $u$ be a turn that changes the sign of $\sqrt e$, and so of $\sqrt b$. Then $u(s)^2 = a - \sqrt b$. So for $r = \sqrt{a - \sqrt b}$ we have $u(s) = r$ or $u(s) = -r$. In any case $r$ is a sum of roots too. And
$$s r = \sqrt{(a + \sqrt b)(a - \sqrt b)} = \sqrt{a^2 - b} .$$

:::try nosquare
Suppose that $a^2 - b$ is not the square of a fraction. Then $sr = \gamma\sqrt f$ with a fraction $\gamma > 0$ and a squarefree $f > 1$. Take a turn $w$ that changes the sign of $\sqrt f$. So $w(s)\,w(r) = -sr$. Find a contradiction. Look first at the case that $w$ does not change $\sqrt b$.
+++ A hint
Turns can be done in any order, and doing one twice changes nothing. So if $u(s) = \varepsilon r$ with $\varepsilon = \pm1$, then $u(r) = \varepsilon s$.
+++ Another hint
If $w$ leaves $\sqrt b$ alone, then $w(s) = \pm s$. Now apply $u$ to this.
+++ Ours
Let $u(s) = \varepsilon r$. Applying $u$ again gives $s = \varepsilon u(r)$, so $u(r) = \varepsilon s$.

*First case: $w$ leaves $\sqrt b$ alone.* Then $w(s)^2 = s^2$, so $w(s) = \delta s$ with $\delta = \pm1$. Now $w(r) = \varepsilon\,w(u(s)) = \varepsilon\,u(w(s)) = \varepsilon\delta\,u(s) = \delta r$. So $w(s)w(r) = \delta^2 sr = sr$, and not $-sr$.

*Second case: $w$ changes the sign of $\sqrt b$.* Then we can take $w$ itself as $u$, with its own $\varepsilon$. So $w(s) = \varepsilon r$ and $w(r) = \varepsilon s$, and again $w(s)w(r) = sr$.

Both cases contradict $w(sr) = -sr$. So $a^2 - b$ is the square of a fraction.
:::

So $\sqrt{3 + \sqrt2}$ is a really new number. No sum of square roots of whole numbers is equal to it, however long it may be.

## A cube root under a cube root

With cube roots, some very surprising formulas are true. This one is due to [Srinivasa Ramanujan](https://en.wikipedia.org/wiki/Nested_radical):
$$\sqrt[3]{\sqrt[3]2 - 1} = \sqrt[3]{\tfrac19} - \sqrt[3]{\tfrac29} + \sqrt[3]{\tfrac49} .$$

:::try ramanujan
Prove it. Write $c = \sqrt[3]2$. The right side is $\frac{1 - c + c^2}{\sqrt[3]9}$. So you have to show that $(1 - c + c^2)^3 = 9(c - 1)$.
+++ A hint
Do not multiply out. What is $(1 + c)(1 - c + c^2)$? And what is $(c - 1)(c^2 + c + 1)$?
+++ Another hint
$(1 + c)^3 = 1 + 3c + 3c^2 + 2$.
+++ Ours
$(1 + c)(1 - c + c^2) = 1 + c^3 = 3$, so $1 - c + c^2 = \frac3{1 + c}$. Next, $(1 + c)^3 = 3 + 3c + 3c^2 = 3(1 + c + c^2)$, and $(c - 1)(1 + c + c^2) = c^3 - 1 = 1$. So $(1 + c)^3 = \frac3{c - 1}$. Together
$$(1 - c + c^2)^3 = \frac{27}{(1 + c)^3} = 9(c - 1) .$$
:::

How does one *find* such a formula? In 1989 Susan Landau gave the first [method](https://en.wikipedia.org/wiki/Nested_radical) that decides for every nested root whether it can be written with fewer layers. It works as we did, only with more general exchanges than a change of sign. One looks at the room in which the number lies, and asks what can be moved in it.

:::found
- $\sqrt{a + \sqrt b}$ comes apart exactly if $a^2 - b$ is a square, and then into two roots
- To show that something is impossible with sums of any length, one needs a view of the whole room
- A formula that looks like a miracle may have a proof of three lines
:::

# Nothing gets lost
@ Which numbers lie between a small field and a large one?

I think of the number $a = \sqrt[3]2$. I do not tell you $a$. I tell you only $b = a + a^2$. You may add, subtract, multiply and divide, with $b$ and with fractions, as often as you like. You may not take roots. Can you get $a$ back?

:::try back
Try it. Calculate $b^2$ first.
+++ A hint
$a^3 = 2$, so $a^4 = 2a$.
+++ Ours
$b^2 = a^2 + 2a^3 + a^4 = a^2 + 4 + 2a$. So $b^2 - b = 4 + a$, and
$$a = b^2 - b - 4 .$$
With numbers: $a = 1.2599\ldots$, $b = 2.8473\ldots$, $b^2 = 8.1072\ldots$ 
:::

Was this luck? Perhaps $a - 3a^2$ hides $a$ better.

:::piece recover
:::

*Choose how $b$ is mixed from $a$ and $a^2$.* The piece finds a way back, if there is one.

:::try noluck
There always seems to be a way back, unless $b = 0$. Try to explain it before you read on. What would it mean for the number $a$ if some mixture lost it?
+++ A hint
In the formula of the piece there is a denominator. When would it be $0$?
+++ Ours
For $b = ua + va^2$ one finds $a = \frac{4uv^2 + u^2b - vb^2}{u^3 - 2v^3}$. The denominator is $0$ only if $u^3 = 2v^3$. For $v \neq 0$ this would make $\frac uv$ a fraction with the cube $2$, and there is none. For $v = 0$ it gives $u = 0$.

This explains it for our mixtures. The reason that follows needs no formula.
:::

## Rooms in rooms

Write $K(b)$ for the smallest field that contains the field $K$ and the number $b$. If $b$ lies in a finite room over $K$, then all numbers of $K(b)$ are polynomials in $b$ with coefficients in $K$, for these polynomials form a finite room, and so a field.

Let $K$ be a field, $M$ a larger one, and $L$ a still larger one. Let $M$ be a room of size $m$ over $K$, and $L$ a room of size $n$ over $M$.

:::law Sizes multiply
Then $L$ is a room of size $mn$ over $K$.
:::

:::try multiply
Prove it. Which $mn$ numbers will do?
+++ A hint
Take $x_1, \ldots, x_m$ for $M$ over $K$ and $y_1, \ldots, y_n$ for $L$ over $M$.
+++ Ours
Take the products $x_iy_j$. A number of $L$ is $\sum_j \mu_jy_j$ with $\mu_j$ in $M$, and each $\mu_j$ is $\sum_i c_{ij}x_i$ with $c_{ij}$ in $K$. So every number of $L$ is $\sum c_{ij}x_iy_j$. If such a sum is $0$, then first all $\mu_j$ are $0$, because the $y_j$ are independent over $M$, and then all $c_{ij}$ are $0$, because the $x_i$ are independent over $K$. (The same is in the library, [with an example](A:fld.extensions.product-basis).)
:::

Now the puzzle solves itself. The numbers $r + sa + ta^2$ with $a = \sqrt[3]2$ form a room of size $3$ over the fractions $\mathbb Q$. Here $1, a, a^2$ are independent: otherwise $a$ would have an equation of degree $1$ or $2$. The polynomial $x^3 - 2$ would then have a factor of smaller degree, and so a root that is a fraction. Between $\mathbb Q$ and this room lies $\mathbb Q(b)$. Its size $m$ divides $3$. If $m = 1$, then $b$ is a fraction. If $m = 3$, then $\mathbb Q(b)$ is the whole room and contains $a$.

*If the size is a prime number, there is nothing between.* Every number that is not a fraction contains the full information about all others.

:::try hide
Now let $a = \sqrt[4]2$. Find a mixture $b$ of $1, a, a^2, a^3$ that is not a fraction and from which $a$ can *not* be got back. How do you prove that it cannot?
+++ A hint
The size of the room is $4 = 2 \cdot 2$.
+++ Ours
$b = a^2 = \sqrt2$. From $b$ and fractions one only gets numbers $r + s\sqrt2$. If $a$ were one of them, then the room of $a$ would have size at most $2$, and $a$ would have an equation of degree at most $2$ with fractions as coefficients. The polynomial $x^4 - 2$ would then have a factor of degree $1$ or $2$ with such coefficients. In the real numbers $x^4 - 2 = (x - a)(x + a)(x^2 + \sqrt2)$. So a factor of degree $1$ or $2$ is one of the three, or $x^2 - \sqrt2$, up to a constant. None of them has only fractions as coefficients.
:::

:::try strangers
The equation $x^5 - x - 1 = 0$ is shortest possible for its solutions: over $\mathbb Q$ the polynomial has no factors of smaller degree. Show that this stays so if one allows $\sqrt[3]2$ in the coefficients.
+++ A hint
Let $z$ be a solution. How large is the room of $z$ and $\sqrt[3]2$ together? Look at it from two sides.
+++ Ours
Let $K = \mathbb Q(\sqrt[3]2)$, and let $k$ be the size of $K(z)$ over $K$. Then $K(z)$ has the size $3k$ over $\mathbb Q$. It contains $\mathbb Q(z)$, which has the size $5$. So $5$ divides $3k$, and $5$ divides $k$. But $k \leq 5$, since $z$ has an equation of degree $5$. So $k = 5$, and no shorter equation with coefficients in $K$ exists.
:::

## Worlds with finitely many numbers

There are fields with finitely many numbers. The remainders modulo a prime $p$ form one, $\mathbb F_p$. If such a field $K$ with $q$ numbers lies in a larger finite field $L$, then $L$ is a finite room over $K$. If its size is $n$, there are $q$ choices for each of the $n$ coefficients, and so $L$ has exactly $q^n$ numbers.

:::try sixtyfour
A field with $64$ numbers contains $\mathbb F_2$. Which sizes can the fields between them have?
+++ Ours
$64 = 2^6$. A field $M$ between has $2^m$ numbers, and $m$ divides $6$, because sizes multiply. So $M$ has $2$, $4$, $8$ or $64$ numbers. There cannot be a field with $16$ or $32$ numbers inside. That $4$ and $8$ do occur is [also true](A:fld.finite.inclusion).
:::

:::answer 2
You have seen when nothing lies between two fields. **What is a larger field, seen from a smaller one?** What does the size of the room decide, and what does it leave open?
:::

:::found
- The sizes of rooms in rooms multiply, so the sizes in between are divisors
- In a room of prime size every new number contains all the others
- A finite field over which another has the size $n$ gives it a number of elements that is an $n$th power
:::

# One total tells all
@ Can a scale see which coins are in a bag?

In a strange country there are four kinds of coins. Somebody puts three coins into a bag, perhaps all of one kind, and closes it. You may put the bag on a scale, and the scale shows the total in grams. *How heavy should the coins be, in whole grams, so that the total always tells you which three are inside?*

With the weights $1$, $2$, $3$, $4$ it does not work, for $1 + 1 + 4 = 2 + 2 + 2$. And nobody wants to carry heavy coins.

:::piece bag
:::

*Choose the weights.* If you press one more than there are kinds, your oldest choice leaves. Below, each bag is a small block that stands above its total. Blocks on top of each other are bags that the scale cannot tell apart. Try to get them all onto the ground, and then to make the heaviest coin lighter.

:::try powers
Here is a choice that always works: $1, 4, 16, 64$ grams, and so on, each weight four times the one before. Why does it work? And why would nobody want it for a hundred kinds?
+++ A hint
How often can each weight occur in a bag? How do we write numbers with the digits $0, 1, 2, 3$?
+++ Ours
Each weight occurs $0$, $1$, $2$ or $3$ times. So these numbers are the digits of the total, if it is written with base $4$. And a number has only one way of being written in base $4$. But the weight of the hundredth coin is $4^{99}$ grams, which is a number with $60$ digits. The whole earth weighs less.
:::

How light can the coins possibly be? For $q$ kinds of coins there are at least $\frac{q^3}6$ different bags, because each bag can be laid out in at most $6$ orders, and there are $q^3$ rows of three coins. If the heaviest coin weighs $W$ grams, then no total is above $3W$. All totals are to be different, so $3W \geq \frac{q^3}6$. For $q = 101$ this gives $W > 57{,}000$. So some coin weighs more than $57$ kilograms. That is a strange currency, but it is very far from $4^{99}$. Is there anything in between?

## A product that knows its factors

Totals forget a lot. *Products* remember: a product of three polynomials $(x + a)(x + b)(x + c)$ tells us its factors, for a polynomial has only one set of roots. And there is a bridge between the two. In the powers of one number, to multiply is to add:
$$z^u \cdot z^v \cdot z^w = z^{u + v + w} .$$
So we look for a world in which the numbers $z + a$ are powers of one single number.

Let $K$ be a field with $q$ numbers, and let $L$ be a larger one which has the size $3$ over $K$. So it has $q^3$ numbers. All of them except $0$ are the powers of a single one, which we call $z$ (this is so [in every finite field](A:grp.abelian.finite-subgroup-of-field-cyclic)). For each $a$ in $K$ the number $z + a$ is not $0$, so it is a power of $z$:
$$z + a = z^{w(a)}, \qquad 1 \leq w(a) \leq q^3 - 1 .$$
Let there be one kind of coin for each number $a$ of $K$, and let it weigh $w(a)$ grams.

:::try bags
Show that two different bags of three coins never have the same total.
+++ A hint
If the totals of the bags $a, b, c$ and $a', b', c'$ are equal, which two products are equal?
+++ Another hint
Multiply out both products. The two $z^3$ cancel. In a room of size $3$, what do you know about $1$, $z$ and $z^2$?
+++ Ours
If the totals are equal, then
$$(z + a)(z + b)(z + c) = (z + a')(z + b')(z + c') .$$
Multiply out and subtract. The two $z^3$ cancel, and $c_2z^2 + c_1z + c_0 = 0$ remains, with coefficients in $K$. Now $z$ is not in $K$, since its powers are all of $L$ except $0$. The field $K(z)$ is all of $L$. So the shortest equation of $z$ over $K$ has the degree $3$, and $1, z, z^2$ are independent. Hence $c_2 = c_1 = c_0 = 0$.

So the two *polynomials* $(x + a)(x + b)(x + c)$ and $(x + a')(x + b')(x + c')$ are the same, and then they have the same roots, each equally often. The two bags are the same.
:::

What happened there? Three factors make a polynomial of degree $3$. The room has only three directions, so there is no place for $z^3$ as a direction of its own. But the leading term is the same for both bags, and it drops out. *What remains fits into the room exactly.* With a room of size $2$ it would be too narrow.

Nothing in this depends on the number three.

:::law One total tells all
Let $q$ be a power of a prime and $h \geq 2$. There are $q$ whole numbers from $1$ to $q^h - 1$ with this property: if one adds $h$ of them, where a number may be taken several times, then the total determines which ones were taken, and how often.
:::

For $q = 101$ and $h = 3$ no coin weighs more than $101^3 - 1 = 1{,}030{,}300$ grams. That is about a tonne. We had seen that $57$ kilograms are not enough. So the field does not find the best weights, but it is wrong only by a factor that stays the same, however many kinds there are. Raj Chandra Bose and Sarvadaman Chowla [published this construction](https://arxiv.org/abs/math/0407117) in 1962.

:::try counting
Show that the factor never gets worse, if the number $h$ of coins in a bag stays the same: for $q$ kinds of coins the heaviest one weighs at least $\frac{q^h}{h \cdot h!}$ grams.
+++ Ours
There are $q^h$ rows of $h$ coins, and each bag belongs to at most $h!$ rows. So there are at least $\frac{q^h}{h!}$ bags. Their totals are different whole numbers from $1$ to $hW$, where $W$ is the largest weight. So $hW \geq \frac{q^h}{h!}$.
:::

## Reading the scale

Take the field $K$ with the numbers $0, 1, 2, 3, 4$, in which one calculates modulo $5$, and let $z$ satisfy $z^3 = z + 2$. In the field $L$ with $125$ numbers the powers of this $z$ reach everything except $0$, and one finds
$$z = z^1, \quad z + 1 = z^{105}, \quad z + 2 = z^3, \quad z + 3 = z^8, \quad z + 4 = z^{49} .$$
So the coins of the five kinds $0, 1, 2, 3, 4$ weigh $1$, $105$, $3$, $8$ and $49$ grams.

:::try thebag
The scale shows $53$ grams. One calculates $z^{53} = z^2 + 4z + 2$. Find the three coins *without trying*, by solving an equation.
+++ A hint
The product $(x + a)(x + b)(x + c)$ has the value $z^2 + 4z + 2$ at $x = z$. But it has the degree $3$. What is $z^3 - z - 2$?
+++ Ours
The polynomial $x^3 - x - 2$ has the value $0$ at $z$. So $x^3 - x - 2 + x^2 + 4x + 2 = x^3 + x^2 + 3x$ has the right value and begins with $x^3$. By what we have proved there is only one such polynomial, and it is the product. It is $x(x^2 + x + 3)$, and modulo $5$ we have $x^2 + x + 3 = x^2 + 6x + 8 = (x + 2)(x + 4)$. So the coins are of the kinds $0$, $2$ and $4$. Indeed $1 + 3 + 49 = 53$.
:::

So whoever knows the field reads the bag by looking for the roots of a polynomial. Whoever knows only the list of weights has to try. In 1984 Benny Chor and Ronald Rivest [built a secret writing](https://people.csail.mit.edu/rivest/pubs/CR84.pdf) on this difference. The weights were mixed and published, and how they had been made was kept secret. It held for some years. Then Serge Vaudenay [showed](https://infoscience.epfl.ch/entities/publication/21409feb-d421-4d89-a375-b986c710e695/articledetails) how to break it for the sizes that had been proposed.

:::found
- In a room of size $h$ the numbers $1, z, \dots, z^{h-1}$ are independent, if $z$ generates the room, and so a product of $h$ factors $z + a$ knows its factors
- Written as powers of one number, products become totals, and weights come out that no two bags can confuse
- Such weights are as light as possible, up to a factor that does not depend on the number of kinds
:::

# A number that satisfies nothing
@ What if there is no equation at all?

I think of a polynomial with fractions as coefficients. It may be as long as you like, for instance $p(x) = \frac12x^7 - 3x^2 + 5$. I will tell you *one* of its values, exactly. At which number should you ask for the value?

:::try oneask
Is $x = 1$ a good choice? Or $x = \sqrt2$? Is there a number for which one value is enough?
+++ A hint
If two polynomials have the same value there, what does their difference have?
+++ Ours
At $x = 1$ you learn only the sum of the coefficients. At $\sqrt2$ the polynomials $p(x)$ and $p(x) + x^2 - 2$ have the same value. In general, if $a$ satisfies an equation $f(a) = 0$, then $p$ and $p + f$ cannot be told apart at $a$.

So take a number without an equation, such as $\pi$, which [satisfies none](A:nt.transc.values). If $p(\pi) = q(\pi)$, then $\pi$ satisfies $p - q = 0$, and so $p - q$ is the zero polynomial. One exact value determines $p$. (To find $p$ from it is another matter. No finite number of digits is enough.)
:::

A number that satisfies no equation with coefficients in $K$ is called *transcendental* over $K$. The others are called *algebraic*. The powers $1, a, a^2, \ldots$ of a transcendental number all go in new directions. So no finite room contains it. And there counting room comes to an end.

:::try noreach
Let $R$ be the set of all numbers $p(\pi)$, where $p$ is a polynomial with fractions as coefficients. Is it closed under sums and products? Is it a field? What happens to the argument "a multiplication that loses nothing reaches everything"?
+++ Ours
Sums and products stay in it. Multiplication by $\pi$ loses nothing. But it does not reach $1$: from $\pi\,p(\pi) = 1$ would follow the equation $x\,p(x) - 1 = 0$ for $\pi$, and this polynomial is not zero, as its value at $0$ is $-1$. So $R$ is not a field. In a space without a finite size a map can lose nothing and still miss something, as the map $n \mapsto n + 1$ of the numbers $0, 1, 2, \ldots$ misses $0$.
:::

:::read R:dev.fld.extensions.one-element.one-equation-or-none | What can one new element satisfy?
Exactly one shortest equation, or none. There both cases are built up side by side.
:::

## No way out by equations

Take an equation whose coefficients are themselves strange, such as
$$x^5 - \sqrt2\,x + \sqrt[3]3 = 0 .$$
Does its solution also satisfy an equation with *fractions* as coefficients? Or does one get to ever new numbers in this way?

:::law Taken twice
If a number satisfies an equation $x^n + c_{n-1}x^{n-1} + \cdots + c_0 = 0$ with $n \geq 1$ whose coefficients are algebraic over $K$, then it is itself algebraic over $K$.
:::

:::try twice
Prove it by counting room. For the equation above, how large can the degree of the new equation be at most?
+++ A hint
Let in one coefficient after the other.
+++ Ours
Let in $c_0$. It is algebraic over $K$, so $K(c_0)$ is a finite room over $K$: high powers of $c_0$ can be replaced by lower ones. Then let in $c_1$. It is algebraic over $K$, and even more so over $K(c_0)$, so the next field is a finite room over the one before. After $n$ steps all coefficients are in, and one more step lets in the solution $x$. Sizes multiply, so all this is one finite room over $K$. In a finite room every number has an equation.

In the example the steps have sizes at most $2$, $3$ and $5$. So there is an equation of degree at most $30$.
:::

So the algebraic numbers are a world of their own. Sums, products and quotients stay in it, and so do the solutions of equations. Whoever wants to leave it needs something other than an equation. And whoever has left it does not come back by calculating:

:::try stayout
Let $a$ be transcendental over $K$, and let $f$ be a polynomial of degree at least $1$ with coefficients in $K$. Show that $f(a)$ is transcendental too.
+++ A hint
Suppose that $r = f(a)$ is algebraic. Which equation does $a$ satisfy then?
+++ Ours
The number $a$ satisfies the equation $f(x) - r = 0$. Its coefficients are algebraic, if $r$ is, and its degree is at least $1$. Then $a$ would be algebraic, by the law. So $\pi^2$, $\pi^3 - \pi$ and $\frac12\pi^7 + 5$ are all transcendental.
:::

## Two that come from one

The numbers $u = \pi^2 + 1$ and $v = \pi^3 - \pi$ satisfy no equation, each for itself. But do they satisfy one *together*? Is there a polynomial $F(x, y)$, not zero, with fractions as coefficients and $F(u, v) = 0$?

:::try together
Find an answer for these two. Then show that it is always so for two numbers $u = f(\pi)$ and $v = g(\pi)$ with polynomials $f$ and $g$.
+++ A hint
For the general question, count. How many products $u^iv^j$ are there with $i, j \leq n$? In which room do they lie?
+++ Another hint
Polynomials in $\pi$ of degree at most $D$ form a space of size $D + 1$.
+++ Ours
Here $v = \pi(\pi^2 - 1)$, so $v^2 = \pi^2(\pi^2 - 1)^2 = (u - 1)(u - 2)^2$.

In general let $d$ and $e$ be the degrees of $f$ and $g$. The products $u^iv^j$ with $i$ and $j$ from $0$ to $n$ are $(n + 1)^2$ in number, and each is a polynomial in $\pi$ of degree at most $n(d + e)$. They lie in a space of dimension $n(d + e) + 1$. For $n = d + e$ we have $(n + 1)^2 > n^2 + 1$ if $n \geq 1$. So the products are not independent (or two of them are equal), and this gives an equation $F(u, v) = 0$. If $n = 0$, both $u$ and $v$ are fractions, and $F = x - u$ will do.
:::

One free number is not enough to feed two. So there is a second kind of size, for worlds without a finite room: how many numbers one can choose that satisfy no equation together. Seen from $\mathbb Q$, all numbers made from $\pi$ have only *one* such freedom.

:::found
- A number without an equation keeps all its powers apart, and one value there determines a polynomial
- Equations with algebraic coefficients lead to nothing new
- Where no finite room exists, one counts freedoms in place of directions
:::

# Your turn
@ What can be known by counting room?

Three times a question that seemed to need calculation was answered by asking how much room there is. For the problems that follow it is worth asking the same before anything is calculated.

## Four problems

:::try even
**A way home.** On squared paper you walk along straight pieces from crossing to crossing and return to the start. The total length is a whole number. Show that it is even.
+++ A hint
You know already that every piece has a whole length.
+++ Another hint
If $m^2 = a^2 + b^2$, compare $m$ with $a + b$ modulo $2$.
+++ Ours
Each piece has a whole length $m$ with $m^2 = a^2 + b^2$, where $a$ and $b$ are the steps along and across, perhaps negative. Modulo $2$ a number and its square, and also its negative, are the same. So $m$ and $a + b$ are both even or both odd. Now add over all pieces. The sum of all $a$ is $0$ and the sum of all $b$ is $0$, because the way returns. So the sum of all $m$ is even.
:::

:::try manyroots
**A long sum.** Let $n \geq 2$ and $s = \sqrt1 + \sqrt2 + \sqrt3 + \cdots + \sqrt n$. Show that the smallest degree of an equation for $s$ with fractions as coefficients is $2^k$, where $k$ is the number of primes up to $n$.
+++ A hint
There are $2^k$ chains of turns. Can two of them give the same number?
+++ Another hint
In the list of $s$ no entry is negative. So a turn that changes anything makes $s$ smaller.
+++ Ours
The room of the $k$ primes has the size $2^k$, so there is an equation of degree at most $2^k$.

For each set of primes there is a chain $t$ of turns that turns exactly these primes. These are $2^k$ chains. If the set is not empty, let $p$ be in it. Then $\sqrt p$ occurs in $s$ with a positive coefficient, and its sign turns. No other sign becomes better, because all coefficients of $s$ are positive or $0$. So $t(s) < s$. Now let $t(s) = t'(s)$ for two chains. Apply $t'$ to both sides. Doing $t'$ twice changes nothing, so $t'(t(s)) = s$. By what we have just seen, $t'$ followed by $t$ turns nothing, and so $t = t'$. So $s$ has $2^k$ different relatives, and every equation for $s$ is true for all of them. Its degree is at least $2^k$.
:::

:::try uncounted
**Nobody counted.** There are $q$ kinds of coins, and $q$ is a power of a prime. This time somebody puts *at most* three coins into the bag, and you are not told how many, perhaps none. Find weights below $q^4$ grams with which the total still tells everything. Why would the weights from the field with $q^3$ numbers not be a safe choice?
+++ A hint
Products of different length have different leading terms. They do not cancel any more.
+++ Another hint
Give the room one direction more.
+++ Ours
Take a field $L$ of size $4$ over the field $K$ with $q$ numbers, let $z$ be a number whose powers are all of $L$ except $0$, and let $z + a = z^{w(a)}$ with $1 \leq w(a) \leq q^4 - 1$. If two bags have the same total, the two products of at most three factors $z + a$ are equal (for the empty bag the product is $1$). Both are polynomials in $z$ of degree at most $3$. As $1, z, z^2, z^3$ are independent over $K$, the two polynomials are the same. So they have the same degree and the same roots, and the bags are equal.

In the field of size $3$ the power $z^3$ is no direction of its own. There $z^3 = z + 2$ held for $q = 5$. So three coins of the kind $0$ weigh $1 + 1 + 1 = 3$ grams, and a single coin of the kind $2$ weighs $3$ grams as well.
:::

:::try fourth
**What can be hidden.** Let $a = \sqrt[4]2$ and $b = w + xa + ya^2 + za^3$ with fractions $w, x, y, z$. Show that $a$ can be got back from $b$ by calculating exactly if $x \ne 0$ or $z \neq 0$.
+++ A hint
If $a$ cannot be got back, then $\mathbb Q(b)$ has the size $1$ or $2$. Suppose it is $2$. Which equation does $a$ have over $\mathbb Q(b)$, and which are its solutions?
+++ Another hint
All numbers of $\mathbb Q(b)$ are real. The solutions of $x^4 = 2$ are $a, -a, ia, -ia$.
+++ Ours
If $x = z = 0$, then $b$ lies in $\mathbb Q(\sqrt2)$, and this field does not contain $a$.

Let $a$ not be in $M = \mathbb Q(b)$. The size of $M$ divides $4$ and is not $4$. If it is $1$, then $b$ is a fraction, and $x = y = z = 0$. If it is $2$, then the room of $a$ has the size $2$ over $M$, and $a$ satisfies an equation $t^2 + ct + d = 0$ with $c$ and $d$ in $M$, but none of degree $1$. Division with remainder shows that $t^2 + ct + d$ is a factor of $t^4 - 2$. So its other solution is $-a$, $ia$ or $-ia$. The coefficient $d$ is the product of the two solutions, and it is real, since $M$ lies in the real numbers. So the other solution is $-a$, and $d = -a^2 = -\sqrt2$. Therefore $\sqrt2$ is in $M$. As $M$ has the size $2$, it is $\mathbb Q(\sqrt2)$. So $b = r + sa^2$, and $x = z = 0$ because the lists are unique.
:::

## Still open

- **Coins, again.** Let there be two coins in the bag, and let no coin weigh more than $N$ grams. How many kinds can there be, if the total is to tell everything? The fields give about $\sqrt N$, and this is right up to a smaller term. Paul Erdős asked whether it is right up to a *constant*. In December 2026 the best bound had [$\sqrt N$ and a little less than $\sqrt[4]N$](https://arxiv.org/abs/2612.41028) in addition. For three coins one does not even know [with which factor](https://arxiv.org/abs/2105.03706) the number grows.
- **Shorter ways.** Can a computer always decide *quickly* which of two sums of square roots is larger? This is Problem 33 in a [list of open problems](https://topp.openproblem.net/p33) in geometry.

:::answer 3
Again, without looking at what you wrote before. **What is a larger field, seen from a smaller one?** What can one know about its numbers without calculating any of them? And what stays hidden from below?
:::

:::ours
A space. Its points are numbers, and the coordinates come from the small field. If finitely many coordinates are enough, very much follows from that alone. One can divide, because a multiplication that loses nothing has no room to miss anything. Every number has an equation, because its powers have no room to stay independent. Sizes of rooms in rooms multiply, so there is often nothing in between, and then every new number contains all others. And because $1, z, z^2$ keep apart, a single total could tell which coins are in a bag, in a puzzle where no field seemed to occur.

From below one does not see everything. The space alone does not know how its points are multiplied, and the coordinates do not know which of two numbers is larger. $\sqrt2$ and $-\sqrt2$ look alike. We made use of that: what is true for a number is true for all its relatives, and so a nonzero sum of roots cannot be too close to $0$, and a nested root shows whether it comes apart.

If a number satisfies no equation, there is no finite room for it. Then one counts something else: how many numbers can be chosen freely, before all others depend on them.
:::

:::found
- To see a field from below is to count: directions, if there are finitely many, and otherwise freedoms
- Counting room proves that something exists, without saying which. Calculating comes afterwards
- What looks the same from below is a tool, and not only a loss
:::
