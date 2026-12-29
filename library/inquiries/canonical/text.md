title: The same move
question: When are two operators the same up to a change of basis?
design: canonical
needs: matrices and their products, a basis, calculating modulo a prime
colour: #59408a
form: chapters

# The picture comes back
@ Can one stir something so that nothing is lost?

Take a picture with $24$ times $24$ points. The point in the column $x$ and the row $y$, both counted from $0$ to $23$, moves to the place
$$(2x + y,\; x + y) ,$$
and whatever runs out of the picture on one side comes in again on the other. So one calculates modulo $24$. Vladimir Arnold drew the head of a cat for this, and since then it is called the cat map.

:::piece cat
:::

*Press "One step" a few times.* The cat is torn to pieces and stirred, until only a grey noise is left. Go on. Then choose another size.

After twelve steps the cat is back, and not a hair is missing. With $25$ points in place of $24$ one has to wait for fifty steps, and with $29$ only for seven. What is behind this?

:::try back
Show that the picture comes back for every size $N \geq 1$.
+++ A hint
First show that no two points go to the same place. How does one find out where a point has come from?
+++ Another hint
There are only finitely many pictures that can arise. So at some time one comes for the second time.
+++ Ours
From $u = 2x + y$ and $v = x + y$ one gets $x = u - v$ and $y = 2v - u$. So one can calculate back, and the step only exchanges the points. Call it $A$, and let $A^k$ be $k$ steps.

There are only finitely many ways to exchange $N^2$ points. So among $A, A^2, A^3, \dots$ two are equal, say $A^j = A^k$ with $j < k$. Take back $j$ steps on both sides. Then $A^{k-j}$ leaves every point in its place.
:::

This proof says nothing about *when* the picture comes back. It would be true for every way of exchanging the points. To know more one must understand this particular step. In the picture it looks like chaos. But that may be due to us. Perhaps we only look at it from a bad side.

:::try reverse
Let the film run backwards. The step back is $(x, y) \mapsto (x - y,\, 2y - x)$. Show that it is the same move as the step forward, if one turns the picture by a quarter first and turns it back at the end.
+++ A hint
The quarter turn is $T(x, y) = (y, -x)$. Compare "first the step back, then $T$" with "first $T$, then the step forward".
+++ Ours
First $T$, then the step forward: $(x, y) \mapsto (y, -x) \mapsto (2y - x,\; y - x)$. First the step back, then $T$: $(x, y) \mapsto (x - y,\, 2y - x) \mapsto (2y - x,\; y - x)$. They are the same. So $TA^{-1} = AT$, or $A^{-1} = T^{-1}AT$. If somebody looks at the picture turned in this way, they cannot tell the film from the one that runs backwards. (This is a quarter turn about the point $(0, 0)$ in the corner, calculated modulo $N$ like everything here. If one turns the square itself about its middle, one row comes to stand on the other side, and one has to push the picture back by this row.)
:::

So two moves can look quite different and still be the same, seen from another side. That is what we want to understand.

:::answer 0
A first answer, however rough. **When are two moves the same, up to the way in which one looks at them?** What would have to agree in both?
:::

# Other names
@ How does one recognise a move if the points have been renamed?

Here are two moves of seven points. Each arrow says where a point goes.

:::piece names
:::

*On the right side you may exchange the names of two points: press one after the other.* The right side is then drawn again with the numbers in their old order. So on the paper the arrows move and the numbers stay. But it is still the same move, and only two names have been exchanged. Can both sides be made to agree?

For points it is easy to say what counts. Follow a point until it comes back. This gives a *cycle*. The names do not matter, but the lengths of the cycles do.

:::try cycles
Two ways $f$ and $g$ of exchanging the same finitely many points are given. Show: one can rename the points so that $f$ becomes $g$ exactly if both have equally many cycles of each length.
+++ A hint
If $r$ is the renaming, then $g$ does the following: back to the old name, then $f$, then to the new name. So $g(r(x)) = r(f(x))$.
+++ Ours
If $g(r(x)) = r(f(x))$ for all $x$, then $r$ takes the cycle $x, f(x), f(f(x)), \dots$ to a cycle of $g$ of the same length. So the lengths agree.

Conversely, pair each cycle of $f$ with a cycle of $g$ of the same length. In each pair choose a point on both, $x$ and $y$, and put $r(x) = y$, $r(f(x)) = g(y)$, and so on. When one has gone round, both are back at the same time, since the lengths are equal. So $r$ is well defined, and it renames $f$ into $g$.
:::

One can also find out without following a single point:

:::try counting
Let $F_k$ be the number of the points that are back in their place after $k$ steps. Show that $F_1, F_2, F_3, \dots$ determine how many cycles of each length there are.
+++ A hint
When is a point on a cycle of length $d$ back after $k$ steps?
+++ Ours
A point on a cycle of length $d$ is back after $k$ steps exactly if $d$ divides $k$. If $c_d$ is the number of cycles of length $d$, then
$$F_k = \sum_{d \text{ divides } k}d\,c_d .$$
So $F_1 = c_1$, and $F_k = k\,c_k + (\text{terms with smaller } d)$. One after the other one calculates $c_1, c_2, c_3, \dots$
:::

## Names of a space

Now to linear moves of a space. There the points of the space are named by lists of numbers, and a basis says how. Whoever takes another basis gives other names to all points at once, by an invertible table $P$. The move that was called $A$ is then called $PAP^{-1}$: first back to the old names, then $A$, then to the new names.

Two tables $A$ and $B$ with $B = PAP^{-1}$ are called *similar*. They describe the same move with different names. Before one looks for $P$, one looks for something in which the two differ.

:::try trace
Let $t(A)$ be the sum of the numbers on the diagonal of a square table $A$. Show that $t(AB) = t(BA)$, and conclude that similar tables have the same $t$.
+++ Ours
In $t(AB)$ the products $a_{ij}b_{ji}$ are added up over all $i$ and $j$, and in $t(BA)$ the products $b_{ji}a_{ij}$, over all $j$ and $i$. These are the same. So
$$t\bigl(P(AP^{-1})\bigr) = t\bigl((AP^{-1})P\bigr) = t(A) .$$
:::

So the sum on the diagonal belongs to the move and not to the names. It is called the *trace*. The determinant is such a number too, since $\det(PAP^{-1}) = \det P\det A\,(\det P)^{-1}$. And so are the trace and the determinant of $A^2$, of $A^3$, and so on.

The trace counts something also for the cat. Now let the picture have infinitely many points: all $(x, y)$ with real coordinates from $0$ up to, but not including, $1$. The step is the same, calculated modulo $1$. Most points never return. But some do.

:::try returning
Let $A = \begin{pmatrix} 2 & 1\\ 1 & 1\end{pmatrix}$ be the step of the cat. Show that after $k \geq 1$ steps exactly $t(A^k) - 2$ points of this picture are back in their place. How many are these for $k = 1, 2, 3$?
+++ A hint
Let $M = A^k - 1$. We look for the points $v$ of the square for which $Mv$ has whole coordinates.
+++ Another hint
What does $M$ do with the area of the square? And how evenly is the picture covered by its image, if one calculates modulo $1$?
+++ Ours
A point $v$ is back exactly if $Mv = A^kv - v$ has whole coordinates.

*How large is the image?* $M$ multiplies areas by $|\det M|$. For a table $B$ with two rows, the trace $t$ and the determinant $d$ we have $\det(B - 1) = d - t + 1$. Here $d = 1$, so $\det M = 2 - t(A^k)$. No entry becomes smaller if one multiplies a table of positive whole numbers by $A$, so $t(A^k) \geq t(A) = 3$ and $\det M \neq 0$.

*Covered evenly.* Calculate modulo $1$. Since $M$ has whole entries, points that agree modulo $1$ have images that agree modulo $1$. And since $M$ is invertible over the real numbers, every point $w$ is hit. It is also hit equally often: if $Mu = w$, then the points sent to $w$ are the $u + v$ with $Mv = 0$ modulo $1$. So each point is hit as often as $0$. The area of the image, counted with repetition, is $|\det M|$, and the picture has the area $1$. So each point is hit $|\det M| = t(A^k) - 2$ times, and $0$ too.

The traces of $A, A^2, A^3$ are $3, 7, 18$. So there are $1$, $5$ and $16$ points.
:::

:::try brauer
A way of exchanging $n$ points gives a move of the space of all lists of $n$ numbers: it exchanges the places. Two such moves $A$ and $B$ are similar as tables of *real* numbers, with any invertible $P$. Show that then the points can already be renamed so that the one becomes the other.
+++ A hint
What does the trace of such a table count?
+++ Ours
In the table there is a $1$ on the diagonal for each point that stays in its place, and a $0$ for every other one. So the trace is the number of points that stay. If $B = PAP^{-1}$, then $B^k = PA^kP^{-1}$, and the traces of $A^k$ and $B^k$ are equal for all $k$. So after $k$ steps equally many points are back, for each $k$. By what we have counted, both have equally many cycles of each length, and one can rename.
:::

:::law No more than renaming
Two ways of exchanging finitely many points that are similar as real tables become the same by a renaming of the points.
:::

That is surprising. There are infinitely many ways of choosing a basis, and only finitely many of renaming the points. The large freedom does not help at all.

# The rhythm of the cat
@ How does one find the names in which a move is simple?

Back to the cat, now with a prime $p$ in place of $24$. The picture is a plane with $p^2$ points, calculated modulo $p$.

:::piece orbit
:::

*Press a point.* You see all the places that it visits until it returns. For one of the primes there are points other than zero that never leave their line through zero. Which prime is it?

If a point $v \neq 0$ stays on its line through zero, then $Av = \lambda v$ with a number $\lambda$. Then one knows everything about it: after $k$ steps it is at $\lambda^kv$. If one finds two such points on different lines, one takes them as a basis, and the move becomes the simplest that one can think of: the one coordinate is multiplied by $\lambda$, the other one by $\mu$.

:::try lines
For which $\lambda$ is there a point $v \neq 0$ with $Av = \lambda v$? Show that $\lambda^2 - 3\lambda + 1 = 0$ modulo $p$. For which primes $p > 5$ does this have a solution?
+++ A hint
From $x + y = \lambda y$ and $2x + y = \lambda x$ one can eliminate $x$.
+++ Another hint
Multiply by $4$: $(2\lambda - 3)^2 = 5$.
+++ Ours
The second coordinate gives $x = (\lambda - 1)y$. Put this into the first: $(2 - \lambda)(\lambda - 1)y + y = 0$, that is $(\lambda^2 - 3\lambda + 1)\,y = 0$. If $y = 0$, then also $x = 0$. So $y \neq 0$, and $\lambda^2 - 3\lambda + 1 = 0$. Conversely, if this holds, $v = (\lambda - 1, 1)$ is such a point.

Since $p$ is odd, one may multiply by $4$ and gets $(2\lambda - 3)^2 = 5$. So there is a solution exactly if $5$ is a square modulo $p$. For $p = 11$ this is so, since $4^2 = 16 = 5$. For $p = 7$ and $p = 13$ it is not.
:::

:::try split
Let $p > 5$ be a prime for which $5$ is a square. Show that the picture is back after $p - 1$ steps at the latest.
+++ A hint
By Fermat $\lambda^{p-1} = 1$ for each $\lambda \neq 0$ modulo $p$.
+++ Ours
Let $r^2 = 5$. Then $\lambda = \frac{3+r}2$ and $\mu = \frac{3-r}2$ are two different solutions, and their product is $\frac{9 - 5}4 = 1$, so neither is $0$. The points $v = (\lambda - 1, 1)$ and $w = (\mu - 1, 1)$ lie on different lines through zero, and each point of the plane is $av + bw$. After $p - 1$ steps it is at $a\lambda^{p-1}v + b\mu^{p-1}w = av + bw$.
:::

It is even enough to take half as many. For $\lambda = \left(\frac{1+r}2\right)^2$ is a square, and so $\lambda^{(p-1)/2} = 1$, and for $\mu$ it is the same. For $p = 11$ these are five steps.

## If the lines are missing

For $p = 7$ no point but zero stays on its line. Then one does not find any names in which the move is a multiplication by two numbers. But something else is always possible: take *any* point $v$ for which $Av$ is not a multiple of $v$, and choose $v$ and $Av$ as the basis.

:::try companion
Let $A$ be a table with two rows and columns, over any field, that is not a multiple of $1$. Let $t$ be its trace and $d$ its determinant. Show that $A$ is similar to $\begin{pmatrix} 0 & -d\\ 1 & t\end{pmatrix}$.
+++ A hint
First show that there is a $v$ for which $v$ and $Av$ are independent. What happens if each vector is only stretched?
+++ Another hint
The new table has the columns "image of $v$" and "image of $Av$". You may calculate that $A^2 = tA - d$.
+++ Ours
Suppose that $Av$ is a multiple of $v$ for every $v$. Then $Ae_1 = ae_1$ and $Ae_2 = be_2$ and $A(e_1 + e_2) = c(e_1 + e_2)$. So $a = c = b$, and $A$ is a multiple of $1$. This was excluded. So there is a $v$ for which $v$ and $Av$ are independent. They form a basis.

In this basis $v$ goes to the second basis vector, and so the first column is $(0, 1)$. The second basis vector $Av$ goes to $A^2v$. For $A = \begin{pmatrix} a & b\\ c & e\end{pmatrix}$ one calculates
$$A^2 - (a + e)A + (ae - bc) = 0 .$$
So $A^2v = -d\,v + t\,Av$, and the second column is $(-d, t)$.
:::

:::law Two by two
Two tables with two rows and two columns over a field, neither of them a multiple of $1$, are similar exactly if they have the same trace and the same determinant.
:::

So all these moves have a *portrait*, and two moves are the same exactly if they have the same portrait. For the cat it is $\begin{pmatrix} 0 & -1\\ 1 & 3\end{pmatrix}$, over any field.

:::try nonsplit
Let $p > 5$ be a prime for which $5$ is *not* a square. Show that the picture is back after $p + 1$ steps at the latest.
+++ A hint
The tables $a + bA$ with numbers $a, b$ modulo $p$ can be added and multiplied, since $A^2 = 3A - 1$. They form a field $K$ with $p^2$ elements. (Why is there an inverse?)
+++ Another hint
In this field $(X + Y)^p = X^p + Y^p$. So $A^p$ satisfies the same equation as $A$.
+++ Ours
*A field.* The product $(a + bA)(a + 3b - bA) = a^2 + 3ab + b^2$ is a number, because $3A - A^2 = 1$. If it were $0$ with $b \neq 0$, then $\frac ab$ would satisfy $z^2 + 3z + 1 = 0$, that is $(2z + 3)^2 = 5$. This is impossible. If $b = 0$ and $a \neq 0$, it is $a^2 \neq 0$. So each $a + bA \neq 0$ has an inverse.

*The power $p$.* In $(X + Y)^p$ all terms in the middle are divisible by $p$. So from $A^2 - 3A + 1 = 0$ one gets by raising to the power $p$, with $3^p = 3$, that $(A^p)^2 - 3A^p + 1 = 0$. In a field this equation has only two solutions. They are $A$ and $A^{-1}$, since $A^{-1} = 3 - A$ satisfies it too.

If $A^p = A$, then every $X = a + bA$ would satisfy $X^p = X$. But an equation of degree $p$ has at most $p$ solutions in a field, and there are $p^2$ such $X$. So $A^p = A^{-1}$, and $A^{p+1} = 1$.
:::

And $p = 5$? There the two lines have fallen together, and it takes ten steps.

:::try five
Let $p = 5$. Show that $A = -1 + N$ with $N \neq 0$ and $N^2 = 0$. When does the picture come back?
+++ Ours
Modulo $5$ we have $3 = -2$, so $A^2 - 3A + 1 = A^2 + 2A + 1 = (A + 1)^2 = 0$. Put $N = A + 1$. Then $N^2 = 0$, and $N = \begin{pmatrix} 3 & 1\\ 1 & 2\end{pmatrix} \neq 0$. In the power $(-1 + N)^k$ everything with $N^2$ disappears, so
$$A^k = (-1)^k(1 - kN) .$$
This is $1$ exactly if $k$ is divisible by $5$ and even. (For odd $k$ it would have to be $kN = 2$. But the square of the left side is $0$, and that of $2$ is not.) So it takes ten steps.
:::

So everything depends on which numbers are available, and on the case in which something like $N$ appears: a move that is not zero, but is zero if one does it twice.

:::answer 1
**When are two moves the same?** For points, for planes: what did one have to compare each time, and what did one not have to?
:::

# Chains
@ What does a move look like that destroys everything in the end?

Take the polynomials with real coefficients whose degree is at most $4$, and the move "take the derivative". It makes $x^4$ into $4x^3$, then $12x^2$, $24x$, $24$, and then $0$. After five steps everything is gone. Such a move is called *nilpotent*.

:::try difference
Another move on the same polynomials is "take the difference": $f(x)$ goes to $f(x + 1) - f(x)$. Show that both are the same move with different names. Which polynomials take the place of $\frac{x^k}{k!}$?
+++ A hint
The derivative takes $\frac{x^k}{k!}$ to $\frac{x^{k-1}}{(k-1)!}$. Which polynomials form such a chain for the difference?
+++ Another hint
Think of Pascal's triangle.
+++ Ours
Let $b_k = \frac{x(x-1)\cdots(x-k+1)}{k!}$, and $b_0 = 1$. By the rule of Pascal's triangle, $\binom{x+1}k - \binom xk = \binom x{k-1}$ for all whole $x \geq 0$, and so for all $x$, since both sides are real polynomials, and they agree at infinitely many places. So the difference takes $b_k$ to $b_{k-1}$ for $k \geq 1$ and $b_0$ to $0$.

The polynomials $\frac{x^k}{k!}$ for $k = 0, \dots, 4$ form a basis, and so do the $b_k$, since each degree occurs once. Let $P$ be the linear map with $P\frac{x^k}{k!} = b_k$. Then "derivative, then $P$" and "$P$, then difference" do the same to each basis vector. So the difference is $P\,(\text{derivative})\,P^{-1}$.
:::

This is why there are so many formulas for sums that look like formulas for integrals. If one renames, the one becomes the other.

In general a nilpotent move can have several chains. We draw each chain as a row of dots. In each step everything moves by one place to the right, and the last dot of each row falls off.

:::piece chains
:::

*Press a dot to give the row this length. Press the last dot of a row to make it shorter.* The *rank* of a power is the number of dots that are left after so many steps. Find chains with the ranks $9, 5, 2, 1, 0$.

:::try falls
Somebody tells you only the ranks $r_0, r_1, r_2, \dots$ of the powers $N^0, N^1, N^2, \dots$ How does one find the lengths of the chains?
+++ A hint
How many dots fall off in the first step? And in the second?
+++ Ours
In the first step one dot falls off each row, so $r_0 - r_1$ is the number of all rows. In the second step a dot falls off each row that had at least two, so $r_1 - r_2$ is the number of rows of length at least $2$. In general $r_{k-1} - r_k$ is the number of rows of length at least $k$. The number of rows of length exactly $k$ is therefore $(r_{k-1} - r_k) - (r_k - r_{k+1})$.

For $9, 5, 2, 1, 0$ the falls are $4, 3, 1, 1$. So there are four rows, three of them with at least two dots, and one with four: the lengths $4, 2, 2, 1$.
:::

But does *each* nilpotent move consist of chains? This is the real theorem.

:::try allchains
Let $N$ be a nilpotent move of a space $V$ of finite dimension. Show that $V$ has a basis that consists of chains, that is of lists $v, Nv, N^2v, \dots, N^{m-1}v$ with $N^mv = 0$.
+++ A hint
By induction on the dimension. The image $NV$ is smaller than $V$ (if $V \ne 0$). Suppose that it already has such a basis.
+++ Another hint
Each chain in $NV$ can be made longer by one at its beginning. Then something may still be missing at the end.
+++ Ours
If $V \neq 0$, then $NV \neq V$, for otherwise $N^kV = V$ for all $k$. So by induction $NV$ has a basis of chains, with beginnings $w_1, \dots, w_s$ and lengths $m_1, \dots, m_s$. Choose $v_i$ with $Nv_i = w_i$. So we get chains $v_i, Nv_i, \dots$ of length $m_i + 1$. Their last vectors $z_i = N^{m_i}v_i$ are independent and lie in the kernel of $N$. Complete them by $u_1, \dots, u_t$ to a basis of the kernel. Each $u_j$ is a chain of length one.

*They are independent.* Take a combination of all these vectors that is $0$, and apply $N$. The $z_i$ and $u_j$ disappear, and what is left is a combination of the basis of $NV$. So all coefficients of the other vectors are $0$. What remains is a combination of the $z_i$ and $u_j$, and these are independent.

*They are enough.* Their number is $(m_1 + \cdots + m_s) + s + t$. The first part is the dimension of $NV$, and $s + t$ is the dimension of the kernel. The sum is the dimension of $V$.
:::

:::try upsidedown
Let $N$ be a nilpotent table with $n$ rows and columns, and let $N^T$ be the table with rows and columns exchanged. Show that $N$ and $N^T$ are similar. And how many nilpotent moves are there for $n = 4$, if one does not count a change of basis?
+++ A hint
A table has as many independent rows as columns.
+++ Ours
The rank of $(N^T)^k = (N^k)^T$ is the rank of $N^k$. So for both the ranks of all powers are the same. The ranks determine the lengths of the chains. So both consist of chains of the same lengths, and the linear map that takes the one basis of chains to the other changes $N$ into $N^T$.

For $n = 4$ one has to divide four dots into rows: $4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$, $1 + 1 + 1 + 1$. So there are five, and among them is the move that is $0$ from the beginning. In general it is the number of ways of writing $n$ as a sum, without regard to the order.
:::

:::law The portrait of a nilpotent move
Two nilpotent moves of spaces of the same finite dimension over the same field are the same up to a change of basis exactly if their powers have the same ranks: $N^k$ and $M^k$ for all $k \geq 1$.
:::

:::read A:lin.operator.chain-lengths | The number of chains of each length
Here the count stands with all its details.
:::

A general move over the complex numbers is not much worse. For each of its numbers $\lambda$ one looks at $A - \lambda$ on the part of the space on which some power of it gives zero. There it is nilpotent, and one draws its chains. The space is the sum of these parts. So a move has as its portrait a small picture of dots for each $\lambda$, and that is all. Camille Jordan published this in 1870.

# Half a move
@ Which moves can be done in two equal halves?

A quarter turn done twice is a half turn. So the half turn has a *half*. Does every move have one? That is, is there for $T$ a move $S$ with $S^2 = T$?

:::try halfcycle
What becomes of a cycle of length $m$ if one does two steps at once? Conclude which ways of exchanging finitely many points have a half.
+++ A hint
Try it with lengths $5$ and $6$.
+++ Ours
If $m$ is odd, one goes round twice and visits all points: one cycle of length $m$ remains. If $m$ is even, one visits only every other point, and two cycles of length $\frac m2$ arise.

So if $T = S^2$, then cycles of even length can arise in $T$ only in pairs. For each *even* length the number of cycles of $T$ must be even. This is also enough: an odd cycle is the square of a cycle on the same points (go $\frac{m+1}2$ steps at once), and two cycles of the same length $k$, $a_1, \dots, a_k$ and $b_1, \dots, b_k$, are the square of the one cycle $a_1, b_1, a_2, b_2, \dots, a_k, b_k$.
:::

:::try mirrorhalf
A mirror sends $(x, y)$ to $(-x, y)$. Show that no real *linear* move of the plane is a half of it. And show that the mirror of the line, $x \mapsto -x$, gets a half if one doubles the line, that is, for $(x, y) \mapsto (-x, -y)$.
+++ Ours
If $S^2$ is the mirror, then $(\det S)^2 = -1$. For real numbers this is impossible. But $(x, y) \mapsto (-x, -y)$ is a half turn, and a quarter turn is a half of it.

Here too: what cannot be halved alone can be halved in a pair.
:::

Now chains.

:::piece halves
:::

*Above you choose the chains of $S$, and below stand the chains of $S^2$.* Find an $S$ for which $S^2$ has chains with the lengths $4, 3, 2, 2, 1$. Then try to get a single chain of length $2$ and nothing else.

:::try halfchain
Which chains arise from a chain of length $m$ if one does two steps at once? Show that $\begin{pmatrix} 0 & 1\\ 0 & 0\end{pmatrix}$ has no half. Why does it get one if one adds a row and a column of zeros?
+++ Ours
The dots with odd numbers form one chain, those with even numbers the other one. So a chain of length $m$ splits into two whose lengths are equal or differ by one, with the sum $m$. (From $m = 1$ there arises only one chain of length $1$.)

If $S^2 = T$ and $T$ is nilpotent, then $S$ is nilpotent too, so it consists of chains. Here $T$ is a single chain of length $2$. But from the chains of $S$ there arises a single chain only if $S$ is one chain of length $1$, and then its length is $1$. So this is impossible.

With an additional zero $T$ has chains of lengths $2$ and $1$. These arise from *one* chain of length $3$.
:::

:::try whichhalf
Let $T$ be nilpotent with chains of lengths $m_1 \geq m_2 \geq \cdots \geq m_s$. Show that $T$ has a half exactly if one can put the chains into pairs whose lengths differ by at most one, where chains of length one may also remain alone. Does the $T$ with lengths $5, 4, 4, 3, 1$ have one? And with $5, 3, 1$?
+++ Ours
If $T = S^2$, the chains of $S$ give such pairs, and a chain of length $1$ in $S$ gives a chain of length $1$ that is alone. The lengths of the chains of $T$ do not depend on the choice of the basis. So there are such pairs.

Conversely, if two chains $a_1, \dots, a_k$ and $b_1, \dots, b_l$ with $k = l$ or $k = l + 1$ are a pair, then $a_1, b_1, a_2, b_2, \dots$ is a chain, and two steps in it are one step in $T$. For a chain of length one that is alone take $S = 0$.

$5, 4, 4, 3, 1$: the pairs $(5, 4)$ and $(4, 3)$, and the $1$ alone. So there is a half. $5, 3, 1$: the $5$ finds no partner, so there is none.
:::

What about a complex move $T$ of a space of finite dimension that is not nilpotent? If it is *invertible*, it [always has a half](A:lin.operator.square-root). In general the space is the sum of two parts, and $T$ takes each to itself. On the one it is invertible, on the other nilpotent. They are the image and the kernel of a high power $T^m$, as the next chapter shows. If $S^2 = T$, then $ST = S^3 = TS$, so $S$ takes the image and the kernel of $T^m$ to themselves too. On the second part it is a half of the nilpotent part of $T$. Conversely a half on each part gives a half on the whole space. So $T$ has a half exactly if its nilpotent part has one, and the difficulty lies only at the number $0$.

For $1 + N$ with nilpotent $N$ one can even write it down, by the series for the square root, which breaks off:

:::try rootseries
Find a half of $1 + N$ if $N^3 = 0$ and one may divide by $2$.
+++ A hint
Try $1 + aN + bN^2$.
+++ Ours
$(1 + aN + bN^2)^2 = 1 + 2aN + (a^2 + 2b)N^2$, as everything with $N^3$ disappears. So $a = \frac12$ and $b = -\frac18$:
$$\Bigl(1 + \tfrac12N - \tfrac18N^2\Bigr)^2 = 1 + N .$$
These are the first numbers in $\sqrt{1 + x} = 1 + \frac x2 - \frac{x^2}8 + \cdots$
:::

:::try everyroot
Which nilpotent moves of a space of dimension $n \geq 1$ have a third, a fourth, and a $k$th part for *every* $k$? That is, for every $k \geq 1$ there is to be an $S$ with $S^k = T$. Answer the same question for the ways of exchanging $n$ points.
+++ A hint
What do you know about $S^n$?
+++ Another hint
For the points: after how many steps is every way of exchanging $n$ points certainly back?
+++ Ours
*Nilpotent.* Only $T = 0$. If $S^k = T$ is nilpotent, so is $S$, and as its chains have at most the length $n$, we have $S^n = 0$. For $k = n$ it follows that $T = 0$. And $0$ has all these parts, namely $0$.

*Points.* Only the one that leaves everything in its place. The length of each cycle is at most $n$, so it divides $n!$, and $S^{n!}$ leaves everything in its place for every $S$. For $k = n!$ it follows that $T$ does so too.

So exchanging finitely many points cannot be spread out over time. A turn of a disc can: there is a turn by half the angle, by a third, by every part.
:::

# Everything ends at one place
@ How probable is it that a random move destroys everything?

Take $n$ points and draw an arrow from each one to a point that is chosen at random, possibly to itself. Here and below each of the $n$ points is equally probable as the end of an arrow, and no arrow depends on the others. If one follows the arrows, one arrives in a circle some time. It can happen that all points arrive at *one* place, which points to itself.

:::piece ends
:::

*Toss once a few times, and then a thousand times.* What do you suspect for three, four and five points?

:::try absorb
Let $k$ of $n$ points be *holes*, $1 \leq k \leq n$. From each of the other $n - k$ points an arrow goes to any of the $n$ points, chosen at random as above. Show: the probability that every point ends in a hole is $\frac kn$.
+++ A hint
By induction on $n - k$. Let $j$ be the number of the points that point directly to a hole. What must the others do then?
+++ Another hint
Now make these $j$ points the new holes, and forget the old ones.
+++ Ours
If $k = n$, it is certain. Now let $k < n$, and put $m = n - k$. Let $j$ be the number of points that point directly to a hole. If $j = 0$, no point ends in a hole. If $j \geq 1$, then the other $m - j$ points point to one of the $m$ points that were no holes, each with the same probability, and still independently of each other. All end in a hole exactly if these end in one of the $j$ points. That is the same question with $m$ points and $j$ holes, and by induction the probability is $\frac jm$. This is also right for $j = 0$.

So the probability we look for is the average of $\frac jm$. Each of the $m$ points points to a hole with probability $\frac kn$. So $j$ is $m\frac kn$ on average, and $\frac jm$ is $\frac kn$.
:::

:::try oneplace
Now each of the $n$ points gets an arrow. Show that all points end at one place with the probability $\frac1n$.
+++ Ours
Let $z$ be a point. It is the end of everything exactly if it points to itself, which has the probability $\frac1n$, and if all others end in it. For this we use what has just been proved with the one hole $z$: the probability is $\frac1n$. Both together have the probability $\frac1{n^2}$. There are $n$ choices for $z$, and two of them cannot happen at once. So the sum is $n \cdot \frac1{n^2} = \frac1n$.
:::

So of the $n^n$ ways of drawing the arrows $n^{n-1}$ end at one place. These are the trees with a marked point, and as each tree has $n$ points to mark, there are $n^{n-2}$ trees on $n$ points. This is the formula of [Cayley](A:comb.graphs.cayley).

## The same for spaces

Now let a random table with $n$ rows and columns be given, over a field with $q$ elements. All $q^{n^2}$ tables shall be equally probable. When does everything end at zero, that is, when is it nilpotent? The set has $n$ points and the answer $\frac1n$. The space has $q^n$ points. One hardly dares to hope.

:::try twoparts
Let $A$ be any move of a space $V$ of finite dimension. Show that $V$ is the sum of two parts $U$ and $W$, with only $0$ in common, so that $A$ takes each part to itself, is invertible on $U$ and nilpotent on $W$. Show that there is only one such pair.
+++ A hint
The images $V \supseteq AV \supseteq A^2V \supseteq \cdots$ become smaller and smaller. When does this stop?
+++ Ours
The dimensions can fall only finitely often. So there is an $m \ge 1$ with $A^mV = A^{m+1}V = \cdots$ Let $U = A^mV$, and let $W$ be the kernel of $A^m$. Both are taken to themselves. On $U$ the map $A$ is onto, since $AU = U$, so it is invertible there. On $W$ it is nilpotent. A vector in both is taken to $0$ by $A^m$, but $A^m$ is invertible on $U$, so it is $0$. And the dimensions of the image and the kernel of $A^m$ add up to that of $V$.

If $U'$, $W'$ is another pair and $k \geq m$ is so large that $A^k = 0$ on $W'$, then $A^kV = A^kU' = U'$, so $U' = U$. And $W'$ lies in the kernel of $A^k$. This has the dimension of $V$ less that of $U$, as $W$ and $W'$ do, so $W' = W$.
:::

:::try nilcount
Let $M_n = q^{n^2}$ be the number of all tables of size $n$ over a field with $q$ elements, $G_n$ the number of the invertible ones and $N_n$ that of the nilpotent ones ($M_0 = G_0 = N_0 = 1$). Show that
$$\frac{M_n}{G_n} = \sum_{k=0}^n\frac{N_{k}}{G_{k}}, \qquad\text{and conclude that}\qquad N_n = q^{n^2 - n} .$$
+++ A hint
In how many ways can one divide the space into a part $U$ of dimension $n - k$ and a part $W$ of dimension $k$? Compare with the number of bases.
+++ Another hint
Write the equation for $n$ and for $n - 1$, and subtract. You may use $G_n = q^{n-1}(q^n - 1)\,G_{n-1}$.
+++ Ours
*Dividing the space.* A basis of $V$ gives a pair $(U, W)$: the first $n - k$ vectors span $U$, the others $W$. There are $G_n$ bases, and each pair arises from $G_{n-k}G_k$ of them. So there are $\frac{G_n}{G_{n-k}G_k}$ pairs. On each one there are $G_{n-k}$ invertible moves of $U$ and $N_k$ nilpotent ones of $W$. By the last task each move of $V$ is counted once:
$$M_n = \sum_{k=0}^n\frac{G_n}{G_{n-k}G_k}\,G_{n-k}N_k = G_n\sum_{k=0}^n\frac{N_k}{G_k} .$$

*Subtracting.* For $n \geq 1$ the sum for $n$ has only one term more than the one for $n - 1$. So
$$\frac{N_n}{G_n} = \frac{q^{n^2}}{G_n} - \frac{q^{(n-1)^2}}{G_{n-1}} , \qquad N_n = q^{n^2} - q^{(n-1)^2}q^{n-1}(q^n - 1) .$$
As $(n-1)^2 + (n - 1) = n^2 - n$, the last product is $q^{n^2-n}(q^n - 1) = q^{n^2} - q^{n^2-n}$. So $N_n = q^{n^2-n}$.

*The formula for $G_n$.* The rows of an invertible table are chosen one after the other, each outside the space that the earlier ones span. So $G_n = (q^n - 1)(q^n - q)\cdots(q^n - q^{n-1})$, and if one takes a factor $q$ out of each bracket but the first, $q^{n-1}(q^n - 1)\,G_{n-1}$ is left.
:::

:::law One over the number of points
Let all maps of a set with $n \geq 1$ points to itself be equally probable. Then a random one ends at one place with the probability $\frac1n$. Let all linear maps of a space with $Q$ points to itself, over a finite field, be equally probable. Then a random one is nilpotent with the probability $\frac1Q$.
:::

In both cases it is one over the number of *points*. For the space this is $q^n$, since $\frac{q^{n^2-n}}{q^{n^2}} = \frac1{q^n}$. Nathan Fine and Israel Herstein found the second part in 1958. That the two sentences are so alike has made people look for a common reason, and Tom Leinster found a proof that is nearly the same for both.

:::answer 2
**When are two moves the same?** What does one compare now? Say it so that points, cat and chains all fit under it.
:::

# Where portraits end
@ What if fewer names are allowed, or if one looks at two moves at once?

## Whole numbers

Two mirrors move the points of the squared paper. The first one exchanges $x$ and $y$. The second one sends $(x, y)$ to $(x, -y)$. Both are mirrors, both have the trace $0$ and the determinant $-1$. So by the law they are similar, over the fractions for instance. But now only those changes of names are allowed that take the points with whole coordinates to *all* points with whole coordinates.

:::piece mirror
:::

*Move the point.* It and its mirror image span a parallelogram. Can you make its area $1$, with the one mirror and with the other?

:::try wholemirror
Show that the two mirrors are not the same move for whole numbers. That is, there is no table $P$ with whole entries whose inverse has whole entries too, with $PA = BP$, where $A$ is the first and $B$ the second mirror.
+++ A hint
If $v$ and $Av$ span all whole points, what about $Pv$ and $PAv$?
+++ Another hint
There is also a shorter way: calculate modulo $2$.
+++ Ours
*With the area.* For $v = (1, 0)$ we have $Av = (0, 1)$, and the two span a parallelogram with the area $1$. If there were such a $P$, its determinant would be $\pm1$, since $\det P$ and $\det P^{-1}$ are whole and have the product $1$. So $w = Pv$ and $Bw = BPv = PAv$ would also span one of area $1$. But for $w = (x, y)$ and $Bw = (x, -y)$ the area is $|2xy|$, and this is even.

*Modulo $2$.* There $-1 = 1$, so $B$ becomes the move that does nothing. From $PA = BP = P$ it would follow that $A$ does nothing. But it exchanges $x$ and $y$ also modulo $2$.
:::

So the table of a move over the whole numbers knows more than its traces and its ranks. Such questions lead deep into the theory of numbers. There is a method that decides always whether two tables of whole numbers are the same in this sense. R. A. Sarkisyan and Fritz Grunewald found it independently of each other, and published it in 1979 and 1980. But there is no portrait that one can see at a glance.

## Two moves at once

For *one* move over the complex numbers the portrait consists of some numbers and some pictures of dots. What about *pairs* of moves? The pairs $(A, B)$ and $(A', B')$ are the same if there is one $P$ with $A' = PAP^{-1}$ and $B' = PBP^{-1}$. One would expect that this is a little more difficult, and that three moves are again a little more difficult.

:::try twoforall
Suppose that somebody can tell of every two *pairs* of tables over the complex numbers whether they are the same. Show that they can do so with a thousand tables at once: from $B_1, \dots, B_m$ of size $n$ one can make a single pair $X, Y$ of size $mn$ so that two lists are the same exactly if their pairs are.
+++ A hint
Let $X$ be made of $m$ blocks on the diagonal, $1, 2, \dots, m$ times the table that does nothing. What does a $P$ look like that satisfies $PX = XP$?
+++ Another hint
In $Y$ put the $B_i$ on the diagonal. Something must force all blocks of $P$ to be equal.
+++ Ours
Divide each table of size $mn$ into $m^2$ blocks of size $n$. Let $X$ have the blocks $1, 2, \dots, m$ (each times the table $E$ that does nothing) on the diagonal. Let $Y$ have the blocks $B_1, \dots, B_m$ on the diagonal, $E$ directly to the right of each of them (except the last), and zeros elsewhere. For $m = 3$:
$$X = \begin{pmatrix} E & 0 & 0\\ 0 & 2E & 0\\ 0 & 0 & 3E\end{pmatrix}, \qquad Y = \begin{pmatrix} B_1 & E & 0\\ 0 & B_2 & E\\ 0 & 0 & B_3\end{pmatrix} .$$
If $B_i' = QB_iQ^{-1}$ for all $i$, let $P$ have the block $Q$ everywhere on the diagonal. Then $PXP^{-1} = X$ and $PYP^{-1} = Y'$.

Conversely let $PX = XP$ and $PY = Y'P$ with an invertible $P$. For the block $P_{ij}$ the first equation says $jP_{ij} = iP_{ij}$, so $P_{ij} = 0$ for $i \neq j$. Only the blocks $P_i = P_{ii}$ on the diagonal are left, and each is invertible. The second equation says on the diagonal $P_iB_i = B_i'P_i$, and next to it $P_i = P_{i+1}$. So all $P_i$ are equal to one $Q$, and $B_i' = QB_iQ^{-1}$ for all $i$.
:::

So *two* are already as difficult as a thousand. Whoever had a portrait for pairs would have one for everything. In algebra such problems are called *wild*, and one counts it as a result if one can show of a question that it contains this one. Then one knows that a full description of its classes would also be one for the lists of a thousand tables.

This is not to say that one cannot decide. Let two pairs $(A, B)$ and $(A', B')$ over the complex numbers be given. Then $PA = A'P$ and $PB = B'P$ are linear equations for the entries of $P$. One solves them. All solutions are $P = t_1P_1 + \cdots + t_sP_s$ with fixed tables $P_i$ and any numbers $t_i$. The determinant of $P$ is a polynomial in the $t_i$, and there is an invertible solution exactly if it is not the polynomial $0$. So every single question has an answer that one can calculate. What is missing is a survey of all classes, as the pictures of dots give it for one move.

## Endless spaces

In a space of infinite dimension there are moves without any chains, and without any $\lambda$. But over the complex numbers in finite dimension, $2$ or more, each move leaves at least one line in its place, as a whole. For a long time one asked whether each bounded linear move $T$ of the Hilbert space leaves some part of it in its place in this sense. The points of this space are the infinite lists of complex numbers for which the squares of the absolute values have a finite sum. The part is to be a closed *linear subspace* $M$, neither $0$ nor everything, and $T$ is to take each point of $M$ to a point of $M$. On 2 December 2026 the company Anthropic published a move for which this is not so, with a proof that a computer has checked line by line. Twelve days later Terence Tao published an explanation of how one could have found it. So there are moves in which one cannot see even the smallest piece of a portrait.

# Your turn
@ Which move is it?

## Four problems

:::try sixteen
**How many moves are there?** Over a field with $q$ elements there are $q^4$ tables with two rows and columns. How many of them are really different, if one does not count a change of basis? Write down the list for $q = 2$.
+++ Ours
A table that is a multiple of $1$ is similar only to itself. There are $q$ of these. All others are determined by trace and determinant, and each pair $(t, d)$ occurs, for $\begin{pmatrix} 0 & -d\\ 1 & t\end{pmatrix}$ is not a multiple of $1$. This gives $q^2$. Together there are $q^2 + q$.

For $q = 2$ these are six among sixteen tables: $0$, $1$, and
$$\begin{pmatrix} 0 & 0\\ 1 & 0\end{pmatrix}, \quad \begin{pmatrix} 0 & 0\\ 1 & 1\end{pmatrix}, \quad \begin{pmatrix} 0 & 1\\ 1 & 0\end{pmatrix}, \quad \begin{pmatrix} 0 & 1\\ 1 & 1\end{pmatrix} .$$
The third one is a step that is its own opposite, and the last one returns after three steps. It is the cat modulo $2$.
:::

:::try dealer
**The perfect shuffle.** A pack of $2n$ cards, $n \geq 1$, is cut into two equal halves, and the cards are laid into each other, one from here, one from there, so that the top card remains on top. Number the places from $0$ to $2n - 1$. Where does the card at the place $x$ go? After how many shuffles is a pack of $52$ cards in its old order?
+++ A hint
For $x < 2n - 1$ calculate modulo $2n - 1$.
+++ Ours
In the upper half, $x < n$, the card goes to the place $2x$. In the lower one, $x \geq n$, it goes to $2(x - n) + 1 = 2x - (2n - 1)$. So for $x < 2n - 1$ the new place is the remainder of $2x$ modulo $2n - 1$, and the last card stays. After $k$ shuffles the card is at $2^kx$. All are back exactly if $2n - 1$ divides $2^k - 1$: this is needed for $x = 1$ (if $n \geq 2$), and it is enough for all.

For $52$ cards we have $2n - 1 = 51 = 3 \cdot 17$. Since $2^8 - 1 = 255 = 5 \cdot 51$, eight shuffles are enough. Fewer are not: $2^k$ for $k = 1, \dots, 7$ is $2, 4, 8, 16, 32, 13, 26$ modulo $51$.
:::

:::try traces
**All traces are zero.** Let $A$ be a complex table with $n \geq 1$ rows and columns, and let the traces of $A, A^2, \dots, A^n$ all be $0$. Show that $A$ is nilpotent. You may use that $A$ is similar to a table with only zeros below the diagonal. Is the same true modulo $2$?
+++ A hint
Let $\lambda_1, \dots, \lambda_r$ be the different numbers other than $0$ on the diagonal, and $m_i$ how often $\lambda_i$ occurs.
+++ Another hint
The determinant with the entries $\lambda_i^{\,k}$ is not zero, by Vandermonde.
+++ Ours
In the similar table the diagonal of the $k$th power consists of the $k$th powers. So $\sum_{i=1}^rm_i\lambda_i^{\,k} = 0$ for $k = 1, \dots, n$. If $r \geq 1$, take the equations for $k = 1, \dots, r$. They are linear equations for the $m_i$, with the determinant $\lambda_1\cdots\lambda_r\prod_{i<j}(\lambda_j - \lambda_i) \neq 0$. So all $m_i = 0$. But they are positive whole numbers. This is a contradiction, so $r = 0$. The diagonal is zero, and the $n$th power of such a table is $0$.

Modulo $2$ it is false. For the table $1$ with two rows all traces are $1 + 1 = 0$, but it is not nilpotent.
:::

:::try commutator
**One more than itself.** Is there a pair of tables $A$, $B$ with $AB - BA = 1$? Show that it is impossible over the real numbers, for each size $n \ge 1$. Then find one modulo a prime $p$, with $p$ rows and columns.
+++ A hint
For the first part take the trace. For the second part think of polynomials, of the derivative and of multiplying by $x$.
+++ Another hint
Modulo $p$ the derivative of $x^p$ is zero. So one may leave out everything from $x^p$ on.
+++ Ours
The trace of $AB - BA$ is $0$, and that of $1$ is $n$. Over the real numbers $n \neq 0$.

Modulo $p$ consider polynomials of degree less than $p$. Let $A$ be the derivative, and let $B$ multiply by $x$ and leave out the term with $x^p$, if one arises. For $f = x^k$ with $k < p - 1$ we have $ABf - BAf = (k + 1)x^k - kx^k = x^k$. For $k = p - 1$ we have $Bf = 0$ and $BAf = (p-1)x^{p-1}$, so $ABf - BAf = -(p - 1)x^{p-1} = x^{p-1}$ modulo $p$. So $AB - BA = 1$, on a space of dimension $p$. The trace has no objection: it is $p = 0$.
:::

## Still open

**Does the cat hesitate?** For a prime $p > 5$ let $R$ be the *least* number of steps, at least $1$, after which every point of the picture with $p$ times $p$ points is back. With $p^2$ times $p^2$ points the least number is $R$ or $pR$. For it is a multiple of $R$, since what holds modulo $p^2$ holds modulo $p$. And $A^R = 1 + pC$ with a table $C$ of whole numbers, so $A^{pR} = (1 + pC)^p = 1$ modulo $p^2$. In all cases that have been calculated it is $pR$. Is there a prime for which it is $R$? Donald Wall asked this in 1960, for the Fibonacci numbers, and that is the same question. For the cat is two steps of $Q(x, y) = (x + y, x)$, which moves along the Fibonacci numbers: it takes $(F_{n+1}, F_n)$ to $(F_{n+2}, F_{n+1})$. The points $(1, 0)$ and $Q(1, 0) = (1, 1)$ are a basis, so the least number for $Q$ is the period of these numbers. It is even, modulo $p$ and modulo $p^2$, because $\det Q = -1$. So it is twice the number for the cat both times. No such prime has been found, although all primes up to $2^{64}$ have been tried. Nobody has proved that there is none.

**How long is it noise?** For most sizes $N$ the picture seems to need rather a lot of steps, but never more than $3N$, as Freeman Dyson and Harold Falk showed in 1992. For $24$ it was only twelve. Are there infinitely many *primes* $p$ for which the picture needs the full $p + 1$ steps? One expects it for a fixed share of all primes, about $39$ in a hundred. Hans Roskam proved such statements in 2000, but only under the assumption of a great conjecture on primes, the generalised Riemann hypothesis.

:::answer 3
**When are two moves the same up to a change of basis?** Answer for the last time. Say what one compares, how one finds good names, which changes of names are allowed, and what happens with two moves at once.
:::

:::ours
**Our answer.** Two linear moves are the same if a change of basis, that is, an invertible linear renaming, makes the one into the other. Any renaming of the points would allow too much: on the line modulo $5$, multiplying by $2$ and multiplying by $3$ both leave $0$ in its place and send the other four points round in one cycle. But they are different linear moves, for their traces are $2$ and $3$. To show that they are different one looks for something that does not depend on the names: the trace, the determinant, the ranks of $A - \lambda$ and its powers. To show that they are the same one gives both the same portrait.

For ways of exchanging points, where any renaming is allowed, the portrait is the list of the lengths of the cycles. For two rows and columns over one field it is the trace and the determinant, if the move is not a multiple of $1$. For a move that destroys everything in the end it is the list of the lengths of the chains, and one reads it from the ranks of the powers. Over the complex numbers each move of a space of finite dimension is made of such chains, one picture for each number $\lambda$.

With good names much becomes easy that looked like chaos: when the cat returns, which moves have a half, how probable it is that everything ends at zero. But the names must be allowed. If only whole numbers may be used, two mirrors are different that are the same for fractions. And for two moves at once there is no portrait that would not at the same time be one for a thousand.
:::

:::found
- Why a stirred picture comes back, and after how many steps at the latest for a prime
- That a list of returns determines the cycles, and that a change of basis can do no more than a renaming
- One portrait for all moves of a plane that are not multiples of $1$
- How many points of the endless picture return after $k$ steps
- Why difference and derivative are the same move
- How one reads the chains from the ranks
- Which moves have a half
- That a random move ends at one place with the probability one over the number of points
- That whole numbers see more than fractions, and that two moves are as difficult as a thousand
:::
