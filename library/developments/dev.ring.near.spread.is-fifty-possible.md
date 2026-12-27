---
id: dev.ring.near.spread.is-fifty-possible
title: What can a calculation modulo $2$ say about real numbers?
status: draft
commission: the reading "how-far-does-a-point-see" of the inquiry "local" in docs/proposals/levels/designs/local.yaml (issue 1632)
mathematics: dev.ring.near.spread.is-fifty-possible/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

I have a matrix of whole numbers with $100$ rows and $100$ columns. I do not show it to you. But I tell you its [rank][^rank] modulo three prime numbers:

[^rank]: The greatest number of columns that are independent. Modulo $p$ one calculates in the field with $p$ elements.

| modulo | $2$ | $3$ | $5$ |
|---|---|---|---|
| rank | $40$ | $42$ | $39$ |

What is the rank of the matrix over the real numbers?

:::write guess line
Which numbers can you exclude? Is $50$ possible? Guess.
:::

## Two vectors

Let us take something small enough to be seen at once. The vectors $(3, 1)$ and $(1, 2)$ are independent modulo $2$, where they are $(1, 1)$ and $(1, 0)$. What does this say about them over the rational numbers?

Their determinant is $3 \cdot 2 - 1 \cdot 1 = 5$. That they are independent modulo $2$ means that this number is odd. So it is not $0$. And then they are independent over $\mathbb{Q}$. A calculation modulo $2$ has said something about rational numbers.

And now back again. Since the determinant is $5$ and not $0$, the vectors are independent modulo every prime number that does not divide $5$. Only modulo $5$ they are not, and there indeed $(3, 1) = 3 \cdot (1, 2)$. *Columns of whole numbers that are independent modulo $2$ are independent modulo all but finitely many prime numbers.*

:::pause
Let $A$ be an integer matrix of any shape, and let its rank modulo $2$ be $r$. Show that its rank over $\mathbb{Q}$ is at least $r$. You may use that the rank of a matrix over a field is [the size of the largest square part whose determinant is not zero][^minor].
+++
If $r = 0$, there is nothing to show. Otherwise there is a part of $A$ with $r$ rows and $r$ columns whose determinant $d$ is not $0$ modulo $2$. So $d$ is an odd whole number, and it is not $0$. So over $\mathbb{Q}$ the rank is at least $r$.
:::

[^minor]: One chooses some rows and as many columns. The determinant of this part is called a *minor*. [How does the rank show without any choice?](/read/dev.lin.rank.minors.root-in-the-answer)

With $3$ in place of $2$ we get at least $42$ for the matrix of the beginning. Do the real numbers make a difference, compared with $\mathbb{Q}$? No. A minor of whole numbers is a whole number, and it is $0$ or not, whatever other numbers there may be.

So every number below $42$ is excluded. What about $50$? The converse of our conclusion is false: that $d$ is not $0$ does not say that it is odd.

:::recall guess
$50$ is possible. Take a diagonal matrix with $50$ zeros on the diagonal, and with $39$ times the number $1$, once $5$, twice $10$ and $8$ times $30$. There are $40$ odd numbers among these, $42$ that $3$ does not divide, and $39$ that $5$ does not divide.
:::

::live ring-near/own-ranks show=told

And if one had the rank modulo *all* prime numbers? Let $r$ be the rank over $\mathbb{Q}$, with $r \ge 1$, and let $d \ne 0$ be a minor of size $r$. Only finitely many prime numbers divide $d$. Modulo all others the rank is at least $r$. And it is never greater. *So the rank over the real numbers is the largest rank that occurs modulo a prime number, and it occurs for all but finitely many of them.*

::drills ranks

::live ring-near/own-ranks

## Around a point

This is a statement about open sets. Let $R$ be a commutative ring. To each prime ideal $P$ belongs a field, [in which the elements of $R$ have their values at $P$][^field]. So a matrix $A$ over $R$ has a rank at each point $P$. It is at least $r$ exactly if some minor of size $r$ is not zero at $P$. And if this minor $d$ is not zero at $P$, it is not zero on the whole set $D(d)$ of the points outside its zeros. This is [an open set][^open] around $P$.

[^field]: The field of fractions of $R/P$. For the multiples of $p$ in $\mathbb{Z}$ it is the field with $p$ elements, and for $\lbrace 0 \rbrace$ it is $\mathbb{Q}$.

[^open]: In a real picture: if a continuous function is not zero at a point, then it is not zero near this point. Here $D(d)$ is open by definition. [Which primes touch a given set of primes?](/read/dev.ring.spec.touching.what-odd-primes-know)

:::atom ring.near.rank | The rank at each point
Let $A$ be a matrix over a commutative ring $R$.

For $r \ge 1$ the points at which $A$ has a rank of at least $r$ form an open set, the union of the sets $D(d)$ for all minors $d$ of size $r$.

If $Q \subseteq P$ are prime ideals, then the rank at $Q$ is at least the rank at $P$.

A matrix of whole numbers has over $\mathbb{Q}$ at least the rank that it has modulo any prime number, and modulo all but finitely many prime numbers it has the same.
:::

So [the rank can only drop at special points][^bars]. Near a point it is never smaller than at the point.

[^bars]: ![bars]
  For the vectors $(3, 1)$ and $(1, 2)$. Each bar shows how many further vectors one needs at this point to span everything. The number is $1$ at $5$ and $0$ elsewhere. The long line stands for $\lbrace 0 \rbrace$, that is, for $\mathbb{Q}$.

The second part explains why $2$ knows something about $\mathbb{Q}$. The ideal $\lbrace 0 \rbrace$ is contained in that of the even numbers. If $d$ is not in the larger ideal, it is not in the smaller one.

## Modules without a matrix

If the columns of a matrix over a field span everything, its rank is the number of rows. So the theorem can be read as a statement about generators: *if elements of $R^m$ span everything at one point, they do so around it.* Is this true for every module?

First we must say what "around" means. Let $M$ be an $R$-module.

- *Near* $P$ we look at the module $M_P$ [of fractions][^fractions]. Everything outside $P$ may be a denominator.
- *On a neighbourhood* of $P$ we look at $M_f$ for one element $f$ outside $P$. Only the powers of $f$ are denominators.

[^fractions]: In a module of fractions an element of $M$ becomes $0$ if one of the denominators kills it. [What may be checked near each point?](/read/dev.ring.near.checking.bring-a-solution)

The second is more. On a neighbourhood a single $f$ has to be enough.

:::aloud
$M_P$ | M localised at P, or M near P
$M_f$ | M with f inverted
:::

:::pause
Let $M_P = 0$. Must there be an $f$ outside $P$ with $M_f = 0$? Each element of $M$ is killed by something outside $P$. Try $R = \mathbb{Z}$ and $P = \lbrace 0 \rbrace$. Then every whole number other than $0$ is outside $P$.
+++
No. Take the sum of all the groups $\mathbb{Z}/p$, that is, all sequences with one entry from $\mathbb{Z}/p$ for each prime number $p$, and only finitely many entries other than $0$. Each of these sequences is killed by the product of the finitely many prime numbers that occur. So $M_{(0)} = 0$. But let $f \ne 0$ be any integer, and $p$ a prime number that does not divide $f$. No power of $f$ kills the element with the single entry $1$ at $p$. So $M_f \ne 0$.
:::

Each element has its own denominator, and infinitely many denominators have no product. We know this kind of failure, and we know what helps. Let $M$ be finitely generated, by $y_1, \dots, y_k$. If $M_P = 0$, there are $s_1, \dots, s_k$ outside $P$ with $s_jy_j = 0$. Then $f = s_1 \cdots s_k$ kills all generators, so it kills all of $M$. And [$f$ is outside $P$][^prime]. So $M_f = 0$.

[^prime]: Because $P$ is prime: a product of elements outside $P$ is outside $P$.

Now the general case is not far.

:::pause
Let $M$ be generated by $y_1, \dots, y_k$, and let the submodule $N$ be generated by $x_1, \dots, x_n$. Suppose that the $x_i$ generate $M_P$. Find an $f$ outside $P$ such that they generate $M_f$.
+++
Near $P$ each $y_j$ is a combination of the $x_i$ with fractions as coefficients. If we multiply by all denominators, and once more by an element outside $P$ if necessary, we get $s_jy_j$ in $N$ with $s_j$ outside $P$. Let $f = s_1 \cdots s_k$. Then $fy_j$ is in $N$ for all $j$. If $f$ may be a denominator, $y_j = \frac{fy_j}f$ is a combination of the $x_i$.
:::

It is the same argument, applied to the module $M/N$. And how do we know that the $x_i$ generate $M_P$? It is enough to look at the point itself. The ring $R_P$ has only one maximal ideal $\mathfrak{m}$, and [there it is enough to generate modulo $\mathfrak{m}$][^nakayama]. The quotient $M_P/\mathfrak{m}M_P$ is a vector space over the field that belongs to $P$. Let us write $M(P)$ for it.

[^nakayama]: This is Nakayama's lemma, and it needs that $M$ is finitely generated. [When do generators at one point generate?](/read/dev.ring.near.fewest.hundred-columns)

:::atom ring.near.spread | What generates at a point generates around it
Let $M$ be a finitely generated module over a commutative ring $R$, and let $P$ be a prime ideal.

Let $x_1, \dots, x_n$ be elements of $M$. If their images span the vector space $M(P)$, then there is an $f$ outside $P$ such that they generate $M_f$. They also generate $M_Q$ for every prime ideal $Q$ that does not contain $f$.

If the images of $x_1, \dots, x_n$ are a basis of $M(P)$, then the dimension of $M(Q)$ is at most that of $M(P)$ for all these $Q$.
:::

So the way went in two steps. [From the point $P$ one comes to the fractions near $P$, and from there to a whole neighbourhood][^steps]. Both times finitely many generators were needed, but for different reasons. In the first step one takes as few generators of a quotient as possible, and if there is one at all, the last of them is not needed. In the second we multiplied finitely many denominators.

[^steps]: ![steps]
  The point, what is near it, and a neighbourhood. The arrows say that generators at one place are generators at the next.

::drills spread

## Two theorems, one picture

Rank can only drop at special points, and the number of generators can only rise there. These are two sides of one thing. Let $A$ be a matrix with $m$ rows, and let $M$ be the quotient of $R^m$ by the submodule that the columns generate. What is $M(P)$? First we pass to fractions. As [exact maps stay exact](/atom/ring.comm.fractions-exact), $M_P$ is the quotient of $R_P^m$ by what the columns generate there. Then we divide by $\mathfrak{m}M_P$ too. Together this divides $R_P^m$ by the columns and by all vectors with entries in $\mathfrak{m}$. If we begin with these vectors, we get the space of columns with $m$ entries over the field of $P$, and there we divide by the span of the columns of $A$. The dimension of this span is the rank of $A$ at $P$. So

$$\dim M(P) = m - \text{rank of } A \text{ at } P .$$

For $(3, 1)$ and $(1, 2)$ the quotient $M$ of $\mathbb{Z}^2$ has [five elements][^five]. At the point $5$ one generator is needed. Everywhere else none is.

[^five]: The class of $(0, 1)$ generates $M$: from $(1, 2) = 0$ we get $(1, 0) = -2 \cdot (0, 1)$, and then $(3, 1) = -5 \cdot (0, 1)$. So $M$ has at most five elements. And $(x, y) \mapsto y - 2x$ modulo $5$ sends both columns to $0$ and $(0, 1)$ to $1$, so there are five. $M$ is isomorphic to $\mathbb{Z}/5$.

:::write whole-proof proof | From one point to a neighbourhood, from memory
Let $R$ be a commutative ring, $P$ a prime ideal and $M$ an $R$-module with finitely many generators $y_1, \dots, y_k$. Suppose that every element of $M$ is killed by some element of $R$ outside $P$.

(a) Prove that there is one element $f$ outside $P$ that kills all of $M$.

(b) Give an example that shows that (a) can fail if $M$ is not finitely generated.
+++ hint
Which elements of $M$ do you have to kill, so that all are killed?
+++
(a) For each $j$ choose $s_j$ outside $P$ with $s_jy_j = 0$. Let $f = s_1 \cdots s_k$. As $P$ is prime, $f$ is outside $P$. And $fy_j = 0$ for each $j$, because $s_j$ is a factor of $f$. Every $x$ in $M$ is a combination $a_1y_1 + \cdots + a_ky_k$, so $fx = 0$.

(b) Let $R = \mathbb{Z}$ and $P = \lbrace 0 \rbrace$. Let $M$ consist of all families with one entry in $\mathbb{Z}/p$ for each prime number $p$, and only finitely many entries other than $0$. A product of finitely many prime numbers kills a given element. But an integer that kills all of $M$ is divisible by every prime number, so it is $0$, and this is in $P$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a whole number is not $0$ modulo one prime number, then it is not $0$. So a minor that is not $0$ modulo $2$ shows that the rank over the real numbers is at least as large.
- The rank of a matrix can only be smaller at special points, and the number of generators of a finitely generated module can only be larger there.
- Near a point every element may have its own denominator. On a neighbourhood one denominator has to serve all. Finitely many can be multiplied.
- To prove that a number is not zero, look for a prime number modulo which one can calculate it easily.
:::

## Problems

::problem x.ring.near.stones

:::write tournament proof | A tournament without balance
In a tournament with $n$ players everybody has played once against everybody else, and no game was a draw. Somebody wants to give each player a weight, a real number. For every player, all those who lost to this player should together have the same weight as all those who won against this player. Of course one can give everybody the weight $0$.

(a) There are three players, and each has won once. Find weights that are not all $0$.

(b) Show that for an even number of players there are no other weights than $0$ for all.
+++ hint
Write the conditions as a matrix with entries $0$, $1$ and $-1$. What does it look like modulo $2$?
+++ hint
Let $J$ be the matrix with $n$ rows and $n$ columns in which every entry is $1$, and $I$ the matrix with $1$ on the diagonal and $0$ elsewhere. Calculate $(J - I)^2$ modulo $2$ for even $n$.
+++
(a) Each player has beaten one and was beaten by one. So the weight $1$ for all three does it.

(b) Let $A$ be the matrix that has in row $i$ and column $j$ the entry $1$ if $i$ has beaten $j$, the entry $-1$ if $j$ has beaten $i$, and $0$ for $i = j$. For the column $w$ of the weights the conditions say $Aw = 0$.

Modulo $2$ all entries outside the diagonal are $1$, whatever the results were. So $A$ is $J - I$ modulo $2$. We have $J^2 = nJ$, and this is $0$ modulo $2$, because $n$ is even. So $(J - I)^2 = J^2 - 2J + I$ is $I$ modulo $2$. So the square of the determinant of $A$ is odd, and the determinant is not $0$. So over the real numbers $Aw = 0$ has only the solution $w = 0$.
:::
