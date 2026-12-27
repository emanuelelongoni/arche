---
id: lin.charpoly.cayley-hamilton
status: draft
reading:
  - id: dev.lin.annihilate.own.four-zeros
    says: 'The proof with the adjugate, step by step, and what is wrong with the shortest argument.'
says: |-
  Let $A$ be an $n$ by $n$ matrix with entries in a commutative ring, and let
  $$\chi_A(t) = \det(tI - A) = t^n + c_{n-1}t^{n-1} + \dots + c_1t + c_0$$
  be its characteristic polynomial. Then the matrix itself is a root of it:
  $$A^n + c_{n-1}A^{n-1} + \dots + c_1A + c_0I = 0 .$$
needs: 'Products of matrices, determinants, and the [characteristic polynomial](/atom/lin.charpoly.polynomials). Two of the three proofs use vectors over a field.'
techniques:
  - name: Compare the coefficients
    says: 'One equation between polynomials in $t$ is a whole list of equations without $t$. Multiply each of them by what you need, and add.'
  - atom: tech.sort-to-a-canonical-form
    name: Bring it into a simple form
    says: 'Whether $\chi_A(A)$ is $0$ does not change when $A$ is replaced by $P^{-1}AP$. So choose the basis in which the question is easy.'
  - name: Calculate with letters
    says: 'Each entry of $\chi_A(A)$ is a polynomial with integer coefficients in the entries of $A$. If it is $0$ for all matrices of complex numbers, it is the polynomial $0$. Then it is $0$ over every commutative ring.'
neighbours:
  weaker:
    items:
      - atom: lin.charpoly.nilpotent
        name: Matrices of which a power is $0$
        says: 'Over a field their characteristic polynomial is $t^n$. So already $A^n = 0$.'
      - atom: lin.charpoly.eg-fibonacci
        name: The Fibonacci numbers
        says: 'For the matrix with the rows $(1, 1)$ and $(1, 0)$ the theorem says $A^2 = A + I$. So its powers contain the Fibonacci numbers.'
  elsewhere:
    items:
      - atom: ring.comm.nakayama
        name: Nakayama’s lemma
        how: carried over by using generators in place of a basis
        says: 'It can be proved with the same equation $M \operatorname{adj}(M) = \det(M)\,I$.'
      - atom: ring.comm.integral-closure
        name: Sums and products of integral elements are integral
        how: carried over by letting an element act on finitely many generators
        says: 'If multiplication by $b$ sends finitely many generators to combinations of them, a matrix describes it. Its characteristic polynomial gives an equation for $b$ with leading coefficient $1$.'
  confused:
    items:
      - atom: lin.charpoly.false-substitution
        name: Put $A$ for $t$ in $\det(tI - A)$
        says: 'No proof. The same words would show that $f(A) = 0$ for $f(t) = \operatorname{tr}(tI - A)$, and this is false.'
      - atom: lin.charpoly.polynomials
        name: The minimal polynomial
        says: 'The polynomial of smallest degree, with leading coefficient $1$, that gives $0$ at $A$. It may be shorter than $\chi_A$. For $A = I$ it is $t - 1$, whatever the size is.'
  next:
    items:
      - atom: lin.charpoly.minimal-divides
        name: The minimal polynomial has the same factors
        says: 'Over a field it divides $\chi_A$, and no irreducible factor of $\chi_A$ is missing in it.'
---

## Three columns, one rule

:::note
![three-ages]
*From one spring to the next.* A pair moves to the right and then stays. The curved arrows are the new pairs, and two arrows stand for two new pairs.
:::

In an enclosure lives a pair of newborn birds. Suppose that nobody ever dies. Each pair that is one year old raises one new pair every spring, and each older pair raises two. How many pairs are there after some years?

| Year | newborn | one year old | older |
| --- | --- | --- | --- |
| $0$ | $1$ | $0$ | $0$ |
| $1$ | $0$ | $1$ | $0$ |
| $2$ | $1$ | $0$ | $1$ |
| $3$ | $2$ | $1$ | $1$ |
| $4$ | $3$ | $2$ | $2$ |
| $5$ | $6$ | $3$ | $4$ |
| $6$ | $11$ | $6$ | $7$ |

Each row can be calculated from the one above it. But now cover two columns, and look at only one of them, say the first: $1, 0, 1, 2, 3, 6, 11$. From the third year on, each number is the sum of the three before it: $2 = 1 + 0 + 1$, then $3 = 2 + 1 + 0$, then $6 = 3 + 2 + 1$. The other two columns do the same. So does the sum of all three columns.

This is odd. The number of newborn birds depends on the others, and we have covered them. Still the column goes on by itself, as if it remembered enough. And why do all columns have the same rule?

Let $A$ be the matrix that makes the next row out of a row:
$$A = \begin{pmatrix} 0 & 1 & 2 \\ 1 & 0 & 0 \\ 0 & 1 & 1 \end{pmatrix}, \qquad \chi_A(t) = t^3 - t^2 - t - 1 .$$
The theorem says $A^3 = A^2 + A + I$. Apply both sides to the numbers of any year: the state three years later is the sum of the three states before. This holds for the whole row, and so for each column. And one finds the rule from $A$ alone, without waiting for a single spring.

| A matrix that says … | what the theorem says about it |
| --- | --- |
| how a population goes on from year to year | each count follows one rule, with at most $n$ earlier numbers |
| how a plane is turned by the angle $\varphi$ | $A^2 = 2\cos\varphi \cdot A - I$ |
| how a figure in the plane is mirrored in a line through the origin | trace $0$ and determinant $-1$, so $A^2 = I$ |
| how space is projected onto a plane along a line | $A(A - I)^2 = 0$; the shorter equation $A(A - I) = 0$ holds too |
| multiplication by $a + b\sqrt2$, written in the basis $1, \sqrt2$ | $x^2 - 2ax + (a^2 - 2b^2) = 0$ for $x = a + b\sqrt2$ |

::drills apply

## The move it allows

Every power of $A$ from the $n$-th on can be written with $I, A, \dots, A^{n-1}$. So a question about all powers becomes a question about $n$ matrices.

It also works backwards. The rule for the birds can be written as
$$I = A^3 - A^2 - A = A\,(A^2 - A - I) .$$
So $A$ has an inverse, and it is $A^2 - A - I$. One can ask for the year before the first one, and calculate it from the years $0$, $1$ and $2$: the row for the year $-1$ is the row for $2$, minus the row for $1$, minus the row for $0$. This gives $(0, -1, 1)$. Applying $A$ to it gives $(1, 0, 0)$, as it must. There is a minus sign in it, so no real flock was there the year before.

In general, if $c_0$ has an inverse in the ring, then
$$A^{-1} = -c_0^{-1}\left(A^{n-1} + c_{n-1}A^{n-2} + \dots + c_1I\right) .$$
And $c_0$ is, up to the sign, the determinant of $A$. *The inverse is always a polynomial in $A$.* So whatever commutes with $A$ commutes with the inverse too.

::drills powers

## Three proofs

One is tempted to put $A$ for $t$ in $\det(tI - A)$ and to read off $\det(A - A) = 0$. But in the determinant $t$ is a number on the diagonal, and in $\chi_A(A)$ a matrix is put into a polynomial that has been multiplied out. The result is a matrix, and $\det(A - A)$ is a number. Something has to be proved.

**With the adjugate.** Every square matrix $M$ over a commutative ring has an adjugate with $M \operatorname{adj}(M) = \det(M)\,I$. Its entries are, up to the sign, determinants of size $n - 1$ that are taken from $M$. Use this for $M = tI - A$, over the ring of polynomials in $t$. The adjugate has entries of degree at most $n - 1$, so we can write it as $B_0 + B_1t + \dots + B_{n-1}t^{n-1}$ with matrices $B_i$ without $t$:
$$(tI - A)(B_0 + \dots + B_{n-1}t^{n-1}) = \chi_A(t)\,I .$$
Put $B_{-1} = B_n = 0$ and $c_n = 1$, and compare the coefficients of $t^i$. This gives $B_{i-1} - AB_i = c_iI$ for $i = 0, \dots, n$. Multiply this equation by $A^i$ from the left. The right side becomes $c_iA^i$, and the left side $A^iB_{i-1} - A^{i+1}B_i$. Now add. On the left each term occurs with both signs, or it is $0$. On the right stands $\chi_A(A)$. So it is $0$.

**One vector at a time.** Let the entries lie in a field. It is enough that $\chi_A(A)v = 0$ for each vector $v \ne 0$. Look at $v, Av, A^2v, \dots$ and stop at the first vector $A^kv$ that is a combination of those before it. This gives a polynomial $f$ of degree $k$ with leading coefficient $1$ and $f(A)v = 0$. Complete $v, Av, \dots, A^{k-1}v$ to a basis. In this basis the matrix of $A$ is
$$\begin{pmatrix} C & * \\ 0 & D \end{pmatrix},$$
since $A$ keeps the span of the first $k$ vectors. In the block $C$ each basis vector goes to the next, and the last one goes to the combination that we have found. [The characteristic polynomial of such a block](/atom/lin.charpoly.companion) is $f$. So $\chi_A = \chi_D \cdot f$, and $\chi_A(A)v = \chi_D(A)f(A)v = 0$.

**Down the stairs.** Let the entries lie in a field again. In some larger field $\chi_A$ has all its roots, and there $A$ can be brought into [triangular form](/atom/lin.charpoly.triangular): $A = PTP^{-1}$, with the roots $\lambda_1, \dots, \lambda_n$ on the diagonal of $T$. Since $\chi_A(A) = P\chi_A(T)P^{-1}$, we only have to show that
$$(T - \lambda_1I)(T - \lambda_2I)\cdots(T - \lambda_nI) = 0 .$$
Let $V_i$ be the span of the first $i$ basis vectors. The factor $T - \lambda_iI$ sends $V_i$ into $V_{i-1}$, for it removes the entry on the diagonal at the place $i$. Begin on the right. The last factor sends everything into $V_{n-1}$, the one before it sends this into $V_{n-2}$, and the first one sends $V_1$ to $0$.

::proofs cayley-three

:::note
*From a field to a ring.* The entries of $\chi_A(A)$ are polynomials with integer coefficients in the entries of $A$. If they vanish for all complex matrices, they are the polynomial $0$. So the second and the third proof also give the theorem over every commutative ring.
:::

The first proof never mentions a vector. It is a calculation with coefficients, and it holds over every commutative ring as it stands. The price is that one can check each line and still not see why it had to be so.

The other two give a reason. In the second each vector has its own equation, the first relation between its images, and $\chi_A$ contains the equations of *all* vectors as factors. For the pair of newborn birds the first relation has degree $3$. So here $\chi_A$ is no longer than it has to be.

In the third each root has one task: to carry everything one stair down. Whoever knows the diagonal of a triangular matrix can see at once in which order the factors work. For this one needs all the roots, and so perhaps numbers that do not occur in $A$.

| If one asks for … | the adjugate | one vector at a time | down the stairs |
| --- | --- | --- | --- |
| a commutative ring in place of a field | holds as it stands | needs the step with letters | needs the step with letters |
| the reason for a single vector | is not visible | its own equation divides $\chi_A$ | it goes down one stair after the other |
| what one must know | the adjugate | a basis, and determinants of blocks | a field with all roots |
| what one gets besides | the adjugate of $A$ is a polynomial in $A$ | the equation of each vector divides $\chi_A$ | the space $V_i$ is sent to $0$ by the first $i$ factors |

::drills inside

## No word can be spared

This is the proof with the adjugate, line by line. Take a condition away, and say which line falls first.

::bench lin.charpoly.cayley-hamilton

The theorem does not say that $\chi_A$ is the only polynomial, or the shortest one, that gives $0$ at $A$. It says that one can always be written down, and that its degree is the size of the matrix.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write inverse-sum proof | A number and its inverse
Let $x \ne 0$ be a complex number for which $x + \frac1x = s$ is an integer.

(a) Show with a matrix that $x^m + \frac1{x^m}$ is an integer for every $m \ge 0$.

(b) Calculate it for $s = 3$ and $m = 6$.
+++ hint
Which matrix of size two with integer entries has the trace $s$ and the determinant $1$? What are the roots of its characteristic polynomial?
+++
(a) Let $A = \begin{pmatrix} s & -1 \\ 1 & 0 \end{pmatrix}$. Then $\chi_A(t) = t^2 - st + 1 = (t - x)\left(t - \frac1x\right)$. By the theorem $A^2 = sA - I$. Multiply by $A^m$ and take traces: the numbers $a_m = \operatorname{tr}(A^m)$ are integers with $a_{m+2} = s\,a_{m+1} - a_m$. The numbers $b_m = x^m + x^{-m}$ satisfy the same rule, because $x^2 = sx - 1$ and $x^{-2} = sx^{-1} - 1$. And $a_0 = 2 = b_0$ and $a_1 = s = b_1$. So $b_m = a_m$ for all $m$, and this is an integer.

(b) $2, 3, 7, 18, 47, 123, 322$. So it is $322$.
:::

:::write sylvester proof | Two matrices with nothing in common
Let $A$ and $C$ be square matrices of complex numbers, perhaps of different sizes, that have no eigenvalue in common. Let $AX = XC$. Show that $X = 0$.
+++ hint
What is $p(A)X$ for a polynomial $p$? Choose $p$ well.
+++
From $AX = XC$ follows $A^2X = AXC = XC^2$, and so on. So $p(A)X = Xp(C)$ for every polynomial $p$. Take $p = \chi_A$. By the theorem the left side is $0$, so $X\chi_A(C) = 0$.

Now $\chi_A(t) = (t - \lambda_1)\cdots(t - \lambda_n)$ with the eigenvalues $\lambda_i$ of $A$. None of them is an eigenvalue of $C$, so each matrix $C - \lambda_iI$ has an inverse, and so has their product $\chi_A(C)$. Hence $X = 0$.
:::

::problem x.lin.charpoly.two-by-two
