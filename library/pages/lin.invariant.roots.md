---
id: lin.invariant.roots
status: draft
reading: dev.lin.invariant.lines.ten-times
says: |-
  Let $V$ be a vector space of finite dimension $n$ over a field $K$, let $T : V \to V$ be linear, and let $\lambda \in K$. **The following say the same:**

  - $Tv = \lambda v$ for some $v \ne 0$, that is, $\lambda$ is an *eigenvalue* of $T$;
  - $T - \lambda$ is not injective: some equation $Tv - \lambda v = b$ has more than one solution;
  - $T - \lambda$ is not surjective: some equation $Tv - \lambda v = b$ has none;
  - $\chi_T(\lambda) = 0$, where $\chi_T(t) = \det(tI - A)$ for the matrix $A$ of $T$ in any basis.

  So there are at most $n$ eigenvalues.
needs: 'What a *basis* and the *dimension* are, the *kernel* and the *image* of a linear map, and its matrix: in another basis the matrix $A$ becomes $P^{-1}AP$. And the *determinant*: a square matrix over a field can be inverted exactly when its determinant is not $0$, and $\det(AB) = \det A \cdot \det B$. $T - \lambda$ is the map
  $v \mapsto Tv - \lambda v$. A linear map from a space to itself is called an *operator*. A vector $v \ne 0$ with $Tv = \lambda v$ is an *eigenvector*. $\chi_T$ is called the *characteristic polynomial*. A polynomial of degree $n$ over a field has at most $n$ roots. For $p(t) = c_0 + c_1 t + \dots + c_d t^d$ one writes $p(T) = c_0 + c_1 T + \dots + c_d T^d$, where $T^2$ means $T$ applied twice, and a number stands for the map that multiplies by it.'
techniques:
  - name: First the number, then the vector
    says: 'In $Tv = \lambda v$ both are unknown. Find the numbers $\lambda$ for which $T - \lambda$ cannot be inverted. For each of them the vectors are the solutions of a linear system.'
  - name: Put $v$ into an equation for $T$
    says: 'If $p(T) = 0$ for a polynomial $p \ne 0$, then $p(\lambda) = 0$ for every eigenvalue $\lambda$, because $p(T)v = p(\lambda)v$. So a law such as $T^2 = T$ leaves few numbers, and no matrix is needed.'
  - name: Move away from the bad numbers
    says: 'Over an infinite field $T - \lambda$ can be inverted for all but at most $n$ numbers $\lambda$. So what is easy for invertible maps can be done for $T - \lambda$ first.'
neighbours:
  same:
    items:
      - name: The eigenvalues of the transposed matrix
        says: 'They are the same, because $\det(tI - A^{\mathsf T}) = \det(tI - A)$. The eigenvectors are different in general.'
  stronger:
    items:
      - atom: lin.invariant.multiplicity
        name: How many independent eigenvectors belong to a root
        says: 'At least one, and at most as many as the root is repeated. All $v$ with $Tv = \lambda v$ form a subspace, the *eigenspace* of $\lambda$.'
      - atom: lin.charpoly.cayley-hamilton
        name: $\chi_T(T) = 0$
        says: 'The polynomial does not only find the eigenvalues. The operator itself is a root of it.'
  weaker:
    items:
      - name: The number $0$
        says: '$0$ is an eigenvalue exactly when $T$ is not injective, and exactly when $\det T = 0$. So either a square system has exactly one solution for every right side, or there is no right side for which it has exactly one.'
  elsewhere:
    items:
      - atom: lin.invariant.false-surjective
        name: Spaces of infinite dimension
        how: the first two conditions still say the same, the third does not follow them, and the fourth has no meaning
        says: 'On the polynomials, multiplication by $t$ does not reach $1$, and still $0$ is not an eigenvalue.'
      - atom: lin.turn.independent
        name: Independent eigenvectors
        how: a second way to at most $n$ eigenvalues
        says: 'Eigenvectors for different eigenvalues are independent, and there is no room for more than $n$ of them. This uses no determinant.'
  confused:
    items:
      - name: The entries on the diagonal
        says: 'They are the eigenvalues of a triangular matrix. In general they are not: $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ has the eigenvalues $1$ and $-1$ over the real numbers.'
      - name: Row operations
        says: 'They keep the solutions of $Av = 0$, but not the eigenvalues. Exchange the two rows of the matrix above, and only the eigenvalue $1$ is left.'
      - name: Operators with the same characteristic polynomial
        says: 'They need not be the same in other bases. $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and the identity both have $(t - 1)^2$.'
  next:
    items:
      - atom: lin.charpoly.triangular
        name: Triangular form
        says: 'If $\chi_T$ is a product of factors $t - \lambda_i$ with $\lambda_i$ in $K$, a basis can be chosen in which the matrix is triangular.'
      - atom: lin.charpoly.trace-sum
        name: Determinant, and the sum of the diagonal
        says: 'If $\chi_T$ is a product of factors $t - \lambda_i$, the product of the $\lambda_i$ is the determinant and their sum is the *trace*, the sum of the entries on the diagonal. Each $\lambda_i$ is taken as often as it occurs.'
---

## An equation with a knob

:::note
![knob]
*Turning the knob.* To the right $\lambda$, upwards the $x$ of the solution. At $-1$ and at $3$ there is none.
:::

If one pushes a swing in its own rhythm, small pushes have a large effect. In most other rhythms they have not. Many things behave like this, and the simplest picture of it is a system of equations with a number $\lambda$ that one can turn like a knob:

$$\begin{aligned} x + 2y &= \lambda x + 1 \\ 2x + y &= \lambda y \end{aligned}$$

For $\lambda = 0$ there is exactly one solution, $x = -\tfrac13$ and $y = \tfrac23$. Turn the knob slowly to the right. For a while nothing special happens. But as $\lambda$ comes near $3$, the solution becomes larger and larger. At $\lambda = 3$ the second equation says $x = y$, the first says $y - x = \tfrac12$, and there is no solution. Behind $3$ everything is well again.

With the matrix $A = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ the system is $Av - \lambda v = b$, with $b = (1, 0)$. Call $\lambda$ *dangerous* if the equation does not always have exactly one solution. One might think that the dangerous places depend on $b$. They do not. Only what goes wrong there does.

:::claim knob | Two dangerous places
Let $A = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ over the real numbers. For every $\lambda$ other than $-1$ and $3$, the equation $Av - \lambda v = b$ has exactly one solution for every $b$. For $\lambda = 3$ it has none if $b = (1, 0)$, and infinitely many if $b = (1, -1)$.
+++
The matrix of the system is $\begin{pmatrix} 1 - \lambda & 2 \\ 2 & 1 - \lambda \end{pmatrix}$, with the determinant $(1 - \lambda)^2 - 4 = (\lambda - 3)(\lambda + 1)$. If it is not $0$, the matrix can be inverted.

For $\lambda = 3$ the equations are $-2x + 2y = b_1$ and $2x - 2y = b_2$. Their left sides add up to $0$. So there is no solution if $b_1 + b_2 \ne 0$. If $b_1 + b_2 = 0$, the second follows from the first, and there is a line of solutions.
:::

So at a dangerous place two bad things happen together: some right sides cannot be reached, and others are reached more than once. And there is a third thing. At $\lambda = 3$ the vector $(1, 1)$ solves the equation with the right side $0$: it satisfies $Av = 3v$. The operator has a direction in which it only stretches, and $3$ is the factor.

That these things always come together is what the theorem says. An eigenvalue is a place where the knob sticks.

| The operator | Its eigenvalues |
| --- | --- |
| a triangular matrix | the entries on its diagonal |
| $T^2 = T$, and $T$ is neither $0$ nor $1$ | $0$ and $1$ |
| $T^2 = 1$, and $T$ is neither $1$ nor $-1$, over the real numbers | $1$ and $-1$ |
| $T^k = 0$ for some $k$, on a space other than $\lbrace 0 \rbrace$ | only $0$ |
| a turn of the real plane about $0$, not by a multiple of $180$ degrees | none |
| $e_1 \to e_2 \to \dots \to e_n \to e_1$ on $\mathbb{C}^n$ | the $n$ numbers $\lambda$ with $\lambda^n = 1$ |

In the table $1$ is the map that leaves everything where it is. The lines can be found from the theorem or with one eigenvector. For example, let $T^2 = T$. If $Tv = \lambda v$ with $v \ne 0$, then $\lambda^2 = \lambda$, so $\lambda$ is $0$ or $1$. Both occur: $T$ leaves each $Tu$ where it is, and sends each $u - Tu$ to $0$.

:::note
![fiveroots]
*Going round five basis vectors.* The five eigenvalues are the complex numbers with $\lambda^5 = 1$. Only one of them is real.
:::

::drills find

## Why the four say the same

*A vector is kept, and two are confused.* If $Tv = \lambda v$ with $v \ne 0$, then $T - \lambda$ sends both $v$ and $0$ to $0$. Conversely, if $T - \lambda$ sends $u$ and $u'$ to the same vector and $u \ne u'$, it sends $v = u - u' \ne 0$ to $0$. So $Tv = \lambda v$.

*Two are confused, and one is missed.* Here one counts. The dimensions of the kernel and of the image of $T - \lambda$ [add up to $n$](/atom/grp.linear.rank-nullity). So the kernel is larger than $\lbrace 0 \rbrace$ exactly when the image is smaller than $V$.

*One is missed, and a determinant is $0$.* By the last step, a $T - \lambda$ that is not surjective is the same as one that is not bijective. The matrix of $T - \lambda$ is $A - \lambda I$. The map is bijective exactly when this matrix can be inverted, that is, when $\det(A - \lambda I) \ne 0$. And $\det(\lambda I - A)$ is the same number up to the sign.

*The polynomial belongs to $T$ and not to the basis.* In another basis the matrix is $P^{-1} A P$. As $tI - P^{-1} A P = P^{-1} (tI - A) P$, both have the same determinant. The rule for $\det(AB)$ may be used here, although the entries are polynomials, because polynomials lie in the field of their fractions.

*At most $n$.* In $\det(tI - A)$ only the product of the diagonal contains $t^n$. So $\chi_T$ has the degree $n$, and it has at most $n$ roots.

The first step holds in any dimension. The second is the only one that connects "one to one" with "onto", and it needs that the dimension is finite. Look what happens otherwise.

:::claim shifts | Without finite dimension the chain breaks
Let $V$ be the space of all sequences $(a_0, a_1, a_2, \dots)$ of real numbers, $S(a_0, a_1, \dots) = (a_1, a_2, \dots)$ and $R(a_0, a_1, \dots) = (0, a_0, a_1, \dots)$. Every real number is an eigenvalue of $S$, and still $S - \lambda$ is surjective for every $\lambda$. No real number is an eigenvalue of $R$, and still $R$ is not surjective.
+++
The sequence $(1, \lambda, \lambda^2, \dots)$ is not $0$, and $S$ multiplies it by $\lambda$. To solve $S(a) - \lambda a = b$, choose $a_0 = 0$ and then $a_{n+1} = \lambda a_n + b_n$, one after the other.

Let $R(a) = \lambda a$. Then $0 = \lambda a_0$ and $a_n = \lambda a_{n+1}$ for all $n$. If $\lambda = 0$, the second says that all $a_n$ are $0$. If $\lambda \ne 0$, then $a_0 = 0$, and then $a_1 = 0$, and so on. So $a = 0$. And $R$ does not reach $(1, 0, 0, \dots)$.
:::

::drills why

## Is there always one?

A turn of the real plane has none, unless it is by a multiple of $180$ degrees. Over the complex numbers every polynomial of degree at least $1$ has a root. So the theorem gives an eigenvalue at once.

:::claim always-one | Over the complex numbers there is always one
Let $V$ be a complex vector space of finite dimension $n \ge 1$. Then every operator $T$ on $V$ has an eigenvalue.
+++
*With the determinant.* $\chi_T$ has the degree $n \ge 1$, so it has a root $\lambda$ in $\mathbb{C}$. By the theorem $\lambda$ is an eigenvalue.

*Without it.* Choose any $v \ne 0$. The $n + 1$ vectors $v, Tv, \dots, T^n v$ are dependent. So $p(T)v = 0$ for a polynomial $p \ne 0$. It is not a constant, because $v \ne 0$. So $p(t) = c\,(t - \lambda_1) \cdots (t - \lambda_m)$ with $c \ne 0$ and $m \ge 1$. If all $T - \lambda_i$ were injective, $p(T)v$ would not be $0$. So one of them is not.
:::

:::pause
Where do both proofs use that the numbers are complex? And where does the second use that $n$ is finite?
+++
Both split a polynomial into factors $t - \lambda$, or at least find a root. Over the real numbers $t^2 + 1$ has none. The dimension is used when one says that $n + 1$ vectors are dependent.
:::

|  | With the determinant | Without it |
| --- | --- | --- |
| Where the polynomial comes from | from the whole operator | from one vector $v$ |
| Its roots | all eigenvalues, and nothing else | among them at least one eigenvalue; there may be others that are none |
| What one must know | determinants | that $n + 1$ vectors in dimension $n$ are dependent |
| When $V$ has infinite dimension | there is no determinant | it still works if some $v \ne 0$ satisfies $p(T)v = 0$ with $p \ne 0$ |

::proofs whole-or-one

::drills relations

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write discs proof | Where the dangerous places can be
Let $A$ be an $n$ by $n$ matrix of complex numbers with the entries $a_{ij}$. For each $i$ let $r_i$ be the sum of the $|a_{ij}|$ with $j \ne i$. Show that every eigenvalue $\lambda$ of $A$ satisfies $|\lambda - a_{ii}| \le r_i$ for at least one $i$. What does this say about a matrix with $|a_{ii}| > r_i$ for all $i$?
+++ hint
Take an eigenvector, and look at an entry with the largest absolute value.
+++
Let $Av = \lambda v$ with $v \ne 0$, and let $v_i$ be an entry of $v$ with the largest absolute value. So $v_i \ne 0$. Line $i$ of the equation says $(\lambda - a_{ii})\,v_i = \sum_{j \ne i} a_{ij} v_j$. So

$$|\lambda - a_{ii}|\,|v_i| \le \sum_{j \ne i} |a_{ij}|\,|v_j| \le r_i\,|v_i| ,$$

and one may divide by $|v_i|$.

If $|a_{ii}| > r_i$ for all $i$, then $\lambda = 0$ satisfies none of the conditions. So $0$ is not an eigenvalue, and by the theorem $A$ can be inverted. No determinant was calculated.
:::

:::write both-orders proof | In both orders
Let $A$ be an $m$ by $n$ matrix and $B$ an $n$ by $m$ matrix over a field.

(a) Show that $AB$ and $BA$ have the same eigenvalues other than $0$.

(b) Let $m = n$. Show that then $0$ is an eigenvalue of both or of neither.

(c) Is (b) also true for operators on a space of infinite dimension?
+++ hint
If $ABv = \lambda v$, which vector is an eigenvector of $BA$?
+++ hint
For (c) use two operators from this page.
+++
(a) Let $ABv = \lambda v$ with $v \ne 0$ and $\lambda \ne 0$. Then $BA(Bv) = B(ABv) = \lambda\,Bv$. And $Bv \ne 0$, because otherwise $\lambda v = A(Bv) = 0$. So $\lambda$ is an eigenvalue of $BA$. The other direction is the same with $A$ and $B$ exchanged.

(b) $0$ is an eigenvalue exactly when the determinant is $0$, and $\det(AB) = \det A \cdot \det B = \det(BA)$.

(c) No. For the operators $S$ and $R$ on sequences, $S(R(a)) = a$ for every $a$. So $0$ is not an eigenvalue of $SR$. But $R(S(1, 0, 0, \dots)) = 0$, so it is one of $RS$.
:::

::problem x.lin.invariant.all-ones
