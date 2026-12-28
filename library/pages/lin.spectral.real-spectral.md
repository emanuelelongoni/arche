---
id: lin.spectral.real-spectral
status: draft
reading: dev.lin.spectral.symmetric.tilted-ellipse
says: |-
  Let $V$ be a real space of finite dimension with an inner product, and let $T : V \to V$ be linear with
  $$\langle Tv, w \rangle = \langle v, Tw \rangle \qquad \text{for all } v, w \in V .$$
  Such a $T$ is called *self-adjoint*. Then $V$ has a basis of vectors of length $1$, any two of them perpendicular, in which $T$ only multiplies each basis vector by a real number.

  For $\mathbb{R}^n$ with the usual product, $T$ is self-adjoint exactly if its matrix is symmetric: the entry in row $i$ and column $j$ equals the one in row $j$ and column $i$.
needs: 'What an *inner product* on a real vector space is, for example $x_1 y_1 + \dots + x_n y_n$ on $\mathbb{R}^n$. The *length* of $v$ is $\sqrt{\langle v, v \rangle}$, and two vectors are *perpendicular* if their product is $0$. A basis of vectors of length $1$, any two of them perpendicular, is called *orthonormal*. If $v \ne 0$ and $Tv = \lambda v$, then $v$ is an *eigenvector* of $T$ and $\lambda$ its *eigenvalue*. For a subspace $U$ of finite dimension every vector is a sum of one in $U$ and one in $U^\perp$, the set of the vectors perpendicular to $U$. The proofs quote a theorem of analysis (a continuous function on a closed and bounded set that is not empty, in finite dimension, has a largest value) and one of algebra (a complex polynomial of degree at least $1$ has a root).'
techniques:
  - atom: tech.choose-coordinates-that-fit
    name: Calculate where the operator is a list of numbers
    says: 'Is $T$ self-adjoint, and is the question about an equation $p(T) = 0$ with a polynomial $p$, such as $T^3 = T$? Write it in an orthonormal basis of eigenvectors. It holds exactly if $p(\lambda) = 0$ for every eigenvalue $\lambda$. Now each eigenvalue can be treated alone.'
  - atom: tech.split-off-one-piece
    name: Take away one eigenvector and go on
    says: 'If $u$ is an eigenvector, the vectors perpendicular to $u$ are mapped to such vectors. So a proof may go down one dimension.'
  - name: Change the inner product, not the operator
    says: 'If a matrix is not symmetric, ask whether the vectors should be measured in another way. For a suitable product the operator may be self-adjoint, and then the whole theorem holds for it.'
neighbours:
  same:
    items:
      - atom: lin.spectral.decomposition
        name: A sum of projections
        says: 'Collect the basis vectors with the same eigenvalue. Then $T = \lambda_1 P_1 + \dots + \lambda_r P_r$, with the orthogonal projections onto the spaces of eigenvectors. Unlike the basis, this is unique up to the order.'
      - name: A quadratic form without mixed terms
        says: 'Every form $\sum a_{ij} x_i x_j$ with a real symmetric matrix becomes $\lambda_1 y_1^2 + \dots + \lambda_n y_n^2$ when one passes to suitable perpendicular axes, with the same unit of length.'
  stronger:
    items:
      - atom: lin.spectral.normal
        name: Normal operators on complex spaces
        says: 'In finite dimension an orthonormal basis of eigenvectors exists exactly if $T$ commutes with its adjoint. The eigenvalues need no longer be real.'
      - atom: ana.hilbert.spectral
        name: Compact self-adjoint operators
        says: 'In a complete space of any dimension. The sum may be infinite, and then the eigenvalues tend to $0$.'
      - atom: lin.spectral.commuting
        name: Several operators at once
        says: 'Self-adjoint operators that commute with each other have one orthonormal basis of eigenvectors for all of them, in finite dimension.'
  weaker:
    items:
      - atom: lin.nearest.projection
        name: Orthogonal projections
        says: 'In finite dimension: the self-adjoint operators whose eigenvalues are all $0$ or $1$. One sees the basis at once: take one of the subspace and one of its perpendicular space.'
  elsewhere:
    items:
      - atom: lin.spectral.eg-second-derivative
        name: The tones of a string
        how: a case of this, for the operator $f \mapsto -f''$ on combinations of $\sin x, \sin 2x, \dots, \sin nx$
        says: 'For $k = 1, 2, \dots, n$ the functions $\sin kx$ are eigenvectors for the different eigenvalues $k^2$. So they are perpendicular, with the integral of a product over $[0, \pi]$ as the inner product.'
      - atom: prob.chains.reversible
        name: Random walks that look the same backwards
        how: a case of this, for an inner product with weights
        says: 'The table of the probabilities need not be symmetric. It is self-adjoint once each place has the right weight: its share in a distribution in which every place has a positive share, and as many walkers go from $x$ to $y$ as from $y$ to $x$.'
  confused:
    items:
      - atom: lin.operator.diagonalisable
        name: Any basis of eigenvectors
        says: 'The matrix $\begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$ has one, $(1, 0)$ and $(1, 1)$, but not a perpendicular one.'
      - atom: lin.spectral.false-symmetric-complex
        name: Symmetric matrices with complex entries
        says: 'They may have no basis of eigenvectors at all. The theorem for complex entries, with real eigenvalues, is about the matrices that are equal to their *conjugate* transpose.'
      - atom: lin.forms.diagonal
        name: Completing the square
        says: 'It also removes the mixed terms of a form, over many fields and without any root. But the new axes need not be perpendicular, and the new coefficients need not be eigenvalues.'
  next:
    items:
      - atom: lin.spectral.courant-fischer
        name: Each eigenvalue as a best value
        says: 'If $V \ne \lbrace 0 \rbrace$, the largest eigenvalue is a maximum, of $\langle Tv, v \rangle$ on the vectors of length $1$. The others can be described too, without the eigenvectors before them.'
      - atom: lin.spectral.square-root
        name: Roots of operators
        says: 'If no eigenvalue is negative, take the root of each. This gives an operator whose square is $T$.'
      - atom: lin.svd.existence
        name: Maps between two spaces
        says: 'Every real matrix $A$ sends some orthonormal basis to perpendicular vectors. One finds the basis from the symmetric matrix $A^{\mathsf T}A$.'
---

## Three rooms in a row

:::note
![threerooms]
*Left:* the temperatures now, and the three patterns that they are made of. *Right:* one hour later. Each pattern has kept its shape.
:::

Three rooms lie in a row, with thin walls between them and thick walls all round. The first room has $12$ degrees, the two others $0$. Heat goes through the thin walls, always from the warmer side. In one hour a wall takes a quarter of the difference from the one room and gives it to the other. So after an hour the temperatures are $9, 3, 0$, and after two hours $7.5,\ 3.75,\ 0.75$. When will the rooms be equally warm, and how does one see it without going hour by hour?

Every room depends on its neighbours, so no temperature can be followed alone. But look at three special patterns:

| Pattern | One hour later |
| --- | --- |
| $a = (1, 1, 1)$ | the same |
| $b = (1, 0, -1)$ | $\frac34$ of it |
| $c = (1, -2, 1)$ | $\frac14$ of it |

Each of them keeps its shape. And $(12, 0, 0) = 4a + 6b + 2c$. So after $n$ hours the temperatures are
$$4a + 6 \left(\tfrac34\right)^n b + 2 \left(\tfrac14\right)^n c .$$
The pattern $c$ is gone soon, $b$ takes longer, and what remains is $4$ degrees everywhere. The rooms never become exactly equal. But the first and the last differ by $12 \left(\frac34\right)^n$, and after $17$ hours this is less than a tenth of a degree.

Where do such patterns come from? Is there always a full set of them, for a hundred rooms with walls of all kinds? And why are any two of the three perpendicular? For instance $b \cdot c = 1 + 0 - 1 = 0$.

It is because a wall works in both directions in the same way. A degree more in room $i$ changes room $j$ by as much as a degree more in room $j$ changes room $i$. In the matrix of one hour,
$$\frac14 \begin{pmatrix} 3 & 1 & 0 \\ 1 & 2 & 1 \\ 0 & 1 & 3 \end{pmatrix} ,$$
this says that row $i$, column $j$ holds the same number as row $j$, column $i$. The theorem says that nothing more is needed.

How much of each pattern is in the given temperatures? Because the patterns are perpendicular, each part is found alone, for example $\frac{(12, 0, 0) \cdot b}{b \cdot b} = \frac{12}2 = 6$.

:::pause
Now put the three rooms in a ring, with one-way fans. In one hour each room gives a quarter of its warmth to the next one, and gets a quarter of the warmth of the one before. Which patterns of real numbers keep their shape?
+++
Let $(x, y, z)$ become $\lambda (x, y, z)$. The equations are $\frac34 x + \frac14 z = \lambda x$, $\frac34 y + \frac14 x = \lambda y$ and $\frac34 z + \frac14 y = \lambda z$. With $\mu = 4\lambda - 3$ they say $z = \mu x$, $x = \mu y$, $y = \mu z$. So $x = \mu^3 x$, and the same for $y$ and $z$. As not all three are $0$, $\mu^3 = 1$, and the only real solution is $\mu = 1$. Then $x = y = z$. Only the pattern with equal temperatures is left. The matrix is not symmetric, and the theorem says nothing about it.
:::

::drills use

## Exactly these operators

:::claim both-directions | The other direction
Let $V$ be a real space of finite dimension with an inner product. A linear map $T : V \to V$ has an orthonormal basis of eigenvectors **if and only if** it is self-adjoint.
+++
One direction is the theorem. For the other let $e_1, \dots, e_n$ be an orthonormal basis with $Te_i = \lambda_i e_i$. For $v = \sum x_i e_i$ and $w = \sum y_i e_i$ both $\langle Tv, w \rangle$ and $\langle v, Tw \rangle$ are $\sum \lambda_i x_i y_i$.
:::

So the equation $\langle Tv, w \rangle = \langle v, Tw \rangle$, which one checks without knowing a single eigenvector, says exactly that the good basis exists. This is what makes the theorem useful. In the good basis one can read off:

- *what happens after many steps*: $T^n$ multiplies the coordinates by $\lambda_i^n$;
- *how much $T$ can stretch*: if $V \ne \lbrace 0 \rbrace$, no vector becomes longer than $\max |\lambda_i|$ times its length;
- *which values $\langle Tv, v \rangle$ can take.*

:::claim range | The values on the unit vectors
Let $T$ be self-adjoint on $V$ of finite dimension, $V \ne \lbrace 0 \rbrace$, and let $\lambda$ be its largest and $\mu$ its smallest eigenvalue. When $v$ runs through the vectors of length $1$, the numbers $\langle Tv, v \rangle$ fill exactly the interval from $\mu$ to $\lambda$.
+++
For $v = \sum x_i e_i$ of length $1$ we have $\langle Tv, v \rangle = \sum \lambda_i x_i^2$, and $\sum x_i^2 = 1$. This is an average of the eigenvalues, so it lies between $\mu$ and $\lambda$. If $\mu = \lambda$, we are done. Otherwise take unit vectors $e$ and $f$ from the basis with $Te = \lambda e$ and $Tf = \mu f$. The vector $\sqrt s\, e + \sqrt{1 - s}\, f$ with $0 \le s \le 1$ has the length $1$ and gives $s \lambda + (1 - s) \mu$. So every number between them occurs.
:::

::drills moves

## Three proofs

If $T$ is self-adjoint and $Tu = \lambda u$, then every $w$ perpendicular to $u$ has
$$\langle Tw, u \rangle = \langle w, Tu \rangle = \lambda \langle w, u \rangle = 0 .$$
So $T$ keeps the space of the vectors perpendicular to $u$. The first two proofs find one eigenvector $u$ in every space $V \ne \lbrace 0 \rbrace$ and then go on in this smaller space. The third one takes the whole basis at once.

### Look for the largest value

Among the vectors of length $1$ [there is one](/atom/ana.contract.compact), $u$, where $\langle Tu, u \rangle$ is as large as possible. Call this value $\lambda$. Then $\langle Tv, v \rangle \le \lambda \langle v, v \rangle$ for all $v$. Put $v = u + sw$ with a real number $s$. As $T$ is self-adjoint, the terms with one factor $s$ are $2s \langle Tu, w \rangle$ and $2s \lambda \langle u, w \rangle$, and the terms without $s$ are equal. So
$$2s\, \langle Tu - \lambda u, w \rangle \le s^2 c \qquad \text{for all } s ,$$
with a number $c$ that does not depend on $s$. For small $s$ of both signs this is possible only if $\langle Tu - \lambda u, w \rangle = 0$. This holds for every $w$, so $Tu = \lambda u$.

### Borrow a complex number

Take an orthonormal basis of $V$, so that $T$ becomes a real symmetric matrix $A$. The polynomial $\det(tI - A)$ [has a complex root](/atom/ana.complex.fundamental-algebra) $\lambda$. So there is a list $z \ne 0$ of complex numbers with $Az = \lambda z$. Calculate $\sum_{i,j} a_{ij}\, \overline{z_i}\, z_j$. It is $\lambda \sum |z_i|^2$. Because $A$ is real and symmetric, it is equal to its own conjugate, so it is real. So $\lambda$ is real. Then $\lambda I - A$ is a real matrix with the determinant $0$, and it sends some real vector $x \ne 0$ to $0$.

### Turn the axes until nothing is left to gain

In an orthonormal basis let $T$ have the matrix $(a_{ij})$. The sum of the squares of *all* entries is the same in every orthonormal basis. For another basis the matrix is $Q^{\mathsf T} A Q$, with $Q^{\mathsf T} Q = I$. Multiplying by $Q^{\mathsf T}$ on the left keeps the length of each column, and multiplying by $Q$ on the right keeps the length of each row.

Take a basis in which the entries *on the diagonal* have the largest possible sum of squares. [There is one](/atom/ana.contract.compact): the matrices $Q$ with $Q^{\mathsf T} Q = I$ form a closed and bounded set that is not empty, and the sum depends continuously on $Q$.

If some $a_{ij}$ with $i \ne j$ were not $0$, turn $e_i$ and $e_j$ in their plane. A quarter turn, $e_i$ to $e_j$ and $e_j$ to $-e_i$, changes the entry from $a_{ij}$ to $-a_{ji}$, which is $-a_{ij}$ by symmetry. The entry changes continuously, so [somewhere on the way it is $0$](/atom/ana.cont.intermediate). Stop there. The four entries in the rows and columns $i$ and $j$ form a small matrix, and it was changed by the same turn. So the sum of its four squares is the same as before. As $a_{ij}$ and $a_{ji}$ are now $0$, their squares have gone to the diagonal places $i$ and $j$. The other diagonal entries did not change. So the sum on the diagonal has grown by $2a_{ij}^2$, and it was not the largest. So the matrix is diagonal.

::proofs three-ways

|  | Largest value | Complex number | Turning the axes |
| --- | --- | --- | --- |
| What it finds | the largest eigenvalue, then the next | some eigenvalue | all at once |
| How often symmetry is used | for $u$, and for the step down | for $\lambda$ real, and for the step down | for the change of sign, and because $a_{ij}$ and $a_{ji}$ vanish together |
| What it quotes | a largest value exists | a polynomial has a root | a best basis exists, and a continuous change of sign passes $0$ |
| What it is good for | estimates | short calculations by hand | calculations by machine |

::drills proofs

## How the three are related

:::write guess-rational line
A symmetric matrix with *rational* entries is given. Is there a proof that finds its eigenvectors by adding, multiplying and dividing, without limits and without roots? Guess, and say why.
:::

The first and the third proof do the same thing on different scales. Each takes something that is best, and shows that a small change would improve it if it were not what we want. The first looks for the best *vector*, the third for the best *basis*. So the first has to be repeated, and the third not.

The second proof seems to be of another kind, without limits. But they are hidden in the theorem that it quotes. In fact *every* proof must use something that is true for real numbers and false for rational ones.

:::claim rational | With rational numbers the theorem is false
On $\mathbb{Q}^2$, with the usual product, the matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ is symmetric. But it has no eigenvector with rational entries.
+++
Its square is $2I$. If $Av = \lambda v$ with $v \ne 0$, then $2v = A^2 v = \lambda^2 v$, so $\lambda^2 = 2$. With rational entries of $v$ also $\lambda$ would be rational. But no rational number has the square $2$.
:::

The equation $\langle Tv, w \rangle = \langle v, Tw \rangle$ is pure algebra, and it gives the step down to the perpendicular space over the rational numbers as well. What it cannot give is the first eigenvector. Each proof goes to the real numbers for it: to a largest value, to a root, or to a place where a changing number passes $0$.

What happens if one changes something else?

- *Complex numbers*, with $\langle Tv, w \rangle = \langle v, Tw \rangle$ for the complex inner product. All three proofs still work. In the first the terms with $s$ are $2s$ times the real part of $\langle Tu - \lambda u, w \rangle$, and one takes $w = Tu - \lambda u$. The second becomes shorter, since one need not come back to real vectors. In the third one adds the squares $|a_{ij}|^2$ of the absolute values. Before the turn one multiplies $e_j$ by a number of absolute value $1$ that makes $a_{ij}$ real.
- *Infinite dimension*. A largest value need not be reached, and there are self-adjoint operators [without any eigenvector](/atom/ana.hilbert.false-eigenvalue). For compact operators the first proof can be saved, with $|\langle Tv, v \rangle|$ in place of $\langle Tv, v \rangle$.
- *A product with both signs.* For $x_1 y_1 - x_2 y_2$ on $\mathbb{R}^2$ the quarter turn $(x_1, x_2) \mapsto (x_2, -x_1)$ satisfies the equation of a self-adjoint operator, and it has no eigenvector. Here “the vectors with $\langle v, v \rangle = 1$” form a hyperbola. It is not bounded, and no largest value is reached.

So it matters that $\langle v, v \rangle > 0$ for $v \ne 0$. But *which* inner product one takes is open, and this is a freedom to use.

:::claim right-product | Find the right product
Let $V$ be a real vector space of finite dimension, and $T : V \to V$ linear. There is a basis of eigenvectors of $T$ if and only if there is an inner product on $V$ for which $T$ is self-adjoint.
+++
If there is such an inner product, use the theorem. Conversely let $b_1, \dots, b_n$ be a basis of eigenvectors, and define $\langle \sum x_i b_i, \sum y_i b_i \rangle = \sum x_i y_i$. This is an inner product, and for it the $b_i$ are an orthonormal basis of eigenvectors. By what we saw above $T$ is self-adjoint.
:::

:::pause
Is $\begin{pmatrix} 1 & 4 \\ 1 & 1 \end{pmatrix}$ self-adjoint for some product $\langle x, y \rangle = x_1 y_1 + g\, x_2 y_2$ with $g > 0$?
+++
$\langle Ax, y \rangle = (x_1 + 4x_2) y_1 + g (x_1 + x_2) y_2$. It must not change when $x$ and $y$ are exchanged. So the number at $x_2 y_1$, which is $4$, must be the number at $x_1 y_2$, which is $g$. So $g = 4$. The vectors $(2, 1)$ and $(2, -1)$ are eigenvectors, with the eigenvalues $3$ and $-1$, and every other eigenvector is a multiple of one of them. Their new product is $4 - 4 = 0$.
:::

:::recall guess-rational
This was your guess about rational matrices:
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write big-rooms proof | Rooms of different size
There are $n \ge 1$ rooms. To warm room $i$ by one degree takes the amount $a_i > 0$ of heat. In one hour the amount $k_{ij} (t_j - t_i)$ of heat goes from room $j$ to room $i$, where $t_i$ and $t_j$ are the temperatures at the beginning of the hour, and $k_{ij} = k_{ji} \ge 0$ for $i \ne j$. If the amount is negative, heat goes the other way. Let $M$ be the map that gives the temperatures one hour later.

(a) Write $M$ down. Is its matrix symmetric?

(b) Find an inner product for which $M$ is self-adjoint.

(c) Suppose that $Mt = t$ holds only for the multiples of $(1, \dots, 1)$, and that every other eigenvalue lies between $-1$ and $1$, without the ends. What do the temperatures tend to?
+++ hint
(b) A large room should count more.
+++ hint
(c) The limit is a multiple of $(1, \dots, 1)$. Which one? Use a projection.
+++
(a) $(Mt)_i = t_i + \frac1{a_i} \sum_{j \ne i} k_{ij} (t_j - t_i)$. The number in row $i$ and column $j \ne i$ is $\frac{k_{ij}}{a_i}$. So the matrix is symmetric only if $a_i = a_j$ whenever $k_{ij} \ne 0$.

(b) Take $\langle x, y \rangle = \sum a_i x_i y_i$. This is an inner product, because all $a_i$ are positive. Then
$$\langle Mx, y \rangle = \sum_i a_i x_i y_i + \sum_{i \ne j} k_{ij} (x_j - x_i)\, y_i .$$
In the second sum write $i$ for $j$ and $j$ for $i$. As $k_{ij} = k_{ji}$, it is also $\sum_{i \ne j} k_{ij} (x_i - x_j)\, y_j$. Half of both together is
$$-\tfrac12 \sum_{i \ne j} k_{ij} (x_i - x_j)(y_i - y_j) .$$
This does not change when $x$ and $y$ are exchanged. So $\langle Mx, y \rangle = \langle My, x \rangle = \langle x, My \rangle$.

(c) By the theorem there is an orthonormal basis of eigenvectors for this product. One of them, $e_1$, is a multiple of $u = (1, \dots, 1)$, and the others have eigenvalues between $-1$ and $1$. Write $t = \sum c_i e_i$. After $m$ hours the temperatures are $M^m t = c_1 e_1 + \sum_{i \ge 2} \lambda_i^m c_i e_i$. When $m$ grows, this tends to $c_1 e_1$. This is the projection of $t$ onto the line of $u$, so it is
$$\frac{\langle t, u \rangle}{\langle u, u \rangle}\, u = \frac{a_1 t_1 + \dots + a_n t_n}{a_1 + \dots + a_n}\, u .$$
All rooms tend to the average of the temperatures, in which each room counts with its size. Nobody had to calculate an eigenvalue.
:::

:::write mirror proof | The mirror knows the patterns
Let $T$ be a self-adjoint operator on a real space $V$ of finite dimension. Let $R : V \to V$ be linear with $R^2 = 1$, $\langle Rv, Rw \rangle = \langle v, w \rangle$ and $RT = TR$.

(a) Let $E$ be the set of all $v$ with $Rv = v$, and $O$ the set of all $v$ with $Rv = -v$. Show that every vector is a sum of one in $E$ and one in $O$, that $E$ and $O$ are perpendicular, and that $T$ maps each of them into itself.

(b) So $V$ has an orthonormal basis of eigenvectors of $T$ that are all in $E$ or in $O$. Use this to find the patterns that keep their shape for *four* equal rooms in a row, with the walls of the opening. By which factor does each of them shrink in an hour?
+++ hint
(a) $v = \frac12 (v + Rv) + \frac12 (v - Rv)$.
+++ hint
(b) Let $R$ turn the row round: $R(w, x, y, z) = (z, y, x, w)$. In $E$ the vectors are $(p, q, q, p)$.
+++
(a) $R(v + Rv) = Rv + v$ and $R(v - Rv) = -(v - Rv)$. So the two halves of $v$ lie in $E$ and in $O$. For $v \in E$ and $w \in O$ we have $\langle v, w \rangle = \langle Rv, Rw \rangle = -\langle v, w \rangle$, so it is $0$. If $Rv = \pm v$, then $R(Tv) = T(Rv) = \pm Tv$.

(b) $T$ is self-adjoint on $E$ and on $O$, so each has an orthonormal basis of eigenvectors, and together they are one of $V$. After an hour $(w, x, y, z)$ becomes $\frac14$ of
$$(3w + x,\ w + 2x + y,\ x + 2y + z,\ y + 3z) .$$
Turning the row round before or after makes no difference.

*In $E$:* $(p, q, q, p)$ becomes $\frac14 (3p + q,\ p + 3q, \dots)$. Up to multiples the eigenvectors are $(1, 1, 1, 1)$ with the factor $1$, and $(1, -1, -1, 1)$ with the factor $\frac12$.

*In $O$:* $(p, q, -q, -p)$ becomes $\frac14 (3p + q,\ p + q, \dots)$. Put $p = 1$. The factor is $\frac{3 + q}4$, and it must satisfy $1 + q = (3 + q)\, q$. So $q^2 + 2q - 1 = 0$ and $q = -1 \pm \sqrt2$. The factors are $\frac{2 + \sqrt2}4 \approx 0.85$ and $\frac{2 - \sqrt2}4 \approx 0.15$.

An equation of degree four has become two of degree two. The pattern that lasts longest, apart from equal temperatures, is $(1, \sqrt2 - 1, 1 - \sqrt2, -1)$: warm at one end and cold at the other.
:::

::problem x.lin.spectral.product
