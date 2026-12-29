---
id: dev.lin.canonical.cyclic.six-of-168
title: Is there a normal form when the eigenvalues are missing?
status: draft
commission: the reading "there-normal-form-over-every" of the inquiry "canonical" in docs/proposals/levels (issue 1651)
checks: dev.lin.canonical.cyclic.six-of-168/checks/
mathematics: dev.lin.canonical.cyclic.six-of-168/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take the numbers $0$ and $1$, and [calculate modulo $2$][^field]. There are exactly $168$ invertible matrices of size three with such entries. Many of them are the same operator in different bases. How many are really different?

The answer is six. And one can name the six without looking at a single matrix.

[^field]: So $1 + 1 = 0$. With this rule $0$ and $1$ form a field with two elements. A matrix is invertible if its columns are independent. For the first there are $7$ choices, for the second $6$, and for the third $4$, because it must not be one of the four combinations $0, u, v, u + v$ of the first two columns $u, v$. And $7 \cdot 6 \cdot 4 = 168$.

:::write guess line | Write your guess
An invertible matrix over this field may have no eigenvalue at all. By what could one name it then?
:::

## A piece with one vector

If the eigenvalues lie in the field, [the Jordan form](/read/dev.lin.canonical.jordan.one-tiny-entry) names an operator. If not, we need something else. Take one vector $v \ne 0$ and move it:

$$v,\ Tv,\ T^2v,\ \dots$$

In finite dimension there is a first member that is a combination of the ones before it, say $T^dv = -c_0v - c_1Tv - \cdots - c_{d-1}T^{d-1}v$. So $f(T)v = 0$ with the polynomial $f = t^d + c_{d-1}t^{d-1} + \cdots + c_0$. The vectors $v, \dots, T^{d-1}v$ span a piece that $T$ keeps. In this basis the matrix of $T$ is

$$C(f) = \begin{pmatrix} 0 & & & -c_0 \\ 1 & \ddots & & -c_1 \\ & \ddots & 0 & \vdots \\ & & 1 & -c_{d-1} \end{pmatrix} .$$

Such a piece is called [cyclic][^cyclic]. No eigenvalue was needed, only the coefficients of $f$. *So one polynomial names a cyclic piece.* Is every space a sum of cyclic pieces?

[^cyclic]: The matrix is the *companion matrix* of $f$. Both its characteristic and its minimal polynomial are $f$: [When does one vector carry the whole operator?](/read/dev.lin.annihilate.cyclic.move-the-list)

## A tempting cut

With eigenvalues we first cut the space by the factors of the minimal polynomial. Then only one irreducible polynomial $p$ is left, and some power of $p(T)$ is $0$. In place of an eigenvector one could now begin with the kernel of $p(T)$, and look for a complement that $T$ keeps.

:::pause
Let $T$ be an operator on a real space of dimension $4$ with one cyclic vector and the polynomial $f = (t^2 + 1)^2$. Then $\ker(T^2 + 1)$ is [a plane][^plane]. Suppose that $T$ keeps a plane $W$ besides. What can the minimal polynomial of $T$ on $W$ be?
+++
It divides $(t^2 + 1)^2$, and its degree is at most $2$. As $t^2 + 1$ is irreducible over $\mathbb{R}$, it is $t^2 + 1$. So $W$ lies in $\ker(T^2 + 1)$. Both are planes, so $W$ is this kernel.
:::

[^plane]: Let $v$ be the cyclic vector and $N = T^2 + 1$, so $N^2 = 0$. The vectors $Nv$ and $NTv$ are independent, because $v, Tv, T^2v, T^3v$ are. So the image of $N$ has at least the dimension $2$, and it lies in the kernel. Together the two dimensions are $4$, so both are $2$.

So the kernel has no complement that $T$ keeps. It was the wrong place to begin. The same happened with a nilpotent operator: *a longest chain always has a complement, and a shorter one may have none.*

## The longest first

What is the longest here? If $V = \{0\}$, there is nothing to split off. So let $V \ne \{0\}$. Let $f_v$ be the smallest monic polynomial with $f_v(T)v = 0$. It divides the minimal polynomial $\mu_T$. And [there is a vector with $f_v = \mu_T$][^whole]. Choose this one. Let $d \ge 1$ be the degree, and let $U$ be the span of $v, Tv, \dots, T^{d-1}v$.

[^whole]: Some vector needs the whole minimal polynomial. This is proved in [When does one vector carry the whole operator?](/read/dev.lin.annihilate.cyclic.move-the-list)

Now use [the idea that has worked for chains][^sees]. Choose a linear function $\varphi$ that is $0$ on $v, Tv, \dots, T^{d-2}v$ and $1$ on $T^{d-1}v$. It sees only the end. And let $W$ consist of all $x$ whose whole path is invisible to it:

$$W = \{\, x : \varphi(T^jx) = 0 \text{ for all } j \ge 0 \,\} .$$

[^sees]: ![path]
  The last member of the list is the only one that $\varphi$ sees. The next vector, $T^dv$, is a combination of all of them. See [What are the chains of a nilpotent operator?](/read/dev.lin.canonical.chains.impossible-ranks)

:::pause
Show that $T$ keeps $W$, that $U \cap W = \{0\}$, and that $\dim W \ge \dim V - d$.
+++
The path of $Tx$ is a part of the path of $x$. So $T$ keeps $W$.

Let $x = c_0v + \cdots + c_iT^iv$ with $c_i \ne 0$ and $i < d$. Move it on by $d - 1 - i$ steps. Then its last term is $c_iT^{d-1}v$, and all others come earlier in the list. So $\varphi$ is $c_i \ne 0$ there, and $x$ is not in $W$.

As $\mu_T(T) = 0$ and $\mu_T$ has the degree $d$, every power $T^j$ with $j \ge d$ is a combination of $1, T, \dots, T^{d-1}$. So only the $d$ conditions with $j < d$ count.
:::

So $V = U \oplus W$. *Where did we use that $v$ needs the whole minimal polynomial?* In the last step. For a vector with a smaller polynomial the first $d$ conditions may not be enough. Let $Ta = b$, $Tb = 0$ and take $v = b$, so $d = 1$. Then $\varphi(b) = 1$, and the second condition $\varphi(Tx) = 0$ excludes $a$. On the plane with the basis $a, b$ this leaves only $W = \{0\}$.

:::atom lin.canonical.split-cyclic | A largest cyclic piece can be split off
Let $T$ be an operator on a vector space $V$ of finite dimension over a field $K$. For $v \in V$ let $\mu_v$ be the monic polynomial of least degree with $\mu_v(T)v = 0$.

(a) If $\mu_v = \mu_T$, then the cyclic subspace $U$ of $v$ has a complement that is invariant under $T$: there is a subspace $W$ with $V = U \oplus W$ and $T(W) \subseteq W$.

(b) If $V \ne \{0\}$, then $V$ is a direct sum of cyclic subspaces of vectors $u_1, \dots, u_k$ whose polynomials $f_i = \mu_{u_i}$ satisfy

$$f_1 \mid f_2 \mid \cdots \mid f_k = \mu_T, \qquad f_1 \ne 1 .$$
:::

:::pause
How does (b) follow from (a), and why does each polynomial divide the next?
+++
Split off $U$ with the polynomial $\mu_T$, and go on with $T$ on $W$. The minimal polynomial there divides $\mu_T$, since $\mu_T(T) = 0$ on $W$ too. Split off a piece with this polynomial, and so on. We have found the largest polynomial first, so the list is written from the end.
:::

::drills pieces

Take a matrix and a vector of your own, modulo $2$. When does the piece of the vector have a complement that is kept?

::live lin-canonical/own-class show=path

## A name for every operator

So every operator has a list of polynomials, each of which divides the next. Could it have two lists? For different irreducible factors one can look at the pieces separately. So let all members be powers of one irreducible $p$. On a cyclic piece with the polynomial $p^a$ the operator $p(T)^e$ has the image spanned by the $p(T)^eT^jv$, and its dimension is $(a - e)\deg p$ for $e \le a$. So the rank falls by $\deg p$ when one goes from $p(T)^{e-1}$ to $p(T)^e$, as long as $e \le a$, and then it stays $0$. [So the ranks count the pieces][^count], as they counted chains. They do not know which pieces we chose.

[^count]: For $p = t$ this is the count of chains, where each step loses $1$. With several irreducible factors one finds the exponents of each factor in this way. As each polynomial divides the next, the exponents of a factor never fall along the list. So they are known if one writes them in order at its end and $0$ before them. The proof belongs to the question [whether a larger field can make two matrices similar](/read/dev.lin.canonical.fields.a-real-one).

:::atom mod.pid.rational-form | A normal form over every field
Let $K$ be a field, $V$ a vector space over $K$ of finite dimension $n \ge 1$, and $T : V \to V$ linear. For a polynomial $f = x^d + c_{d-1}x^{d-1} + \cdots + c_0$ with $d \ge 1$ let $C(f)$ be the $d \times d$ matrix of the map that sends $e_i$ to $e_{i+1}$ for $i < d$ and $e_d$ to $-c_0e_1 - \cdots - c_{d-1}e_d$.

(a) There is exactly one list of polynomials $f_1, \dots, f_k$ with leading coefficient $1$ and positive degrees, where $f_i$ divides $f_{i+1}$, such that $T$ has in some basis the block diagonal matrix with the blocks $C(f_1), \dots, C(f_k)$. The minimal polynomial of $T$ is $f_k$, and the characteristic polynomial is $f_1 \cdots f_k$.

(b) Two $n \times n$ matrices over $K$ are similar if and only if they have the same list.

(c) If two matrices over $K$ are similar over a larger field, they are similar over $K$.

(d) Every matrix over $K$ is similar to its transpose.
:::

The matrix is called the *rational normal form*, because it is found with the four operations of the field alone. No root of a polynomial has to be found. Parts (c) and (d) are surprising, and we leave them for later.

## The six

Now back to the $168$ matrices. Each is named by a list $f_1 \mid \cdots \mid f_k$ over the field with two elements, and the degrees add up to $3$. The matrix is invertible exactly if $0$ is not a root of $f_k$.

:::pause
Write down all lists. Begin with those that have only one member.
+++
A polynomial $t^3 + at^2 + bt + 1$ has two free coefficients. So there are four lists with one member:

$$\begin{gathered} t^3 + t + 1, \quad t^3 + t^2 + 1, \\ t^3 + 1, \quad (t + 1)^3 . \end{gathered}$$

With two members, $f_1$ has degree one and $0$ is not a root, so $f_1 = t + 1$. Then $f_2$ is a multiple of it of degree two without the root $0$, so $f_2 = (t + 1)^2$. With three members all are $t + 1$, and the matrix is the identity.
:::

These are six. And they are really different: the characteristic polynomials are $t^3 + t + 1$, $t^3 + t^2 + 1$, $t^3 + 1$, and three times $(t + 1)^3$. In the last three cases $A - 1$ has the ranks $2$, $1$ and $0$.

*Two of the six have no eigenvalue in the field.* And $t^3 + 1 = (t + 1)(t^2 + t + 1)$ has only one root there, because $t^2 + t + 1$ has none. So three of the six have no Jordan form over this field.

::drills classes

Find all six yourself.

::live lin-canonical/own-class show=six

:::write whole-proof proof | A complement for the largest piece
Let $T$ be an operator on a space $V$ of finite dimension over a field, with the minimal polynomial $\mu$ of degree $d \ge 1$. Let $v$ be a vector for which $v, Tv, \dots, T^{d-1}v$ are independent, and let $U$ be their span. Prove without looking back that there is a subspace $W$ with $V = U \oplus W$ and $T(W) \subseteq W$.
+++ hint
Take a linear function that sees only the last vector.
+++
Complete the $d$ vectors to a basis of $V$. Let $\varphi$ be the linear function that is $1$ at $T^{d-1}v$ and $0$ at the other members of this basis. Let $W$ be the set of all $x$ with $\varphi(T^jx) = 0$ for all $j \ge 0$. It is a subspace. If $x \in W$, then $Tx \in W$.

Since $\mu(T) = 0$, the powers $T^j$ with $j \ge d$ are combinations of $1, \dots, T^{d-1}$. So $W$ is given by the $d$ equations with $j < d$, and $\dim W \ge \dim V - d$.

Let $x \in U$ and $x \ne 0$. Then $x = c_0v + \cdots + c_iT^iv$ with $c_i \ne 0$. And $\varphi(T^{d-1-i}x) = c_i \ne 0$. So $x \notin W$, and $U \cap W = \{0\}$. Now $\dim U + \dim W \ge \dim V$, so $V = U \oplus W$.
:::

:::recall guess
This was your idea for a name:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- One vector and its path give a cyclic piece. It is named by one polynomial, and no eigenvalue is needed.
- A cyclic piece that needs the whole minimal polynomial has a complement that the operator keeps. A linear function that sees only the end of the path gives one. For a smaller piece there may be none.
- So every operator in finite dimension is a direct sum of cyclic pieces, and in the list of their polynomials each divides the next. There is only one such list, and two matrices are similar exactly if they have the same list.
- The matrices of a given size over a finite field can be sorted into classes by writing down lists.
:::

## Problems

:::write count-classes proof | How many classes?
Let $K$ be a field with $q$ elements.

(a) How many classes of similar matrices of size two are there over $K$? How many of them consist of invertible matrices?

(b) Do the same for size three.
+++ hint
How many monic polynomials of degree $d$ are there? If $f_1$ divides $f_2$, count the quotients.
+++
There are $q^d$ monic polynomials of degree $d$, since $d$ coefficients are free. If $0$ is not a root, the last coefficient is not $0$, and there are $q^{d-1}(q - 1)$.

(a) A list with one member: $q^2$. A list with two members of degree one: they divide each other, so they are equal, and there are $q$. Together there are $q^2 + q$ classes. The invertible ones: $q(q - 1) + (q - 1) = q^2 - 1$.

(b) One member: $q^3$. Two members: $f_1$ has degree one and $f_2 = f_1g$ with $g$ of degree one, so there are $q \cdot q = q^2$. Three members: $q$. Together $q^3 + q^2 + q$. The invertible ones: $q^2(q - 1) + (q - 1)^2 + (q - 1) = q^3 - q$. *For $q = 2$ this is $6$.*
:::

:::write seven proof | Matrices that come back after seven steps
Let $G$ be the group of the $168$ invertible matrices of size three over the field with two elements. The six classes have the sizes $1$, $21$, $42$, $56$, $24$, $24$, for $I$, for the list $t + 1, (t + 1)^2$, and for $(t + 1)^3$, $t^3 + 1$, $t^3 + t + 1$, $t^3 + t^2 + 1$.

(a) For each class find the order of its members, that is, the smallest $m \ge 1$ with $A^m = I$.

(b) How many subgroups with seven elements does $G$ have?

(c) Let $A$ have the list $t^3 + t + 1$. Show that $A$ moves the seven vectors that are not $0$ around in one circle.
+++ hint
(a) $A^m = I$ means that $\mu_A$ divides $t^m - 1$. Over this field $t^4 + 1 = (t + 1)^4$, and $t^7 + 1 = (t + 1)(t^3 + t + 1)(t^3 + t^2 + 1)$.
+++
(a) In characteristic $2$ we have $t^m - 1 = t^m + 1$. The identity has order $1$. For $\mu = (t + 1)^2 = t^2 + 1$ the order is $2$. The polynomial $(t + 1)^3$ divides $t^4 + 1 = (t + 1)^4$ but not $t^2 + 1$. So the order divides $4$ and is not $1$ or $2$: it is $4$. For $t^3 + 1$ we have $A^3 = I$ and $A \ne I$, so the order is $3$. The last two divide $t^7 + 1$. As $7$ is a prime number and $A \ne I$, the order is $7$.

(b) There are $24 + 24 = 48$ matrices of order $7$. A subgroup with seven elements contains six of them, and two different ones have only $I$ in common. So there are $48 / 6 = 8$.

(c) $1$ is not a root of $t^3 + t + 1$, so $A$ fixes no vector but $0$. The length of the circle of $x \ne 0$ divides $7$, and it is not $1$. So it is $7$, and all seven vectors lie in one circle.

*Repeating one matrix runs through all vectors that are not zero. Machines use this to produce long sequences of zeros and ones that look random:* they begin with a vector that is not $0$ and write down one coordinate after each step. Here the sequence repeats after seven steps and not before. For every size $n$ [there is a polynomial of degree $n$][^long] for which it repeats only after $2^n - 1$ steps.
:::

[^long]: Take the field with $2^n$ elements. [The elements other than $0$ are the powers of one of them][^powers], say $g$. So $g$ lies in no smaller field, and its minimal polynomial $f$ over the field with two elements has the degree $n$. In the basis $1, g, \dots, g^{n-1}$ the multiplication by $g$ has the matrix $C(f)$. So $C(f)$ moves all $N = 2^n - 1$ vectors that are not $0$ around in one circle. In this circle a given coordinate is $1$ exactly $2^{n-1}$ times. Let the sequence of this coordinate repeat after $m$ steps and not before. Then $m$ divides $N$, and the circle consists of $N/m$ equal parts. So $N/m$ divides $2^{n-1}$. But it also divides the odd number $N$, so it is $1$. It is not enough that $f$ is irreducible: $t^4 + t^3 + t^2 + t + 1$ is, but it divides $t^5 + 1$, and there everything repeats after $5$ steps and not after $15$.

[^powers]: A finite group of numbers in a field, with multiplication, [is always cyclic](/atom/grp.abelian.finite-subgroup-of-field-cyclic).
