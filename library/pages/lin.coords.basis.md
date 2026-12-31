---
id: lin.coords.basis
status: draft
reading:
  - id: dev.lin.bases.basis.one-name
    says: How one finds the definition, beginning with a sum of squares, and how a good basis makes a hard question easy.
  - id: dev.lin.bases.existence.always-a-basis
    says: Why every vector space has a basis, also when nobody can write one down.
  - id: dev.lin.bases.maps.any-values
    says: Why the values of a linear map on a basis may be chosen freely.
  - id: dev.lin.bases.matrix.two-tables
    says: What becomes of a linear map when it is written down in two bases.
says: |-
  Let $V$ be a vector space over a field $K$. A *basis* of $V$ is a family $(b_i)$ of vectors such that every $v \in V$ can be written as
  $$v = \sum c_i\, b_i$$
  in **exactly one** way, with $c_i \in K$ and only finitely many $c_i \ne 0$. The numbers $c_i$ are the *coordinates* of $v$ in this basis.

  *At least one way* means that the family *spans* $V$. (Its *span* is the set of all its combinations.) *At most one way* means that it is *independent*: $\sum c_i b_i = 0$ only when all $c_i$ are $0$. For if a vector
  is written in two ways, subtract them. If the family is not independent, it is *dependent*, and a sum $\sum c_i b_i = 0$ with some $c_i \ne 0$ is a *relation*.
needs: 'What a *vector space* over a field is: vectors can be added, and multiplied by the elements of the field, the *scalars*. The rational
  numbers $\mathbb{Q}$, the real numbers $\mathbb{R}$, and $\mathbb{F}_2 = \lbrace 0, 1 \rbrace$ with $1 + 1 = 0$ are fields. A *combination* of vectors is a finite sum of multiples of them, and the sum with no terms is $0$. A *subspace* is a set of vectors that contains
  all combinations of its members. A *linear map* $T$ respects sums and multiples: $T(v + w) = T(v) + T(w)$ and $T(cv) = c\,T(v)$.'
techniques:
  - name: Choose the basis to suit the question
    says: 'Is there a vector, a subspace or a map that matters? Begin with an independent list taken from it, and complete the list to a basis. The rest of the
      proof is often one line.'
  - atom: tech.extend-to-a-basis
    name: Carry one basis to another
    says: 'Two situations are the same up to an invertible linear map when each can be written into a basis in the same way. Send the
      first basis to the second.'
  - name: Check it on a basis
    says: 'Two linear maps are equal if they agree on a basis. A linear map is $0$ if it is $0$ there. So an equation between linear maps has to be checked only at the basis vectors.
      Other statements cannot be checked in this way: a linear map may be different from $0$ at each basis vector, and be $0$ at their sum.'
neighbours:
  same:
    items:
      - atom: lin.coords.maximal
        name: An independent set to which no vector can be added
        says: 'If $v$ is not reached, adding it keeps the set independent. So an independent set that cannot be enlarged reaches everything.'
      - atom: lin.coords.minimal
        name: A spanning set from which no vector can be left out
        says: 'If the set is dependent, some vector is a combination of the others and is not needed. So a spanning set from which nothing can be left out is independent.'
      - atom: lin.bases.free
        name: A family on which the values of a linear map can be prescribed at will, and decide it
        says: 'This is said without coordinates. Every choice of values, in every space, belongs to at least one linear map exactly when the family is independent, and to at most one
          exactly when it spans. (The atom proves it for both halves together.)'
      - atom: lin.bases.coordinate-map
        name: An isomorphism from a space of lists of scalars
        says: 'It sends the list $(c_i)$ to $\sum c_i b_i$. So a basis with $n$ members is the same thing as an isomorphism $K^n \to V$.'
  stronger:
    items:
      - atom: mod.free.basis
        name: A basis of a module
        says: 'The scalars come from a ring, and a scalar other than $0$ need not have an inverse. The definition stays, word for word. What is lost: many modules have no basis at all.'
  weaker:
    items:
      - atom: lin.spectral.orthonormal-basis
        name: An orthonormal basis
        says: 'In a space with an inner product, of finite dimension. Now each coordinate can be found from its own basis vector alone: it is the inner product $\langle v, b_i \rangle$, and
          the others need not be known.'
      - atom: lin.operator.diagonalisable
        name: A basis of eigenvectors
        says: 'A basis that suits one linear map from the space to itself. The map multiplies each coordinate by a number. Not every such map has such a basis.'
  elsewhere:
    items:
      - atom: geo.affine.independent
        more: geo.affine.coordinates
        name: A frame of points
        how: carried over by taking differences
        says: 'Points $P_0, \dots, P_n$ are a frame exactly when the shifts $P_1 - P_0, \dots, P_n - P_0$ are a basis of the shifts. Then every point is an average of them
          in one way, with weights from $K$ that add up to $1$.'
      - atom: grp.abelian.free-abelian-group
        name: A basis of a commutative group
        how: this definition, with the whole numbers as scalars
        says: 'The positive rational numbers under multiplication have one, the primes: each is a product of powers of primes, with whole exponents, in exactly one
          way. The group $\mathbb{Z}/2$ has none.'
      - atom: fld.transcendental.basis
        name: A transcendence basis of a field
        how: only alike
        says: 'Independent elements that cannot be enlarged, and again any two have the same size. But the other elements are roots of polynomials, not combinations, and need not be determined by coefficients.'
  confused:
    items:
      - name: A list in which no vector is a multiple of another
        says: 'This is not enough for independence: $(1, 0)$, $(0, 1)$, $(1, 1)$. A relation may need three vectors, or thirty.'
      - atom: ana.hilbert.orthonormal
        name: An orthonormal basis of a Hilbert space
        says: 'There *infinite* sums are allowed, and they converge. If the dimension is infinite, such a family is not a basis in the sense of this page: finite sums do not reach everything.'
      - atom: top.base.lists
        name: A basis of a topology
        says: 'Every open set is a union of members of it. Only the first half is asked for. The same open set may be a union in many ways.'
  next:
    items:
      - atom: grp.series.finite-bases-have-the-same-cardinality
        name: Any two finite bases of a space have the same number of vectors
        says: This number is the dimension of the space.
      - atom: lin.maps.dual
        name: The dual vectors
        says: The map that sends $v$ to its coordinate at $b_i$ is linear. It belongs to the whole basis, as the drawing with the two streets shows.
      - atom: lin.bases.matrix
        name: The matrix of a linear map
        says: 'Choose a finite basis in each of the two spaces. The columns are the coordinates of the images of the first basis, taken in the second.'
---

## How much green is in white?

:::note
![whitelamps]
*White, made three times.* Each row has other lamps. A bar that goes down means that the lamp has to be taken away.
:::

A screen has red, green and blue lamps. Write a colour as the three amounts of light. With all three lamps on, one sees white: $W = (1, 1, 1)$. Red and green together, without blue, give yellow: $Y = (1, 1, 0)$. Green and blue together give a light blue that is called cyan: $C = (0, 1, 1)$.

How much green is in white? One unit, says the owner of the screen, since $W = R + G + B$. Now somebody builds a screen with *yellow*, green and blue lamps. There $W = Y + B$, and there is no green in it. A third screen has yellow, green and cyan lamps, and $Y + C = (1, 2, 1)$ has too much green. So $W = Y - G + C$. Now there is $-1$ unit of green in white.

It is the same white and the same green lamp each time. The question has no answer until somebody has said *what the other lamps are*. No lamp can shine with the strength $-1$, of course. But $W + G = Y + C$ makes sense: hold the green lamp to the other side.

So one has to name all building blocks together. If they reach every vector, and each of them in only one way, then “how much of this one” is a clear question. Such a family is a basis, and the answers are the coordinates.

| Vectors, and the scalars | A basis | The coordinates of a vector |
| --- | --- | --- |
| lists of $n$ elements of $K$; over $K$ | the lists with one $1$ and zeros elsewhere | its entries |
| real polynomials of degree at most $2$, and $0$; over $\mathbb{R}$ | $1$, $x$, $x^2$ | its coefficients |
| the same space | the three of them that are $1$ at one of the places $0, 1, 2$ and $0$ at the other two | its values at $0$, $1$ and $2$ |
| the numbers $a + b\sqrt2$ with rational $a$, $b$; over $\mathbb{Q}$ | $1$, $\sqrt2$ | $a$ and $b$ |
| sequences of real numbers with $f_{n+2} = f_{n+1} + f_n$; over $\mathbb{R}$ | the one that begins $1, 0$ and the one that begins $0, 1$ | the first two terms |
| functions $f : \mathbb{R} \to \mathbb{R}$ with $f'' = -f$; over $\mathbb{R}$ | $\cos$, $\sin$ | $f(0)$ and $f'(0)$ |
| the subsets of a finite set, where $A + B$ holds what is in exactly one of the two; over $\mathbb{F}_2$ | the subsets with one element | for each element: is it in, or not? |
| only the vector $0$; over any field | the empty family | there are none |

::drills read

## A coordinate belongs to the whole basis

:::note
![streets]
*Two maps of one town.* The point $v$ and the street $b_1$ stay. The cross streets run along $b_2$ or along $b_2'$. The coordinate at $b_1$ is read where the cross street through $v$ meets the line of $b_1$.
:::

With the lamps, the amount of green was $1$, $0$ or $-1$. Could it have been $5$? What can happen in general is quickly said: anything.

:::claim any-number | A coordinate can be anything
Let $b_1 \ne 0$ and let $v$ be a vector that is not a multiple of $b_1$. For *every* scalar $a$ there is a basis that contains $b_1$ and in which $v$ has the coordinate $a$ at $b_1$. If $v = c\,b_1$, then the coordinate at $b_1$ is $c$ in every basis that contains $b_1$.
+++
Let $b_2 = v - a\,b_1$. This is not a multiple of $b_1$, since otherwise $v$ would be one. Since $b_1 \ne 0$ too, $b_1, b_2$ are independent. Every independent family can be completed to a basis, and we do so. In it $v = a\,b_1 + 1 \cdot b_2$, so the coordinate at $b_1$ is $a$. The last sentence holds because $v = c\,b_1$ is a way to write $v$, and there is only one.
:::

What exactly does the coordinate at $b_1$ depend on? On $b_1$, and on the *span* of the other vectors together. Which vectors were taken to span it does not matter. For $c_1$ is the only number for which $v - c_1 b_1$ lies in this span. In the drawing, only the direction of the cross streets matters, and not how long their blocks are.

::drills whole

## How one uses it

There are three moves.

*Compare.* If two linear maps agree on a basis, they agree everywhere, because every vector is a combination.

*Prescribe.* To make a linear map, choose the images of the basis vectors, any vectors you like. Then $T(\sum c_i b_i) = \sum c_i\, T(b_i)$ says what happens to the others. This makes sense because the $c_i$ are determined by the vector. Nothing has to be checked.

*Choose.* A basis is not found, it is taken. Every independent family, finite or infinite, can be completed to a basis, so one may ask for a basis that contains the vectors one cares about.

Here are the last two at work. Let $U$ be a subspace of $V$ and $v$ a vector outside it. Is there a linear map to the scalars that is $0$ on all of $U$ and $1$ at $v$? Take a basis of $U$. With $v$ it is still independent. Complete it to a basis of $V$, and prescribe: $1$ at $v$, and $0$ at all other members. Done.

:::pause
Where did we use that $v$ is outside $U$?
+++
Where we put $v$ next to the basis of $U$. If $v$ were in $U$, the family would be dependent. And there could be no such map, since it would have to be $0$ and $1$ at $v$.
:::

::drills move

## Why this is the right definition

:::write find-it line
Somebody proposes: “a basis is a family that reaches every vector.” What would you miss, if this were the definition?
:::

One wants to calculate with lists of scalars in place of vectors. For this every vector needs a list, and two people who write down the same vector must write down the same list. The definition says this and no more.

That it is a good notion shows in another way too. There are four different wishes, and over a field they all lead to it:

- every vector has exactly one list;
- the family is independent, and no vector can be added without a relation;
- the family spans, and no vector can be left out without a loss;
- the values of a linear map can be prescribed at will, and decide it.

But the proofs that the second and the third lead to the first each contain a division by a scalar. With whole numbers as scalars one cannot divide, and these two go their own way. The fourth stays with the first.

:::claim whole-numbers | Where the wishes differ
Take the whole numbers themselves as vectors, and as scalars too. The family $2, 3$ spans, and neither of the two can be left out. But it is not independent, since $3 \cdot 2 - 2 \cdot 3 = 0$. The family consisting of $2$ alone is independent, and no whole number can be added without a relation. But it does not span. The only bases are $1$ and $-1$, each alone.
+++
$n = n \cdot 3 - n \cdot 2$, so $2, 3$ spans. The multiples of $2$ alone, or of $3$ alone, are not everything. If $c \cdot 2 = 0$, then $c = 0$, so $2$ is independent. For any $m$ the relation $m \cdot 2 - 2 \cdot m = 0$ has the coefficient $-2 \ne 0$ at $m$. For the same reason two numbers $m, n$ are never independent: $n \cdot m - m \cdot n = 0$, and if both are $0$, then $1 \cdot m = 0$. So a basis has at most one member, and the empty family reaches only $0$. One number $m$ reaches $1$ only if $m = 1$ or $m = -1$, and these are bases.
:::

Now take away the words of the definition, one at a time.

| Leave out … | and one gets |
| --- | --- |
| “at least one way” | red and green lamps without blue: every colour that they make has one recipe, but blue has none |
| “at most one way” | lamps in red, green, blue and yellow: $W = R + G + B$ and $W = Y + B$ are two recipes for one colour |
| “finitely many” | sums with infinitely many terms. The laws of a vector space do not say what such a sum is. Where one can say it, by limits, [another notion](/atom/ana.hilbert.orthonormal) comes out |
| “family”, and say “set” | almost the same. But the two columns of $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ form a set with one member, and this set is independent. As a family with two members they are not |

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write new-second proof | Change one vector
Let $b_1, b_2$ be a basis of $V$, and let $v = c_1 b_1 + c_2 b_2$. Replace the *first* vector by $b_1 + b_2$ and keep the second. Show that $b_1 + b_2,\ b_2$ is again a basis, and find the coordinates of $v$ in it. Which coordinate can have changed? Explain this without a calculation.
+++ hint
$b_1 = (b_1 + b_2) - b_2$.
+++ hint
On what does the coordinate at a basis vector depend, besides the vector itself?
+++
$v = c_1 b_1 + c_2 b_2 = c_1 (b_1 + b_2) + (c_2 - c_1)\, b_2$. So every vector is a combination of the new family. If $d_1(b_1 + b_2) + d_2 b_2 = 0$, then $d_1 b_1 + (d_1 + d_2)\, b_2 = 0$, so $d_1 = 0$ and then $d_2 = 0$. So it is a basis, and the coordinates are $c_1$ and $c_2 - c_1$.

The coordinate at the vector that we replaced is the same as before, and the one at the vector that we kept changes, unless $c_1 = 0$. The reason: the coordinate at $b_2$ depends on $b_2$ and on the line of the *other* vector, and this line has been turned. The coordinate at the first place is the number $c$ for which $v - c\,b_1$ lies on the line of $b_2$. This line has stayed, and $b_1$ and $b_1 + b_2$ differ only by a vector on it.
:::

:::write fibonacci proof | A better basis
Take the space of all sequences of real numbers with $f_{n+2} = f_{n+1} + f_n$ for all $n \ge 0$. Find two sequences of the form $1, r, r^2, r^3, \dots$ in it, and show that they are a basis. Then find a formula for the sequence $0, 1, 1, 2, 3, 5, \dots$
+++ hint
$r^{n+2} = r^{n+1} + r^n$ for all $n$ says that $r^2 = r + 1$.
+++ hint
A sequence in this space is known as soon as one knows its first two terms.
+++
$r^2 = r + 1$ has the two solutions $r = \tfrac{1 + \sqrt5}2$ and $s = \tfrac{1 - \sqrt5}2$. Both sequences are in the space, because $r^{n+2} = r^n r^2 = r^n(r + 1)$.

Let $f$ be in the space. We look for $c$ and $d$ with $f_n = c\,r^n + d\,s^n$ for all $n$. Both sides are sequences of the space, so it is enough that they agree in the first two terms: $c + d = f_0$ and $c\,r + d\,s = f_1$. Since $r \ne s$, there is exactly one solution, $c = \frac{f_1 - s f_0}{r - s}$ and $d = \frac{r f_0 - f_1}{r - s}$. So each $f$ is a combination of the two in exactly one way.

For $f_0 = 0$ and $f_1 = 1$ we get $c = \tfrac1{\sqrt5}$ and $d = -\tfrac1{\sqrt5}$, since $r - s = \sqrt5$. So
$$f_n = \frac1{\sqrt5}\left(\Big(\frac{1 + \sqrt5}2\Big)^{\!n} - \Big(\frac{1 - \sqrt5}2\Big)^{\!n}\right) .$$
In the basis of the table the coordinates are the first two terms. They are easy to read off, but one does not see $f_{100}$ in them. In the new basis, going one step further multiplies the two coordinates by $r$ and $s$.
:::

::problem x.lin.bases.choose
