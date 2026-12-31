---
id: ring.quotient.ring
status: draft
reading:
  - id: dev.ring.quotient.kill.what-else-is-zero
    says: How one finds the definition, by asking what else becomes zero when some elements do.
  - id: dev.ring.quotient.kill.maps-out
    says: How to map out of a quotient, and which ideals it has.
  - id: dev.ring.quotient.kill.adjoin-root
    says: How a quotient makes a root for a polynomial that had none.
says: |-
  Let $I$ be an ideal of a ring $R$. Call $a$ and $b$ *congruent modulo* $I$ if $a - b \in I$. The elements congruent to $a$
  form its *class* $[a] = a + I$. The classes are a ring, written $R/I$, with
  $$[a] + [b] = [a + b], \quad [a]\,[b] = [ab] .$$
  The map $a \mapsto [a]$ is a ring map from $R$ onto $R/I$, and exactly the elements of $I$ go to zero.
needs: 'A *ring* here has an element $1$, and its multiplication need not commute. An *ideal* $I$ is a subset that contains
  $0$, contains the sums and the negatives of its elements, and contains $ra$ and $ar$ for all $a \in I$ and $r \in R$. A
  *ring map* respects sums and products and sends $1$ to $1$.'
techniques:
  - atom: tech.work-in-a-quotient
    name: Work in a quotient
    says: 'Reach for it when a part of the data only disturbs. Set it to zero, calculate, and say at the end what the result
      means for $R$: an equation in $R/I$ is an equation in $R$ up to an element of $I$.'
  - atom: tech.check-well-definedness
    name: Take another member of the class
    says: 'Whenever a rule for classes picks a member, pick a second one and compare. For products this is the place where
      both halves of the word *ideal* are used.'
  - atom: tech.identify-a-quotient-by-a-surjection
    name: Recognise the quotient by a map
    says: 'To show that $R/I$ is a ring $S$ that you know, do not touch the classes. Find a ring map from $R$ onto $S$ that
      sends exactly $I$ to zero.'
neighbours:
  same:
    items:
      - atom: ring.forced.image
        name: The values of a ring map $f$
        says: 'They form a ring, and it is $R/\ker f$ under other names, where $\ker f$ is the set of all elements that $f$ sends to zero: the class of $a$ is called $f(a)$. Every quotient
          arises so, from the map $a \mapsto [a]$.'
      - atom: ring.quotient.congruence
        name: Classes of a congruence
        says: 'An equivalence relation that respects sums and products. The class of $0$ is an ideal, and the relation is
          congruence modulo this ideal, as proved above.'
  stronger:
    items:
      - atom: alg.structures.quotient
        name: The quotient of any algebra
        says: 'For sets with other operations one divides by a congruence. In general no single class determines it, and
          there is no ideal to speak of.'
  weaker:
    items:
      - atom: ring.residues.classes
        name: The whole numbers modulo $n$
        says: The case $R = \mathbb{Z}$, where $I$ consists of the multiples of $n \ge 1$.
      - atom: ring.splitting.quotient
        name: Polynomials modulo an irreducible one
        says: Over a field the quotient is again a field, and in it the class of $X$ is a root.
  elsewhere:
    items:
      - atom: grp.cosets.quotient-group
        name: The quotient group
        how: carried over by forgetting the multiplication
        says: 'For the addition alone $R/I$ is the quotient of a commutative group by a subgroup. There the sum of two
          classes is also the set of all sums of a member of one and a member of the other. For the product of a ring
          the like need not hold.'
  confused:
    items:
      - name: A part of $R$
        says: 'The elements of $R/I$ are not elements of $R$. The digits $0, \dots, 9$ name the classes modulo $10$, but
          $7 + 5 = 2$ is false in $\mathbb{Z}$, and no ring map goes from $\mathbb{Z}/10$ to $\mathbb{Z}$.'
      - atom: ring.quotient.false-reduction
        name: Reducing the coefficients
        says: 'Let $k \ge 1$. To set $kX$ to zero in $\mathbb{Z}[X]$ is not to set $k$ to zero.'
  next:
    items:
      - atom: ring.forced.descent
        name: Maps out of $R/I$
        says: They are the ring maps out of $R$ that send $I$ to zero.
      - atom: ring.quotient.ideals
        name: The ideals of $R/I$
        says: They match the ideals of $R$ that contain $I$.
      - atom: ring.quotient.field-simple
        name: When is it a field?
        says: 'For a commutative ring: exactly when $I \ne R$ and no ideal lies strictly between $I$ and $R$.'
---

## A corner too small to count

:::note
![corner]
*What one leaves out.* The side of the square grows from $1$ to $1 + \varepsilon$. The area grows by two strips and a corner.
:::

A square tile has the side $1$. It is heated, and the side grows by a very small $\varepsilon$. How much larger is the tile? Its area is $(1 + \varepsilon)^2 = 1 + 2\varepsilon + \varepsilon^2$. The engineer writes $1 + 2\varepsilon$ and says: “$\varepsilon^2$ is so small that we set it equal to zero.”

But no number except $0$ has the square $0$. If $\varepsilon^2$ is zero, then so is $\varepsilon$, and the tile has not grown at all. So how small must $\varepsilon$ be, for $\varepsilon^2$ to be zero and $\varepsilon$ not?

No size will do. The engineer has left the real numbers, and calculates in another ring. Take all polynomials in a letter $X$ with real coefficients, and *set $X^2$ equal to zero*. With $X^2$ all its multiples become zero, $X^3$ and $5X^2 - X^7$ and so on, and nothing else has to. In particular $X$ stays different from zero, for it is not a multiple of $X^2$. Call its class $\varepsilon$, and write $a$ also for the class of a real number $a$. Then $\varepsilon^2 = 0$ and $\varepsilon \ne 0$, and $\varepsilon$ is not small. It is only an element with this property.

Each class is $[a + bX] = a + b\varepsilon$ for exactly one pair of real numbers $a, b$, because every polynomial differs from exactly one $a + bX$ by a multiple of $X^2$. One calculates as the engineer does:

$$(a + b\varepsilon)(c + d\varepsilon) = ac + (ad + bc)\,\varepsilon .$$

To set something equal to zero and to go on calculating: this is what $R/I$ is for. The ideal $I$ is the list of everything that has become zero.

| The ring | Set equal to zero | What is left |
| --- | --- | --- |
| the whole numbers | the multiples of $10$ | ten classes; for numbers that are not negative, the last digit |
| polynomials with real coefficients | the multiples of $X^2$ | the $a + b\varepsilon$, with $\varepsilon^2 = 0$ |
| polynomials with rational coefficients | the multiples of $X^2 - 2$ | the numbers $a + b\sqrt2$ with rational $a, b$ |
| the convergent sequences of real numbers | those with limit $0$ | the limit, a real number |
| all functions from a set $S$ to $\mathbb{R}$ | those that are $0$ on a part $T$ of $S$ | the functions from $T$ to $\mathbb{R}$ |
| the real matrices $\begin{pmatrix} a & b \\ 0 & d \end{pmatrix}$ | those with $a = d = 0$ | the pairs $(a, d)$ |

In each line “what is left” is again a ring, and the map from the first column to the third is a ring map. Look at the last line. The matrices do not commute. After the corner $b$ is forgotten, they do.

::drills left

## What one can do with it

:::note
*Down, not up.* An equation goes down from $R$ to $R/I$ and stays true. From $R/I$ nothing need come back.
:::

:::note
![cubes-seven]
*Third powers modulo $7$.* Seven numbers above, their third powers below. In the lower row only the full dots are reached.
:::

**Show that something is impossible.** Is there a solution of $7x^3 + 2 = y^3$ in whole numbers? If there were, it would still be one after $7$ is set equal to zero. There the equation says $y^3 = 2$. But in $\mathbb{Z}/7$ the third powers of $0, 1, 2, 3, 4, 5, 6$ are $0, 1, 1, 6, 1, 6, 6$, and $2$ is not among them. So there is none. We tried seven cases in place of infinitely many.

**Keep only what matters.** Let us calculate $f(x + \varepsilon)$ for a polynomial $f$ and a real number $x$.

:::claim tangent | The coefficient of $\varepsilon$ is the derivative
Let $f$ be a polynomial with real coefficients, and let $\varepsilon^2 = 0$ as above. For every real number $x$

$$f(x + \varepsilon) = f(x) + f'(x)\,\varepsilon .$$
+++
For a constant $f$ both sides are $f$. Let $n \ge 1$, and multiply out $(x + \varepsilon)^n$. All terms with $\varepsilon^2$ or a higher power vanish. What remains is $x^n$ and, from the $n$ factors, $n$ times $x^{n-1}\varepsilon$. So the formula holds for $f = X^n$. If it holds for two polynomials it holds for their sum, and for their multiples by real numbers, and so for all.
:::

:::pause
Read off the rule for the derivative of a product $fg$. Multiply $f(x + \varepsilon)$ and $g(x + \varepsilon)$.
+++
The product is
$f(x)g(x) + \bigl(f(x)g'(x) + f'(x)g(x)\bigr)\varepsilon$, since $\varepsilon^2 = 0$. It is also $(fg)(x + \varepsilon)$, so the coefficient of $\varepsilon$ is $(fg)'(x)$. The rule is the multiplication of the ring.
:::

::drills compute

## Why this is the right definition

:::write what-to-forget line
You want to put the elements of a ring into classes, and to calculate with the classes. What must hold, so that this makes sense?
:::

Forget ideals for a moment. All one wants is this: if $a$ and $a'$ count as the same, and $b$ and $b'$ too, then $a + b$ and $a' + b'$ must count as the same, and so must $ab$ and $a'b'$. An equivalence relation with this property is called a *congruence*. It seems that one could build them in all sorts of ways. But each of them comes from an ideal.

:::claim congruences-are-ideals | Whoever wants to calculate with classes needs an ideal
Let $\sim$ be a congruence on a ring $R$, and let $I$ be the class of $0$. Then $I$ is an ideal, and $a \sim b$ holds exactly when $a - b \in I$. So congruences and ideals correspond to each other, one to one.
+++
*$I$ is an ideal.* If $a \sim 0$ and $b \sim 0$, then $a + b \sim 0 + 0 = 0$. If $a \sim 0$ and $r$ is any element, then $ra \sim r \cdot 0 = 0$ and $ar \sim 0 \cdot r = 0$. With $r = -1$ this says $-a \sim 0$.

*$I$ knows the whole relation.* If $a \sim b$, add $-b \sim -b$ to both: $a - b \sim 0$. If $a - b \sim 0$, add $b \sim b$: $a \sim b$.

*Every ideal occurs.* Let $I$ be an ideal. Congruence modulo $I$ is an equivalence relation, because $I$ contains $0$, negatives and sums. Now let $a' = a + i$ and $b' = b + j$ with $i, j \in I$. Then $a' + b' = a + b + (i + j)$ and
$$a'b' = ab + \underbrace{aj}_{\in I} + \underbrace{ib}_{\in I} + \underbrace{ij}_{\in I} .$$
So congruence modulo $I$ respects sums and products. The class of $0$ is $I$ itself.
:::

The last display shows where the two rules of absorption are used. That $I$ contains $aj$ is absorption from the left, and that it contains $ib$ is absorption from the right.

After this the laws of a ring come for free. For example $[a]([b] + [c]) = [a(b + c)] = [ab + ac] = [a][b] + [a][c]$. Each law of $R$ is an equation between elements, and equal elements have equal classes.

::drills why

Now change the definition, and see what breaks.

| What if … | What one gets |
| --- | --- |
| $I$ is only closed under sums and negatives | Take $\mathbb{Z}$ in $\mathbb{Q}$. Then $1$ counts as $0$, but $\tfrac12 \cdot 1$ does not count as $\tfrac12 \cdot 0$. Classes can be added, not multiplied. |
| $I$ absorbs from the left only | Take the real $2 \times 2$ matrices whose second column is zero. Then $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ counts as $0$. But for $B = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ the product $AB = B$ does not. |
| $[a][b]$ is the set of all products of a member of $[a]$ and a member of $[b]$ | Often too few elements. Modulo $2$ the products of two even numbers are the multiples of $4$. The even number $2$ is missing. |
| $1 \in I$ | Then $r = r \cdot 1 \in I$ for all $r$, and $R/I$ has a single element. That is allowed: it is the ring in which $1 = 0$. |

## Techniques

The linked pages speak of groups. For a ring read *ideal* where they say *normal subgroup*.

::techniques

## Its neighbours

::neighbours

## Problems

:::write no-way-back proof | Solvable below, unsolvable above
Show that $(2x - 1)(3x - 1) = 0$ has a solution in $\mathbb{Z}/n$ for every $n \ge 1$, and none in $\mathbb{Z}$.
+++ hint
For which $n$ has $2x = 1$ a solution in $\mathbb{Z}/n$? For which has $3x = 1$?
+++ hint
Write $n = 2^k m$ with $m$ odd. By the Chinese remainder theorem one may prescribe the class of $x$ modulo $2^k$ and modulo $m$.
+++
In $\mathbb{Z}$ one of the factors would have to be $0$, and neither $\tfrac12$ nor $\tfrac13$ is a whole number.

Let $n = 2^k m$ with $m$ odd. Modulo $m$ the number $2$ has an inverse, namely $\tfrac{m+1}{2}$, so there is $u$ with $m \mid 2u - 1$. Modulo $2^k$ the number $3$ has an inverse, since $3$ and $2^k$ have no common prime factor, so there is $v$ with $2^k \mid 3v - 1$. The Chinese remainder theorem gives a whole number $x$ with $x \equiv u$ modulo $m$ and $x \equiv v$ modulo $2^k$. Then $m$ divides $2x - 1$ and $2^k$ divides $3x - 1$. So $n$ divides the product.

So an equation may survive in every one of these quotients and still have no solution in $\mathbb{Z}$.
:::

In the next problem $(kx)$ is the ideal of all multiples of $kx$, and $x$ is the letter that was called $X$ above.

::problem x.ring.quotient.kx
