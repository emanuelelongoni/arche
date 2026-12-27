---
id: fld.galois.artin
status: draft
reading:
  - id: dev.fld.symmetry.larger-base.what-is-left
    says: 'What becomes of the symmetries if more numbers are allowed as coefficients. The theorem does the last step.'
says: |-
  Let $G$ be a *finite* group of automorphisms of a field $L$, and let $K$ be the field of all elements that every $\sigma \in G$ leaves in place. Then
  $$[L : K] = |G| ,$$
  and there are no other automorphisms of $L$ that leave every element of $K$ in place: $\operatorname{Aut}(L/K) = G$.
needs: 'What an [automorphism over a base field and a fixed field](/atom/fld.galois.group) are, and that $[L : K]$ is the dimension of $L$ as a vector space over $K$.'
techniques:
  - name: More unknowns than equations
    says: 'A system of linear equations with $0$ on the right side has a solution other than $0$, if there are more unknowns than equations.'
  - atom: tech.choose-an-extremal-object
    name: Take the shortest relation
    says: 'Among all solutions choose one with as few entries other than $0$ as possible. If a second one can be made from it, their difference is shorter, and so it is $0$.'
  - name: Multiply over an orbit
    says: 'Move $\alpha$ around with the group and form the polynomial with these roots. The group only changes the order of the factors. So the coefficients stay in place.'
neighbours:
  stronger:
    items:
      - atom: fld.layers.rings-of-maps
        name: Subfields and rings of maps
        says: 'In place of a group one takes a ring of additive maps from $L$ to $L$ that contains all multiplications. If its dimension over $L$ is finite, it is the degree of $L$ over a subfield, and each subfield of finite degree occurs.'
  weaker:
    items:
      - atom: fld.transcendental.symmetric
        name: Rational functions in $n$ variables
        says: 'Let all permutations act on the variables. Then $[L : K] = n!$, and $K$ consists of the symmetric functions.'
  confused:
    items:
      - atom: fld.galois.equivalent
        name: As many automorphisms as the degree
        says: 'If one starts with a finite extension $L/K$, there may be fewer automorphisms than the degree. For $\mathbb Q(\sqrt[3]2)$ over $\mathbb Q$ there is one, and the degree is $3$. Artin’s theorem starts with the group.'
  next:
    items:
      - atom: fld.galois.correspondence
        name: The Galois correspondence
        says: 'Apply the theorem to each subgroup of $G$. Different subgroups have different fixed fields, and each field between $K$ and $L$ is the fixed field of one of them.'
      - atom: fld.galois.normal-basis
        name: A basis that the group permutes
        says: 'If $K$ is infinite, there is some $b \in L$ for which the $|G|$ elements $\sigma(b)$ are a basis of $L$ over $K$.'
---

## Even, odd, and more

:::note
![even-odd]
*A curve and its mirror image.* The thick line in the middle is the even part, the half of the sum of the two.
:::

Take a function such as
$$f(x) = \frac1{1 - x} .$$
It is neither even nor odd. But one can write it as an even function plus an odd one. Add the mirror image and halve, subtract the mirror image and halve:
$$\frac1{1 - x} = \frac1{1 - x^2} + \frac x{1 - x^2} .$$
The odd part is $x$ times an even function. So every quotient of polynomials with real coefficients has the form $p + q\,x$, with *even* functions $p$ and $q$, and in only one way.

In the language of vector spaces: let $L$ be the field $\mathbb R(x)$ of all quotients of polynomials, and $K$ the field of the even ones. Then $1$ and $x$ are a basis of $L$ over $K$, and $[L : K] = 2$. There are also two symmetries, to do nothing and to replace $x$ by $-x$. Is this a coincidence?

Take another symmetry of the same functions, a less obvious one. Replacing $x$ by $1 - x$ and replacing $x$ by $\frac1x$ can be mixed. This gives [six substitutions](/atom/x.fld.galois.six-functions), not more:
$$x, \;\; 1 - x, \;\; \frac1x, \;\; \frac1{1 - x}, \;\; \frac{x - 1}x, \;\; \frac x{x - 1} .$$
Which functions stay the same under all six? One can search and find $\frac{(x^2 - x + 1)^3}{x^2(x - 1)^2}$. How large is $L$, compared with the field of all these functions? One would have to know them all, and then find a basis. The theorem gives the answer without any of this: the dimension is $6$.

| The field $L$ | the group | $K$, and $[L : K]$ |
| --- | --- | --- |
| the complex numbers | nothing, and $z \mapsto \overline z$ | the real numbers, $2$ |
| $\mathbb R(x)$ | the six substitutions | the functions that stay the same, $6$ |
| $\mathbb Q(x_1, \dots, x_n)$, with $n \ge 1$ variables | all permutations of the variables | the symmetric functions, $n!$ |
| a field with $p^n$ elements, $n \ge 1$ | the powers of $a \mapsto a^p$, of which there are $n$ | the field with $p$ elements, $n$ |

::drills apply

## The move it allows

Usually a field $K$ is given, one adjoins roots, and then looks for the symmetries. That is laborious, and there may be fewer than one hopes. The theorem allows one to *begin with the group*. Take any field with a finite group of symmetries, look at what stays in place, and everything fits.

So one can answer a question that sounds difficult. Which finite groups occur as the group of all automorphisms of a finite extension? *All of them.* Let $G$ be a group with $n$ elements. It permutes its own elements by multiplication from the left, and different elements of $G$ give different permutations. So let it permute $n$ variables in the same way. It becomes a group of automorphisms of $L = \mathbb Q(x_1, \dots, x_n)$. Let $K$ be its fixed field. Then $\operatorname{Aut}(L/K) = G$, by the theorem.

We have not chosen $K$, we have received it. If one insists on $K = \mathbb Q$, nobody knows the answer for all finite groups.

It also helps to find a fixed field. Suppose that you know some functions that stay in place, and $M$ is the field that they generate. If $[L : M] \le |G|$, you have found them all. For $M \subseteq K \subseteq L$ and $[L : K] = |G|$, so $M = K$. For the even functions: $x$ is a root of $t^2 - x^2$, so $L$ has a degree of at most $2$ over $\mathbb R(x^2)$. So the even functions are exactly the rational functions of $x^2$.

::drills found

## Three proofs

Let $n = |G|$.

**Equations.** *The degree is at most $n$.* Suppose that $u_1, \dots, u_{n+1}$ in $L$ are independent over $K$. Look at the equations
$$\sigma(u_1)x_1 + \dots + \sigma(u_{n+1})x_{n+1} = 0 ,$$
one for each $\sigma \in G$. There are $n$ equations for $n + 1$ unknowns, so there is a solution in $L$ other than $0$. Choose one with as few entries other than $0$ as possible, and divide by one of them, so that some entry is $1$. Now apply an element $\tau$ of $G$ to all equations. With $\sigma$ also $\tau\sigma$ runs through $G$. So the same equations come out, only in another order, and $\tau(x_1), \dots, \tau(x_{n+1})$ is a solution too. Subtract the two. The difference is $0$ wherever $x_j$ was $0$, and also at the place with the $1$. So it has fewer entries other than $0$, and must be $0$. Hence $\tau(x_j) = x_j$ for all $\tau$ and all $j$: the $x_j$ lie in $K$. But the equation for $\sigma = \mathrm{id}$ now says that the $u_j$ are dependent over $K$.

*The degree is at least the number of automorphisms over $K$.* Let $b_1, \dots, b_r$ be a basis of $L$ over $K$, and suppose that there are more than $r$ automorphisms that leave $K$ in place. Take $r + 1$ of them. For the unknowns $y_\sigma$ the $r$ equations $\sum_\sigma \sigma(b_i)\,y_\sigma = 0$ have a solution other than $0$. Then $\sum_\sigma y_\sigma\,\sigma(x) = 0$ for all $x \in L$, since each $x$ is a combination of the $b_i$ with coefficients in $K$. But [different automorphisms are independent](/atom/fld.galois.independence).

So $n \le |\operatorname{Aut}(L/K)| \le [L : K] \le n$, and all these numbers are equal.

**Orbits.** Let $\alpha \in L$, and let $\alpha_1, \dots, \alpha_r$ be the different elements among the $\sigma(\alpha)$. The polynomial $(t - \alpha_1)\cdots(t - \alpha_r)$ does not change under $G$, because $G$ only permutes the factors. So its coefficients lie in $K$. Each element of $L$ is therefore the root of a polynomial over $K$ of degree at most $n$, and this has no multiple root. Now choose $\alpha$ with the largest degree over $K$. If $\beta$ is any other element, [some single $\gamma$ generates $K(\alpha, \beta)$](/atom/fld.galois.primitive). Its degree is not larger than that of $\alpha$, so $K(\alpha, \beta) = K(\alpha)$, and $\beta \in K(\alpha)$. So $L = K(\alpha)$, and $[L : K] \le n$. An automorphism that leaves $K$ in place is determined by where it sends $\alpha$, and there are at most $[L : K]$ roots to choose from. So again $n \le |\operatorname{Aut}(L/K)| \le [L : K] \le n$.

**A ring of maps.** Let $A$ be the set of all maps $c_1\sigma_1 + \dots + c_n\sigma_n$ from $L$ to $L$, with $c_i \in L$. The maps can be composed, since $\sigma$ after the multiplication by $c$ is the multiplication by $\sigma(c)$ after $\sigma$. So $A$ is a ring. It contains all multiplications, and since the $\sigma_i$ are independent, its dimension over $L$ is $n$. The maps in $A$ are all linear over $K$, and $K$ is exactly the set of those $m \in L$ for which this is so. By [the theorem on such rings](/atom/fld.layers.rings-of-maps) $A$ consists of *all* maps that are linear over $K$, and $[L : K] = n$. An automorphism $\tau$ that leaves $K$ in place is such a map. So it is a combination of the $\sigma_i$, and by independence it is one of them.

::proofs artin-three

:::note
*Where does the group matter?* In the equations it is that $\tau\sigma$ runs through $G$ when $\sigma$ does. In the orbit it is that $\tau$ only permutes. In the ring it is that a product of two maps is again in it. It is always the same fact.
:::

*Equations* is Artin’s own proof. It knows neither polynomials nor roots, and uses only that systems with too many unknowns have solutions. So it can stand at the beginning of the theory.

*Orbits* explains more. It shows how each single element behaves: all roots of its minimal polynomial lie in $L$, and they are different. This is used again and again in Galois theory. The price is the theorem on the single generator, and one has to make sure that it was proved without this one.

*A ring of maps* is short, because most of the work is done in the theorem that it uses. It takes the group as only one way to make a ring of maps. So it belongs to a larger picture that also covers extensions without automorphisms.

| | what it needs | what one learns besides |
| --- | --- | --- |
| equations | linear equations, independent automorphisms | that no other automorphisms are left, by the same count |
| orbits | one generator is enough | minimal polynomials have all their roots in $L$, and different ones |
| a ring of maps | the theorem on rings of maps | each map that is linear over $K$ is a combination of the group |

::drills inside

## No word can be spared

This is the heart of the first proof, that $[L : K]$ is at most $n = |G|$. Take a condition away, and say which line falls first.

::bench fld.galois.artin

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write symmetric-functions proof | All symmetric functions
Let $L = \mathbb Q(x_1, \dots, x_n)$ with $n \ge 1$, and let $e_1, \dots, e_n$ be the coefficients, up to the sign, of
$$\begin{aligned} (t &- x_1)\cdots(t - x_n) \\ &= t^n - e_1t^{n-1} + \dots \pm e_n . \end{aligned}$$
Show that every rational function that stays the same under all permutations of the variables is a rational function of $e_1, \dots, e_n$.
+++ hint
Let $M = \mathbb Q(e_1, \dots, e_n)$. How large can $[L : M]$ be, if one adjoins the $x_i$ one after the other?
+++
All permutations of the variables form a group $G$ of $n!$ automorphisms of $L$. Let $K$ be its fixed field. The $e_i$ do not change, so $M \subseteq K$. By the theorem $[L : K] = n!$.

Now $x_1$ is a root of the given polynomial, which has degree $n$ and coefficients in $M$. So $[M(x_1) : M] \le n$. Over $M(x_1)$ one can divide the polynomial by $t - x_1$. So $x_2$ is a root of a polynomial of degree $n - 1$ over $M(x_1)$, and so on. Multiplying the degrees gives $[L : M] \le n(n - 1)\cdots 1 = n!$.

From $M \subseteq K \subseteq L$ we get $n! = [L : K] \le [L : M] \le n!$. So $[K : M] = 1$, and $K = M$.
:::

:::write little-in-common proof | Two fields with little in common
Let $L = \mathbb R(x)$. Let $K_1$ be the field of functions that stay the same when $x$ is replaced by $-x$, and $K_2$ the field of those that stay the same when $x$ is replaced by $1 - x$.

(a) What are $[L : K_1]$ and $[L : K_2]$?

(b) Show that only the constants lie in both fields. So $L$ is not finite over $K_1 \cap K_2$.
+++ hint
Do one replacement after the other.
+++
(a) Each of the two replacements undoes itself. So each of them, together with the identity, is a group with two elements, and both degrees are $2$.

(b) Let $f$ be in both fields. Then $f(x) = f(-x)$. In $f(x) = f(1 - x)$ replace $x$ by $-x$: $f(-x) = f(1 + x)$. So $f(x + 1) = f(x)$. Take a real number $a$ for which none of the numbers $a, a + 1, a + 2, \dots$ is a zero of the denominator. This is possible, for the denominator has only finitely many zeros. Then $f$ takes the value $c = f(a)$ at infinitely many points. The numerator of $f - c$ has infinitely many zeros, so it is $0$, and $f = c$.

And $x$ satisfies no equation with real coefficients other than $0 = 0$. So $L$ has infinite degree over $\mathbb R$. *The two replacements together generate an infinite group.*
:::

::problem x.fld.galois.six-functions
