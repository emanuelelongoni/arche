---
id: dev.fld.galois.artin.six-numbers
title: What does a group of automorphisms fix?
status: draft
commission: the reading "what-group-automorphisms-fix" of the inquiry "galois" in docs/proposals/levels
mathematics: dev.fld.galois.artin.six-numbers/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.symmetry.torsor, capability: apply}
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: lin.systems.read-off, capability: apply}
---

Take the number $3$. You may apply two operations to it, as often as you like: $x\mapsto1-x$ and $x\mapsto\frac1x$. You get

$$3,\quad-2,\quad\tfrac13,\quad-\tfrac12,\quad\tfrac23,\quad\tfrac32$$

and nothing else. Their sum is $3$, and their product is $1$. Start with $5$ instead:

$$5,\quad-4,\quad\tfrac15,\quad-\tfrac14,\quad\tfrac45,\quad\tfrac54 .$$

The sum is $3$ again, and the product is $1$ again. In both rows the numbers come from the start $x$ by the same six rules: $x$, $1-x$, $\frac1x$, $\frac1{1-x}$, $\frac{x-1}x$ and $\frac x{x-1}$, in some order. If you start with $2$, the six rules give only $2,-1,\frac12$, and each of them twice. Counted twice, they have the sum $3$ and the product $1$ as well.

:::write guess line
Now add the *squares* of the six numbers. Is this result also the same for every start? Guess first, and then calculate it for $3$ and roughly for $5$.
:::

## Constant is one thing, fixed is another

For $3$ the sum of the squares is $\frac{289}{18}\approx16.06$, and for $5$ it is $\frac{8661}{200}\approx43.3$. So it is not constant. But it has another property: whoever starts with $-2$ or with $\frac23$ gets the same six numbers as with $3$, and so the same sum of squares.

To see this clearly we pass from numbers to functions. Let $L=\mathbb{Q}(x)$ be the field of the rational functions with rational coefficients. The substitution $x\mapsto1-x$ turns each function $f(x)$ into $f(1-x)$. It respects sums and products and can be undone. So it is an automorphism of the field $L$, and so is $f(x)\mapsto f(\frac1x)$. Together they generate a group $G$ of six automorphisms, which send $x$ to

$$x,\quad1-x,\quad\frac1x,\quad\frac1{1-x},\quad\frac{x-1}x,\quad\frac x{x-1} .$$

For these six functions are different, each arises by the two substitutions, and if one replaces $x$ by $1-x$ or by $\frac1x$ in one of them, one gets one of the six again.

:::pause
Let $s(x)$ be the sum of the squares of these six functions. Why does every automorphism in $G$ leave $s$ as it is?
+++
An automorphism $\tau$ in $G$ sends the six functions to the six functions, in another order, because with $\sigma$ also $\tau\sigma$ runs through all of $G$. A sum does not depend on the order.
:::

So $s$ is not a constant, but it is *fixed*. All fixed functions together form a field: sums, products and quotients of fixed functions are fixed. For any group $G$ of automorphisms of a field $L$ we write

$$L^G=\{a\in L:\sigma(a)=a\text{ for all }\sigma\in G\}$$

and call it [the fixed field][^sum] of $G$. In our example, which functions lie in it? The constants, $s$, and all that one can calculate from $s$. Is there more?

[^sum]: The sum of the six functions themselves is fixed too. It happens to be the constant $3$. Such a sum may be a mere constant, although it is always fixed.

Instead of $s$ we take a function that is a little simpler:

$$j=\frac{(x^2-x+1)^3}{x^2(x-1)^2} .$$

One finds $s=2j-3$. For $x=3$ we have $j=\frac{343}{36}$, and $2\cdot\frac{343}{36}-3=\frac{289}{18}$.

::live fld-between/six

[A horizontal line above the height $\frac{27}4$][^graph] meets the graph of $j$ six times. These are the six numbers.

[^graph]: ![six-points]
  The graph of $j$ over the real numbers. At the height $\frac{27}4$ the line touches it at $-1$, $\frac12$ and $2$. These are the three numbers of the start $2$, each counted twice. Why six points above this height? To the right of $2$ the graph is continuous and climbs from $\frac{27}4$ beyond every bound. So the line meets it at some $t>2$. The six rules turn $t$ into numbers with the same $j$, and these lie one each in the intervals $x<-1$, $-1<x<0$, $0<x<\frac12$, $\frac12<x<1$, $1<x<2$ and $x>2$. There are no more than six, since $j(x)=c$ is an equation of degree $6$ for $x$.

## How far down is the fixed field?

Let us try to find *all* fixed functions by asking for a degree. The variable $x$ is a root of a polynomial over $\mathbb{Q}(j)$, namely of

$$(T^2-T+1)^3-j\,T^2(T-1)^2 .$$

Its degree in $T$ is $6$. So $[L:\mathbb{Q}(j)]\le6$. And $\mathbb{Q}(j)$ lies in the fixed field $L^G$:

$$\mathbb{Q}(j)\subseteq L^G\subseteq L .$$

:::pause
Suppose that we knew $[L:L^G]=6$. What would follow for $\mathbb{Q}(j)$ and $L^G$?
+++
$6\ge[L:\mathbb{Q}(j)]=[L:L^G]\cdot[L^G:\mathbb{Q}(j)]=6\cdot[L^G:\mathbb{Q}(j)]$. So the last degree is $1$, and the two fields are equal. Every fixed function would be a rational function of $j$.
:::

So we need a statement that says how large the degree over a fixed field is, *without knowing the fixed field*. It is the theorem of Artin.

:::atom fld.galois.artin | The degree is the order of the group
Let $G$ be a finite group of automorphisms of a field $L$, and let $K=L^G$. Then $[L:K]=|G|$, and every automorphism of $L$ that fixes all elements of $K$ lies in $G$.
:::

Nothing is assumed about the field $L$. And no roots and no polynomials occur. The group has six elements, so $L$ has the degree $6$ over its fixed field. That is all.

::drills degree

## Half of it, and a step that breaks

One half is known: a finite extension has at most as many automorphisms over $K$ [as its degree][^bound]. So $[L:K]\ge|G|$, if the degree is finite. The new half is that the degree is not *larger* than $|G|$. For this one has an idea at once.

[^bound]: [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

Let $a\in L$. The images $\sigma(a)$ with $\sigma\in G$ are at most $|G|$ elements. Let $f$ be the product of the factors $T-b$, one for each *different* image $b$. The group only exchanges these factors, so it fixes the coefficients of $f$. So $f$ has coefficients in $K$ and the root $a$. Therefore each $a\in L$ has at most the degree $|G|$ over $K$.

:::pause no
"Each element has at most the degree $n$. So the extension has at most the degree $n$." Is this step allowed?
+++
No. Let $K$ be the field of the rational functions in $r$ variables modulo $p$, and adjoin a $p$th root $b_i$ of each variable. The $p$th power of each element of the extension lies in $K$, so each element has at most the degree $p$. But the extension has the degree $p^r$. For the $p^r$ products of powers $b_i^{k_i}$ with $0\le k_i<p$ span it. And [they are independent][^powers]. Already for $r=2$ the step fails, and for large $r$ the degree is as large as one likes. [When is one element enough to generate an extension?](/read/dev.fld.galois.primitive.three-digits)
:::

[^powers]: Let the variables be $s_i=b_i^p$. In a relation one can take polynomials $P_k$ in the variables as coefficients: $\sum_kP_k(s)\,b_1^{k_1}\cdots b_r^{k_r}=0$. Its $p$th power is $\sum_kP_k(s)^p\,s_1^{k_1}\cdots s_r^{k_r}=0$, and this is an equation between polynomials in the $s_i$. All exponents in $P_k(s)^p$ are multiples of $p$. So in the summand of $k$ the exponents are $k_1,\dots,k_r$ modulo $p$. Different summands have no monomial in common, so nothing cancels, and all $P_k$ are $0$.

In our case the step can be repaired: the polynomial $f$ has simple roots only (one says that the elements are *separable*), and then each finite extension of $K$ inside $L$ is generated by an element of its own. So it has at most the degree $n$. Any $n+1$ elements of $L$ lie in such a finite extension, since each of them satisfies an equation over $K$. So they are linearly dependent over $K$. But there is a direct way, and it explains more.

## The shortest solution

Let $n=|G|$. Suppose that $n+1$ elements $u_1,\dots,u_{n+1}$ of $L$ were linearly independent over $K$. We write down the equations

$$\sigma(u_1)x_1+\sigma(u_2)x_2+\dots+\sigma(u_{n+1})x_{n+1}=0 ,$$

one for each $\sigma\in G$.

These are $n$ linear equations with $n+1$ unknowns in the field $L$. So there is a solution in $L$ that is not $0$. The equation for $\sigma=1$ says $\sum u_jx_j=0$. If the $x_j$ lay in $K$, this would contradict the independence. But they lie only in $L$.

Among all solutions other than $0$ we choose one with *as few entries different from $0$ as possible*. We multiply it by an element of $L$, so that one entry is $1$.

:::pause
Apply an automorphism $\tau\in G$ to all equations at once. What happens to the system? What do you get from the solution $(x_1,\dots,x_{n+1})$?
+++
$\tau$ turns the equation for $\sigma$ into $\sum\tau\sigma(u_j)\,\tau(x_j)=0$. The coefficients are those of the equation for $\tau\sigma$. So the equations only change places, and $(\tau(x_1),\dots,\tau(x_{n+1}))$ is a solution of the *same* system.
:::

Now subtract the two solutions. The difference $(\tau(x_j)-x_j)$ is a solution again. Where $x_j=0$, it is $0$. And where the entry was $1$, it is $0$ too. So it has fewer entries different from $0$ than the shortest solution. So it is $0$ everywhere: $\tau(x_j)=x_j$ for all $j$. This holds for each $\tau\in G$. So all $x_j$ lie in $K$, and this is the contradiction.

What is behind this? The system as a whole does not change under the group. A shortest solution is, up to a factor, [so special][^special] that it cannot change either. *What is determined by something fixed is fixed itself.*

[^special]: If two solutions with entries different from $0$ at the same places were not multiples of each other, one could combine them to a shorter one.

With this $[L:K]\le n$, and together with the first half $[L:K]=n$. And an automorphism outside $G$ that fixes $K$ is impossible: then there would be $n+1$ automorphisms over $K$ and the degree $n$.

:::pause
Let $\varepsilon$ be the substitution $x\mapsto-x$ in $\mathbb{Q}(x)$. Use the theorem to find all rational functions with $f(-x)=f(x)$.
+++
The group $\{1,\varepsilon\}$ has two elements. So $L$ has the degree $2$ over the fixed field. The function $x^2$ is fixed, and $x$ is a root of $T^2-x^2$, so $[L:\mathbb{Q}(x^2)]\le2$. So the fixed field is $\mathbb{Q}(x^2)$: the even functions are the rational functions of $x^2$.
:::

## Finding fixed elements by adding up

How does one find fixed elements, if nobody hands one a $j$? One adds up over the group:

$$T(a)=\sum_{\sigma\in G}\sigma(a) .$$

This *orbit sum* is always fixed. If several $\sigma$ give the same number, it is added as many times. For the extension of $K$ the sum is also called the *trace* of $a$. In the opening we saw that it may be a constant, since $T(x)=3$. Could it even happen that *all* orbit sums are $0$?

:::pause no
The field with four elements $\{0,1,\omega,\omega+1\}$ has the automorphism $a\mapsto a^2$. The group has two elements. Calculate $T(1)$. Are all orbit sums $0$?
+++
$T(1)=1+1=0$. But $T(\omega)=\omega+\omega^2=1$. So they are not all $0$.
:::

It is never the case that all orbit sums are $0$. The reason is the same trick as before, a shortest relation. The theorem is due to Dedekind:

:::atom fld.galois.independence | Different automorphisms are independent
Let $\sigma_1,\dots,\sigma_n$ be different automorphisms of a field $L$, and let $c_1,\dots,c_n\in L$ with $c_1\sigma_1(a)+\dots+c_n\sigma_n(a)=0$ for all $a\in L$. Then all $c_i$ are $0$.
:::

In particular the sum of all $\sigma\in G$ is not the zero map. And if $T(a)=c\ne0$ for one $a$, then $T\left(\frac kc\,a\right)=k$ for each $k\in K$, because $\frac kc$ is fixed and can be taken out of the sum. So:

:::atom fld.between.orbit-sum | Orbit sums give everything
Let $G$ be a finite group of automorphisms of $L$ and $K=L^G$.

(a) The map $T\colon L\to K$ is linear over $K$, and it reaches every element of $K$.

(b) Let $k$ be a subfield of $K$, and let $B$ span $L$ as a vector space over $k$. Then the orbit sums $T(b)$ with $b\in B$ span $K$ over $k$.
:::

Part (b) is a recipe. If $L$ has a finite degree over $k$, one needs only the orbit sums of a basis of $L$ over $k$, a finite list. In characteristic $0$ the proof is shorter: there $T(k)=|G|\,k$ for $k\in K$. But for $a\in\mathbb{F}_4$ above this short way is closed, as $|G|=2$ is $0$ there.

::drills sums

:::write six-sum line
What is the orbit sum of $x^2$ for the group of six? And that of $\frac1{x^2}$? Do not calculate.
:::

## Four points on a line

Why these six functions? Take four different points on a line and a photograph of the line. Here *photograph* means the image under any projective map of the line, also one that no camera could take because it sends a point between the four to infinity. [The cross-ratio][^cross] $\lambda$ of the four points is the same in each photograph. But it can change with the order in which one names the points. If one names the same four points in another order, one gets one of the six values $\lambda,1-\lambda,\frac1\lambda,\frac1{1-\lambda},\frac{\lambda-1}\lambda,\frac\lambda{\lambda-1}$.

[^cross]: A projective map is $x\mapsto\frac{ax+b}{cx+d}$ with $ad-bc\ne0$. It may send a point to $\infty$, the point that is added to the line. If one carries the first three points to $\infty$, $0$ and $1$ by such a map, the fourth one goes to $\lambda$.

:::pause
You see two sets of four points, without names. When is one a photograph of the other in this sense? Which number would you calculate?
+++
Not $\lambda$, since it can change with the names. A number that is the same for all six values is needed: $j(\lambda)$. It is enough, because $j(\lambda)=j(\mu)$ only if $\mu$ is one of the six values of $\lambda$. For the polynomial $(T^2-T+1)^3-j(\lambda)\,T^2(T-1)^2$ is the product of the six factors $T-\lambda'$, where $\lambda'$ runs through the six values, each counted as often as it occurs. So it has no other roots.
:::

:::atom fld.between.four-points | When can four points be carried to four points?
Let $F$ be a field and $j(\lambda)=\frac{(\lambda^2-\lambda+1)^3}{\lambda^2(\lambda-1)^2}$. Two sets of four points on the projective line over $F$ with the cross-ratios $\lambda$ and $\mu$, in any order of the points, can be carried to each other by a projective map if and only if $j(\lambda)=j(\mu)$.
:::

So a fixed function is what remains if one *forgets the names*.

:::recall guess
This was your guess about the sum of the squares. What is it a function of?
:::

:::write whole-proof proof | At most as large as the group, with nothing in front of you
Let $G$ be a group of $n$ automorphisms of a field $L$, and let $K=L^G$. Prove that $[L:K]\le n$.
+++ hint
Take $n+1$ elements and a homogeneous system with one equation for each $\sigma\in G$.
+++ hint
Among the solutions other than $0$ choose one with as few entries other than $0$ as possible, and make one of these entries $1$.
+++
Suppose $u_1,\dots,u_{n+1}\in L$ are linearly independent over $K$. The system $\sum_j\sigma(u_j)x_j=0$, with one equation for each $\sigma\in G$, has $n$ equations and $n+1$ unknowns. So it has a solution in $L$ other than $0$. Among these let $(x_j)$ be one with the smallest number of entries other than $0$. By multiplying with an element of $L$ we may assume that $x_k=1$ for some $k$.

Let $\tau\in G$. If we apply $\tau$ to all equations, we get $\sum_j\tau\sigma(u_j)\tau(x_j)=0$ for all $\sigma\in G$. As $\tau\sigma$ runs through $G$, $(\tau(x_j))$ is a solution of the same system. So the difference $(\tau(x_j)-x_j)$ is a solution. It is $0$ wherever $x_j=0$, and also at $k$. So it has fewer entries other than $0$, and by the choice of $(x_j)$ it is the zero solution. So $\tau(x_j)=x_j$ for all $j$ and all $\tau\in G$, that is, $x_j\in K$.

The equation for $\sigma=1$ is $\sum_ju_jx_j=0$ with $x_j\in K$ and $x_k=1$. This contradicts the linear independence.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- What a group of automorphisms of $L$ fixes is a field. If the group is finite, $L$ has exactly the degree $|G|$ over it.
- To show that a guessed function generates the fixed field, check first that it is fixed. Then compare degrees: at most from an equation, at least from the group.
- Fixed elements are found by adding up over a finite group. The sums may all be constants, but they are never all $0$, and every fixed element is such a sum.
- Let a group of automorphisms of a field act on the coefficients of a homogeneous linear system, and suppose that it only permutes the equations. Let it act on a solution entry by entry, each entry in its own place. Among the solutions other than $0$, one with as few entries other than $0$ as possible is fixed, if one of its entries is $1$.
- A bound for the degrees of the elements need not be a bound for the degree of the extension.
:::

## Problems

::problem x.fld.between.fixed-functions

:::write symmetric proof | Symmetric functions
Let $L=\mathbb{Q}(x_1,\dots,x_n)$ be the field of the rational functions in $n$ variables. The group $S_n$ acts by exchanging the variables. Let $e_1,\dots,e_n$ be the coefficients of $\prod(T-x_i)$, up to signs, so $e_1=x_1+\dots+x_n$ and $e_n=x_1\cdots x_n$.

(a) Show that $[L:\mathbb{Q}(e_1,\dots,e_n)]\le n!$.

(b) Conclude that every symmetric rational function is a rational function of $e_1,\dots,e_n$.

(c) Show that each finite group is the group of all automorphisms of some field over some subfield.
+++ hint
For (a), adjoin the $x_i$ one after the other. Of which degree is an equation for $x_2$, once $x_1$ is there?
+++
(a) Let $E=\mathbb{Q}(e_1,\dots,e_n)$. The polynomial $f=\prod(T-x_i)$ has coefficients in $E$, so $[E(x_1):E]\le n$. Over $E(x_1)$ the polynomial $\frac f{T-x_1}$ has the degree $n-1$ and the root $x_2$, and so on. So $[L:E]\le n(n-1)\cdots1=n!$.

(b) The $n!$ permutations give different automorphisms, and they fix $E$. So $E\subseteq L^{S_n}$. By the theorem $[L:L^{S_n}]=n!$. So $n!\ge[L:E]=n!\cdot[L^{S_n}:E]$, and $E=L^{S_n}$.

(c) A finite group $H$ with $n$ elements acts on itself by multiplication, so it is a subgroup of $S_n$. By the theorem the automorphisms of $L$ that fix $L^H$ are exactly those in $H$.
:::

:::write six-fixed proof | The number of the opening generates everything
Let $G$ be the group of six automorphisms of $L=\mathbb{Q}(x)$ from the text, and let $s$ be the sum of the squares of the six functions.

(a) The polynomial $P(T)=\prod_{\sigma\in G}(T-\sigma(x))$ has the form $T^6-3T^5+eT^4+fT^3+eT^2-3T+1$. Explain the symmetry of the coefficients without calculating them.

(b) Show that $f=5-2e$. Compare $P(0)$ and $P(1)$.

(c) Conclude that $L^G=\mathbb{Q}(s)$.
+++ hint
The set of the six functions does not change under $x\mapsto\frac1x$ and $x\mapsto1-x$.
+++
(a) The product of the six functions is $1$ and their sum is $3$. If $a$ is one of the six, so is $\frac1a$. So $T^6P(\frac1T)$ has the same six roots, and its leading coefficient is $P(0)=1$. So $T^6P(\frac1T)=P(T)$, and the coefficients read the same from both ends.

(b) If $a$ is one of the six, so is $1-a$. So $P(1)=\prod(1-\sigma(x))=\prod\sigma(x)=1=P(0)$. This gives $1-3+e+f+e-3+1=1$, so $f=5-2e$.

(c) By (a) and (b) all coefficients of $P$ lie in $\mathbb{Q}(e)$, and $x$ is a root. So $[L:\mathbb{Q}(e)]\le6$. The coefficient $e$ is fixed by $G$, so $\mathbb{Q}(e)\subseteq L^G$, and $[L:L^G]=6$. So $L^G=\mathbb{Q}(e)$. The sum of the squares is the square of the sum minus twice the sum of the products of pairs: $s=9-2e$. So $\mathbb{Q}(s)=\mathbb{Q}(e)$.
:::
