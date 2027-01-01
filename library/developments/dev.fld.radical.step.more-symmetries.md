---
id: dev.fld.radical.step.more-symmetries
title: What does one root sign look like in the group?
status: draft
commission: the reading "what-radical-step-look-like" of the inquiry "radicals" in docs/proposals/levels/designs/radicals.yaml
mathematics: dev.fld.radical.step.more-symmetries/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

The field $\mathbb Q(\sqrt[3]2)$ consists of the numbers $a+b\sqrt[3]2+c\sqrt[3]4$ with rational $a,b,c$. It has no symmetry at all, except the identity. For a symmetry would send $\sqrt[3]2$ to a cube root of $2$, and the field contains only one of them, since the other two are not real.

Now enlarge the base. Let $\omega=\frac{-1+\sqrt{-3}}2$, a cube root of $1$, and let $K=\mathbb Q(\omega)$. This number has nothing to do with $2$. Adjoin the same $\sqrt[3]2$ to $K$. The new field $K(\sqrt[3]2)$ has *three* symmetries that fix $K$.

One would expect the opposite. Take a finite Galois extension and adjoin new numbers to the base and to the field. This never gives more symmetries. [Those are left that fix everything in the old field that also lies in the new base](/read/dev.fld.symmetry.larger-base.what-is-left), often fewer, sometimes all.

:::write guess line
Why are there more here? What does the field gain by $\omega$?
:::

## What can a symmetry do to a root sign?

Let $K$ be a field, and let $a\ne0$ be a number in a larger field whose $n$th power $c=a^n$ lies in $K$. So $a$ is an $n$th root of $c$. We ask for the symmetries of $L=K(a)$ that fix every element of $K$.

:::pause
Let $\sigma$ be such a symmetry. What do you know about $\sigma(a)$?
+++
$\sigma(a)^n=\sigma(a^n)=\sigma(c)=c=a^n$. So $\left(\frac{\sigma(a)}a\right)^n=1$. *The number $a$ can only be multiplied by an $n$th root of $1$.*
:::

So we write $\sigma(a)=\chi(\sigma)\,a$. And $\sigma$ is known as soon as $\chi(\sigma)$ is known, because $a$ generates $L$. In $\mathbb Q(\sqrt[3]2)$ there is no root of $1$ of order $3$, so there is nothing to multiply with. This is the answer to the riddle. With $\omega$ all three cube roots $a,\omega a,\omega^2a$ lie in the field, and [so there are as many symmetries as the degree says](/read/dev.fld.symmetry.torsor.as-many-as-the-degree). The field $\mathbb Q(\sqrt[3]2)$ is not Galois over $\mathbb Q$, and the theorem on larger bases does not speak of it.

From now on let $K$ contain $n$ different $n$th roots of $1$. There are never more, so these are all.

:::write step proof | Two symmetries, one after the other
Let $\sigma$ and $\tau$ be symmetries of $K(a)$ over $K$. Calculate $\sigma(\tau(a))$. Conclude that $\sigma\tau=\tau\sigma$. Where do you use that the roots of $1$ lie in $K$?
+++
$\sigma(\tau(a))=\sigma(\chi(\tau)\,a)=\chi(\tau)\,\sigma(a)=\chi(\tau)\chi(\sigma)\,a$. In the second step $\sigma$ fixes $\chi(\tau)$, and this holds *because $\chi(\tau)$ lies in $K$*. The result does not change if $\sigma$ and $\tau$ are exchanged. And a symmetry is determined by what it does to $a$.
:::

So $\chi$ turns the composition of symmetries into the multiplication of numbers. The group of $K(a)$ over $K$ is a part of the group of the $n$th roots of $1$. This is a finite group of numbers $\ne0$ in a field, so [it is cyclic](/atom/grp.abelian.finite-subgroup-of-field-cyclic). And [each subgroup of a cyclic group is cyclic](/read/dev.grp.foundations.subgroups-of-cyclic.every-divisor).

:::atom fld.radical.step-embeds-in-roots-of-unity | One root sign, one cyclic group
Let $K$ contain $n$ different $n$th roots of $1$, and let $L=K(a)$ with $a\ne0$ and $a^n\in K$. Then $L/K$ is Galois, and $\sigma\mapsto\frac{\sigma(a)}a$ is an injective homomorphism from its group to the group of the $n$th roots of $1$.
:::

*So the group is cyclic, and its order divides $n$*, as for every subgroup of a cyclic group with $n$ elements.

:::pause
Why "divides", and not "is"? Look at $\sqrt[4]4$ over $\mathbb Q(i)$.
+++
$\sqrt[4]4=\sqrt2$. The number has degree $2$ over $\mathbb Q(i)$, and not $4$. Its symmetries multiply it by $1$ or $-1$ and never by $i$. A root sign may promise more than it keeps.
:::

::drills group

## The other direction

So a root sign gives a cyclic group, if the roots of $1$ are in the base. Does every cyclic group come from a root sign?

For $n=2$ we know the answer. Let the characteristic not be $2$. In a field of degree $2$ over $K$ take any number $b$ outside $K$ and its other image $\sigma(b)$. Then $a=b-\sigma(b)$ changes its sign under $\sigma$. So $a^2$ is fixed, and $L=K(a)$. This is the formula for quadratic equations.

:::pause
Let $\sigma$ have order $3$, and let $\omega\in K$. Try to repair $b$ in the same way. You want a number $a$ with $\sigma(a)=\omega a$. Which multiples of $b$, $\sigma(b)$ and $\sigma^2(b)$ do you add?
+++
$a=b+\omega^2\sigma(b)+\omega\sigma^2(b)$. Then $\sigma(a)=\sigma(b)+\omega^2\sigma^2(b)+\omega b=\omega\,\bigl(b+\omega^2\sigma(b)+\omega\sigma^2(b)\bigr)=\omega a$.
:::

This is [the sum that solved the cubic](/read/dev.fld.radical.cubic.six-and-two). There $b$ was a root. Now take any $n$. Let $L/K$ be a Galois extension whose group is generated by one symmetry $\sigma$ of order $n$, and let $\zeta\in K$ be a root of unity of order $n$. For $b$ in $L$ put

$$\begin{aligned}b_k=b&+\zeta^{-k}\sigma(b)+\zeta^{-2k}\sigma^2(b)\\ &+\cdots+\zeta^{-(n-1)k}\sigma^{n-1}(b) .\end{aligned}$$

In the same way one sees that $\sigma(b_k)=\zeta^kb_k$. So $b_1$ is what we are looking for. There is only one danger: it might be $0$.

::live fld-radical/weights

Each $b$ is taken apart by these sums. If one adds $b_0,b_1,\ldots,b_{n-1}$, all terms with $\sigma(b),\sigma^2(b),\ldots$ cancel, since the sum of all $n$th roots of $1$ is $0$ for $n\ge2$, and the same holds for their $j$th powers if $n$ does not divide $j$. So

$$b=\tfrac1n\,(b_0+b_1+\cdots+b_{n-1}) .$$

*The field $L$ is spanned by numbers that $\sigma$ only multiplies by a power of $\zeta$.* (An operator $\sigma$ with $\sigma^n=1$ [splits the space](/read/dev.lin.canonical.primary.four-derivatives) in just this way. One can divide by $n$, since otherwise there would not be $n$ different $n$th roots of $1$.)

:::write not-all-zero proof | Every multiplier occurs
Call $k$ *used* if there is $a\ne0$ in $L$ with $\sigma(a)=\zeta^ka$. Show:

1. If $k$ and $l$ are used, so is $k+l$.
2. If all used numbers were multiples of a divisor $d>1$ of $n$, then $\sigma^{n/d}$ would be the identity.
3. So $1$ is used.
+++ hint
For the first part multiply the two numbers. In a field the product is not $0$.
+++ hint
For the second part use that the numbers $a$ of this kind span $L$.
+++
1. If $\sigma(a)=\zeta^ka$ and $\sigma(a')=\zeta^la'$, then $\sigma(aa')=\zeta^{k+l}aa'$, and $aa'\ne0$.
2. Let $k=dm$ be used, $\sigma(a)=\zeta^{dm}a$. Then $\sigma^{n/d}(a)=\zeta^{nm}a=a$. Such numbers span $L$ over $K$, so $\sigma^{n/d}$ fixes everything.
3. The used numbers, taken modulo $n$, are closed under addition, and $0$ is used. So they form a subgroup of $\mathbb Z/n$. It consists of the multiples of some divisor $d$ of $n$. If $d>1$, then $\sigma^{n/d}$ is the identity by the second part, though $\sigma$ has the order $n$. So $d=1$, and $1$ is used.
:::

So there is $a\ne0$ with $\sigma(a)=\zeta a$. The rest is short.

:::pause
Why is $a^n\in K$? Why is $L=K(a)$?
+++
$\sigma(a^n)=\zeta^na^n=a^n$. Only elements of $K$ are fixed by $\sigma$, since $L/K$ is Galois and $\sigma$ generates the group. The numbers $a,\zeta a,\ldots,\zeta^{n-1}a$ are the images of $a$ under the powers of $\sigma$, and they are different. So only the identity fixes $a$, and [$a$ generates the field](/read/dev.fld.galois.correspondence.two-missing-fields).
:::

:::atom fld.galois.kummer | Each cyclic layer is made by one root sign
Let $K$ contain an element of order $n$ in its multiplicative group, and let $L/K$ be a Galois extension whose group is cyclic of order $n$. Then $L=K(a)$ for some $a$ with $a^n\in K$.
:::

The field $L$ is now [cut into $n$ lines][^lines] $K,\ Ka,\ Ka^2,\ldots,Ka^{n-1}$, and $\sigma$ multiplies each line by its own root of $1$.

[^lines]: ![lines]
  The field $K(\sqrt[3]2)$ for $K=\mathbb Q(\omega)$, and the symmetry $\sigma$ over $K$ that sends $\sqrt[3]2$ to $\omega\sqrt[3]2$. The field is the sum of three lines, and $\sigma$ multiplies them by $1$, $\omega$ and $\omega^2$.

::drills find

## A cyclic group that is not a cube root

The number $x=2\cos40°$ is a root of $x^3-3x+1$. [Its field over $\mathbb Q$ has a cyclic group of order three](/atom/fld.galois.eg-cubics): $x\mapsto x^2-2$ sends $2\cos\varphi$ to $2\cos2\varphi$, so $40°$ to $80°$, to $160°$, and to $320°$, which has the same cosine as $40°$.

:::pause no
"The group is cyclic of order three. So $\mathbb Q(2\cos40°)=\mathbb Q(\sqrt[3]c)$ for some rational $c$." Is this right?
+++
No. The field is real. There is no number $\omega$ in it, so $\sigma(a)=\omega a$ makes no sense in it, and the proof breaks down. The claim itself is false too. If $a^3=c$ is rational and $a$ generates the field, then $a$ has degree $3$, and all three roots of $y^3-c$ lie in the field, as it is Galois. But two of them are not real.
:::

Now put $\omega$ into the base and look for the root sign. It must exist now. Take $b=x$ and calculate the sum. Let $\eta=\cos40°+i\sin40°$, so $x=\eta+\eta^{-1}$ and $\eta^3=\cos120°+i\sin120°=\omega$.

:::pause
There is a symmetry $\sigma$ over $K=\mathbb Q(\omega)$ with $\sigma(\eta)=\omega\eta$. Calculate $x+\omega^2\sigma(x)+\omega\sigma^2(x)$.
+++
$\sigma(x)=\omega\eta+\omega^2\eta^{-1}$ and $\sigma^2(x)=\omega^2\eta+\omega\eta^{-1}$. So the sum is
$$\begin{aligned}(1&+\omega^3+\omega^3)\,\eta\\ &+(1+\omega^4+\omega^2)\,\eta^{-1}=3\eta .\end{aligned}$$
So $\eta$ generates the field $K(x)$, and $\eta^3=\omega$ lies in $K$.
:::

*The cube root was there all the time. One could not see it from the real numbers.*

:::atom fld.radical.eg-cosine | Two bases for $2\cos40°$
The field $\mathbb Q(2\cos40°)$ is Galois over $\mathbb Q$ with a group of order three, and it is not of the form $\mathbb Q(a)$ with $a^3\in\mathbb Q$. Over $K=\mathbb Q(\omega)$ the same number generates $K(\sqrt[3]\omega)$.
:::

## Which numbers under the root sign?

The number $a$ is not unique. For which $a'\ne0$ in $L$ is also $\sigma(a')=\zeta a'$?

:::pause
Look at $\frac{a'}a$. And which root sign do you get if you take $a^2$ in the place of $a$?
+++
$\sigma$ fixes $\frac{a'}a$, so $a'=ea$ with $e\ne0$ in $K$. The number under the root sign becomes $e^nc$. So $\sqrt[3]2$ and $\sqrt[3]{16}=2\sqrt[3]2$ make the same field.

$a^2$ is multiplied by $\zeta^2$, and $(a^2)^n=c^2$. If $n$ is odd, $\zeta^2$ has the order $n$ as well. Then $a^2$ generates the same field, and $c^2$ stands under the root sign. So $\sqrt[3]2$ and $\sqrt[3]4$ make the same field over $\mathbb Q(\omega)$. If $n$ is even, $\zeta^2$ has only the order $\frac n2$. Then $a^2$ is an $\frac n2$th root of $c$ and generates a smaller field.
:::

In characteristic $p$ and for $n=p$ this way is closed. [There is only one $p$th root of $1$][^artin-schreier], so a symmetry over $K$ has to fix every $a$ with $a^p\in K$. No Galois extension of degree $p$ is generated by such a number.

[^artin-schreier]: Since $x^p-1=(x-1)^p$. There one looks for $\sigma(a)=a+1$ in the place of $\sigma(a)=\zeta a$, and [the equation $x^p-x=c$](/atom/fld.galois.artin-schreier) takes the place of $x^p=c$.

::drills same-field

:::recall guess
The field did not gain symmetries by $\omega$ because there is more to fix. It gained *room*: the images of $\sqrt[3]2$ are now in the field. Is this what you had in mind?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A symmetry can only multiply an $n$th root by an $n$th root of $1$. If the base $K$ contains $n$ different ones, and $a^n\in K$ with $a\ne0$, the group of $K(a)$ over $K$ is cyclic.
- Without the roots of $1$ the field may have too few symmetries.
- To make a number with $\sigma(a)=\zeta a$, add up the images of a number $b$ with the powers of $\zeta^{-1}$ as factors. The sum may be $0$, but not for every $b$. With the powers of $\zeta^{-k}$ one gets a number with the multiplier $\zeta^k$. All these numbers, for all $b$ in the field and all $k=0,\ldots,n-1$, span the field, since each $b$ is $\frac1n$ times the sum of its own $n$ numbers.
- If the base contains a root of $1$ of order $n$, each cyclic Galois extension of degree $n$ is made by one $n$th root. Without this root of $1$ it can be false, as the field of $2\cos40°$ over $\mathbb Q$ shows.
:::

## Problems

::problem x.fld.radical.fifth-unity

:::write prime-root proof | All or nothing
Let $K$ be any field, $p$ a prime number and $c\in K$. Show that $x^p-c$ is irreducible over $K$, or $c$ is the $p$th power of an element of $K$. Nothing is assumed about roots of $1$.
+++ hint
Let $g$ be a factor of degree $k$ with $1\le k<p$ and leading coefficient $1$. Look at its last coefficient.
+++ hint
$k$ and $p$ are coprime, so $rk+sp=1$ for some integers $r,s$.
+++
If $c=0$, it is the $p$th power of $0$. Let $c\ne0$, and let $a$ be a root of $x^p-c$ in a larger field. In a field that contains all roots, each root $b$ satisfies $\left(\frac ba\right)^p=1$. Let $g\in K[x]$ be a factor of degree $k$ with $1\le k<p$ and leading coefficient $1$. Its last coefficient is up to the sign the product of $k$ roots, so it is $\pm\varepsilon a^k$ with $\varepsilon^p=1$. So $e=\varepsilon a^k$ lies in $K$, and $e^p=a^{pk}=c^k$.

Choose integers $r,s$ with $rk+sp=1$. Then $c=c^{rk+sp}=(e^p)^r(c^s)^p=(e^rc^s)^p$. So $c$ is the $p$th power of $e^rc^s\in K$.
:::

:::write four-and-two proof | How much a fourth root keeps
Let $K$ contain $i$ with $i^2=-1$, let its characteristic be different from $2$, and let $c\ne0$ in $K$. Let $a$ be a root of $x^4-c$ in a larger field.

(a) Show that the degree of $K(a)$ over $K$ is $1$, $2$ or $4$. Express each case by whether $c$ is a square or a fourth power in $K$.

(b) Find the degree for $K=\mathbb Q(i)$ and $c=2$, $c=9$, $c=-4$.
+++ hint
The group consists of multiplications by certain fourth roots of $1$.
+++ hint
If the group consists only of $\pm1$, which power of $a$ is fixed?
+++
(a) $K$ contains the four different fourth roots $1,i,-1,-i$ of $1$. So the group is a subgroup of a cyclic group of order $4$, and the degree is $1$, $2$ or $4$.

The degree is $1$ if $a\in K$, and then $c=a^4$ is a fourth power. Conversely, if $c=e^4$ with $e\in K$, then $a$ is $e$ times a fourth root of $1$, so $a\in K$.

The degree divides $2$ exactly if the group only multiplies $a$ by $\pm1$. This is so exactly if it fixes $a^2$, that is, if $a^2\in K$. Then $c=(a^2)^2$ is a square. Conversely, if $c=e^2$ with $e\in K$, then $a^2=\pm e\in K$.

So the degree is $4$ if $c$ is no square, $2$ if it is a square but no fourth power, and $1$ if it is a fourth power.

(b) For $c=2$: a square root of $2$ has degree $2$ over $\mathbb Q$. If it were in $\mathbb Q(i)$, it would generate this field, and $i$ would be in the real field $\mathbb Q(\sqrt2)$. So $2$ is no square, and the degree is $4$. For $c=9=3^2$ the degree is $1$ or $2$. If $9=e^4$, then $e^2=\pm3$, and $\mathbb Q(i)$ would contain $\sqrt3$ or $\sqrt{-3}=\pm i\sqrt3$, and so $\sqrt3$ in both cases. This is excluded as before. So the degree is $2$. For $c=-4$ the number $(1+i)^4=(2i)^2=-4$ is a fourth power, and the degree is $1$.
:::
