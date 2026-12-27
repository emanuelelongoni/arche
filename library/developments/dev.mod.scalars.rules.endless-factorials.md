---
id: dev.mod.scalars.rules.endless-factorials
title: Which rules work on all modules at once?
status: draft
commission: the reading "what-modules-know-of-ring" of the inquiry "modules-first" in docs/proposals/levels/designs/modules-first.yaml
mathematics: dev.mod.scalars.rules.endless-factorials/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Multiply by $0! + 1! + 2! + 3! + \cdots$.

As a number this sum makes no sense, since it grows beyond every bound. On a clock it does. With twelve hours $4! = 24$ is $0$, and $5!, 6!, \dots$ are multiples of $24$, so they are $0$ too. What remains is $1 + 1 + 2 + 6 = 10$. On this clock the endless sum is multiplication by $10$. On a clock with seven hours it is multiplication by $6$, and with five hours by $4$.

It even acts on every finite abelian group $A$. [Some $n \ge 1$ kills all of $A$][^kills], and $n$ divides $k!$ for every $k \ge n$. So in

$$t(a) = 0!\,a + 1!\,a + 2!\,a + 3!\,a + \cdots$$

only finitely many terms are not $0$. And if $f : A \to B$ is a homomorphism of finite abelian groups, then $f(t(a)) = t(f(a))$, because $f$ respects each multiple of $a$.

[^kills]: The number of elements of $A$ does. That $n$ *kills* $a$ means $na = 0$.

Multiplication by $5$ has all these properties, and so has multiplication by any other integer.

:::write guess line
Which integer is the endless sum? You know that it is $10$ on the clock with twelve hours, $6$ with seven and $4$ with five. Write down what you believe about it.
:::

## One question for each module

Let us first ask for more, and look at all modules over a [ring][^ring] $R$. A *rule* gives for each $R$-module $M$ a map $t_M : M \to M$. We do not ask that $t_M$ is linear, or that it respects sums. The only condition is that the rule agrees with all linear maps:

$$f(t_M(m)) = t_N(f(m))$$

for every linear $f : M \to N$ and every $m$ in $M$.

[^ring]: With $1$, and not necessarily commutative. A module is a left module, an abelian group on which $R$ acts. A map $f$ between modules is *linear* if it respects sums and $f(rm) = rf(m)$. [More about modules](/read/dev.mod.first.action.what-a-ring-does).

Each element $r$ of the ring gives such a rule, $m \mapsto rm$, since this is what linear maps respect. But a rule might be much stranger. It might look at the size of the module, treat the elements that $2$ kills in another way than the rest, or make thousands of exceptions.

:::pause no
Here is a recipe for abelian groups, the modules over $\mathbb{Z}$. If $a + a = 0$, answer with $a$. Otherwise answer with $0$. Is this a rule?
+++
Send the integers to $\mathbb{Z}/2$ by taking remainders. In $\mathbb{Z}$ the answer for $1$ is $0$, so in $\mathbb{Z}/2$ the answer for the image of $1$ should be the image of $0$. But there $1 + 1 = 0$, and the answer is $1$.
:::

One well-chosen map was enough. For groups that need not be commutative [the same question](/read/dev.cat.natural.power-maps.a-rule-for-everyone) is decided by a single element of a single group, and so it is here.

:::pause
Which module would you ask, and which of its elements, so that the answer decides everything?
+++
The ring itself, and its element $1$. For each $m$ in a module $M$ there is a [linear map](/read/dev.mod.first.cyclic.one-element) $\varphi : R \to M$ with $\varphi(1) = m$, namely $\varphi(x) = xm$. Let $r = t_R(1)$. Then
$$\begin{aligned} t_M(m) &= t_M(\varphi(1)) = \varphi(t_R(1)) \\ &= \varphi(r) = rm . \end{aligned}$$
:::

So the ring answers for all. Whatever the rule did with $1$ in $R$, linear maps carry it to every element of every module.

:::atom mod.first.natural | The ring can be found again in its modules
Let $R$ be a ring with $1$. Suppose that for each $R$-module $M$ an additive map $t_M : M \to M$ is given, such that $f(t_M(m)) = t_N(f(m))$ for all linear maps $f : M \to N$ and all $m$ in $M$.

Then there is exactly one $r$ in $R$ with $t_M(m) = rm$ for all $M$ and all $m$ in $M$.

Conversely, for each $r$ in $R$ the maps $m \mapsto rm$ have this property. Adding two such families of maps, or applying one after the other, corresponds to adding and multiplying in $R$.
:::

The word *additive* stands there because one usually asks for it. The proof made no use of it. A rule that agrees with all linear maps respects sums, whether it wants to or not.

[There is only one $r$][^one], since $r = r \cdot 1$ is what the rule makes of $1$. And so, if the ring got lost and only its modules and their linear maps were left, one could make it anew from the rules.

[^one]: If $r$ and $r'$ give the same rule, then $r = r \cdot 1 = r' \cdot 1 = r'$.

:::note
*A rule need not be linear.* If $R$ is not commutative, multiplication by $r$ respects sums, but $r(sm)$ and $s(rm)$ may differ. All its maps are linear exactly if $rs = sr$ for all $s$ in $R$, as one sees in $R$ itself.
:::

::drills recipes

## Fewer modules

Now back to finite abelian groups only. There are fewer of them than abelian groups, so one might think that the theorem holds for them all the more.

:::pause
Run the proof for the endless sum. Which step cannot be done?
+++
The first. It asks the module $\mathbb{Z}$ what becomes of $1$, and $\mathbb{Z}$ is not finite. The rule says nothing about it, and the endless sum has no value there.
:::

Fewer modules mean fewer questions one may ask. They also mean fewer conditions for the rule, and so there may be more rules.

What can still be done? Nobody in the class can answer for all. But if $n$ kills $a$, then [there is a homomorphism][^out] $\varphi : \mathbb{Z}/n \to A$ with $\varphi(1) = a$, and the clock $\mathbb{Z}/n$ is finite. Let $r_n$ be the answer for $1$ there. As before,

$$t_A(a) = t_A(\varphi(1)) = \varphi(r_n) = r_n a .$$

[^out]: $\varphi(k) = ka$. This makes sense because $k$ and $k + n$ give the same multiple of $a$. For the same reason the product $r_na$ of a remainder modulo $n$ with $a$ makes sense.

So a rule is known from one remainder on each clock. Can these remainders be chosen as one likes? Suppose that $n$ divides $m$. Then taking remainders is a homomorphism $\mathbb{Z}/m \to \mathbb{Z}/n$ that sends $1$ to $1$, and so it sends $r_m$ to $r_n$. The big clock tells the small one what to do.

:::atom mod.scalars.some-modules | Rules on the finite abelian groups
Suppose that for each finite abelian group $A$ a map $t_A : A \to A$ is given, such that $f(t_A(a)) = t_B(f(a))$ for all homomorphisms $f : A \to B$ of finite abelian groups and all $a$ in $A$.

(a) There is exactly one family of remainders $r_n$ in $\mathbb{Z}/n$, one for each $n \ge 1$, such that $t_A(a) = r_na$ whenever $na = 0$. If $n$ divides $m$, then $r_m$ has the remainder $r_n$ modulo $n$.

(b) Conversely, every family $(r_n)$ in which $r_m$ has the remainder $r_n$ modulo $n$ whenever $n$ divides $m$ gives a rule in this way. All its maps $t_A$ respect sums.
:::

We say that the remainders in such a family *fit together*.

:::pause
Prove (b). An element $a$ is killed by many numbers. Why does it not matter which one is used? And why is $t_A(a + b) = t_A(a) + t_A(b)$?
+++
Let $m$ and $n$ kill $a$. Then $mn$ kills $a$ too, and $r_{mn}$ has the remainders $r_m$ and $r_n$. So $r_ma = r_{mn}a = r_na$.

If $m$ kills $a$ and $n$ kills $b$, then $mn$ kills $a$, $b$ and $a + b$. So $t_A(a + b) = r_{mn}(a + b) = r_{mn}a + r_{mn}b = t_A(a) + t_A(b)$.

And if $n$ kills $a$ and $f$ is a homomorphism, then $n$ kills $f(a)$, and $f(r_na) = r_nf(a)$.
:::

Here is a place to make a rule of your own. On some clocks you may say what is to become of $1$.

::live mod-scalars/fit

As long as one looks at finitely many clocks, a family that fits together is nothing new. If $N$ is a common multiple of all their numbers of hours, the remainder $r_N$ decides on all of them, and an integer with this remainder does the same as the rule. What if one looks at all clocks at once?

::drills remainders

## The integer that is not there

The endless sum has the remainder

$$r_n \equiv 0! + 1! + \dots + (n-1)!$$

on the clock with $n$ hours, for $n$ divides all later factorials. Suppose that an integer $N$ does the same on all clocks. Let us put the question to the clocks with $1!, 2!, 3!, \dots$ hours. On the clock with $m!$ hours the sum may stop before $m!$. Call this short sum $s_m$. [The first ones are][^clocks]

$$\begin{gathered} s_1 = 1 , \quad s_2 = 2 , \quad s_3 = 4 , \\ s_4 = 10 , \quad s_5 = 34 , \quad s_6 = 154 . \end{gathered}$$

[^clocks]: ![clocks]
  The clocks with $6$, $24$ and $120$ hours. The hand stands at $4$, at $10$ and at $34$. Below, the least numbers from $0$ on that serve the clocks up to there. They run away to the right.

Whatever integer one proposes, one of these clocks refutes it.

::live mod-scalars/endless

:::pause
Prove this. Compare $s_m$ with $m!$.
+++
For $m \ge 4$ the sum $s_m$ is at most $\frac12 m!$. This holds for $s_4 = 10$ and $4! = 24$. If it holds for $m$, then $s_{m+1} = s_m + m! \le \frac32 m! \le \frac12 (m + 1)\, m!$, so it holds for $m + 1$.

Now let $N$ be an integer that serves all clocks. Choose $m \ge 4$ with $\lvert N \rvert < \frac12 m!$. Then $N$ and $s_m$ are less than $m!$ apart, and their difference is a multiple of $m!$. So $N = s_m$. The same is true for $m + 1$, so $N = s_{m+1} = s_m + m!$. This is a contradiction.
:::

:::recall guess
The endless sum is no integer at all. It is a rule that agrees with all homomorphisms between finite abelian groups, and not one of the multiplications.
:::

An endless sum need not be so strange. Take $1 \cdot 1! + 2 \cdot 2! + 3 \cdot 3! + \cdots$. It makes sense on every clock for the same reason, and it *is* an integer. A few small clocks are enough to guess which one.

## What the rules make together

Rules can be added, and one can apply one after the other. For the families this means to add and multiply on each clock. The integers are among them, and we have just seen that they are not all. So the finite abelian groups know a larger ring than the one that we let act on them.

One may also ask an even smaller class. Take the finite abelian groups whose number of elements is a power of $10$. The clocks with $10$, $100$, $1000$ hours and so on are enough, and a rule is a family of remainders modulo these numbers that fit together. Each remainder continues the one before by one more digit on the left. So a rule is [a number whose digits go on to the left for ever](/read/dev.nt.digits.expansion.digits-to-the-left). With a prime number $p$ in the place of $10$, and digits to the base $p$, these are the *$p$-adic integers*.

And the integers may be replaced by the polynomials over $\mathbb{C}$. A module is then [a complex space with an operator](/read/dev.lin.annihilate.module.times-t) $T$, and a linear map one that commutes with the operators. On the spaces of finite dimension there is a rule that everyone who solves differential equations knows, $v \mapsto e^Tv$. By the same proof [it is a polynomial in $T$ on each single space][^exp]. But no polynomial does it on all of them.

[^exp]: Let $\mu$ be a polynomial, not $0$, with $\mu(T) = 0$, and ask the space $\mathbb{C}[t]/(\mu)$ what becomes of $1$. For one polynomial $p$ and all spaces of dimension $1$ we would have $p(\lambda) = e^\lambda$ for every number $\lambda$. Then $p(2\pi i k) = 1$ for all integers $k$. So $p$ is constant, and $e^\lambda$ is not. [More about $e^T$](/read/dev.ana.ode.exponential.ball-on-the-ice).

:::write whole-proof proof | All modules, from memory
Let $R$ be a ring with $1$. For each $R$-module $M$ let $t_M : M \to M$ be a map, with $f(t_M(m)) = t_N(f(m))$ for all linear $f : M \to N$ and all $m$. Prove that there is exactly one $r$ in $R$ with $t_M(m) = rm$ for all $M$ and $m$. Then say at which point the proof fails if only finite modules are allowed, and what one can still conclude for $R = \mathbb{Z}$.
+++ hint
Which linear maps go out of $R$?
+++
Let $r = t_R(1)$. For $m$ in $M$ the map $\varphi(x) = xm$ from $R$ to $M$ is linear, with $\varphi(1) = m$. So $t_M(m) = t_M(\varphi(1)) = \varphi(t_R(1)) = rm$. If also $t_M(m) = r'm$ for all $M$ and $m$, then $r' = r' \cdot 1 = t_R(1) = r$.

The proof asks the module $R$. If $R$ is infinite, it is not in the class of the finite modules. For $R = \mathbb{Z}$ an element $a$ with $na = 0$, $n \ge 1$, is the image of $1$ under a homomorphism from $\mathbb{Z}/n$. With $r_n = t_{\mathbb{Z}/n}(1)$ we get $t_A(a) = r_na$. If $n$ divides $m$, the map $\mathbb{Z}/m \to \mathbb{Z}/n$ that takes remainders shows that $r_m$ has the remainder $r_n$. So one gets a family of remainders that fit together, and it need not come from one integer.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To refute a recipe, look for one linear map with which it does not agree.
- To see that a rule is known, look for one element that can be sent everywhere. Among all modules this is $1$ in the ring.
- A theorem about all modules need not hold for fewer modules. Look whether the module that the proof asks is still there.
- If no single module can be asked for all, ask many. Their answers must fit together.
- What fits together on finitely many clocks comes from an integer. On all clocks it need not.
:::

## Problems

:::write halving proof | Half of everything
In an abelian group with an odd number of elements each element $a$ has exactly one half, an element $h$ with $2h = a$.

(a) Prove this. Show that $a \mapsto h$ agrees with all homomorphisms between finite abelian groups of odd order, and find the remainder $r_n$ for each odd $n \ge 1$. Is there an integer $N$ with $h = Na$ in all these groups?

(b) In a finite abelian group each $a$ is in exactly one way a sum $a = b + c$, where the order of $b$ is a power of $2$ and the order of $c$ is odd. Show that $a \mapsto c$ is a rule on all finite abelian groups. What is $r_{12}$? Is there an integer that does the same?

(c) On all finite abelian groups answer with $a$ if the order of $a$ is odd, and with $0$ otherwise. Is this a rule?
+++ hint
In (a) try $\frac{n+1}2 a$. In (b) write $1 = b + c$ on the clock with twelve hours.
+++ hint
In (c) send $\mathbb{Z}/6$ to $\mathbb{Z}/3$.
+++
(a) Let $n$ be the odd number of elements. Then $h = \frac{n+1}2a$ satisfies $2h = (n + 1)a = a$. If $2h = 2h'$, then $2(h - h') = 0$ and $n(h - h') = 0$, and so $h - h' = n(h - h') - \frac{n-1}2 \cdot 2(h - h') = 0$. If $2h = a$, then $2f(h) = f(a)$, so $f(h)$ is the half of $f(a)$. On the clock with $n$ hours the half of $1$ is $\frac{n+1}2$. An integer $N$ with $2N \equiv 1$ modulo every odd $n$ would make $2N - 1$ divisible by all odd numbers. Then $2N - 1 = 0$, which is impossible.

(b) The order of $f(b)$ divides the order of $b$, so it is a power of $2$, and the order of $f(c)$ is odd. So $f(a) = f(b) + f(c)$ is the only such sum for $f(a)$, and its second part is $f(c)$. On the clock with twelve hours $1 = 9 + 4$. The order of $9$ is $4$, and that of $4$ is $3$. So $r_{12} = 4$. An integer $N$ that does the same would be $0$ modulo every power of $2$, so $N = 0$. But on the clock with three hours the rule leaves $1$ as it is.

(c) No. Take remainders modulo $3$, a homomorphism from $\mathbb{Z}/6$ to $\mathbb{Z}/3$. In $\mathbb{Z}/6$ the order of $1$ is $6$, so the answer is $0$, which goes to $0$. In $\mathbb{Z}/3$ the order of $1$ is $3$, so the answer is $1$.
:::

:::write telescope short | An endless sum that is an integer
On a finite abelian group let $u(a) = 1 \cdot 1!\,a + 2 \cdot 2!\,a + 3 \cdot 3!\,a + \cdots$. Find an integer $N$ with $u(a) = Na$ for all finite abelian groups and all $a$.
+++ hint
$k \cdot k! = (k + 1)! - k!$.
+++
$1 \cdot 1! + \dots + (m - 1)(m - 1)! = (2! - 1!) + (3! - 2!) + \dots + (m! - (m-1)!) = m! - 1$. If $ma = 0$ with $m \ge 1$, then $m$ kills all terms from $m \cdot m!\,a$ on, and it divides $m!$. So $u(a) = (m! - 1)a = -a$. The integer is $-1$. This endless sum of positive numbers does the same as $-1$.
:::

:::write circle proof | The fractions modulo one
Let $C = \mathbb{Q}/\mathbb{Z}$ be the group of the fractions, where two count as equal if they differ by an integer. Let $h : C \to C$ be a homomorphism. Show that there is exactly one family of remainders $r_n$ in $\mathbb{Z}/n$ that fit together with $h(\frac kn) = \frac{r_nk}n$ for all integers $k$ and $n \ge 1$, and that each such family occurs.
+++ hint
Where can a homomorphism send $\frac1n$?
+++
$n$ kills $\frac1n$, so it kills $h(\frac1n)$. The elements of $C$ that $n$ kills are $0, \frac1n, \dots, \frac{n-1}n$. So $h(\frac1n) = \frac{r_n}n$ for exactly one remainder $r_n$ modulo $n$, and then $h(\frac kn) = \frac{r_nk}n$. If $m = nd$, then $\frac1n = d \cdot \frac1m$, and so $\frac{r_n}n = d \cdot \frac{r_m}m = \frac{r_m}n$ in $C$. This says that $r_m$ has the remainder $r_n$ modulo $n$.

Conversely let the family fit together. Then $\frac{r_nk}n$ depends only on the element $\frac kn$ of $C$. For if $\frac kn$ and $\frac{k'}{n'}$ are equal in $C$, write both with the denominator $m = nn'$. The numerators $kn'$ and $k'n$ differ by a multiple of $m$, so $\frac{r_mkn'}m = \frac{r_mk'n}m$ in $C$. The first is $\frac{r_mk}n = \frac{r_nk}n$, and the second is $\frac{r_{n'}k'}{n'}$. With a common denominator one also sees that sums go to sums.
:::
