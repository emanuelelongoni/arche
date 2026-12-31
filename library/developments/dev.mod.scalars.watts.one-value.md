---
id: dev.mod.scalars.watts.one-value
title: How much of a construction is known from one value?
status: draft
commission: the reading "which-constructions-are-tensor" of the inquiry "modules-first" in docs/proposals/levels/designs/modules-first.yaml
mathematics: dev.mod.scalars.watts.one-value/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Somebody has a construction. It makes an abelian group $F(M)$ from every abelian group $M$, and a homomorphism $F(f) : F(M) \to F(N)$ from every homomorphism $f : M \to N$. They do not say how it works. They say that it is well-behaved, in a sense that we shall make precise, and they tell you one value:

$$F(\mathbb{Z}) = \mathbb{Z}/6 .$$

Then you can tell them that $F(\mathbb{Z}/4)$ has two elements, that $F(\mathbb{Z}/35) = 0$ and that $F(\mathbb{Q}) = 0$.

:::write guess line
How can you know? Which properties of the construction would you need, to get from the integers to $\mathbb{Z}/4$?
:::

## What well-behaved means

The group $\mathbb{Z}/4$ is made from the integers by setting the multiples of $4$ equal to $0$. This is an [exact sequence][^exact]

$$\mathbb{Z} \xrightarrow{4} \mathbb{Z} \to \mathbb{Z}/4 \to 0 .$$

[^exact]: At each place exactly what arrives becomes $0$ in the next step. Here the second map is surjective, and it sends to $0$ exactly the multiples of $4$. [More about exact sequences](/read/dev.mod.sequences.ends.twice-on-four-hours).

Apply the construction. We want

$$F(\mathbb{Z}) \xrightarrow{F(4)} F(\mathbb{Z}) \to F(\mathbb{Z}/4) \to 0$$

to be exact again. So we ask that $F$ *keeps cokernels*: whenever $A \to B \to C \to 0$ is exact, so is $F(A) \to F(B) \to F(C) \to 0$.

Then $F(\mathbb{Z}/4)$ is $\mathbb{Z}/6$ modulo the image of $F(4)$. But which map is $F(4)$? Multiplication by $4$ is a sum of four maps, each of them the identity. So we ask that $F$ [respects identities, composites and sums of maps][^functor]: $F(1) = 1$, $F(gf) = F(g)F(f)$ and $F(f + f') = F(f) + F(f')$. Then $F(4)$ is multiplication by $4$ on $\mathbb{Z}/6$. It reaches $0, 2, 4$, and two classes remain.

[^functor]: A construction that respects identities and composites is called a *functor*. [What must a construction do to maps?](/read/dev.cat.natural.preserves.through-and-back)

:::pause
Find $F(\mathbb{Z}/35)$ in the same way.
+++
It is $\mathbb{Z}/6$ modulo the multiples of $35$. Modulo $6$ the number $35$ is $-1$, so every element is a multiple. Nothing remains, $F(\mathbb{Z}/35) = 0$.
:::

And the fractions? They have [infinitely many generators][^fractions], so we need one more wish. We ask that $F$ *keeps direct sums*, also infinite ones: the maps $F(M_i) \to F(\bigoplus M_i)$ that come from the inclusions make $F(\bigoplus M_i)$ the direct sum of the $F(M_i)$. A direct sum of copies of $\mathbb{Z}$ then goes to a direct sum of copies of $\mathbb{Z}/6$. As $\mathbb{Q}$ is a quotient of the first, $F(\mathbb{Q})$ is a quotient of the second, so $6$ kills all of $F(\mathbb{Q})$. On the other hand, multiplication by $6$ on $\mathbb{Q}$ has an inverse. So $F(6)$, multiplication by $6$ on $F(\mathbb{Q})$, has one too. A group in which multiplication by $6$ is $0$ and has an inverse is $0$.

[^fractions]: Finitely many fractions have a common denominator $q$, and with integer coefficients one never leaves the multiples of $\frac1q$.

So all three answers were forced. What about the others?

::drills forced

## Everything is known

There is a construction with $F(\mathbb{Z}) = \mathbb{Z}/6$ that we know well: $F(M) = \mathbb{Z}/6 \otimes M$. Tensor products [keep cokernels and direct sums](/read/dev.mod.scalars.lost.four-goes-missing), and they respect sums of maps. Could there be another one?

Let us look for a map from $\mathbb{Z}/6 \otimes M$ to $F(M)$, for any $F$ with these properties and with $P = F(\mathbb{Z})$. An element $m$ of $M$ is the same as a homomorphism $\varphi_m : \mathbb{Z} \to M$, the one with $1 \mapsto m$. The construction turns it into a homomorphism $F(\varphi_m) : P \to F(M)$. So from $p$ in $P$ and $m$ in $M$ we get an element of $F(M)$, namely $F(\varphi_m)(p)$. It respects sums in $p$ and in $m$. This is just what one needs for a map on $P \otimes M$.

The same works over any ring $R$ with $1$ and for all left $R$-modules. There $P = F(R)$ is more than a group. For each $r$ in $R$ the map $\rho_r : R \to R$, $x \mapsto xr$, is linear for left modules, and $F(\rho_r)$ acts on $P$. This makes $P$ a *right* module, with $pr = F(\rho_r)(p)$.

:::pause
Why a right module? Compare $\rho_s(\rho_r(x))$ with $\rho_{rs}(x)$.
+++
Both are $xrs$. So $(pr)s = F(\rho_s)F(\rho_r)(p) = F(\rho_{rs})(p) = p(rs)$. The element $r$ acts first and stands next to $p$.
:::

:::atom mod.scalars.watts | One value is enough
Let $R$ be a ring with $1$, and let $F$ assign to each left $R$-module an abelian group and to each linear map a homomorphism. Suppose that $F$ respects identities, composites and sums of maps, that it keeps cokernels, and that it keeps all direct sums. Let $P = F(R)$, with $R$ acting from the right by $pr = F(\rho_r)(p)$.

Then for every left $R$-module $M$ there is an isomorphism

$$\begin{gathered} \tau_M : P \otimes_R M \to F(M) , \\ p \otimes m \mapsto F(\varphi_m)(p) , \end{gathered}$$

where $\varphi_m : R \to M$ is the linear map with $1 \mapsto m$. These isomorphisms fit together: $F(f) \circ \tau_M = \tau_N \circ (1 \otimes f)$ for every linear $f : M \to N$.
:::

Samuel Eilenberg and Charles Watts found this theorem around 1960. Its proof goes up [a staircase][^stairs] with three steps: the ring, the direct sums of copies of the ring, and all modules. For $\mathbb{Z}/4$ and $\mathbb{Q}$ we have climbed it already.

[^stairs]: ![stairs]
  Above the modules, below what $F$ makes of them. Only the first place below is filled in. The others follow from left to right.

*The maps $\tau_M$ exist.* We have to check that scalars may cross. Here $\varphi_m(\rho_r(x)) = xrm = \varphi_{rm}(x)$, so $\varphi_m\rho_r = \varphi_{rm}$. Hence $F(\varphi_m)(pr) = F(\varphi_m)F(\rho_r)(p) = F(\varphi_{rm})(p)$, as it should be. And $\tau$ fits with linear maps because $f\varphi_m = \varphi_{f(m)}$.

*For the ring itself.* $\tau_R$ sends $p \otimes r$ to $F(\rho_r)(p) = pr$. This is the isomorphism $P \otimes_R R \cong P$.

*For direct sums of copies of the ring.* Both sides keep direct sums, and $\tau$ fits with the inclusions. So $\tau$ is on each summand what it is for the ring, and it is an isomorphism.

*For every module.* Each $M$ has [generators and relations](/read/dev.mod.free.basis.exactly-one-way). So there is an exact sequence $A \xrightarrow{f} B \xrightarrow{g} M \to 0$ in which $A$ and $B$ are direct sums of copies of $R$. The two rows

$$\begin{aligned} P \otimes_R A \to P \otimes_R B \to P \otimes_R M &\to 0 \\ F(A) \to F(B) \to F(M) &\to 0 \end{aligned}$$

are exact, and $\tau_A$ and $\tau_B$ are isomorphisms.

:::pause
Finish the proof. Why is $\tau_M$ surjective, and why does it send only $0$ to $0$?
+++
An element of $F(M)$ is $F(g)(y)$ for some $y$ in $F(B)$, and $y = \tau_B(z)$ for some $z$. So it is $F(g)(\tau_B(z)) = \tau_M((1 \otimes g)(z))$, and $\tau_M$ is surjective.

Let $\tau_M(w) = 0$. Write $w = (1 \otimes g)(z)$. Then $F(g)(\tau_B(z)) = \tau_M(w) = 0$. By exactness $\tau_B(z) = F(f)(y)$ for some $y$ in $F(A)$, and $y = \tau_A(z')$. So $\tau_B(z) = F(f)(\tau_A(z')) = \tau_B((1 \otimes f)(z'))$. As $\tau_B$ is injective, $z = (1 \otimes f)(z')$, and $w = (1 \otimes g)(1 \otimes f)(z') = 0$.
:::

:::recall guess
Identities, composites and sums tell us what $F$ does to the multiplication by $4$. Cokernels lead from there to $\mathbb{Z}/4$. Direct sums are needed for modules with infinitely many generators or relations.
:::

## Where the action matters

For abelian groups it is enough to know the *group* $F(\mathbb{Z})$. Integers can act on it in one way only.

For other rings one has to know how the ring acts on $F(R)$. Take a field $K$ and the ring $K[t]$ of polynomials. Let $F$ and $G$ be the two constructions

$$\begin{gathered} F(M) = M/tM , \\ G(M) = M/(t - 1)M . \end{gathered}$$

At the ring both have the value $K$, up to isomorphism. But $t$ acts on the first as $0$ and on the second as $1$. And the two are different: for $M = K[t]/(t)$ the first gives $K$ and the second gives $0$, because on $M$ the element $t - 1$ acts as $-1$.

## Two near misses

The conditions are not there for decoration. Consider for an abelian group $M$ the group of all elements that $2$ kills,

$$F(M) = \{x \in M : 2x = 0\} .$$

It respects identities, composites and sums of maps, and it keeps direct sums. Its value at $\mathbb{Z}$ is $0$. If it were a tensor product, all its values would be $0$. But $F(\mathbb{Z}/2)$ has two elements.

:::pause
Which step breaks? Apply $F$ to $\mathbb{Z} \xrightarrow{2} \mathbb{Z} \to \mathbb{Z}/2 \to 0$.
+++
One gets $0 \to 0 \to \mathbb{Z}/2 \to 0$. The map to $\mathbb{Z}/2$ is not surjective any more. The element $1$ of $\mathbb{Z}/2$ is killed by $2$, but no integer over it is. So $F$ does not keep cokernels.
:::

Compare this with $G(M) = M/2M$, which is a tensor product. For every *finite* abelian group the two have [equally many elements][^equal]. A list of values, however long, need not tell them apart.

[^equal]: The multiplication by $2$ has $F(M)$ as its kernel and $2M$ as its image. So $|M| = |F(M)| \cdot |2M|$, and also $|M| = |M/2M| \cdot |2M|$.

::live mod-scalars/two-constructions

For the second near miss let $F(M)$ be the group of all infinite sequences $(x_1, x_2, x_3, \dots)$ of elements of $M$. It keeps cokernels, since one can go through a sequence place by place. For *finite* direct sums it is all right too. Its value at $\mathbb{Z}$ is the group $P$ of all sequences of integers.

:::pause
Is $F(\mathbb{Q})$ the group $P \otimes \mathbb{Q}$, by the map $\tau$? Think of the sequence $1, \frac12, \frac13, \frac14, \dots$
+++
No. The map sends $(x_k) \otimes q$ to the sequence $(x_kq)$. A sum of finitely many such sequences has a common denominator for all its entries. The sequence $1, \frac12, \frac13, \dots$ has none. So $\tau$ is not surjective.

The condition on infinite direct sums fails. In the direct sum of infinitely many copies of $\mathbb{Z}$, with the basis $e_1, e_2, e_3, \dots$, the sequence $e_1, e_2, e_3, \dots$ does not lie in the sum of finitely many of the $F(\mathbb{Z}e_k)$.
:::

Not all is lost in this case. A construction that respects identities, composites and sums of maps [keeps finite direct sums by itself][^finite]. So if it keeps cokernels as well, the proof goes through for every module with finitely many generators and finitely many relations. For these, one value still decides everything.

[^finite]: In $M \oplus N$ the inclusions $i, j$ and the projections $p, q$ satisfy $pi = 1$, $qj = 1$, $pj = 0$, $qi = 0$ and $ip + jq = 1$. The construction keeps these equations, and they say that $F(M \oplus N)$ is the direct sum of $F(M)$ and $F(N)$.

::drills misses

:::write whole-proof proof | From the integers to a clock
Let $F$ assign to each abelian group an abelian group and to each homomorphism a homomorphism, and suppose that it respects identities, composites and sums of maps and keeps cokernels. Let $P = F(\mathbb{Z})$ and $n \ge 1$. Prove that $F(\mathbb{Z}/n)$ is isomorphic to $P/nP$. Then show that no such $F$ has $F(\mathbb{Z}) = 0$ and $F(\mathbb{Z}/2) \ne 0$, and say which condition the construction $M \mapsto \{x \in M : 2x = 0\}$ violates.
+++ hint
What is $F$ of the map $x \mapsto nx$?
+++
The map $x \mapsto nx$ on $\mathbb{Z}$ is the sum of $n$ copies of the identity. So $F$ sends it to the sum of $n$ copies of the identity of $P$, that is, to multiplication by $n$. The sequence $\mathbb{Z} \xrightarrow{n} \mathbb{Z} \to \mathbb{Z}/n \to 0$ is exact. So $P \xrightarrow{n} P \to F(\mathbb{Z}/n) \to 0$ is exact. The last map is surjective with the kernel $nP$. So $F(\mathbb{Z}/n) \cong P/nP$.

If $P = 0$, then $P/2P = 0$. So $F(\mathbb{Z}/2) = 0$. The elements that $2$ kills form $0$ in $\mathbb{Z}$ and $\mathbb{Z}/2$ in $\mathbb{Z}/2$. So this construction does not keep the cokernel of $\mathbb{Z} \xrightarrow{2} \mathbb{Z}$. It respects identities, composites and sums.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A construction on modules that respects sums of maps, cokernels and all direct sums is a tensor product with its value at the ring.
- The proof goes from the ring to direct sums of copies of the ring, and from there to all modules by generators and relations. It serves for many statements about all modules.
- Over the integers the group at $\mathbb{Z}$ is enough. Over other rings one needs the action of the ring on this value.
- To refute that something is a tensor product, look for one exact sequence or one direct sum that it does not keep.
- Equal values do not make equal constructions. One has to look at the maps too.
:::

## Problems

:::write recognise proof | Which of these are tensor products?
Decide for each construction on abelian groups whether it is a tensor product $M \mapsto P \otimes M$ with a group $P$, up to isomorphisms that fit with all homomorphisms. If yes, name $P$. If no, name an exact sequence or a direct sum that is not kept.

(a) $M \oplus M/6M$

(b) $2M$, the group of all $2x$ with $x$ in $M$

(c) $M$ modulo the subgroup of all elements of finite order

(d) the group of all homomorphisms $\mathbb{Z}^3 \to M$

(e) the group of all homomorphisms $\mathbb{Q} \to M$
+++ hint
Try $\mathbb{Z} \xrightarrow{2} \mathbb{Z} \to \mathbb{Z}/2 \to 0$. For (e) calculate the value at $\mathbb{Z}$ first.
+++
(a) Yes, $P = \mathbb{Z} \oplus \mathbb{Z}/6$, since $\mathbb{Z} \otimes M \cong M$ and $\mathbb{Z}/6 \otimes M \cong M/6M$.

(b) No. From $\mathbb{Z} \xrightarrow{2} \mathbb{Z} \to \mathbb{Z}/2 \to 0$ it makes $2\mathbb{Z} \xrightarrow{2} 2\mathbb{Z} \to 0 \to 0$. The first map reaches only $4\mathbb{Z}$, so this is not exact.

(c) No. The same sequence becomes $\mathbb{Z} \xrightarrow{2} \mathbb{Z} \to 0 \to 0$, which is not exact.

(d) Yes, $P = \mathbb{Z}^3$. A homomorphism $\mathbb{Z}^3 \to M$ is the choice of three elements of $M$, so the group is $M \oplus M \oplus M \cong \mathbb{Z}^3 \otimes M$.

(e) No. A homomorphism $h : \mathbb{Q} \to \mathbb{Z}$ is $0$, for $h(x) = n\,h(\frac xn)$ is divisible by every $n \ge 1$. So the value at $\mathbb{Z}$ is $0$. If it were a tensor product, all values would be $0$. But the identity is a homomorphism $\mathbb{Q} \to \mathbb{Q}$. A sequence that is not kept is any $A \to B \to \mathbb{Q} \to 0$ in which $A$ and $B$ are direct sums of copies of $\mathbb{Z}$. It becomes $0 \to 0 \to \mathbb{Q} \to 0$.
:::

:::write compose proof | One after the other
Let $P$ and $Q$ be abelian groups, $F(M) = P \otimes M$ and $G(M) = Q \otimes M$. Use the theorem to show that there is a group $T$ with $G(F(M)) \cong T \otimes M$ for all $M$, and that $T$ is $Q \otimes P$. For $P = \mathbb{Z}/4$ and $Q = \mathbb{Z}/6$, what is $T$?
+++
$GF$ respects identities, composites and sums of maps, since $F$ and $G$ do. If $A \to B \to C \to 0$ is exact, then so is the sequence that $F$ makes from it, and then the one that $G$ makes from that. In the same way direct sums are kept. So $GF$ is a tensor product with its value at $\mathbb{Z}$. This is $G(F(\mathbb{Z})) \cong G(P) = Q \otimes P$. For the two clocks $T = \mathbb{Z}/6 \otimes \mathbb{Z}/4$ is $\mathbb{Z}/6$ modulo the multiples of $4$, so it is $\mathbb{Z}/2$.
:::

:::write natural-maps proof | Maps between constructions
Let $P$ and $Q$ be abelian groups. Suppose that for each abelian group $M$ a homomorphism $u_M : P \otimes M \to Q \otimes M$ is given, such that $(1 \otimes f) \circ u_M = u_N \circ (1 \otimes f)$ for every homomorphism $f : M \to N$. Show that there is exactly one homomorphism $h : P \to Q$ with $u_M(p \otimes m) = h(p) \otimes m$ for all $M$, $p$ and $m$.
+++ hint
Look at $M = \mathbb{Z}$, and send $1$ to $m$.
+++
$p \mapsto p \otimes 1$ is an isomorphism $P \to P \otimes \mathbb{Z}$, and the same holds for $Q$. So $u_{\mathbb{Z}}(p \otimes 1) = h(p) \otimes 1$ defines a homomorphism $h : P \to Q$, and no other $h$ is possible.

For $m$ in $M$ let $\varphi : \mathbb{Z} \to M$ be the homomorphism with $\varphi(1) = m$. Then
$$\begin{aligned} & u_M(p \otimes m) \\ &= u_M((1 \otimes \varphi)(p \otimes 1)) \\ &= (1 \otimes \varphi)(u_{\mathbb{Z}}(p \otimes 1)) \\ &= (1 \otimes \varphi)(h(p) \otimes 1) \\ &= h(p) \otimes m . \end{aligned}$$
So everything is known from the value at $\mathbb{Z}$ here too.
:::
