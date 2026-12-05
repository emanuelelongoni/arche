---
id: lesson.tech.use-the-smallest-prime-divisor
title: Use the smallest prime divisor
technique: tech.use-the-smallest-prime-divisor
state: draft
near:
  - tech.act-on-normal-subgroup-by-automorphisms
  - tech.compare-the-order-with-n-factorial
  - tech.narrow-the-sylow-count
checks:
  scripts: [checks/use-the-smallest-prime-divisor.py]
  attack: {date: 2026-12-05, objections: 30, open: 0, note: "two attacks; 22 objections in round 1 and 8 in round 2, all fixed or answered"}
---

# Use the smallest prime divisor

Notation used throughout. All groups in this lesson are finite unless a statement says otherwise. For a finite group $G$ with more than one element, $p$ is the smallest prime dividing $|G|$. $D_n$ is the dihedral group of order $2n$, with rotation $r$ of order $n$ and reflection $s$, so that $s r s = r^{-1}$. For integers $m, n \ge 1$ and an integer $t$ with $t^n \equiv 1 \pmod m$, the group $\mathbb{Z}/m \rtimes_t \mathbb{Z}/n$ has elements $(a, b)$ with $a \in \mathbb{Z}/m$, $b \in \mathbb{Z}/n$ and product $(a, b)(c, d) = (a + t^b c,\ b + d)$. Three of these groups recur:

- $F_{21} = \mathbb{Z}/7 \rtimes_2 \mathbb{Z}/3$, the non-abelian group of order $21$; it is the group of maps $x \mapsto ux + v$ of $\mathbb{Z}/7$ with $u \in \lbrace 1, 2, 4 \rbrace$.
- $F_{20} = \mathbb{Z}/5 \rtimes_2 \mathbb{Z}/4$, the group of all maps $x \mapsto ux + v$ of $\mathbb{Z}/5$ with $u \ne 0$.
- $\mathrm{Dic}_3 = \mathbb{Z}/3 \rtimes_{-1} \mathbb{Z}/4$, of order $12$, in which the generator of $\mathbb{Z}/4$ inverts $\mathbb{Z}/3$ ([[grp.zoo.dic3]]).

If $P$ is a Sylow $p$-subgroup of $G$, a *normal $p$-complement* is a normal subgroup $K$ of $G$ with $|K| = [G : P]$. Then $K \cap P = \lbrace e \rbrace$, $KP = G$, and $G/K \cong P$.

## Three problems first

Try each problem before opening its solution.

**Problem 1** (from [[grp.actions.smallest-prime-index]]). A group $G$ of order $105$ has a subgroup $H$ of order $35$. Show that $H$ is the only subgroup of $G$ of order $35$.

<details>
<summary>Solution</summary>

The subgroup $H$ has index $105/35 = 3$, and $3$ is the smallest prime dividing $105 = 3 \cdot 5 \cdot 7$. So $H$ is normal ([[grp.actions.smallest-prime-index]]); the reason is recalled below. Then $G/H$ is a group of order $3$.

Let $K$ be any subgroup of order $35$, and let $\pi \colon G \to G/H$ be the quotient map. The image $\pi(K)$ is a quotient of $K$, so its order divides $35$, and it is a subgroup of $G/H$, so its order divides $3$ ([[grp.cosets.lagrange]]). Since $\gcd(35, 3) = 1$, $\pi(K)$ is trivial, that is, $K \le H$. Both have $35$ elements, so $K = H$.

*Why $H$ is normal.* Let $G$ act on the three left cosets of $H$ by left multiplication. This is a homomorphism $\varphi \colon G \to S_3$ whose kernel $N$ lies in $H$ ([[grp.actions.n-factorial]]). The order of the image $G/N$ divides $|G| = 105$ and $|S_3| = 6$, so it divides $\gcd(105, 6) = 3$. It is at least $3$, because the image moves the coset $H$ to each of the other two. So $[G : N] = 3 = [G : H]$, and $N \le H$ gives $N = H$, a kernel, hence normal.

</details>

**Problem 2** (from [[x.grp.cosets.normal-subgroups.19]], a case of [[grp.actions.normal-of-smallest-prime-order-is-central]]). A group $G$ of order $1001 = 7 \cdot 11 \cdot 13$ has a normal subgroup $N$ of order $7$. Show that every element of $N$ commutes with every element of $G$.

<details>
<summary>Solution</summary>

For $g \in G$, conjugation $n \mapsto g n g^{-1}$ maps $N$ to itself, because $N$ is normal, and is an automorphism of $N$. This gives a homomorphism $\gamma \colon G \to \operatorname{Aut}(N)$ whose kernel is the centraliser $C_G(N)$. Since $N$ is cyclic of order $7$, $\operatorname{Aut}(N)$ has order $7 - 1 = 6$ ([[grp.homs.aut-of-cyclic]]).

The order of the image of $\gamma$ divides $|G| = 1001$ and divides $6$. The primes dividing $6$ are $2$ and $3$, both smaller than $7$, and $7$ is the smallest prime dividing $1001$; so $\gcd(1001, 6) = 1$. The image is trivial, the kernel is all of $G$, and $C_G(N) = G$: every element of $N$ commutes with every element of $G$.

</details>

**Problem 3** (from [[grp.extensions.burnside-normal-complement]]). Let $G$ be a group of order $2m$ with $m$ odd. Show that the elements of $G$ of odd order form a subgroup of index $2$.

<details>
<summary>Solution</summary>

The prime $2$ is the smallest prime dividing $|G|$, and a Sylow $2$-subgroup $P$ has order $2$, so $P$ is cyclic.

*Step 1: $P$ lies in the centre of its normaliser.* $P$ is abelian, so $P \le C_G(P) \le N_G(P)$, and $N_G(P)/C_G(P)$ is isomorphic to a subgroup of $\operatorname{Aut}(P)$ ([[grp.homs.n-over-c]]). A group of order $2$ has only the identity automorphism, so $N_G(P) = C_G(P)$.

*Step 2: a normal complement.* By Burnside's normal complement theorem ([[grp.extensions.burnside-normal-complement]]), a Sylow $p$-subgroup that lies in the centre of its normaliser has a normal $p$-complement. So $G$ has a normal subgroup $K$ of order $m$ and index $2$.

*Step 3: $K$ is the set of elements of odd order.* Every element of $K$ has order dividing $m$, which is odd. Conversely let $g$ have odd order $k$. Its image in $G/K$, a group of order $2$, has order dividing both $k$ and $2$, so it is the identity, and $g \in K$.

*A proof without Burnside's theorem.* By Cauchy's theorem ([[grp.actions.cauchy]]) $G$ has an element $t$ of order $2$. Let $G$ act on itself by left multiplication; this is a homomorphism $\lambda$ from $G$ to the group of permutations of the $2m$ elements of $G$. The permutation $\lambda(t)$ fixes no element, since $tx = x$ forces $t = e$, and its square is the identity, so it is a product of $m$ disjoint transpositions, an odd permutation because $m$ is odd. Composing $\lambda$ with the sign gives a homomorphism from $G$ onto $\lbrace 1, -1 \rbrace$ whose kernel $K$ has index $2$. Step 3 then applies as before.

</details>

**What did the three solutions share?**

<details>
<summary>Answer</summary>

Each solution had a homomorphism from $G$, or from a subgroup of $G$, into a small group: into $S_3$ by permuting three cosets; into $\operatorname{Aut}(N)$, of order $6$, by conjugating; from $N_G(P)$ into $\operatorname{Aut}(P)$, of order $1$. The order of the image divides the order of the acting group ($G$, or $N_G(P)$, whose order divides $|G|$) and also divides the order of that small group. The small group's order was built from primes no larger than a certain prime $p$ ($3$, $7$, $2$), and $p$ was the smallest prime dividing $|G|$. So the only prime the two orders could share was $p$ itself, and when the small group's order had $p$ at most once ($3! = 6$) or not at all ($7 - 1 = 6$, and $1$), the image was forced to be as small as possible. A small image means a large kernel, and the large kernel was the conclusion: $H$ normal, $N$ central, $P$ central in its normaliser.

</details>

## The move

Let $G$ be finite with more than one element and let $p$ be the smallest prime dividing $|G|$. Every prime dividing $|G|$ is at least $p$; every prime dividing $(p-1)!$ is less than $p$. Hence

$$\gcd\bigl(|G|,\ (p-1)!\bigr) = 1, \qquad \gcd\bigl(|G|,\ p!\bigr) = p .$$

The second holds because $p$ appears exactly once in $p! = p \cdot (p-1)!$. In words: **a homomorphism from $G$ (or from a subgroup of $G$) into a group whose order divides $p!$ has image of order $1$ or $p$, and into a group whose order divides $(p-1)!$ has trivial image.** Three uses of this one fact make up the move.

1. **Index $p$ gives a normal subgroup.** If $[G : H] = p$, the action on the cosets of $H$ maps $G$ into $S_p$. The image is transitive on $p$ points, so its order is a multiple of $p$, hence exactly $p$, so the kernel has index $p$; it lies in $H$, so it is $H$ ([[grp.actions.smallest-prime-index]]).
2. **Order $p$ and normal gives central.** If $N \trianglelefteq G$ and $|N| = p$, conjugation maps $G$ into $\operatorname{Aut}(N)$, of order $p - 1$, which divides $(p-1)!$; the image is trivial and $N \le Z(G)$ ([[grp.actions.normal-of-smallest-prime-order-is-central]]).
3. **A cyclic Sylow $p$-subgroup has a normal $p$-complement.** If a Sylow $p$-subgroup $P$ is cyclic of order $p^a$, then $N_G(P)/C_G(P)$ embeds in $\operatorname{Aut}(P)$, of order $p^{a-1}(p-1)$. Its order is prime to $p$, because $P \le C_G(P)$ makes it divide $[N_G(P) : P]$, which is prime to $p$ since $P$ is a Sylow subgroup of $N_G(P)$. So it divides $p - 1$, and it also divides $|G|$; since $\gcd(|G|, p - 1) = 1$, it is trivial. With $P$ in the centre of its normaliser, Burnside's theorem gives a normal $p$-complement ([[grp.extensions.cyclic-sylow-smallest-prime]]).

**What you need.** A finite group, the smallest prime $p$ of its order, and a homomorphism into $S_p$, into $\operatorname{Aut}$ of a group of order $p$, or into $\operatorname{Aut}$ of a cyclic $p$-group. The first two come for free from a subgroup of index $p$ or a normal subgroup of order $p$. In use 3 the last step needs Burnside's theorem, which rests on the transfer and is not proved in this lesson.

**What it gives.** A normal subgroup ($H$ itself, or a $p$-complement), or a centralising statement. Uses 1 and 2 give nothing about existence: they do not produce a subgroup of index $p$, and $A_4$, with $p = 2$, has none ([[grp.actions.false-smallest-prime-index-exists]]). Use 3 does produce subgroups, but only under the strong hypothesis that $P$ is cyclic: the $p$-complement $K$, and, since $G/K \cong P$ is cyclic of order $p^a$ with $a \ge 1$, the preimage of the subgroup of index $p$ of $G/K$, a normal subgroup of $G$ of index $p$. In $\mathrm{Dic}_3$, with $p = 2$, $K$ has order $3$ and that preimage has order $6$.

## The cue

Reach for the move when:

- a statement says "the smallest prime dividing $|G|$", or names an order whose least prime factor stands out: an odd order (so $p \ge 3$), an order $2m$ with $m$ odd, an order such as $105$ or $1001$;
- a subgroup has index equal to the least prime of $|G|$, often disguised: a subgroup of order $|G|/3$ in a group of odd order divisible by $3$; a subgroup of order $q$ in a group of order $pq$ with $p < q$;
- a normal subgroup has order equal to that prime, and the question is about what commutes with it;
- an induction on the order needs a normal subgroup to pass to, and every Sylow subgroup is known to be cyclic; the smallest prime is the one to start from.

What looks like the cue and is not:

- **A prime index that is not the smallest prime.** A subgroup of index $3$ in a group of order $6$ or $48$ need not be normal ([[grp.actions.false-prime-index-is-normal]]). Check which prime is smallest before anything else.
- **Index or order $p^2$.** The arithmetic needs $p$ exactly; see the first two false statements below.
- **A Sylow $p$-subgroup that is abelian but not cyclic**, or cyclic for a prime that is not the smallest; see the third.
- **An infinite group.** There is no order for $p$ to be smallest in. Index $2$ survives in every group, since the left coset other than $H$ and the right coset other than $H$ are both the complement of $H$ ([[grp.cosets.index-two-normal]]); index $3$ does not ([[grp.actions.false-index-three-is-normal-in-an-infinite-group]]). Exercise 14 asks what replaces finiteness.
- **A normal subgroup of order $q$ that is not the smallest prime**, when $q - 1$ shares no prime with $|G|$. Then the subgroup is central, but the reason is the coprimality of $|G|$ and $|\operatorname{Aut}(N)|$, which is [[tech.act-on-normal-subgroup-by-automorphisms]] in general; see "Near techniques".

## Worked instances

The six instances run from the case where the smallest prime is automatic to one whose statement does not mention a prime at all.

<!-- unit: kind=example id=tech.use-the-smallest-prime-divisor.eg-index-two check=attacked,script -->
**Index two.** *Serves* [[grp.cosets.index-two-normal]].

If $H$ has index $2$ in a finite group $G$ then $|G|$ is even and $2$ is the smallest prime dividing it, because there is no smaller prime. Use 1 of the move applies with $p = 2$: the action on the two cosets maps $G$ into $S_2$, the image has order $2$, and its kernel, which lies in $H$, has index $2$ and so equals $H$. Here the step "no prime smaller than $p$ divides $|G|$" costs nothing, which is why index $2$ is the case everyone knows.

Examples: $A_4$ is the only subgroup of index $2$ in $S_4$ and is normal. $D_4$ has three subgroups of index $2$, namely $\langle r \rangle$, $\lbrace e, r^2, s, r^2 s \rbrace$ and $\lbrace e, r^2, rs, r^3 s \rbrace$; $D_6$ has three as well, $\langle r \rangle$, $\langle r^2, s \rangle$ and $\langle r^2, rs \rangle$; $Q_8$ has three, $\langle i \rangle$, $\langle j \rangle$, $\langle k \rangle$; all are normal. $A_4$ has none ([[grp.actions.false-smallest-prime-index-exists]]).

For index $2$ a direct argument works in every group, finite or not: the left coset other than $H$ is the complement of $H$, and so is the right coset other than $H$, so left and right cosets agree. That argument has no analogue for index $3$.

<!-- unit: kind=example id=tech.use-the-smallest-prime-divisor.eg-index-p check=attacked,script -->
**Index $p$, with the arithmetic in view.** *Serves* [[grp.actions.smallest-prime-index]].

Let $[G : H] = p$ and let $\varphi \colon G \to S_p$ come from the action on the cosets of $H$; its kernel $N$ lies in $H$. The order of $G/N$ divides $\gcd(|G|, p!)$, which is $p$ by the computation in "The move". The table shows the corresponding gcd for a few orders, writing $\ell$ for the prime index used, which need not be the smallest prime.

| $\lvert G \rvert$ | prime $\ell$ used | smallest prime? | $\gcd(\lvert G \rvert, \ell!)$ | conclusion |
|---|---|---|---|---|
| $105$ | $3$ | yes | $3$ | a subgroup of index $3$ is normal |
| $385 = 5 \cdot 7 \cdot 11$ | $5$ | yes | $5$ | a subgroup of index $5$ is normal |
| $3^4 \cdot 7 = 567$ | $3$ | yes | $3$ | a subgroup of index $3$ is normal |
| $48$ | $3$ | no | $6$ | nothing: $G/N$ may have order $6$ |
| $20$ | $5$ | no | $20$ | nothing: $G/N$ may be all of $G$ |

The last two rows have witnesses. In $S_4 \times C_2$, of order $48$, the subgroup $D_4 \times C_2$ has index $3$ and is not normal. In $F_{20}$ each subgroup of order $4$ has index $5$ and is not normal, since there are five of them (Exercise 2).

<!-- unit: kind=example id=tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient check=attacked -->
**A normal subgroup of order $p$ is central, and what follows.** *Serves* [[grp.actions.normal-of-smallest-prime-order-is-central]].

*Claim.* Let $N \trianglelefteq G$ with $|N| = p$, and suppose $G/N$ is cyclic. Then $G$ is abelian.

By use 2 of the move, $N \le Z(G)$: conjugation maps $G$ into $\operatorname{Aut}(N)$, of order $p - 1$, and $\gcd(|G|, p - 1) = 1$. So $G/Z(G)$ is a quotient of the cyclic group $G/N$, hence cyclic, and a group whose quotient by its centre is cyclic is abelian ([[tech.rule-out-cyclic-central-quotient]]).

*Consequence.* For an odd prime $q$, a group of order $2q$ with a normal subgroup of order $2$ is cyclic: it is abelian by the claim, with $p = 2$ and $G/N$ of prime order $q$, and an abelian group of order $2q$ is cyclic. By [[grp.classification.order-2p]] the groups of order $2q$ are $C_{2q}$ and $D_q$. $C_{2q}$, generated by $x$, has the normal subgroup $\langle x^q \rangle$ of order $2$, and $D_q$ has none: its $q$ subgroups of order $2$ are generated by the $q$ reflections, which are all conjugate.

The hypothesis "smallest" matters: with $p = 3$ and $G = S_3$, the subgroup $A_3$ is normal of order $3$, $S_3/A_3$ is cyclic, and $S_3$ is not abelian. Here $\gcd(6, 3 - 1) = 2$.

<!-- unit: kind=example id=tech.use-the-smallest-prime-divisor.eg-order-pqr check=attacked,script -->
**Groups of order $pqr$.** *Serves* [[grp.sylow.order-pqr]] and [[grp.sylow.order-pq]].

Let $p < q < r$ be primes and $|G| = pqr$. Counting elements shows that some Sylow subgroup of $G$ is normal ([[grp.sylow.order-pqr]], by [[tech.count-elements-until-no-room]]); take that as known. *Then the Sylow $r$-subgroup is normal, and $G$ has a normal subgroup of order $qr$.* The move does all the rest, three times; counting would do each of the three steps as well, as the paragraph "Counting would do as well" below says.

Let $S$ be a normal Sylow subgroup, of prime order $s$. The quotient $G/S$ has order the product of the other two primes, say $u < v$. By Cauchy's theorem $G/S$ has a subgroup of order $v$; its index is $u$, the smallest prime dividing $|G/S|$, so it is normal (use 1). Its preimage $M$ is normal in $G$ of order $sv$. The prime $r$ divides $sv$: either $s = r$, or $r$ is one of $u < v$ and then $v = r$. Write $|M| = r t$ with $t < r$.

In $M$, a Sylow $r$-subgroup $R$ has index $t$, the smallest prime dividing $|M|$, so $R \trianglelefteq M$ (use 1 again), and $R$ is then the only subgroup of $M$ of order $r$ ([[grp.sylow.normal-iff-unique]]). For $g \in G$, the conjugate $gRg^{-1}$ lies in $gMg^{-1} = M$ and has order $r$, so it is $R$. Hence $R \trianglelefteq G$ ([[tech.pass-through-a-characteristic-subgroup]]).

Finally $G/R$ has order $pq$; a subgroup of order $q$ in it has index $p$, the smallest prime, so it is normal (use 1 a third time), and its preimage is a normal subgroup of $G$ of order $qr$. The last step alone is the first half of the classification of groups of order $pq$ ([[grp.sylow.order-pq-structure]]).

*Counting would do as well.* Each of the three uses is to a subgroup of order the larger prime in a group whose order is a product of two primes, and such a subgroup is a Sylow subgroup. In $G/S$ the number $n_v$ of subgroups of order $v$ divides $u < v$ and is $1 \bmod v$; in $M$, $n_r$ divides $t < r$ and is $1 \bmod r$; in $G/R$, $n_q$ divides $p < q$ and is $1 \bmod q$. Each count is $1$ ([[tech.narrow-the-sylow-count]]). So in this instance the move is one of two equal routes. It is the short route where the subgroup of index $p$ is not a Sylow subgroup, as in Problem 1, where a subgroup of order $35$ in a group of order $105$ is shown to be the only one. Counting reaches Problem 1 too, but only by a detour that first proves $n_5 = n_7 = 1$. Sylow's theorems allow $n_7 \in \lbrace 1, 15 \rbrace$ and $n_5 \in \lbrace 1, 21 \rbrace$, and both large values together would need $15 \cdot 6 + 21 \cdot 4 = 174 > 105$ elements. If $n_7 = 15$ then $n_5 = 1$, the product of the normal Sylow $5$-subgroup $P_5$ with a Sylow $7$-subgroup $P_7$ is a subgroup of order $35$, and it normalises $P_7$, because in a group of order $35$ the number of subgroups of order $7$ divides $5$ and is $1 \bmod 7$, so it is $1$. Then $|N_G(P_7)| \ge 35$ and $n_7 = [G : N_G(P_7)] \le 105/35 = 3$, a contradiction. The same argument with $5$ and $7$ exchanged gives $n_5 = 1$. A subgroup of order $35$ contains a subgroup of order $5$ and one of order $7$, which are then $P_5$ and $P_7$, so it equals $P_5 P_7$.

For instance, among the groups of order $30$, in $C_{30}$, $D_{15}$, $C_3 \times D_5$ and $C_5 \times S_3$ the subgroup of order $5$ is normal and there is a normal subgroup of order $15$; among the groups of order $105$, in $C_{105}$ and $C_5 \times F_{21}$ the subgroup of order $7$ is normal and there is a normal subgroup of order $35$. In $C_5 \times F_{21}$ the subgroups of order $3$ are not normal (there are $7$), so the Sylow $r$-subgroup and the subgroup of order $qr$ are the right things to ask for.

<!-- unit: kind=example id=tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement check=attacked,script -->
**A cyclic Sylow subgroup for the smallest prime.** *Serves* [[grp.extensions.burnside-normal-complement]] and [[grp.extensions.cyclic-sylow-smallest-prime]].

*Claim.* If the Sylow $p$-subgroups of $G$ are cyclic, $G$ has a normal $p$-complement.

Let $P$ be a Sylow $p$-subgroup, cyclic of order $p^a$. Since $P$ is abelian, $P \le C_G(P) \le N_G(P)$. Conjugation gives a homomorphism $N_G(P) \to \operatorname{Aut}(P)$ with kernel $C_G(P)$, so $N_G(P)/C_G(P)$ is isomorphic to a subgroup of $\operatorname{Aut}(P)$ ([[grp.homs.n-over-c]]), whose order is $p^{a-1}(p-1)$ ([[grp.homs.aut-of-cyclic]]). Its order also divides $[N_G(P) : P]$, which is prime to $p$ because $P$ is a Sylow subgroup of $N_G(P)$. So $|N_G(P)/C_G(P)|$ divides $p - 1$, and it divides $|G|$; by the move it is $1$. So $P$ lies in the centre of its normaliser, and Burnside's theorem ([[grp.extensions.burnside-normal-complement]]) supplies the normal complement. Only that last step needs the transfer.

*Instances.* The groups of order $12$ with a cyclic Sylow $2$-subgroup are $C_{12}$ and $\mathrm{Dic}_3$ ([[grp.classification.order-12]]). Each has a normal subgroup of order $3$, the $2$-complement. Three groups of order $20$ with a cyclic Sylow $2$-subgroup are $C_{20}$, $\mathrm{Dic}_5 = \mathbb{Z}/5 \rtimes_{-1} \mathbb{Z}/4$ and $F_{20}$. Each has a normal subgroup of order $5$. In $F_{20}$ the normaliser of a Sylow $2$-subgroup is that subgroup itself, since there are $5$ of them, so $N_G(P) = C_G(P) = P$ as the argument predicts.

<!-- unit: kind=example id=tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable check=attacked -->
**Groups whose Sylow subgroups are all cyclic are solvable.** *Serves* [[grp.extensions.all-sylow-cyclic]] and [[grp.extensions.z-group-is-solvable]].

*Claim.* If every Sylow subgroup of $G$ is cyclic, $G$ is solvable. In particular every group of squarefree order is solvable, since its Sylow subgroups have prime order.

The statement mentions no smallest prime, and the move is what starts the induction ([[tech.induct-on-the-order]]). If $|G| = 1$ there is nothing to prove. Otherwise let $p$ be the smallest prime dividing $|G|$ and $P$ a Sylow $p$-subgroup. By the previous instance $G$ has a normal $p$-complement $K$, with $G/K \cong P$ cyclic. The Sylow subgroups of $K$ have the same orders as Sylow subgroups of $G$ for the primes dividing $|K|$, and each lies in a Sylow subgroup of $G$ of that order, so it is one; so they are cyclic. By induction $K$ is solvable, and an extension of a solvable group by a cyclic one is solvable ([[grp.solvable.closure-properties]]).

Running the induction down gives more: $G = K_0 \trianglerighteq K_1 \trianglerighteq K_2 \trianglerighteq \cdots$ where, if $p_1 < p_2 < \cdots$ are the primes dividing $|G|$, $K_i$ is a normal $p_i$-complement in $K_{i-1}$, whose order is the part of $|G|$ made of $p_{i+1}, p_{i+2}, \dots$, and $K_{i-1}/K_i$ is a $p_i$-group. Each $K_i$ is normal in $G$, not only in $K_{i-1}$. First, it is the only subgroup of $K_{i-1}$ of its order: a subgroup $L'$ of $K_{i-1}$ with $|L'| = |K_i|$ maps into $K_{i-1}/K_i$ with image of order dividing $|L'|$, which is prime to $p_i$, and dividing a power of $p_i$; so the image is trivial, $L' \le K_i$, and $L' = K_i$. Second, suppose $K_{i-1} \trianglelefteq G$, which holds for $i = 1$. Conjugation by $g \in G$ carries $K_{i-1}$ to itself and $K_i$ to a subgroup of $K_{i-1}$ of the same order, which is $K_i$. By induction on $i$, every $K_i$ is normal in $G$. For $|G| = 1155 = 3 \cdot 5 \cdot 7 \cdot 11$ the chain has normal subgroups of orders $385$, $77$ and $11$; in $F_{21} \times F_{55}$, where $F_{55} = \mathbb{Z}/11 \rtimes_3 \mathbb{Z}/5$, they are $C_7 \times F_{55}$, $C_7 \times C_{11}$ and $C_{11}$.

## Where it fails

<!-- unit: kind=false-statement id=tech.use-the-smallest-prime-divisor.false-index-p-squared check=attacked,script -->
**False: "a subgroup whose index is $p^2$, for $p$ the smallest prime dividing $|G|$, is normal."**

*Why it is tempting.* Index $p$ works, and in a $p$-group every prime in sight is $p$.

*A witness.* In $D_4$, of order $8$, the subgroup $\lbrace e, s \rbrace$ has index $4 = 2^2$, and $r s r^{-1} = r^2 s \ne s$, so it is not normal. This is the smallest witness: a subgroup of index $p^2$ needs $p^2$ to divide $|G|$, every group of order $4$ is abelian, and $D_4$ and $Q_8$ are the non-abelian groups of order $8$ (in $Q_8$ every subgroup is normal). A second witness, where the core is trivial: in $A_4$ a subgroup of order $3$ has index $4$, and its four conjugates meet only in $e$.

*The step that breaks.* The kernel $N$ of the action on the $p^2$ cosets has $|G/N|$ dividing $\gcd(|G|, (p^2)!)$, and that is no longer $p^2$: the factorial $(p^2)!$ contains $p$ to a power larger than $2$, and also every prime between $p$ and $p^2$. Here $\gcd(8, 24) = 8$ and $\gcd(12, 24) = 12$, so $G/N$ may be all of $G$, and in both witnesses it is.

<!-- unit: kind=false-statement id=tech.use-the-smallest-prime-divisor.false-normal-of-order-p-squared-central check=attacked,script -->
**False: "a normal subgroup of order $p^2$, for $p$ the smallest prime dividing $|G|$, is central."**

*Why it is tempting.* Order $p$ works, and a group of order $p^2$ is abelian ([[grp.pgroups.order-p-squared]]), as a group of order $p$ is.

*A witness.* In $D_4$ the rotation subgroup $\langle r \rangle$ has order $4 = 2^2$ and is normal, and $s r s^{-1} = r^{-1} \ne r$. The smallest witness has order $8$, for the same reason as before; $Q_8$ with $\langle i \rangle$ is another. With $p$ odd: in $\mathbb{Z}/9 \rtimes_4 \mathbb{Z}/3$, of order $27$, the subgroup $\mathbb{Z}/9 \times \lbrace 0 \rbrace$ is normal of order $9$, and $(0, 1)$ conjugates $(1, 0)$ to $(4, 0)$. With a non-cyclic subgroup: $V_4$ is normal in $A_4$ and not central.

*The step that breaks.* Conjugation maps $G$ into $\operatorname{Aut}(N)$, and the move needs $|\operatorname{Aut}(N)|$ to have no prime factor dividing $|G|$. For $N$ cyclic of order $p^2$, $|\operatorname{Aut}(N)| = p(p-1)$, and $p$ divides $|G|$. In $D_4$ the image is all of $\operatorname{Aut}(C_4)$, of order $2$. For $N = V_4$, $|\operatorname{Aut}(N)| = 6$ ([[grp.homs.aut-of-v4]]), and in $A_4$ the image has order $3$.

<!-- unit: kind=false-statement id=tech.use-the-smallest-prime-divisor.false-abelian-sylow-complement check=attacked,script -->
**False: "a Sylow $p$-subgroup that is abelian, for $p$ the smallest prime, has a normal $p$-complement"; and "a cyclic Sylow subgroup for any prime has one".**

*Why it is tempting.* The proof in the cyclic case needed $P$ to lie in the centre of its normaliser, that is $N_G(P) = C_G(P)$. An abelian $P$ is only known to lie in its own centraliser, $P \le C_G(P)$, which is weaker; the two conditions are easily confused. The second version drops the word "smallest", which the statement can seem to carry for no reason.

*A witness to the first.* $A_4$ with $p = 2$: the Sylow $2$-subgroup $V_4$ is abelian, and a normal $2$-complement would be a normal subgroup of order $3$, but $A_4$ has four subgroups of order $3$, all conjugate. No smaller witness exists: below $12$, the orders with a non-cyclic Sylow subgroup for their smallest prime are $4$, $8$ and $9$, prime powers, where the trivial subgroup is a normal complement. This is also [[grp.extensions.false-smallest-prime-abelian-sylow]].

*A witness to the second.* $S_3$ with the prime $3$: the Sylow $3$-subgroup $A_3$ is cyclic, and a normal $3$-complement would be a normal subgroup of order $2$, which $S_3$ does not have.

*The step that breaks.* $N_G(P)/C_G(P)$ embeds in $\operatorname{Aut}(P)$, and its order divides $|G|$ and is prime to $p$. The argument needs it to be $1$, which follows when no prime factor of $|\operatorname{Aut}(P)|$ other than $p$ divides $|G|$; for a cyclic $P$ and the smallest prime $p$, those other factors divide $p - 1$, and that is where the argument breaks for other $P$ or other $p$. For $A_4$, $N_G(V_4)/C_G(V_4) = A_4/V_4$ has order $3$, which divides $|\operatorname{Aut}(V_4)| = 6$ and $|A_4|$: the factor $3$ is a prime of $|\operatorname{Aut}(P)|$ larger than $p$. For $S_3$, $N_G(A_3)/C_G(A_3) = S_3/A_3$ has order $2$, which divides $|\operatorname{Aut}(C_3)| = 2$ and $|S_3|$: the factor $2$ of $p - 1$ divides $|G|$ because $3$ is not the smallest prime.

## Near techniques

**[[tech.act-on-normal-subgroup-by-automorphisms]].** Let $|G| = 105 = 3 \cdot 5 \cdot 7$. *If $N \trianglelefteq G$ has order $3$, is $N$ central?* Both work: $3$ is the smallest prime (use 2), or, which is the same computation, $G/C_G(N)$ embeds in $\operatorname{Aut}(N)$ of order $2$ and $\gcd(105, 2) = 1$. *If $N \trianglelefteq G$ has order $5$, is $N$ central?* The move is silent, since $5$ is not the smallest prime. The near technique answers: $\operatorname{Aut}(N)$ has order $4$ and $\gcd(105, 4) = 1$, so $N \le Z(G)$. *If $N \trianglelefteq G$ has order $7$?* Neither concludes: $\gcd(105, 6) = 3$, and in $C_5 \times F_{21}$ the normal subgroup of order $7$ is not central. The move is the case of the near technique in which the coprimality comes free from the smallest prime; the near technique reaches every $N$ with $\gcd(|G|, |\operatorname{Aut}(N)|) = 1$. Use 1 of the move, about index, is out of its reach, since there is no normal subgroup to act on.

**[[tech.compare-the-order-with-n-factorial]].** *A group of order $105$ has a subgroup $H$ of index $3$.* Comparing orders: $105$ does not divide $3! = 6$, so the core of $H$ is a normal subgroup other than $e$. The move says more, that $H$ itself is normal, because it computes $\gcd(105, 3!) = 3$ instead of only seeing that $105 \nmid 6$. *A group of order $24$ has a Sylow $2$-subgroup $H$, of index $3$.* Here the move is silent, because $3$ is not the smallest prime dividing $24$, and comparing orders still works: $24 \nmid 6$, so $G$ is not simple. In $S_4$ the Sylow $2$-subgroup $D_4$ is not normal, and its core is $V_4$. The move is the comparison with $n!$ made sharp by the arithmetic of the smallest prime; the comparison reaches any index.

**[[tech.narrow-the-sylow-count]].** *Is every group of order $15$ cyclic?* The move shows that a subgroup of order $5$, of index $3$, is normal, and says nothing about a subgroup of order $3$, whose index $5$ is not the smallest prime. Counting does both: $n_5$ divides $3$ and is $1 \bmod 5$, and $n_3$ divides $5$ and is $1 \bmod 3$, so both are $1$; the two normal subgroups meet only in $e$, so $G \cong C_3 \times C_5 \cong C_{15}$. Conversely, *in a group of order $105$ is a subgroup of order $35$ normal?* A subgroup of order $35$ is not a Sylow subgroup, so counting cannot speak of it directly. It can still answer by a detour: first prove $n_5 = n_7 = 1$, using the bound $n_7 \le [G : N_G(P_7)]$ as in [[tech.use-the-smallest-prime-divisor.eg-order-pqr]], and then note that a subgroup of order $35$ contains the unique subgroups of orders $5$ and $7$ and so is their product. The move answers in one step (Problem 1).

## Choose the technique

Sixteen exercises. Some are solved by the move of this lesson and some are not; deciding which is part of each exercise.

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.01 form=compute marking=rule level=1 check=attacked -->
**Exercise 1.** For which of the orders $6$, $27$, $33$, $48$ and $75$ is every subgroup of index $3$, in every group of that order, normal? For each order where this fails, give a group and a subgroup of index $3$ that is not normal.

<details>
<summary>Solution</summary>

*How the choice could be made.* A subgroup of index $3$ is normal when $3$ is the smallest prime dividing the order, so the first thing to look at is whether the order is even.

**Answer.** For $27$, $33$ and $75$. It fails for $6$ and $48$.

$27 = 3^3$, $33 = 3 \cdot 11$ and $75 = 3 \cdot 5^2$ are odd and divisible by $3$, so $3$ is the smallest prime dividing each, and every subgroup of index $3$ is normal ([[grp.actions.smallest-prime-index]]). For $6$ and $48$ the smallest prime is $2$, the move does not apply, and there are witnesses. In $S_3$ the subgroup $\lbrace e, (1\,2) \rbrace$ has index $3$ and $(1\,3)(1\,2)(1\,3) = (2\,3)$. In $S_4 \times C_2$, with $D_4 = \langle (1\,2\,3\,4), (1\,3) \rangle$, the subgroup $D_4 \times C_2$ has order $16$ and index $3$; conjugating by $((1\,2), e)$ carries $((1\,3), e)$ to $((2\,3), e)$, which is not in $D_4 \times C_2$ because $(2\,3)$ is not one of the eight symmetries of the square $1\,2\,3\,4$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]].

**Where else.** [[grp.actions.false-prime-index-is-normal]] for the witness of order $6$; [[x.grp.cosets.lagrange.16]]; [[grp.pgroups.maximal-subgroups]], for the order $27$.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.02 form=true-false marking=rule level=1 check=attacked,script -->
**Exercise 2.** True or false? In every group of order $20$, every subgroup of order $4$ is normal.

<details>
<summary>Solution</summary>

*How the choice could be made.* A subgroup of order $4$ has index $5$, and $5$ is not the smallest prime dividing $20$; the move does not apply. A subgroup of order $4$ is a Sylow $2$-subgroup, so the question is whether $n_2$ can exceed $1$.

**Answer.** False.

By the Sylow theorems $n_2$ divides $5$ and is odd, so $n_2 \in \lbrace 1, 5 \rbrace$; counting allows $5$. It occurs in $F_{20}$, the group of maps $x \mapsto ux + v$ of $\mathbb{Z}/5$ with $u \ne 0$. The map $x \mapsto 2x$ has order $4$, since $2$ has order $4$ modulo $5$, and so do its conjugates $x \mapsto 2x + v$ for $v \in \mathbb{Z}/5$; these generate five different subgroups of order $4$, one fixing each point $-v$ of $\mathbb{Z}/5$, where the map $x \mapsto 2x + v$ fixes $x = -v$. Different subgroups of order $4$ are conjugate Sylow subgroups, so none of them is normal.

**Techniques.** [[tech.narrow-the-sylow-count]] to see that $5$ is allowed, and [[tech.realise-inside-a-concrete-group]] to find a group where it occurs, as affine maps of $\mathbb{Z}/5$.

**Where else.** [[grp.sylow.eg-order-twenty]]; [[grp.sylow.counting]]; [[grp.sylow.false-every-allowed-count-occurs]], which warns that an allowed count need not occur, though here it does.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.03 form=true-false marking=rule level=1 check=attacked -->
**Exercise 3.** True or false? (a) In every group of order $63$, every normal subgroup of order $3$ lies in the centre. (b) In every group of order $30$, every normal subgroup of order $3$ lies in the centre.

<details>
<summary>Solution</summary>

*How the choice could be made.* A normal subgroup of prime order, and a question about the centre: the move applies when that prime is the smallest dividing the order. It is in (a), where $63 = 3^2 \cdot 7$, and it is not in (b), where $2$ divides $30$.

**Answer.** (a) True. (b) False.

(a) Let $N$ be normal of order $3$. Conjugation maps $G$ into $\operatorname{Aut}(N)$, which has order $2$; the image has order dividing $\gcd(63, 2) = 1$, so every element of $G$ acts on $N$ as the identity, and $N \le Z(G)$.

(b) In $D_{15}$ the subgroup $\langle r^5 \rangle$ has order $3$. It is normal, because it is the only subgroup of order $3$ of the cyclic normal subgroup $\langle r \rangle$, and conjugation preserves $\langle r \rangle$ and orders. It is not central: $s r^5 s^{-1} = r^{-5} \ne r^5$. Here $\operatorname{Aut}(N)$ has order $2$ and $\gcd(30, 2) = 2$, and the reflection $s$ acts on $N$ by inversion.

**Techniques.** [[tech.use-the-smallest-prime-divisor]] in (a); [[tech.search-the-small-groups-first]] in (b).

**Where else.** [[grp.actions.normal-of-smallest-prime-order-is-central]]; [[x.grp.cosets.normal-subgroups.19]], the general statement as an exercise; [[x.grp.actions.class-equation.10]], a flawed proof of the version without "smallest".

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.04 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 4.** Find a group of order $12$ that contains an element of order $4$ and has no normal subgroup of order $3$, or show that none exists.

<details>
<summary>Solution</summary>

*How the choice could be made.* An element of order $4$ in a group of order $12$ generates a Sylow $2$-subgroup, so the Sylow $2$-subgroups are cyclic, for the smallest prime $2$. A normal subgroup of order $3$ is exactly a normal $2$-complement. Counting Sylow subgroups is also on offer: $n_3 \in \lbrace 1, 4 \rbrace$, and the case $n_3 = 4$ leaves so little room that it collapses. That route, the third below, needs neither Burnside's theorem nor the sign of a permutation, and is at least as easy here; the move is what explains why a cyclic Sylow $2$-subgroup is the hypothesis that matters, and it works for every order.

**Answer.** None exists.

Let $P$ be a Sylow $2$-subgroup, cyclic of order $4$. Then $N_G(P)/C_G(P)$ embeds in $\operatorname{Aut}(P)$, which has order $2$, and has odd order, because $P \le C_G(P)$ and $[N_G(P) : P]$ divides $3$. So $N_G(P) = C_G(P)$, and by [[grp.extensions.burnside-normal-complement]] $G$ has a normal subgroup $K$ of order $3$.

*Without Burnside's theorem.* Let $g$ have order $4$ and let $G$ act on itself by left multiplication. The permutation $\lambda(g)$ has no fixed point and its cycles all have length $4$, so it is a product of three $4$-cycles, an odd permutation. The kernel $E$ of the sign of $\lambda$ has index $2$ ([[grp.permutations.order-twice-odd]]), so order $6$. $E$ has a subgroup $K$ of order $3$ ([[grp.actions.cauchy]]) of index $2$ in $E$, normal in $E$ ([[grp.cosets.index-two-normal]]), and the only subgroup of order $3$ in $E$ ([[grp.sylow.normal-iff-unique]]). So every conjugate of $K$ by an element of $G$, which lies in the normal subgroup $E$ and has order $3$, is $K$: $K \trianglelefteq G$.

*By counting.* $n_3$ divides $4$ and is $1 \bmod 3$, so $n_3 \in \lbrace 1, 4 \rbrace$. Suppose $n_3 = 4$. Distinct subgroups of order $3$ meet only in $e$, so $G$ has $4 \cdot 2 = 8$ elements of order $3$, and $4$ elements of other orders. A Sylow $2$-subgroup has $4$ elements, none of order $3$, so it consists of exactly those four; hence there is only one, $P$, it is normal, and it contains $g$, so $P = \langle g \rangle \cong C_4$. A subgroup $Q$ of order $3$ acts on $P$ by conjugation through $\operatorname{Aut}(P)$, of order $2$, and $\gcd(3, 2) = 1$, so every element of $Q$ acts on $P$ as the identity, and $P$ and $Q$ commute elementwise. Since $P \cap Q = \lbrace e \rbrace$, $PQ$ has $12$ elements, so $G = PQ$, which is abelian. Then every subgroup of $G$ is normal and $n_3 = 1$, against $n_3 = 4$. So $n_3 = 1$, and the subgroup of order $3$ is normal.

The hypothesis of an element of order $4$ cannot be dropped: $A_4$ has Sylow $2$-subgroup $V_4$ and no normal subgroup of order $3$. The other groups of order $12$, $C_6 \times C_2$ and $D_6$, have Sylow subgroup $V_4$ and a normal subgroup of order $3$ all the same.

**Techniques.** [[tech.use-the-smallest-prime-divisor]] in the first proof; in the second [[tech.act-on-itself-by-translation]], [[tech.track-a-parity-invariant]] and [[tech.pass-through-a-characteristic-subgroup]]; in the third [[tech.narrow-the-sylow-count]], [[tech.count-elements-until-no-room]] and [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** [[grp.classification.order-12]]; [[grp.zoo.dic3]], the non-abelian group in question; [[grp.extensions.false-smallest-prime-abelian-sylow]] for $A_4$.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.05 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 5.** Find a group $G$ of odd order with a normal subgroup $N$ of order $5$ that is not contained in $Z(G)$, or show that none exists.

<details>
<summary>Solution</summary>

*How the choice could be made.* $5$ need not be the smallest prime dividing $|G|$; $|G|$ might be divisible by $3$. So the move cannot be quoted. But the question is the one the move answers, what commutes with a normal subgroup of prime order, and the general form of that argument compares $|G|$ with $|\operatorname{Aut}(N)|$.

**Answer.** None exists.

Conjugation gives a homomorphism $G \to \operatorname{Aut}(N)$ with kernel $C_G(N)$ ([[grp.homs.n-over-c]]), and $\operatorname{Aut}(N)$ has order $4$ ([[grp.homs.aut-of-cyclic]]). The image has order dividing $|G|$, which is odd, and $4$, so it is $1$. Hence $C_G(N) = G$ and $N \le Z(G)$.

For even order such a group exists: in $D_5$, of order $10$, $\langle r \rangle$ is normal of order $5$ and $s$ inverts it.

**Techniques.** [[tech.act-on-normal-subgroup-by-automorphisms]]. The smallest prime plays no part: $|G|$ may be $3 \cdot 5 = 15$ or $3 \cdot 5 \cdot 7$, where $5$ is not the smallest.

**Where else.** [[grp.homs.n-over-c]]; [[grp.actions.normal-of-smallest-prime-order-is-central]], the special case the move covers; [[grp.nilpotent.fitting-self-centralising]], the same habit in a larger setting.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.06 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 6.** The following argument claims that every group $G$ of order $21$ is cyclic. Exactly one step is wrong. Which, and why?

1. By Cauchy's theorem $G$ has a subgroup $P$ of order $3$ and a subgroup $Q$ of order $7$.
2. $Q$ has index $3$, the smallest prime dividing $21$, so $Q$ is normal.
3. $P$ has index $7$, a prime, so $P$ is normal.
4. $P \cap Q = \lbrace e \rbrace$, because its order divides $3$ and $7$.
5. Two normal subgroups that meet only in $e$ commute elementwise, so $G = PQ \cong P \times Q \cong C_3 \times C_7 \cong C_{21}$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Steps 2 and 3 both turn an index into normality, and only one of them names the smallest prime.

**Answer.** Step 3.

A subgroup of prime index need not be normal; the prime must be the smallest dividing $|G|$, and $7$ is not. A witness: in $F_{21}$, the maps $x \mapsto ux + v$ of $\mathbb{Z}/7$ with $u \in \lbrace 1, 2, 4 \rbrace$, the map $x \mapsto 2x$ has order $3$ and fixes $0$; its conjugate by $x \mapsto x + 1$ is $x \mapsto 2x - 1$, which fixes $1$ and so is not a power of $x \mapsto 2x$. So $\langle x \mapsto 2x \rangle$ is not normal, and $F_{21}$ has $7$ subgroups of order $3$. $F_{21}$ is not abelian, so the conclusion is false too. Steps 1, 2 and 4 are correct, and step 5 is correct when both subgroups are normal.

**Techniques.** [[tech.use-the-smallest-prime-divisor]]: the correct use in step 2 and the misuse in step 3 differ exactly in whether the prime is the smallest.

**Where else.** [[grp.actions.false-largest-prime-index-is-normal]]; [[grp.sylow.false-index-a-prime-not-smallest]]; [[grp.classification.eg-order-21]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.07 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 7.** The lines below, in the right order, prove that every group $G$ of order $105$ has a normal subgroup of order $35$ and a normal subgroup of order $7$. Two lines do not belong. Give the order and name the two.

- **A.** In $M$, a subgroup of order $7$ has index $5$, the smallest prime dividing $35$, so it is normal in $M$, and it is the only subgroup of $M$ of order $7$.
- **B.** The Sylow $3$-subgroup has index $35$, so it is normal.
- **C.** If $n_5 = 21$ and $n_7 = 15$, there would be $21 \cdot 4 + 15 \cdot 6 = 174$ elements of order $5$ or $7$, more than $105$. So $G$ has a normal subgroup $S$ of order $5$ or of order $7$.
- **D.** Conjugation by any $g \in G$ carries $M$ to itself and so carries the only subgroup of $M$ of order $7$ to itself; it is normal in $G$.
- **E.** By the Sylow theorems $n_5 \in \lbrace 1, 21 \rbrace$ and $n_7 \in \lbrace 1, 15 \rbrace$.
- **F.** $G/S$ has order $21$ or $15$. In either case it has a subgroup of index $3$, of order $7$ or $5$, and $3$ is the smallest prime dividing $|G/S|$, so that subgroup is normal; its preimage $M$ is a normal subgroup of $G$ of order $35$.
- **G.** $7$ is the largest prime dividing $105$, so a subgroup of index $7$ is normal.

<details>
<summary>Solution</summary>

*How the choice could be made.* Two kinds of step are on offer: counting Sylow subgroups, which only speaks of Sylow subgroups, and turning an index that is the smallest prime into normality. The proof uses counting to get started. The finishing steps, about subgroups whose index is the smallest prime in groups of order $21$, $15$ and $35$, are done at once by the smallest prime, and could be done by counting again: in $G/S$ of order $21$ or $15$, $n_7$ or $n_5$ divides $3$ and so is $1$; in $M$, of order $35$, $n_7$ divides $5$ and so is $1$.

**Answer.** E, C, F, A, D. Lines B and G do not belong.

E: $n_5$ divides $21$ and is $1 \bmod 5$, so it is $1$ or $21$; $n_7$ divides $15$ and is $1 \bmod 7$, so it is $1$ or $15$. C: distinct subgroups of prime order meet in $e$, so the count is correct, and it exceeds $105$. F: the preimage of a normal subgroup is normal ([[grp.homs.correspondence]]), of order $|S| \cdot |M/S| = 35$ in both cases. A: in a group of order $35$, $5$ is the smallest prime. D: the subgroup of order $7$ is the only one of its order in the normal subgroup $M$.

Line B is false: the index $35$ is not a prime, and $n_3 = 7$ occurs, in $C_5 \times F_{21}$. Line G is false: the largest prime is not the useful one ([[grp.actions.false-largest-prime-index-is-normal]]); a subgroup of order $15$ and index $7$ exists in $C_5 \times F_{21}$ and is not normal.

**Techniques.** [[tech.narrow-the-sylow-count]] and [[tech.count-elements-until-no-room]] (lines E, C); [[tech.use-the-smallest-prime-divisor]] (lines F, A, which could equally be done by [[tech.narrow-the-sylow-count]]); [[tech.pass-through-a-characteristic-subgroup]] (line D).

**Where else.** [[tech.use-the-smallest-prime-divisor.eg-order-pqr]], the same argument for any $pqr$; [[grp.sylow.order-pqr]]; [[x.grp.actions.n-factorial.09]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.08 form=compute marking=rule level=3 check=attacked -->
**Exercise 8.** How many groups of order $255 = 3 \cdot 5 \cdot 17$ are there, up to isomorphism?

<details>
<summary>Solution</summary>

*How the choice could be made.* Two routes are open. The largest prime, $17$, has a forced Sylow count, and then the question is how the rest of the group can act on a normal subgroup of order $17$. Or the smallest prime, $3$, has a cyclic Sylow subgroup, which gives a normal subgroup of order $85$. The first route avoids Burnside's theorem, using Sylow counting and the action on a normal subgroup; the second uses Burnside's theorem. Route A is the one to take here, since it rests on less; route B is given to show the move at work on the same group.

**Answer.** One: $C_{255}$.

*Route A.* $n_{17}$ divides $15$ and is $1 \bmod 17$, so $n_{17} = 1$ and the Sylow $17$-subgroup $R$ is normal. Conjugation maps $G$ into $\operatorname{Aut}(R)$, of order $16$, and $\gcd(255, 16) = 1$, so $R \le Z(G)$. The quotient $G/R$ has order $15$ and is cyclic, because both of its Sylow counts are forced to be $1$ (as under "Near techniques" above), so $G/Z(G)$, a quotient of $G/R$, is cyclic, and $G$ is abelian ([[tech.rule-out-cyclic-central-quotient]]). An abelian group of squarefree order is cyclic, since it is the product of its Sylow subgroups, which are cyclic of coprime orders.

*Route B.* The Sylow $3$-subgroup $P$ has order $3$, so it is cyclic, and $3$ is the smallest prime. By [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]] there is a normal subgroup $K$ of order $85$. $K$ is cyclic: $n_{17}(K) = 1$ and $n_5(K)$ divides $17$ and is $1 \bmod 5$, so it is $1$, and the two normal Sylow subgroups give $K \cong C_5 \times C_{17}$. $P$ acts on $K$ by conjugation through $\operatorname{Aut}(K)$, of order $\varphi(85) = 64$, and $\gcd(3, 64) = 1$, so $P$ centralises $K$. Then $P$ is normal too, since $G = KP$, every element of $K$ commutes with $P$, and $P$ normalises itself; with $K \cap P = \lbrace e \rbrace$, $G = K \times P \cong C_5 \times C_{17} \times C_3 \cong C_{255}$.

**Techniques.** Route A: [[tech.narrow-the-sylow-count]], [[tech.act-on-normal-subgroup-by-automorphisms]], [[tech.rule-out-cyclic-central-quotient]]. Route B: [[tech.use-the-smallest-prime-divisor]], then [[tech.act-on-normal-subgroup-by-automorphisms]].

**Where else.** [[grp.sylow.eg-orders-with-one-group]]; [[grp.sylow.order-pqr]]; [[grp.homs.n-over-c]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.09 form=prove marking=judged level=2 check=attacked -->
**Exercise 9.** Let $G$ be a group of odd order and let $x \in G$ be conjugate to $x^{-1}$. Prove that $x = e$.

<details>
<summary>Solution</summary>

*How the choice could be made.* "Odd order" says that the smallest prime is at least $3$, but there is no subgroup of index $p$ and no normal subgroup of order $p$ in sight; the question is about one element and one conjugating element. What odd order gives here is that every element is a power of its own square.

Let $g x g^{-1} = x^{-1}$. Then

$$g^2 x g^{-2} = g x^{-1} g^{-1} = (g x g^{-1})^{-1} = x,$$

so $g^2$ commutes with $x$. The order of $g$ is odd, say $2k + 1$, so $g = g^{2k+2} = (g^2)^{k+1}$, a power of $g^2$; hence $g$ commutes with $x$ too. Then $x^{-1} = g x g^{-1} = x$, so $x^2 = e$. The order of $x$ divides $2$ and divides the odd number $|G|$, so it is $1$.

**Techniques.** [[tech.bezout-on-exponents]]: since $\gcd(2, |g|) = 1$, $g$ is a power of $g^2$.

**Where else.** [[grp.actions.inverse-of-class-is-class]], by which the inverses of the elements of a class form a class, so that in a group of odd order the classes other than $\lbrace e \rbrace$ come in pairs; [[tech.pair-off-with-an-involution]], which turns that pairing into a count.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.10 form=prove marking=judged level=2 check=attacked -->
**Exercise 10.** Let $G$ be a finite group of odd order, $H$ a subgroup of index $3$, and $K$ a subgroup of $G$ not contained in $H$. Prove that $HK = G$, that $[K : K \cap H] = 3$, and that $K \cap H$ is normal in $K$.

<details>
<summary>Solution</summary>

*How the choice could be made.* $3$ divides $|G|$, because it is the index of a subgroup, and $|G|$ is odd, so $3$ is the smallest prime dividing $|G|$: $H$ is a subgroup whose index is the smallest prime.

By the move, $H \trianglelefteq G$ ([[grp.actions.smallest-prime-index]]). So $HK$ is a subgroup ([[tech.multiply-by-a-normal-subgroup]]), it contains $H$, and it is larger than $H$ because it contains $K \not\subseteq H$. Its index $[HK : H]$ divides $[G : H] = 3$ and is greater than $1$, so it is $3$ and $HK = G$.

The map $K \to G/H$, $k \mapsto kH$, is a homomorphism with kernel $K \cap H$, so $K \cap H \trianglelefteq K$. It is onto, because every coset of $H$ in $G = HK = KH$ has the form $kH$ with $k \in K$. By the first isomorphism theorem ([[grp.homs.first-isomorphism]]), $K/(K \cap H) \cong G/H$, so $[K : K \cap H] = 3$.

There is a second way, which does not use the normality of $H$. The set $HK$ has $|H|\,|K| / |H \cap K|$ elements ([[grp.cosets.product-formula]]) and lies in $G$, so $[K : K \cap H] = |K|/|K \cap H| \le |G|/|H| = 3$. That index is greater than $1$, because $K \not\le H$, and it divides $|K|$, which divides the odd number $|G|$; so it is odd, and it is $3$. Then $HK$ has $|G|$ elements, so $HK = G$ as a set. Finally $|K|$ is odd and divisible by $3$, so $3$ is the smallest prime dividing $|K|$, and $K \cap H$, of index $3$ in $K$, is normal in $K$ by the move applied in $K$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]], then [[tech.multiply-by-a-normal-subgroup]].

**Where else.** [[grp.cosets.product-is-subgroup]]; [[grp.homs.second-isomorphism]], which this is a case of; [[x.grp.cosets.lagrange.16]], on the indices of proper subgroups.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.11 form=true-false marking=rule level=2 check=attacked -->
**Exercise 11.** True or false? If $p$ is the smallest prime dividing $|G|$ and $N$ is a normal subgroup of $G$ of order $p$, then $N$ is contained in every Sylow $p$-subgroup of $G$.

<details>
<summary>Solution</summary>

*How the choice could be made.* The hypothesis names the smallest prime, so the move tempts; but its conclusions are about normality and the centre, and this question is about Sylow subgroups. Try the statement without the word "smallest".

**Answer.** True, and "smallest" is not needed.

Let $P$ be a Sylow $p$-subgroup. Since $N$ is normal, $NP$ is a subgroup ([[tech.multiply-by-a-normal-subgroup]]), of order $|N|\,|P| / |N \cap P|$, a power of $p$. It contains $P$, and $P$ is a $p$-subgroup of the largest possible order, so $NP = P$ and $N \le P$. The argument works for any normal $p$-subgroup $N$ and any prime $p$: $A_3$, normal of order $3$ in $S_3$, lies in the only Sylow $3$-subgroup, and $3$ is not the smallest prime dividing $6$.

**Techniques.** [[tech.multiply-by-a-normal-subgroup]]. The move is not used: the hypothesis on $p$ is idle.

**Where else.** [[grp.sylow.p-core]]; [[grp.sylow.product-with-normal-p-subgroup]]; [[grp.sylow.containment]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.12 form=prove marking=judged level=3 check=attacked -->
**Exercise 12.** Prove that every group of order $210 = 2 \cdot 3 \cdot 5 \cdot 7$ has a normal subgroup of order $105$ and a normal subgroup of order $35$.

<details>
<summary>Solution</summary>

*How the choice could be made.* Sylow counting is weak here: Sylow's theorems allow $n_7 \in \lbrace 1, 15 \rbrace$ and $n_5 \in \lbrace 1, 6, 21 \rbrace$, and counting the elements of orders $5$ and $7$ does not exclude the large values, since $15 \cdot 6 + 21 \cdot 4 = 174$ elements still fit in $210$. (In fact $n_5 = n_7 = 1$ in every group of order $210$, as the remark at the end shows; the allowed values $6$, $15$ and $21$ never occur.) But each Sylow subgroup has prime order, so it is cyclic, and the smallest prime can be peeled off, then the next smallest.

*Order $105$.* The Sylow $2$-subgroups have order $2$, so they are cyclic, and $2$ is the smallest prime dividing $210$. By [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]], $G$ has a normal $2$-complement $K$, of order $105$. (Without Burnside's theorem: as in Problem 3, an element of order $2$ acts on $G$ by left multiplication as $105$ transpositions, an odd permutation, and the kernel of the sign has index $2$.)

*Order $35$.* In $K$, of order $3 \cdot 5 \cdot 7$, the smallest prime is $3$ and the Sylow $3$-subgroups are cyclic, so $K$ has a normal $3$-complement $L$ of order $35$. (Or use Exercise 7, [[x.tech.use-the-smallest-prime-divisor.07]], since $|K| = 105$; that route avoids Burnside's theorem.) $L$ is the only subgroup of $K$ of order $35$: any subgroup $L'$ of order $35$ maps to $K/L$, of order $3$, with image of order dividing $\gcd(35, 3) = 1$, so $L' \le L$. Hence each conjugate $gLg^{-1}$ with $g \in G$, which lies in $gKg^{-1} = K$ and has order $35$, equals $L$, and $L \trianglelefteq G$.

*Remark.* In $L$, of order $35$, the number of subgroups of order $7$ divides $5$ and is $1 \bmod 7$, and the number of order $5$ divides $7$ and is $1 \bmod 5$; so each is $1$. By the same conjugation argument, with $L$ in place of $K$, the subgroups of $L$ of orders $5$ and $7$ are normal in $G$; a normal Sylow subgroup is the only one of its order ([[grp.sylow.normal-iff-unique]]), so $n_5 = n_7 = 1$ in $G$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]], twice; [[tech.squeeze-by-coprime-divisibility]] for the uniqueness of $L$ in $K$; [[tech.pass-through-a-characteristic-subgroup]] to lift normality from $K$ to $G$; [[tech.narrow-the-sylow-count]] in the remark.

**Where else.** [[grp.extensions.z-group-is-solvable]], which runs the same peeling to the end; [[grp.sylow.twice-odd-order]]; [[grp.classification.twice-odd-index-two]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.13 form=compute marking=rule level=2 check=attacked -->
**Exercise 13.** For which $n$ in the list $15, 21, 33, 35, 39, 51, 55, 57$ is there a non-abelian group of order $n$?

<details>
<summary>Solution</summary>

*How the choice could be made.* Each $n$ is a product $pq$ of primes with $p < q$. A subgroup of order $q$ has index $p$, the smallest prime, so it is normal. Counting gives the same normality just as fast: the number of subgroups of order $q$ divides $p < q$ and is $1 \bmod q$, so it is $1$. Either works; what decides the question is the next step, how a subgroup of order $p$ can act on the normal subgroup, which is a question about $\operatorname{Aut}(C_q)$.

**Answer.** $21$, $39$, $55$ and $57$.

Let $|G| = pq$ with $p < q$. By Cauchy's theorem there are subgroups $P$ of order $p$ and $Q$ of order $q$, and $Q$ is normal, by the move or by counting. $G = QP$ with $Q \cap P = \lbrace e \rbrace$, and $G$ is abelian exactly when every element of $P$ acts on $Q$ by conjugation as the identity. That action is a homomorphism $P \to \operatorname{Aut}(Q)$, a cyclic group of order $q - 1$; a non-trivial one exists exactly when $p$ divides $q - 1$, and then $\mathbb{Z}/q \rtimes_t \mathbb{Z}/p$ with $t$ of order $p$ modulo $q$ is non-abelian ([[tech.build-a-semidirect-product]]).

| $n$ | $p, q$ | $p$ divides $q - 1$? |
|---|---|---|
| $15$ | $3, 5$ | no |
| $21$ | $3, 7$ | yes, $t = 2$ |
| $33$ | $3, 11$ | no |
| $35$ | $5, 7$ | no |
| $39$ | $3, 13$ | yes, $t = 3$ |
| $51$ | $3, 17$ | no |
| $55$ | $5, 11$ | yes, $t = 3$ |
| $57$ | $3, 19$ | yes, $t = 7$ |

**Techniques.** [[tech.use-the-smallest-prime-divisor]], or equally [[tech.narrow-the-sylow-count]], for the normality of $Q$; [[tech.act-on-normal-subgroup-by-automorphisms]] for the action; [[tech.build-a-semidirect-product]] for existence.

**Where else.** [[grp.sylow.order-pq]]; [[grp.classification.eg-order-21]]; [[grp.classification.false-pq-cyclic]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.14 form=explore marking=judged level=4 check=attacked -->
**Exercise 14.** In an infinite group there is no order and no smallest prime dividing it. This exercise asks what can stand in for them.

(a) Let $p$ be a prime and $G$ a group, possibly infinite, in which every element has finite order and no prime smaller than $p$ divides the order of any element. Is every subgroup of index $p$ normal?

(b) What if $G$ is only assumed to have no element whose order is finite and divisible by a prime smaller than $p$, so that elements of infinite order are allowed?

(c) For $p = 2$ the answer to (a) and (b) is yes in every group. Why does index $2$ need no hypothesis?

<details>
<summary>Solution</summary>

*How the choice could be made.* The finite proof used $|G|$ only to bound the image of the action on cosets. That image is a finite group in any case, so the task is to find a hypothesis on $G$ that still controls the primes dividing its order.

**(a) Yes.** Let $[G : H] = p$, and let $\varphi \colon G \to S_p$ come from the action on the cosets of $H$; its kernel $N$ lies in $H$ ([[grp.actions.n-factorial]]), and its image $I$ is a finite group of order dividing $p!$, transitive on $p$ points, so $p$ divides $|I|$. Suppose a prime $q < p$ divides $|I|$. By Cauchy's theorem $I$ has an element of order $q$, say $\varphi(g)$. The element $g$ has finite order $m$, and $\varphi(g)^m = e$, so $q$ divides $m$, against the hypothesis. So every prime dividing $|I|$ is at least $p$; since $|I|$ divides $p!$ it is a power of $p$ dividing $p!$, so $|I| = p$. Then $[G : N] = p = [G : H]$ and $N = H$.

**(b) No.** Torsion-free groups satisfy the weaker hypothesis vacuously, and some have non-normal subgroups of index $3$: the group of maps of $\mathbb{Z} \times \mathbb{Z}$ found in [[x.grp.actions.n-factorial.16]] is one. The step of (a) that fails is "$g$ has finite order $m$": an element of infinite order can map to an element of order $2$ in $S_3$.

**(c)** For $p = 2$ the argument of (a) has nothing to exclude: no prime is smaller than $2$, so $|I|$ divides $2! = 2$ for any $G$. Equivalently, the coset other than $H$ is the complement of $H$ on both sides ([[grp.cosets.index-two-normal]]).

*What else a reader might find.* [[x.grp.actions.n-factorial.15]] gives a different replacement for finiteness at $p = 3$: every element is a square. At $p = 3$ the hypothesis of (a) implies that one: an element $g$ of odd order $2k + 1$ is the square of $g^{k+1}$. The converse fails: in the additive group of the rationals every element is a double, yet every non-zero element has infinite order. Without either hypothesis index $3$ can fail, as the infinite dihedral group shows ([[grp.actions.false-index-three-is-normal-in-an-infinite-group]]). The same replacement works for use 2 of the move: in a group whose element orders are all finite and have no prime factor less than $p$, a normal subgroup of order $p$ is central, by the same argument applied to the image in $\operatorname{Aut}(N)$, of order dividing $p - 1$.

**Techniques.** [[tech.use-the-smallest-prime-divisor]], generalised; [[tech.act-on-cosets]]; [[tech.test-against-infinite-groups]] for (b).

**Where else.** [[x.grp.actions.n-factorial.15]]; [[x.grp.actions.n-factorial.16]]; [[grp.actions.false-index-three-is-normal-in-an-infinite-group]].

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.15 form=fill-step marking=rule level=1 check=attacked,script -->
**Exercise 15.** Here is a proof, with one step missing, that every group $G$ of order $45$ is abelian. Supply the missing step.

1. $n_3$ divides $5$ and is $1 \bmod 3$, so $n_3 = 1$, and the Sylow $3$-subgroup $P$, of order $9$, is normal.
2. (Missing.)
3. $P \cap Q = \lbrace e \rbrace$ and $|PQ| = 45$, so $G$ is the internal direct product of $P$ and $Q$.
4. $P$ has order $3^2$, so it is abelian, and $Q$ is cyclic; so $G \cong P \times Q$ is abelian.

<details>
<summary>Solution</summary>

*How the choice could be made.* Step 3 needs a normal subgroup $Q$ of order $5$. Its index is $9$, not a prime, so the smallest prime offers nothing; and the subgroup of index $5$ is $P$, already handled, and $5$ is not the smallest prime of $45$ anyway. The count of Sylow $5$-subgroups is what is left.

**The missing step.** $n_5$ divides $9$ and is $1 \bmod 5$. The divisors of $9$ are $1$, $3$, $9$, which are $1$, $3$, $4$ modulo $5$; so $n_5 = 1$, and the Sylow $5$-subgroup $Q$ is normal.

**Techniques.** [[tech.narrow-the-sylow-count]].

**Where else.** [[grp.sylow.forced-means-normal]]; [[grp.pgroups.order-p-squared]] for step 4; [[grp.products.internal-direct-product]] for step 3.

</details>

<!-- unit: kind=exercise id=x.tech.use-the-smallest-prime-divisor.16 form=prove marking=judged level=2 check=attacked -->
**Exercise 16.** Prove that no group of order $36$ is simple.

<details>
<summary>Solution</summary>

*How the choice could be made.* The smallest prime is $2$, but nothing in sight has index $2$, and a Sylow $2$-subgroup has index $9$. A Sylow $3$-subgroup has index $4$, which is small compared with $36$.

$n_3$ divides $4$ and is $1 \bmod 3$, so $n_3 \in \lbrace 1, 4 \rbrace$. If $n_3 = 1$ the Sylow $3$-subgroup is normal, of order $9$, and $G$ is not simple. If $n_3 = 4$, $G$ acts on its four Sylow $3$-subgroups by conjugation, transitively ([[grp.sylow.conjugacy]]), so the action is a homomorphism $G \to S_4$ that is not trivial. Its kernel is not all of $G$, and it is not $\lbrace e \rbrace$, because $|G| = 36$ does not divide $|S_4| = 24$. So the kernel is a normal subgroup other than $e$ and $G$, and $G$ is not simple.

**Techniques.** [[tech.narrow-the-sylow-count]], then [[tech.compare-the-order-with-n-factorial]].

**Where else.** [[grp.sylow.no-simple-below-60]]; [[grp.sylow.sylow-count-factorial]]; [[grp.actions.core-nontrivial-criterion]].

</details>

## Where it lives

The move is [[tech.use-the-smallest-prime-divisor]] in the registry. Places where it is used, or where the plan of the library calls for it:

- **Its three statements.** [[grp.actions.smallest-prime-index]], with both proofs [[grp.actions.smallest-prime-index.proof-index-of-core-divides-p-minus-one-factorial]] and [[grp.actions.smallest-prime-index.proof-orbits-of-h-on-cosets-are-points]]; [[grp.actions.normal-of-smallest-prime-order-is-central]], whose proof [[grp.actions.normal-of-smallest-prime-order-is-central.proof-map-to-the-automorphism-group]] is the move's arithmetic; [[grp.extensions.cyclic-sylow-smallest-prime]], with [[grp.extensions.burnside-normal-complement]] behind it. [[grp.actions.small-primes-missing-from-h]] extends the first to composite index.
- **Index two.** [[grp.cosets.index-two-normal]], the case $p = 2$; [[grp.classification.twice-odd-index-two]] and [[grp.sylow.twice-odd-order]], the case $p = 2$ of the cyclic Sylow statement.
- **Orders with few primes.** [[grp.sylow.order-pq]], through [[grp.sylow.order-pq-structure.proof-smallest-prime-index]]; [[grp.sylow.order-p-times-q-power]], through [[grp.sylow.order-p-times-q-power.proof-smallest-prime-index]]; [[grp.sylow.order-pqr]]; [[grp.sylow.normal-subgroup-toolkit]], which lists it among four ways to produce a normal subgroup.
- **Groups with cyclic Sylow subgroups.** [[grp.extensions.all-sylow-cyclic]] and [[grp.extensions.z-group-is-solvable]], where it starts the induction.
- **Exercises elsewhere that use it.** In the actions cluster [[x.grp.actions.n-factorial.03]], [[x.grp.actions.n-factorial.04]], [[x.grp.actions.n-factorial.09]] and [[x.grp.actions.class-equation.10]]; in cosets [[x.grp.cosets.lagrange.16]] and [[x.grp.cosets.normal-subgroups.19]]; in $p$-groups [[x.grp.pgroups.order-p-squared.10]], [[x.grp.pgroups.order-p-squared.17]], [[x.grp.pgroups.normal-meets-centre.04]], [[x.grp.pgroups.normal-meets-centre.05]], [[x.grp.pgroups.normal-meets-centre.13]], [[x.grp.pgroups.subgroups-of-every-order.10]] and [[x.grp.pgroups.normalisers-grow.05]], where $p$ is the only prime; in Sylow theory [[x.grp.sylow.conjugacy-and-counting.16]] and [[x.grp.sylow.forcing-a-normal-sylow.14]]; in solvable groups [[x.grp.solvable.minimal-normal-and-maximal-subgroups.05]].
- **In this lesson.** Problems 1 to 3; the six worked instances (in [[tech.use-the-smallest-prime-divisor.eg-order-pqr]] counting would do each step as well); Exercises 1, 3(a), 6, 10, 12 and 14, where the move is the route taken; Exercises 4, 7 and 13, where counting Sylow subgroups does the same step at least as easily and the solutions say so; and Exercise 8, where route B uses the move but route A, which avoids it, is the one to take.

## Check record

**State.** This lesson has been written, scripted and attacked twice. The first attacker, given only this file and its script, re-derived every proof and solution before reading it, recomputed the concrete claims, and examined all $25$ units. It raised $22$ objections: $3$ errors, $5$ gaps, $5$ unclear passages and $9$ nits, all checked by the writer, found right and fixed. The second attacker examined all $25$ units again. It re-derived the mathematics of the six worked instances, the false statement on abelian Sylow subgroups, and Exercises 2, 3, 4, 5, 7, 8, 10, 12 and 13, with the tags of 4, 7 and 13; it read the units whose only change in round 1 was the check attribute (eg-index-two, eg-cyclic-sylow-complement, the other two false statements, and Exercises 1, 6, 9, 11, 14, 15 and 16), re-deriving some of their claims by hand and relying on the script for the rest. So every unit is marked `attacked`. The second attack raised $8$ objections, $1$ unclear passage and $7$ nits, numbered 23 to 30 below. All $8$ were checked by the writer, by computation where possible, and found right; all are fixed. That makes $30$ objections in all, none open, and no unit is disputed. The text changed in round 2 has not been attacked. Nothing here has been read by a mathematician.

**Script.** `checks/use-the-smallest-prime-divisor.py` runs in a few seconds and prints one line for each unit it checks. It builds every group it needs by hand, as permutation groups or as sets of pairs with the product $(a, b)(c, d) = (a + t^b c, b + d)$, and finds subgroups by closing up sets of one or two generators. It does not use the theorems of the lesson: normality, centres, Sylow counts and normal complements are computed from the multiplication.

**Units marked `script`.** Every concrete claim in the unit is asserted. One rule decides what counts as a concrete claim, and it is applied to every unit. A concrete claim is a claim about named, finite objects: an order, a count, a list of subgroups, a witness, a gcd, the arithmetic of a Sylow count. A general statement that a unit proves by argument, such as "every group of order $pqr$ has a normal subgroup of order $qr$" in a worked instance, or "every group of order $105$ has ..." in the statement of Exercise 7 or 15, is not one: it is checked by the attack, and the script checks its instances. But when the *answer* of an exercise is a verdict about every group of some order (Exercises 1, 3 and 4), that verdict is what the exercise asks for, and the exercise is marked `script` only if a written unit it cites lists the groups of that order and the script checks the verdict in each of them. Exercise 4 meets this, through [[grp.classification.order-12]]; Exercises 1 and 3 do not, and are `attacked` only. Where a unit says "the groups of order $n$ are ...", the list comes from a written classification unit cited there and its completeness is not checked by the script; where no such unit is written (orders $20$, $30$, $105$), the lesson names groups without claiming the list is complete.

- [[tech.use-the-smallest-prime-divisor.eg-index-two]]: the subgroups of index $2$ of $S_4$, $D_4$, $D_6$, $Q_8$ and $A_4$, counted ($1$, $3$, $3$, $3$, $0$) and tested for normality; the named subgroups of $D_4$, $D_6$ and $Q_8$.
- [[tech.use-the-smallest-prime-divisor.eg-index-p]]: the five gcds of the table, the witnesses in $S_4 \times C_2$ and $F_{20}$, and the conclusions of the last two rows: the core of $D_4 \times C_2$ in $S_4 \times C_2$ has order $8$, so $G/N$ has order $6$, and each subgroup of order $4$ of $F_{20}$ has trivial core.
- [[tech.use-the-smallest-prime-divisor.eg-order-pqr]]: in $C_{30}$, $D_{15}$, $C_3 \times D_5$, $C_5 \times S_3$, $C_{105}$ and $C_5 \times F_{21}$, the subgroup of order $r$ is unique and normal and a normal subgroup of order $qr$ exists; $C_5 \times F_{21}$ has $7$ subgroups of order $3$; for primes $u < v$ up to $31$, $1$ is the only divisor of $u$ that is $1 \bmod v$; the counting detour to Problem 1 ($n_7 \in \lbrace 1, 15 \rbrace$, $n_5 \in \lbrace 1, 21 \rbrace$, $174 > 105$, $105/35 = 3$), and in $C_{105}$ and $C_5 \times F_{21}$ one subgroup each of orders $5$ and $7$, whose product has order $35$ (and is cyclic) and normalises the subgroup of order $7$; in a group of order $35$ the counts of subgroups of orders $5$ and $7$ are forced to be $1$.
- [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]]: $|\operatorname{Aut}(C_{p^a})| = \varphi(p^a) = p^{a-1}(p-1)$ for $p^a \le 49$; the cyclic Sylow $2$-subgroups and the unique normal subgroup of odd order $3$ or $5$ in $C_{12}$, $\mathrm{Dic}_3$, $C_{20}$, $\mathrm{Dic}_5$ and $F_{20}$; $N_G(P) = C_G(P) = P$ in $F_{20}$.
- The three false statements: their witnesses, that the four subgroups of order $3$ of $A_4$ are all conjugate, the cores in $D_4$ and $A_4$, the gcds named under "the step that breaks", the orders of the images in $\operatorname{Aut}(N)$ and of $N_G(P)/C_G(P)$, that every subgroup of $Q_8$ is normal, and the list $4, 8, 9$ of orders below $12$ divisible by the square of their smallest prime.
- Exercise 2: the five subgroups of order $4$ of $F_{20}$, none normal, each fixing exactly one point of $\mathbb{Z}/5$, the five points all different.
- Exercise 4, whose verdict covers the five groups of order $12$ listed in [[grp.classification.order-12]]: among $C_{12}$, $\mathrm{Dic}_3$, $A_4$, $C_6 \times C_2$ and $D_6$, exactly the first two have an element of order $4$, and all but $A_4$ have a normal subgroup of order $3$; the arithmetic of the third route ($n_3 \in \lbrace 1, 4 \rbrace$, $8 + 4 = 12$, $|\operatorname{Aut}(C_4)| = 2$), with $A_4$ as the case $n_3 = 4$.
- Exercises 6 and 7: the claims about $F_{21}$ and $C_5 \times F_{21}$ in the solutions, the Sylow arithmetic and the count $174$; in $C_{105}$ and $C_5 \times F_{21}$ a normal subgroup of order $35$ and a unique subgroup of order $7$; the counts that would replace lines F and A.
- Exercise 15: the arithmetic, and that $C_{45}$ and $C_3 \times C_{15}$ are abelian with one subgroup of order $5$.

The three opening problems, "The move" and the comparisons under "Near techniques" are not units; their concrete claims are asserted as well: in $\mathrm{Dic}_3$, the normal subgroup of order $3$ and the normal subgroup of order $6$ and index $2$ that use 3 produces; the unique subgroup of order $35$ in $C_{105}$ and $C_5 \times F_{21}$; $\gcd(1001, 6) = 1$; the odd-order elements forming a normal subgroup of index $2$ in eleven groups of order $2m$ with $m$ odd; the central and non-central normal subgroups of $C_{105}$ and $C_5 \times F_{21}$; the core $V_4$ of $D_4$ in $S_4$.

**Units marked `attacked` only, with what the script checks of them.** Each makes a claim for every group of some order, or for a family, that the script cannot check in full, or (Exercise 14) is not checked.

- [[tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient]], a claim for every odd prime $q$: for $q = 3, 5, 7$, the normal subgroups of order $2$ of $C_{2q}$ (one) and of $D_q$ (none, among $q$ subgroups of order $2$); the $S_3$ contrast.
- Exercise 1, a claim about every group of orders $27$, $33$ and $75$: the smallest primes; the witnesses in $S_3$ and $S_4 \times C_2$, including the conjugation named; that the subgroups of index $3$ are normal in two groups of order $27$. No group of order $33$ or $75$ is built.
- Exercise 3, whose verdict in (a) is a claim about every group of order $63$: $|\operatorname{Aut}(C_3)| = 2$, the gcds, and the witness in $D_{15}$ for (b). As a sample, the script checks that every normal subgroup of order $3$ is central in $C_{63}$, $C_3 \times C_{21}$, $C_3 \times F_{21}$ and $\mathbb{Z}/7 \rtimes_2 \mathbb{Z}/9$. These are the four groups of order $63$, but the unit does not state that list, no classification unit for order $63$ is written to cite, and the script does not check that the list is complete; the verdict in (a) rests on the argument.
- [[tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable]]: in $F_{21} \times F_{55}$, the elements of order prime to $3$, to $15$, and dividing $11$ form normal subgroups of orders $385$, $77$ and $11$, which are exactly the elements of order dividing $385$, $77$ and $11$; the first has a centre of order $7$ and is not abelian, the second is abelian; not the general induction.
- Exercise 5: in $C_5 \times F_{21}$, $F_{55}$, $C_{15}$, $C_5 \times C_{15}$ and $\mathbb{Z}/25 \rtimes_6 \mathbb{Z}/5$ every normal subgroup of order $5$ is central; the $D_5$ contrast.
- Exercise 8: the arithmetic ($n_{17} = 1$, $\gcd(255, 16) = 1$, $n_5 = 1$ in order $85$, $\varphi(85) = 64$); the uniqueness of the group rests on the theorems cited.
- Exercise 9: in $F_{21}$, $F_{55}$, $C_5 \times F_{21}$, $\mathbb{Z}/9 \rtimes_4 \mathbb{Z}/3$, $\mathbb{Z}/19 \rtimes_7 \mathbb{Z}/3$ and $\mathbb{Z}/13 \rtimes_3 \mathbb{Z}/3$, no element other than $e$ is conjugate to its inverse.
- Exercise 10: in $F_{21}$, $\mathbb{Z}/9 \rtimes_4 \mathbb{Z}/3$, $C_9 \times C_3$, $C_3 \times F_{21}$ and $C_5 \times F_{21}$, groups of odd order, every subgroup of index $3$ is normal, and for every subgroup $K$ (among those generated by two elements) not inside it, $|HK| = |H||K|/|H \cap K| = |G|$, $[K : K \cap H] = 3$ and $K \cap H \trianglelefteq K$.
- Exercise 11: in $S_3$, $D_5$, $D_6$, $F_{21}$, $\mathrm{Dic}_3$ and $C_3 \times S_3$, $D_6$ and $\mathrm{Dic}_3$ each have a normal subgroup of order $2$, their centre, and it lies in each of their three Sylow $2$-subgroups; in the other four groups there is no normal subgroup of order $p$ to test.
- Exercise 12: eight groups of order $210$ ($C_{210}$, $D_{105}$, $S_3 \times C_{35}$, $C_3 \times D_{35}$, $C_5 \times D_{21}$, $C_7 \times D_{15}$, $F_{21} \times C_{10}$, $C_5 \times F_{42}$ with $F_{42} = \mathbb{Z}/7 \rtimes_3 \mathbb{Z}/6$) have normal subgroups of orders $105$ and $35$, and one subgroup of order $5$ and one of order $7$; the allowed values of $n_5$ and $n_7$, and the count $174 < 210$.
- Exercise 13: the table's arithmetic, the Sylow count $n_q = 1$ for each pair, and that each $\mathbb{Z}/q \rtimes_t \mathbb{Z}/p$ listed is a non-abelian group of order $n$; that the other orders have only the cyclic group rests on the argument.
- Exercise 16: the possible values of $n_3$ and $36 \nmid 24$.
- Exercise 14: not checked.

**Dependence on unwritten units.** A search for unit markers under `lessons/groups/` finds $14$ of the units this lesson cites not yet written. They fall in three groups.

- *Burnside's normal complement theorem*, [[grp.extensions.burnside-normal-complement]], which the plan of the extensions cluster proves by the transfer, with [[grp.extensions.cyclic-sylow-smallest-prime]] resting on it. Use 3 of the move, the worked instance [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]] and everything that cites it ([[tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable]], the first half of Exercise 12, route B of Exercise 8), the first proof of Problem 3 and the first proof of Exercise 4 rest on it. Problem 3 and Exercise 4 have other proofs that avoid it, through the written [[grp.permutations.order-twice-odd]] and, for Exercise 4, by counting; so does Exercise 12, through the sign for its first half and Exercise 7 for its second; Exercise 8 has route A.
- *Standard results used as warrants*, planned and not yet written. The places were found by searching the lesson for $\operatorname{Aut}$, "Cauchy", $N_G(P)/C_G(P)$ and "index $2$". [[grp.actions.cauchy]]: Problem 3, the worked instance on order $pqr$, Exercises 4 (second proof), 6 (step 1), 12 (the route without Burnside's theorem, which needs an element of order $2$), 13 and 14, and the existence of the subgroups in line F of Exercise 7, which Sylow's existence theorem would also give. [[grp.homs.n-over-c]], the embedding of $N_G(H)/C_G(H)$ in $\operatorname{Aut}(H)$, and [[grp.homs.aut-of-cyclic]], the order of the automorphism group of a cyclic group: Problems 2 and 3, uses 2 and 3 of the move, "The cue" (its last point), the worked instances [[tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient]] and [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]], the false statements on normal subgroups of order $p^2$ and on abelian Sylow subgroups, "Near techniques" (the orders $2$, $4$, $6$ of $\operatorname{Aut}(N)$), Exercises 3, 4 (first proof and third route, through $|\operatorname{Aut}(C_4)| = 2$), 5, 8, 13 ($|\operatorname{Aut}(C_q)| = q - 1$) and 14 (the closing remark). [[grp.cosets.index-two-normal]]: the worked instance on index two, "The cue", Exercise 4 (second proof, where a subgroup of index $2$ in $E$ is normal in $E$; it is cited there) and Exercise 14; [[grp.sylow.order-pqr]], which [[tech.use-the-smallest-prime-divisor.eg-order-pqr]] takes as known for its first step. Exercise 7 proves the case of order $105$ with no help from it, and that case is all Exercise 12 needs.
- *Units only pointed to*, in "Serves", "Where else" or "Where it lives", which no argument here depends on: [[grp.extensions.all-sylow-cyclic]], [[grp.extensions.z-group-is-solvable]], [[grp.extensions.false-smallest-prime-abelian-sylow]], [[grp.sylow.twice-odd-order]], [[grp.classification.twice-odd-index-two]], [[grp.sylow.no-simple-below-60]] and [[grp.nilpotent.fitting-self-centralising]].

**Objections of the first attack, 5 December 2026, and what was done.** Severity as the attacker gave it. Every objection was checked by the writer before acting; all were found right.

1. *The move, "What it gives"* (not a unit). Error: the text said the move gives nothing about existence, but use 3 produces a $p$-complement $K$ and, since $G/K$ is cyclic of order $p^a$, a normal subgroup of index $p$ (in $\mathrm{Dic}_3$, of order $6$). Fixed: the paragraph now says uses 1 and 2 give no existence, and use 3 does under the hypothesis that $P$ is cyclic, with the $\mathrm{Dic}_3$ example; the script asserts it.
2. *Three problems first, the shared answer* (not a unit). Unclear: "the order of the group acted on" should be the order of the acting group. Fixed as proposed.
3. *Three problems first, Problem 2* (not a unit). Unclear: the source was given as [[grp.homs.n-over-c]], the tool, so that the three problems seemed to come from three clusters. Fixed: the source is now [[x.grp.cosets.normal-subgroups.19]], the same statement as an exercise of the cosets cluster, noted as a case of [[grp.actions.normal-of-smallest-prime-order-is-central]]. The three problems now come from the actions, cosets and extensions clusters.
4. *The move, use 3* (not a unit). Nit: no reason for "prime to $p$", and "trivial" needs "divides $|G|$". Fixed: both clauses added.
5. [[tech.use-the-smallest-prime-divisor.eg-order-pqr]]. Gap: each of the three steps is to a Sylow subgroup for the larger prime in a group of order a product of two primes, where counting gives $n = 1$ as fast. Checked and right. Fixed: a closing paragraph says so, with the three counts, and says the move is needed where the subgroup is not a Sylow subgroup (Problem 1); the script asserts the counting arithmetic for all pairs of primes up to $31$.
6. [[x.tech.use-the-smallest-prime-divisor.07]]. Error: "the proof needs ... the smallest prime to finish" is false, since lines F and A can be done by counting. Fixed: the opening of the solution now says the finishing steps can be done by either, with the counts, and **Techniques** says lines F and A could equally be tagged [[tech.narrow-the-sylow-count]]; the script asserts the counts.
7. [[x.tech.use-the-smallest-prime-divisor.13]]. Gap: the normality of $Q$ follows from counting as fast as from the move. Fixed: the solution says either works and that the action on $Q$ is what decides; both techniques are tagged for that step; the script asserts $n_q = 1$ for each pair.
8. [[x.tech.use-the-smallest-prime-divisor.04]]. Gap: the most elementary route, counting with $n_3 \in \lbrace 1, 4 \rbrace$, is missing. Checked: if $n_3 = 4$ the four remaining elements form a unique, normal $P \cong C_4$, a subgroup of order $3$ acts on it as the identity because $|\operatorname{Aut}(C_4)| = 2$, and $G$ is abelian, a contradiction. Fixed: added as a third proof, with the opening saying it is at least as easy; its techniques are tagged; the script asserts its arithmetic.
9. [[x.tech.use-the-smallest-prime-divisor.12]]. Error: "$n_7$ may be $1$ or $15$" read as if those values occur; in every group of order $210$, $n_5 = n_7 = 1$. Checked: the Sylow subgroups of $L$ are unique in $L$ and so normal in $G$; the script finds one subgroup of order $5$ and one of order $7$ in all eight groups. Fixed: the text now says Sylow's theorems *allow* these values, that counting elements does not exclude them ($174 < 210$), and that they never occur, with a closing remark proving $n_5 = n_7 = 1$. This record now says "the allowed values".
10. [[x.tech.use-the-smallest-prime-divisor.12]] and this record. Nit: the second half needs only Exercise 7, since $|K| = 105$, which removes its dependence on Burnside's theorem and on [[grp.sylow.order-pqr]]. Fixed: the alternative now cites Exercise 7, and the dependence paragraph above is corrected. Exercise 7 still uses Cauchy's theorem or Sylow existence in line F, which is said there.
11. [[x.tech.use-the-smallest-prime-divisor.08]]. Unclear: route A uses more than Sylow's theorems; route B's $G = K \times P$ needs $P \trianglelefteq G$. Fixed: "the first route avoids Burnside's theorem", and a clause shows $P$ normal.
12. [[x.tech.use-the-smallest-prime-divisor.05]]. Unclear: "the search fails for even order" was backwards. Fixed: "for even order such a group exists".
13. [[tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable]]. Gap: the uniqueness of $K_i$ in $K_{i-1}$ was asserted without proof. Fixed: the coprime-image argument is given, and the normality in $G$ is now an induction on $i$; the script asserts that each $K_i$ is exactly the set of elements of order dividing $|K_i|$ in the instance.
14. [[tech.use-the-smallest-prime-divisor.false-abelian-sylow-complement]]. Unclear: two garbled phrases. Fixed: "why it is tempting" now contrasts $N_G(P) = C_G(P)$ with $P \le C_G(P)$, and "the step that breaks" says the order of $N_G(P)/C_G(P)$ must be $1$, which follows when no prime factor of $|\operatorname{Aut}(P)|$ other than $p$ divides $|G|$.
15. [[x.tech.use-the-smallest-prime-divisor.10]]. Nit: the statement repeated the cue word for word. Fixed: the statement now reads "$|G|$ odd and $[G : H] = 3$", so the reader must see that $3$ is the smallest prime; the solution is rewritten for $p = 3$ and the script checks it in five groups of odd order.
16. [[x.tech.use-the-smallest-prime-divisor.10]], second way. Nit: the second way used $[K : K \cap H] = p$, which had been derived from the normality of $H$. Fixed differently from the proposal, whose product formula still used $HK = G$: the second way now counts the set $HK$, getting $[K : K \cap H] \le 3$, then $= 3$ because it is odd and greater than $1$, then $HK = G$, and applies the move in $K$, without the normality of $H$.
17. [[x.tech.use-the-smallest-prime-divisor.02]]. Nit: counting shows $5$ allowed, not possible. Fixed: "allowed".
18. [[tech.use-the-smallest-prime-divisor.eg-index-p]]. Nit: the table header used $p$ for a prime that is not always the smallest. Fixed: the header and the sentence above it use $\ell$.
19. [[tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient]]. Nit: additive $\langle q \rangle$, and an uncited classification. Fixed: $\langle x^q \rangle$ for a generator $x$, and [[grp.classification.order-2p]] cited.
20. This record, dependence on unwritten units. Gap: several more unwritten units are leaned on. Checked by a search for unit markers, which found $14$, more than the attacker listed. Fixed: the paragraph above lists them all, sorted into those used as warrants and those only pointed to.
21. This record, units marked `script`. Nit: the conjugacy of the subgroups of order $3$ of $A_4$ was not asserted, and Exercise 3 rests on an uncited list of the groups of order $63$. Fixed: the script now asserts the conjugacy; the record for Exercise 3 now says the four groups are a sample, that the verdict rests on the argument, and that the list is not cited or checked for completeness.
22. Choose the technique, overall. Nit: the move solves $10$ of $16$ exercises, and in $3$ of them counting does as well, which the solutions did not say. Fixed through objections 6 to 8: Exercises 4, 7 and 13 now show the choice and tag both techniques. The balance is now $7$ exercises where the move is the route taken (1, 3, 6, 8, 10, 12, 14), $3$ where either works (4, 7, 13), and $6$ where it is not used (2, 5, 9, 11, 15, 16), which is about half; "Where it lives" lists them that way. No exercise was replaced. (Superseded in round 2 by objection 26: Exercise 8 is now counted with 4, 7 and 13, and the balance is $6$, $4$, $6$.)

**Units whose text changed after the first attack:** [[tech.use-the-smallest-prime-divisor.eg-index-p]], [[tech.use-the-smallest-prime-divisor.eg-central-and-cyclic-quotient]], [[tech.use-the-smallest-prime-divisor.eg-order-pqr]], [[tech.use-the-smallest-prime-divisor.eg-all-sylow-cyclic-solvable]], [[tech.use-the-smallest-prime-divisor.false-abelian-sylow-complement]], and Exercises 2, 4, 5, 7, 8, 10, 12 and 13; also "The move" and Problem 2's source, which are not units.

**Objections of the second attack, 5 December 2026, and what was done.** Severity as the attacker gave it. Every objection was checked by the writer before acting, by computation where possible; all were found right.

23. [[tech.use-the-smallest-prime-divisor.eg-order-pqr]], and "Near techniques" (not a unit). Unclear: the text said the move "is needed" for the subgroup of order $35$ in a group of order $105$, and "Near techniques" said counting cannot reach it; but counting with the normaliser bound proves $n_5 = n_7 = 1$, and then a subgroup of order $35$ is unique. Checked by hand ($n_7 = 15$ forces $n_5 = 1$, so $P_5 P_7$, of order $35$, normalises $P_7$ and $n_7 \le 3$; and symmetrically) and by the script. Fixed: the unit now says the move is the short route there and gives the counting detour in full; "Near techniques" says counting answers by a detour and the move in one step. The script asserts the detour's arithmetic, and in $C_{105}$ and $C_5 \times F_{21}$ that the product of the subgroups of orders $5$ and $7$ is cyclic of order $35$ and normalises the one of order $7$.
24. [[tech.use-the-smallest-prime-divisor.eg-order-pqr]]. Nit: "the four groups" of order $30$ and "the two groups" of order $105$ claimed complete lists with no classification cited, and none is written. Checked: no classification unit for order $30$ or $105$ has been written. Fixed: the unit now says "for instance, among the groups of order $30$, in ..." without claiming completeness. The same was done in [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]] for order $20$ ("three groups of order $20$"), and its list for order $12$ now cites the written [[grp.classification.order-12]]; this record no longer says "both groups of order $105$".
25. [[x.tech.use-the-smallest-prime-divisor.03]]. Nit: marked `script` though its verdict (a) is about every group of order $63$ and checked only on a sample, while Exercise 1, of the same kind, was `attacked` only. Fixed: one rule, stated under "Units marked `script`" above and applied to every unit. Exercise 3 is now `attacked` only. Exercise 4 keeps `script`, since its verdict covers the groups of order $12$ of the written [[grp.classification.order-12]], all five of which the script checks. Exercises 7 and 15 keep `script`: their statements prove a general fact, but their answers (an order of lines, a missing step) rest on concrete claims, all asserted.
26. [[x.tech.use-the-smallest-prime-divisor.08]], with objection 22 and "Where it lives". Nit: route A, which avoids the move and Burnside's theorem, comes first and is the more elementary, yet Exercise 8 was counted among the exercises where the move is the route taken, and the solution did not say which route to prefer. Fixed: the opening now says route A is the one to take and route B shows the move at work; "Where it lives" lists Exercise 8 separately. The balance is now $6$ exercises where the move is the route taken (1, 3, 6, 10, 12, 14), $4$ where another route is at least as good (4, 7, 8, 13), and $6$ where it is not used (2, 5, 9, 11, 15, 16).
27. [[x.tech.use-the-smallest-prime-divisor.02]]. Nit: the tag [[tech.search-the-small-groups-first]] does not fit, since $F_{20}$ is not one of the registry's small groups and is built as affine maps, which is the registry move of [[tech.realise-inside-a-concrete-group]]. Checked against the registry. Fixed: Exercise 2 is now tagged [[tech.realise-inside-a-concrete-group]]. For Exercise 3(b), named as a weaker case, the tag is kept: the witness $D_{15}$ is found by trying the dihedral family, of which $S_3 = D_3$ and $D_4$ in the registry's list are the first members, and no concrete model is built for it.
28. [[x.tech.use-the-smallest-prime-divisor.12]]. Nit: two moves untagged, the coprime squeeze that makes $L$ the only subgroup of $K$ of order $35$, and the Sylow count in the remark. Checked against the registry. Fixed: [[tech.squeeze-by-coprime-divisibility]] and [[tech.narrow-the-sylow-count]] added to **Techniques**.
29. This record, dependence on unwritten units. Nit: the list of $14$ unwritten units is right, but the places that lean on them were incomplete (Exercise 4 on [[grp.homs.n-over-c]], [[grp.homs.aut-of-cyclic]] and [[grp.cosets.index-two-normal]]; Exercise 13 and the worked instance on central subgroups on $|\operatorname{Aut}(C_n)|$; Exercise 12 on Cauchy's theorem). Checked: the $14$ were recomputed, and the lesson was searched for every use, which found more than the attacker listed (the false statements on normal subgroups of order $p^2$ and on abelian Sylow subgroups, "The cue", "Near techniques", Exercise 14's closing remark, Exercise 6's step 1). Fixed: the list of standard results above now names every place, and Exercise 4's second proof cites [[grp.cosets.index-two-normal]] at the step.
30. [[tech.use-the-smallest-prime-divisor.eg-index-p]]. Nit: the table's conclusions "$G/N$ may have order $6$" and "$G/N$ may be all of $G$" were not asserted. Checked by computation: the core of $D_4 \times C_2$ in $S_4 \times C_2$ has order $8$, and each subgroup of order $4$ of $F_{20}$ has trivial core. Fixed: the script asserts both.

**Units whose text changed after the second attack:** [[tech.use-the-smallest-prime-divisor.eg-order-pqr]], [[tech.use-the-smallest-prime-divisor.eg-cyclic-sylow-complement]], and Exercises 2, 4, 8 and 12; the check attribute of Exercise 3; also "Near techniques" and "Where it lives", which are not units.
