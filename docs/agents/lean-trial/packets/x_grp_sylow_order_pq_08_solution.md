ENTRY x.grp.sylow.order-pq.08.solution
Kind: solution

It solves the exercise x.grp.sylow.order-pq.08:

Let $G_2 = \langle a, b \mid a^7 = e,\ b^3 = e,\ b a b^{-1} = a^2 \rangle$ and $G_4 = \langle c, d \mid c^7 = e,\ d^3 = e,\ d c d^{-1} = c^4 \rangle$. Both have order $21$, and in each the elements have a unique normal form ($a^i b^j$, respectively $c^i d^j$, with $0 \le i < 7$ and $0 \le j < 3$). The following argument claims to show that $G_2$ and $G_4$ are not isomorphic. Exactly one step is wrong. Which, and why?

> Suppose $f \colon G_2 \to G_4$ is an isomorphism.
> (1) $\langle a \rangle$ is the only subgroup of order $7$ of $G_2$ and $\langle c \rangle$ is the only subgroup of order $7$ of $G_4$, so $f(a) = c^i$ for some $i$ not divisible by $7$.
> (2) $f(b)$ has order $3$, so it lies outside $\langle c \rangle$; by the normal form, $f(b) = c^m d^j$ with $j = 1$ or $j = 2$.
> (3) Applying $f$ to $b a b^{-1} = a^2$ gives $f(b)\, c^i f(b)^{-1} = c^{2i}$.
> (4) Conjugation by $c^m$ fixes $c^i$, and conjugation by $d$ sends $c^i$ to $c^{4i}$; so $f(b)\, c^i f(b)^{-1} = c^{4i}$.
> (5) By (3) and (4), $c^{4i} = c^{2i}$, so $c^{2i} = e$, so $7$ divides $2i$, so $7$ divides $i$.
> (6) This contradicts (1). So there is no isomorphism.

TEXT OF THE ENTRY 
**Answer.** Step (4).

Conjugation by $f(b) = c^m d^j$ is conjugation by $d^j$ followed by conjugation by $c^m$, and conjugation by $d^j$ sends $c^i$ to $c^{4^j i}$ ([[grp.sylow.order-pq-relation]], part 2). So $f(b)\, c^i f(b)^{-1} = c^{4^j i}$. Step (4) is right when $j = 1$ and wrong when $j = 2$: then the result is $c^{16 i} = c^{2i}$, because $16 \equiv 2 \pmod 7$. Step (4) silently took $j = 1$, although step (2) had left both values open.

With $j = 2$, step (3) is satisfied for every $i$ and every $m$, and there is no contradiction. Indeed $f(a) = c$, $f(b) = d^2$ does define an isomorphism: in $G_4$ we have $c^7 = e$, $(d^2)^3 = e$ and $d^2 c\, d^{-2} = c^{16} = c^2$, so the relations of $G_2$ hold; the image contains $c$ and $(d^2)^2 = d$; and both groups have order $21$.

The other steps are correct. (1): an isomorphism carries the only subgroup of order $7$ to the only subgroup of order $7$, and a generator to a generator. (2): elements of $\langle c \rangle$ have order $1$ or $7$. (3): $f$ is a homomorphism. (5): $c$ has order $7$, and $7$ is prime to $2$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.sylow.order-pq-relation] : **Proposition (the relation between the generators).** Let $p < q$ be primes, let $G$ be a group of order $pq$, let $a$ generate its subgroup $Q$ of order $q$, and let $b \in G$ have order $p$. Then:

1. There is exactly one integer $s$ with $1 \le s \le q - 1$ and $b a b^{-1} = a^s$.
2. $b^j a^i b^{-j} = a^{i s^j}$ for all integers $i$ and all integers $j \ge 0$.
3. $s^p \equiv 1 \pmod q$.
4. $G$ is abelian if and only if $s = 1$. So $G$ is not abelian exactly when $s$ has order $p$ modulo $q$.
5. If $b$ is replaced by $b^k$ for an integer $k \ge 1$ with $p \nmid k$, then $s$ is replaced by $s^k$ (reduced modulo $q$). Every element of $\langle b \rangle$ other than $e$ is such a $b^k$, since $b^k$ depends only on $k$ modulo $p$. If $a$ is replaced by another generator of $Q$, then $s$ does not change.
