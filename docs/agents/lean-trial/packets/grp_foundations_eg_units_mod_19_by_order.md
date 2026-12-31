ENTRY grp.foundations.eg-units-mod-19-by-order
Kind: example

TEXT OF THE ENTRY 
**Example (the units mod $19$, sorted by order).** The powers of $2$ mod $19$, for $k = 1, 2, \dots, 18$, are

$$2,\ 4,\ 8,\ 16,\ 13,\ 7,\ 14,\ 9,\ 18,\ 17,\ 15,\ 11,\ 3,\ 6,\ 12,\ 5,\ 10,\ 1 .$$

These are the eighteen non-zero residues, each once, so the unit group $(\mathbb{Z}/19)^\times$, of order $\varphi(19) = 18$, is cyclic with generator $g = 2$. The two theorems on cyclic groups now sort it without computing a single further order.

- *Generators* ([[grp.foundations.generators-of-cyclic]]): the $2^k$ with $0 \le k \le 17$ and $\gcd(k, 18) = 1$, that is $k = 1, 5, 7, 11, 13, 17$, giving $2, 13, 14, 15, 3, 10$. There are $\varphi(18) = 6$.
- *Elements of each order* ([[grp.foundations.elements-of-order-d-in-cyclic]]): the divisors of $18$ are $1, 2, 3, 6, 9, 18$, and the elements of order $d$ are the $2^{r \cdot 18/d}$ with $0 \le r \le d - 1$ and $\gcd(r, d) = 1$.

| order $d$ | exponents $k$ | elements $2^k$ mod $19$ | $\varphi(d)$ |
|---|---|---|---|
| $1$ | $0$ | $1$ | $1$ |
| $2$ | $9$ | $18$ | $1$ |
| $3$ | $6,\ 12$ | $7,\ 11$ | $2$ |
| $6$ | $3,\ 15$ | $8,\ 12$ | $2$ |
| $9$ | $2,\ 4,\ 8,\ 10,\ 14,\ 16$ | $4,\ 16,\ 9,\ 17,\ 6,\ 5$ | $6$ |
| $18$ | $1,\ 5,\ 7,\ 11,\ 13,\ 17$ | $2,\ 13,\ 14,\ 15,\ 3,\ 10$ | $6$ |

The last column adds up to $18$, the totient identity for $n = 18$. The element of order $2$ is $18 \equiv -1$. The elements of order $9$ are the $4^r = 2^{2r}$ with $r = 1, 2, 4, 5, 7, 8$, the generators of $\langle 4 \rangle$, which is the subgroup of order $9$.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.foundations.generators-of-cyclic] : **Theorem (the generators of a cyclic group).** Let $G = \langle g \rangle$ be a cyclic group with generator $g$.

1. *Finite order.* Suppose $g$ has finite order $n$, so that $G$ has $n$ elements. For every integer $k$, the element $g^k$ generates $G$ if and only if $\gcd(k, n) = 1$. The generators of $G$ are the elements $g^k$ with $0 \le k \le n - 1$ and $\gcd(k, n) = 1$; these are pairwise different, so $G$ has exactly $\varphi(n)$ generators. In the language of generating sets: the one-element subsets of $G$ that generate $G$ are exactly the sets $\lbrace g^k \rbrace$ with $0 \le k \le n - 1$ and $\gcd(k, n) = 1$, and there are $\varphi(n)$ of them.
2. *Infinite order.* Suppose $g$ has infinite order. Then $g^k$ generates $G$ if and only if $k = 1$ or $k = -1$. So $G$ has exactly two generators, $g$ and $g^{-1}$, and exactly two one-element generating sets, $\lbrace g \rbrace$ and $

[grp.foundations.elements-of-order-d-in-cyclic] : **Theorem (the elements of each order in a cyclic group).** Let $G = \langle g \rangle$ be cyclic of finite order $n$.

1. The order of every element of $G$ divides $n$.
2. Let $d$ be a divisor of $n$ and let $0 \le k \le n - 1$. Then $|g^k| = d$ if and only if $k = r \cdot (n/d)$ for an integer $r$ with $0 \le r \le d - 1$ and $\gcd(r, d) = 1$.
3. Consequently, for each divisor $d$ of $n$, the group $G$ has exactly $\varphi(d)$ elements of order $d$, and it has no element whose order does not divide $n$. The elements of order $d$ are the generators of $\langle g^{n/d} \rangle$, which is the only subgroup of $G$ of order $d$ ([[grp.foundations.subgroups-of-cyclic]]); so all of them lie in that one subgroup.

Part 2 was set as [[x.grp.foundations.order-of-power.09]]; here it gets two proofs, one through the subgroups of $G$ and one by arithmetic alone. The hypothesis that $G$ is cyclic ca
