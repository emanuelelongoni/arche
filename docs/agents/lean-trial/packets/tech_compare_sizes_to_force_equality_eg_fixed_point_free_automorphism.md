ENTRY tech.compare-sizes-to-force-equality.eg-fixed-point-free-automorphism
Kind: example

TEXT OF THE ENTRY 
**Automorphisms that fix only the identity.** *Serves* [[grp.homs.fixed-point-free-automorphism]].

Let $G$ be a finite group and $f$ an automorphism of $G$ with $f(a) = a$ only for $a = e$. *Then every element of $G$ is $a^{-1} f(a)$ for exactly one $a \in G$. If also $f f = \mathrm{id}_G$, then $f(g) = g^{-1}$ for every $g$, and $G$ is abelian.*

The map $\varphi(a) = a^{-1} f(a)$ is not a homomorphism in general, so "trivial kernel" is not available; injectivity has to be checked by hand. If $a^{-1} f(a) = b^{-1} f(b)$, then $b a^{-1} = f(b) f(a)^{-1} = f(b a^{-1})$, so $b a^{-1}$ is fixed by $f$, and $b a^{-1} = e$. So $\varphi$ is injective from $G$ to $G$, and $G$ is finite, so $\varphi$ is onto.

For the second statement, write $g = a^{-1} f(a)$. Then $f(g) = f(a)^{-1} f(f(a)) = f(a)^{-1} a = g^{-1}$. So $f$ is inversion, and inversion is a homomorphism only in an abelian group: $(xy)^{-1} = x^{-1} y^{-1}$ for all $x, y$ gives $y^{-1} x^{-1} = x^{-1} y^{-1}$, so any two inverses commute, and every element is an inverse.

The move is disguised twice: the map is not a homomorphism, and the conclusion ("every element has the form …") does not mention a map at all. For infinite groups the first statement fails: on $\mathbb{Z}$ with $f(a) = -a$ the values of $-a + f(a) = -2a$ are the even integers ([[grp.homs.false-fixed-point-free-infinite]]). An instance in a finite group is in [[grp.homs.eg-fixed-point-free]].


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.homs.fixed-point-free-automorphism] : **Theorem (automorphisms that fix only the identity).** Let $G$ be a finite group and $f$ an automorphism of $G$ such that $f(a) = a$ only for $a = e$.

1. The map $\varphi \colon G \to G$, $\varphi(a) = a^{-1} f(a)$, is a bijection. So every element of $G$ can be written as $a^{-1} f(a)$, for exactly one $a \in G$.
2. If moreover $f f = \mathrm{id}_G$, then $f(x) = x^{-1}$ for every $x \in G$, the group $G$ is abelian, and $|G|$ is odd.

Part 1 uses that $G$ is finite to pass from injective to bijective. Part 2 uses part 1, and the hypothesis $ff = \mathrm{id}_G$ in its first line.

[grp.homs.false-fixed-point-free-infinite] : **False: "part 1 of the theorem on automorphisms fixing only $e$ holds for infinite groups"** (the hypothesis "finite", dropped).

*Why it is tempting.* The proof that $a \mapsto a^{-1} f(a)$ is injective never uses finiteness.

[grp.homs.eg-fixed-point-free] : **Example (automorphisms fixing only $e$).** In $V_4 = \lbrace e, a, b, c \rbrace$, the automorphism $f$ with $a \mapsto b \mapsto c \mapsto a$ fixes only $e$. The values of $x^{-1} f(x)$ are $e \mapsto e$, $a \mapsto ab = c$, $b \mapsto bc = a$, $c \mapsto ca = b$: each element of $V_4$ once, as part 1 of [[grp.homs.fixed-point-free-automorphism]] says. Here $ff \ne \mathrm{id}$ ($f$ has order $3$), and part 2 does not apply. In $C_5$, written additively, inversion $x \mapsto -x$ fixes only $0$ and is its own inverse, and part 2 holds: $C_5$ is abelian of odd order.
