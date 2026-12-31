ENTRY x.grp.free.words-and-relations.15.solution
Kind: solution

It solves the exercise x.grp.free.words-and-relations.15:

Let $G$ be a group. For $a \in G$ let $\lambda_a(x) = ax$ and $\rho_a(x) = xa$, maps from $G$ to $G$.

(a) Prove that $\lambda_a \circ \lambda_b = \lambda_{ab}$, that $\rho_a \circ \rho_b = \rho_{ba}$, and that $\lambda_a \circ \rho_b = \rho_b \circ \lambda_a$ for all $a, b \in G$.
(b) Let $\varphi \colon G \to G$ be any map with $\varphi \circ \rho_b = \rho_b \circ \varphi$ for every $b \in G$. Prove that $\varphi = \lambda_c$ for $c = \varphi(e)$.

TEXT OF THE ENTRY 
(a) For $x \in G$: $\lambda_a(\lambda_b(x)) = a(bx) = (ab)x = \lambda_{ab}(x)$; $\rho_a(\rho_b(x)) = (xb)a = x(ba) = \rho_{ba}(x)$; and $\lambda_a(\rho_b(x)) = a(xb) = (ax)b = \rho_b(\lambda_a(x))$. Each uses associativity once.

(b) For $x \in G$, $x = ex = \rho_x(e)$. So $\varphi(x) = \varphi(\rho_x(e)) = \rho_x(\varphi(e)) = \varphi(e)\, x = \lambda_c(x)$. $\blacksquare$

In the table of $G$, the $\lambda_a$ are the rows and the $\rho_b$ are the columns. Part (a) says the rows compose like the elements that label them, which is the forward direction of [[grp.free.rows-closed-test]], and that rows and columns commute. Part (b) says the rows are exactly the maps that commute with every column.


BACKGROUND, entries that the text cites (not to be formalised, shortened)

[grp.free.rows-closed-test] : **Theorem (the rows test).** Let $M$ be a set with a binary operation and a two-sided identity $e$. For $a \in M$ let $\lambda_a \colon M \to M$ be the map $x \mapsto ax$; in the table of the operation, $\lambda_a$ is the row of $a$. The operation is associative if and only if, for all $a, b \in M$, the composite $\lambda_a \circ \lambda_b$ equals $\lambda_c$ for some $c \in M$. When this holds, $c = ab$.

Combined with the previous theorem: when $T$ generates $M$, it is enough that $\lambda_x \circ \lambda_s$ is a row for every $x \in M$ and every $s \in T$, since that says $x(sy) = (xs)y$ for all $y$.
