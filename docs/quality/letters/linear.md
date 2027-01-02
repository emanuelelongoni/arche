# Linear algebra

| What | Write |
|---|---|
| Space, field, vectors, scalars | $V$, $W$ over $K$; $v, w$, plain letters without arrows; $a, b$ or $\lambda$ |
| Linear map, kernel, image | $T : V \to W$, $\ker T$, $\operatorname{im} T$ |
| Matrix, its entries | $A$, $a_{ij}$: first the row, then the column |
| Matrix of a map | The columns are the **images of the basis vectors**, and vectors are columns: $Av$ |
| Another basis | The columns of $P$ are the **new** basis in the old one, and the new matrix is $P^{-1}AP$. If you write $A = PDP^{-1}$, it is the same $P$ |
| Identity matrix, transpose | $I$, `A^{\mathsf T}` |
| Adjoint, dual space | $T^*$ with $\langle Tv, w \rangle = \langle v, T^*w \rangle$; $V^*$. Say which star it is if both occur |
| Inner product, length | $\langle v, w \rangle$, **linear in the first place**; $\lVert v\rVert$; $W^\perp$ |
| Determinant, trace | $\det A$, $\operatorname{tr} A$ |
| Eigenvalue | $\lambda$, then $\mu$. Characteristic polynomial $\chi_A(t) = \det(tI - A)$ |
| Sum of subspaces | $U + W$; $U \oplus W$ only if it is direct |

**Words.** *Table* for a reader who meets matrices for the first time, *matrix* from then on, and never both on one page without the sentence that joins them. *Operator* is a linear map from a space to itself. *Perpendicular* in a picture, *orthogonal* in a theorem.

**In pictures** a quarter turn goes to the left, and the first basis vector points to the right. An arrow begins at the origin unless the text moves it.
