ENTRY library/drills/grp.linear.transvections-generate.yaml#grp.linear.transvections-generate/corner-one
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: grp.linear.transvections-generate/corner-one
form: choice
question: In $\begin{pmatrix} 5 & 7 \\ 2 & 3 \end{pmatrix}$ the corner is to become $1$, by adding a multiple of
  one row to the other. Which move does it in one step?
options:
- add $-2$ times the second row to the first
- divide the first row by $5$
- add $-\frac25$ times the first row to the second
- add $2$ times the second row to the first
notes:
- ''
- This is not a move of this kind. It changes the determinant.
- This clears the entry below the corner. The corner stays $5$.
- Then $9$ stands in the corner.
answer: 0
explanation: $5 - 2 \cdot 2 = 1$. The general formula $\frac{1 - a}{b}$ gives $\frac{1 - 5}{2} = -2$.
