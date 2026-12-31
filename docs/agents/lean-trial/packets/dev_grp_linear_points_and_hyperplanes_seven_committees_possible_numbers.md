ENTRY library/drills/dev.grp.linear.points-and-hyperplanes.seven-committees.yaml#dev.grp.linear.points-and-hyperplanes.seven-committees/possible-numbers
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: dev.grp.linear.points-and-hyperplanes.seven-committees/possible-numbers
form: choice
many: true
question: Which of these numbers can be the number of points that a renaming keeps?
options:
- $0$
- $1$
- $2$
- $3$
- $5$
answer:
- 0
- 1
- 3
notes:
- For example $1 \to 2 \to 4 \to 3 \to 6 \to 7 \to 5 \to 1$.
- For example the one with $1 \to 2 \to 4 \to 1$, which keeps only $7$.
- With two points the third on their line stays, too.
- For example the one that exchanges $4$ with $5$ and $6$ with $7$.
- Five points and $0$ would be six vectors, and no subspace has six.
explanation: The points that stay, together with $0$, form a subspace. So there are $0$, $1$, $3$ or $7$. The last
  happens only for the identity.
