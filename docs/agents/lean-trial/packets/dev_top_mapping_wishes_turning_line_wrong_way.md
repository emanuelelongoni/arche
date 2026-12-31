ENTRY library/drills/dev.top.mapping.wishes.turning-line.yaml#dev.top.mapping.wishes.turning-line/wrong-way
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: dev.top.mapping.wishes.turning-line/wrong-way
form: fault
question: Someone proves that two right topologies $\mathcal S$ and $\mathcal T$ on $C(X, Y)$ are equal. Which is
  the first line that does not follow?
lines:
- With the parameters $C(X, Y)$ and the topology $\mathcal T$, the family $f \mapsto f$ is continuous.
- So the evaluation is a film with these parameters.
- Since $\mathcal S$ lets it pass, $f \mapsto f$ is continuous from $C(X, Y)$ with $\mathcal T$ to $C(X, Y)$ with
  $\mathcal S$.
- So each set that is open for $\mathcal T$ is open for $\mathcal S$.
answer: 3
explanation: The direction is wrong. For a continuous map the preimages of open sets of the *target* are open. The
  target has $\mathcal S$, so each open set of $\mathcal S$ is open for $\mathcal T$. Since the roles can be exchanged,
  the result is still true. In such a proof write down the preimage once.
