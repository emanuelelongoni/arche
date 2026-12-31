ENTRY library/drills/top.coverings.covering.yaml#top.coverings.covering/section
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: top.coverings.covering/section
form: fault
question: Someone shows that every surjective covering $p$ of $X$ by $E$ has a continuous map $s$ from $X$ to $E$
  with $p(s(x)) = x$ for all $x$. Which is the first line that does not follow?
lines:
- Every point lies in an evenly covered open set $U$.
- Over $U$ there is a sheet $V$, and the inverse of $p$ on $V$ is continuous from $U$ to $E$.
- Choose such a sheet for every $U$. The maps on the different sets $U$ together give a map $s$ on $X$.
answer: 2
explanation: On two sets that overlap, the chosen sheets may disagree. For $z \mapsto z^2$ on the circle no choice
  of sheets fits together everywhere, for the square root comes back with the other sign.
