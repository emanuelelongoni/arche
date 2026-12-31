ENTRY library/drills/top.mapping.ascoli.yaml#top.mapping.ascoli/true-sentences
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: top.mapping.ascoli/true-sentences
form: choice
many: true
question: Let $F$ be a set of continuous real functions on a compact space $K$. Which sentences are true?
options:
- If $F$ is compact, it has a common margin at each place.
- If $F$ has a compact closure, $F$ is closed.
- If $F$ is closed and satisfies both conditions, it is compact.
- If $F$ is closed and bounded, it is compact.
notes:
- ''
- Look at the integrals in the table.
- ''
- Think of the sines.
answer:
- 0
- 2
explanation: Compactness of the closure and closedness of the set are two things. Both together say that $F$ is
  compact. Closed and bounded is enough for sets in $\mathbb R^n$ and not for sets of functions.
