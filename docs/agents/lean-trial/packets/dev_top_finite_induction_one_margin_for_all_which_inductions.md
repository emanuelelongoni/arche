ENTRY library/drills/dev.top.finite.induction.one-margin-for-all.yaml#dev.top.finite.induction.one-margin-for-all/which-inductions
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: dev.top.finite.induction.one-margin-for-all/which-inductions
form: choice
many: true
question: $X$ is a compact space, and every point has an open set around it with the property. For which properties
  does it follow that $X$ has it?
options:
- The set is countable or finite.
- The set is path connected or empty.
- The set can be covered by at most countably many sets of a given family. (Finitely many or none are allowed.)
- Any two points of the set are at a distance less than $1$ (in a metric space).
- On the set a given sequence of functions converges to $0$ uniformly.
notes:
- ''
- Think of two separate intervals.
- ''
- How long may the union of two short intervals be?
- ''
answer:
- 0
- 2
- 4
explanation: In these three cases the sets with the property form an ideal. For the last one take the larger of
  the two places from which on the functions are small. For the other two take a space with only two points, at
  the distance $1$. It is compact, and each point is an open set by itself, path connected and with no two points
  far apart. But the whole space is not path connected, and its two points are not at a distance less than $1$.
