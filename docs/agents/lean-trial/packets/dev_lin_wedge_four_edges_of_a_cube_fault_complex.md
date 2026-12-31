ENTRY library/drills/dev.lin.wedge.four.edges-of-a-cube.yaml#dev.lin.wedge.four.edges-of-a-cube/fault-complex
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: dev.lin.wedge.four.edges-of-a-cube/fault-complex
form: fault
question: Four real lines are given, no two of which meet. Which is the first line that is wrong?
lines:
- The lines belong to a real matrix $M$ with two rows.
- The characteristic polynomial of $M$ has degree two.
- So $M$ has a real eigenvector.
- So at least one real line meets all four.
answer: 2
explanation: The roots may be complex. Then the common lines are complex too.
