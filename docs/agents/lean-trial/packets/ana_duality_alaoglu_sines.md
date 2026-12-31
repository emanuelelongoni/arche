ENTRY library/drills/ana.duality.alaoglu.yaml#ana.duality.alaoglu/sines
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: ana.duality.alaoglu/sines
form: numbers
question: For $w_n(t) = \sin^2(2\pi nt)$ on $[0, 1]$ and every integrable $g$ the integrals $\int w_ng$ tend to
  $c\int g$. What is $c$?
rows:
- $c$
answer:
- 1/2
explanation: $\sin^2 = \frac12 - \frac12\cos(4\pi nt)$, and the cosine part tends to $0$ against every integrable
  $g$. The limit is the average and not the square of the limit of the sines, which is $0$.
