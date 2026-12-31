ENTRY library/drills/dev.grp.free.von-dyck.two-short-rules.yaml#dev.grp.free.von-dyck.two-short-rules/decimals
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: dev.grp.free.von-dyck.two-short-rules/decimals
form: numbers
question: The decimals of $\frac17 = 0.142857\,142857\dots$ repeat after $6$ places and not earlier. Let $a^7 =
  e$, $b^n = e$ and $bab^{-1} = a^{10}$.
rows:
- The least $n \ge 1$ for which $a$ can have the order $7$ is
- 'The largest group for $n = 6$ has so many elements:'
- 'The largest group for $n = 4$ has so many elements:'
answer:
- '6'
- '42'
- '4'
explanation: The number $7$ divides $10^n - 1$ exactly if the decimals repeat after $n$ places, that is, if $6$
  divides $n$. For $n = 6$ there are $6 \cdot 7$ elements. For $n = 4$ the prime number $7$ does not divide $9999$.
  So $a = e$, and only the four powers of $b$ are left.
