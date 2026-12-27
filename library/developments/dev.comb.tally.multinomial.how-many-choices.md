---
id: dev.comb.tally.multinomial.how-many-choices
title: In how many ways can one choose?
status: draft
commission: the reading "how-many-choices" of the inquiry "counting-means" in docs/proposals/levels
checks: dev.comb.tally.multinomial.how-many-choices/checks/
mathematics: dev.comb.tally.multinomial.how-many-choices/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Write down all words of length two that one can make from $a$ and $b$. There are four: $aa$, $ab$, $ba$, $bb$. Now suppose that the order does not matter, as with two scoops of ice cream in one cup. Two things can be put in order in two ways. So every cup has been counted twice, and there are $\frac42 = 2$ of them.

But there are three: two scoops of $a$, two of $b$, or one of each.

With three scoops it gets worse. There are eight words, and three things can be ordered in six ways. Nobody has ever seen $\frac86$ cups. And yet the same calculation is right every day: from ten people one can choose a team of two in $\frac{10 \cdot 9}2 = 45$ ways, and nobody complains. What is the difference?

:::write guess line
When may one divide by the number of orders? Guess in one line.
:::

## Two questions

Before one counts, one has to know what is to be counted. Two questions decide it. Does the order matter? And may the same thing be taken twice?

:::atom comb.tally.words | Four ways to choose
Let $X$ be a set and $k \ge 0$ a whole number.

- A *word* of length $k$ is a list $x_1x_2 \dots x_k$ of elements of $X$. The order matters, and an element may occur more than once.
- An *arrangement* of $k$ elements of $X$ is a word in which no element occurs twice.
- A *selection* of $k$ elements is a subset of $X$ with $k$ elements. It has no order.
- A *selection with repetition* only says how often each element is taken, where the numbers add up to $k$.
:::

A code for a lock is a word. The first three places in a race are an arrangement. A team is a selection. And the scoops in the cup are a [selection with repetition][^four].

[^four]: ![four]
  Two letters from $a$ and $b$. On the left the order matters, on the right it is forgotten. Each line leads from a word to its selection.

::drills four-questions

## Letter by letter

Words are easy. Let $X$ have $n$ elements. There is one word of length $0$, the empty one. For $k \ge 1$ send each word of length $k$ to the word of its first $k - 1$ letters. Over each shorter word there are $n$ longer ones, because any element of $X$ may follow. [All fibres have the same size][^fibre], so the number of words is multiplied by $n$ with every new letter.

[^fibre]: The *fibre* of a map over a point is the set of all elements that are sent there. A finite set is counted by [adding the sizes of the fibres](/read/dev.comb.tally.rules.same-number). If there are $b$ fibres with $m$ elements each, this gives $b \cdot m$.

For arrangements do the same. *Which* letters may follow depends on the letters that were written before. But *how many* there are does not. After $k - 1$ different letters, $n - (k - 1)$ are left.

:::atom comb.tally.maps | Words, arrangements, subsets
Let $X$ have $n$ elements, and let $k \ge 0$.

There are $n^k$ words of length $k$ with letters in $X$, where $0^0 = 1$.

There are $n(n-1) \cdots (n-k+1)$ arrangements of $k$ elements of $X$, a product of $k$ factors. For $k = n$ this is $n! = n(n-1) \cdots 2 \cdot 1$, and $0! = 1$.

$X$ has $2^n$ subsets.
:::

If $k > n$, one of the factors is $0$, and indeed there is no arrangement. The subsets are words in disguise. Go through the elements of $X$ one after another, and write $1$ if the element belongs to the subset and $0$ if it does not. So a subset is a [word of length $n$][^bits] written with the letters $0$ and $1$.

:::aloud
$n!$ | n factorial
$n^k$ | n to the k
:::

[^bits]: ![bits]
  The eight subsets of a set with three elements, as words. A full dot is an element of the subset. One can also [calculate with them](/atom/x.grp.order.sets-families-multisets.17), as with vectors whose entries are $0$ and $1$, where $1 + 1 = 0$.

Building something step by step, and multiplying the numbers of possibilities, is so common that one does it without thinking. It has two conditions. *The number of possibilities at each step must not depend on the steps before. And different choices must give different results.*

:::pause
How many pairs $i < j$ can one form from the numbers $1, 2, 3$? Choose $i$ first. What do you multiply?
+++
Nothing. If $i = 1$, there are two possibilities for $j$. If $i = 2$, there is one, and if $i = 3$, there is none. The fibres have different sizes, and one has to add: $2 + 1 + 0 = 3$.
:::

::drills step-by-step

## Forgetting the order

Now to teams. We have counted the arrangements of $k$ different elements. Send each arrangement to the set of its elements. This is the map that forgets the order. The fibre over a set $A$ with $k$ elements consists of all arrangements of the elements of $A$, and there are $k!$ of these, *whatever set $A$ is*. So all fibres have the same size, and one may divide.

:::atom comb.count.binomial | The number of selections
For whole numbers $n, k \ge 0$ let $\binom nk$ be the number of subsets with $k$ elements of a set with $n$ elements. Then

$$\binom nk = \frac{n(n-1) \cdots (n-k+1)}{k!} ,$$

and for $k \le n$ this is $\dfrac{n!}{k!\,(n-k)!}$. One reads "$n$ choose $k$".
:::

The fraction is a whole number, because it counts something. So among other things we have learned that the product of any $k$ whole numbers in a row can be divided by $k!$. (If one of them is $0$, or if all are negative, this is clear or follows at once.) It is not so easy to see this without counting.

Now back to the words $aa$, $ab$, $ba$, $bb$. Nothing is wrong with the map that forgets the order. But its fibres have the sizes $1, 2, 1$. The word $aa$ has two places that one can exchange, and the result is the same word again. But if two *different* people change places in an arrangement, one sees that something has happened. Suppose that with every word one also counts all its other orders. Then division by $k!$ is right when all these words have $k$ *different* letters, and [not otherwise](/atom/comb.tally.false-divide).

::live comb-tally/cups

:::recall guess
This was your guess. Would you change it?
:::

::drills may-one-divide

## How many words belong to one selection?

If the fibres have different sizes, let us see what they are. Take a selection with repetition: three letters $A$, two letters $P$ and one $Y$. How many words can be written with these six letters?

*Give names to equal letters.* Write $A_1, A_2, A_3, P_1, P_2, Y$. Now all letters are different, and there are $6! = 720$ arrangements. Forget the names again. For a word such as PAPAYA, the names of the letters $A$ can be put back in $3!$ ways, and those of the $P$ in $2!$ ways. So every word comes from $3! \cdot 2! \cdot 1! = 12$ arrangements, and there are $\frac{720}{12} = 60$ words.

*Or choose places.* First choose the three places for the letters $A$, in $\binom63 = 20$ ways. Three places are left, and of these two are chosen for the letters $P$, in $\binom32 = 3$ ways. The $Y$ takes the last one. This gives $20 \cdot 3 = 60$ words.

Both ways work for any numbers of letters.

:::atom comb.tally.multinomial | Words with prescribed letters
Let $k_1, \dots, k_r \ge 0$ be whole numbers with the sum $n$, where $r \ge 1$. The number of words of length $n$ with letters from $1, \dots, r$ in which the letter $i$ occurs exactly $k_i$ times, for $i = 1, \dots, r$, is

$$\frac{n!}{k_1!\,k_2! \cdots k_r!} .$$

This number is written $\binom n{k_1, \dots, k_r}$. For $r = 2$ it is $\binom n{k_1}$.
:::

How are the two proofs related? The first one makes a list that is too long, and divides. The second never counts anything twice. But look at [the maps][^tower]. From an arrangement with names one gets a word by forgetting the names. From a word one gets a set of places by forgetting which of the other letters stands where. The words are in the middle of a tower. The first proof comes down to them from above, and the second goes up to them from below.

[^tower]: ![tower]
  Each step forgets something, and all fibres of a step have the same size: $720 = 12 \cdot 60$ and $60 = 3 \cdot 20$.

And one may take both steps at once. From the arrangements to the sets of places the fibres have $12 \cdot 3 = 36 = 3! \cdot 3!$ elements, and $\frac{720}{36} = 20$ is the formula for $\binom63$. *If one forgets in steps, and in each step all fibres have the same size, then these sizes are multiplied.*

:::note
*If you know groups.* The indices of a [subgroup inside a subgroup](/read/dev.grp.cosets.index.multiply-and-meet) are multiplied for the same reason. The cosets of the smaller one are sent to those of the larger one, and all fibres have the same size.
:::

::drills letters

::live comb-tally/letters

:::write whole-proof proof | Words with prescribed letters, from memory
Let $k_1, \dots, k_r \ge 0$ be whole numbers with the sum $n$, and $r \ge 1$. Prove that there are $\dfrac{n!}{k_1! \cdots k_r!}$ words of length $n$ in which the letter $i$ occurs exactly $k_i$ times, for each $i$. Say where you use that all fibres have the same size.
+++ hint
Make the equal letters different.
+++
Take $n$ different letters: for each $i$ the letters $(i, 1), (i, 2), \dots, (i, k_i)$. They can be arranged in $n!$ ways. Send each arrangement to the word in which every $(i, j)$ is replaced by $i$. In this word $i$ occurs $k_i$ times.

Let $w$ be a word in which each $i$ occurs $k_i$ times. An arrangement that is sent to $w$ is found by giving the names $1, \dots, k_i$ to the $k_i$ places of the letter $i$, for each $i$. For one letter there are $k_i!$ ways, whatever was done for the others. So the fibre over $w$ has $k_1! \cdots k_r!$ elements. This number is the same for all $w$. Therefore $n!$ is the number of words times $k_1! \cdots k_r!$.
:::

## The same numbers in an old formula

Multiply out $(x + y)(x + y)(x + y)$, and do not collect anything yet. From each bracket one takes $x$ or $y$. So there is one product for each word of length three:

$$xxx + xxy + xyx + yxx + xyy + yxy + yyx + yyy .$$

Now let $xy = yx$. Then the order of the factors is forgotten, and words in which $x$ occurs equally often become equal products. How many words lead to $x^3$, to $x^2y$, to $xy^2$, to $y^3$? We have just learned to count them: $1, 3, 3, 1$.

:::atom comb.tally.multinomial-theorem | The power of a sum
Let $x_1, \dots, x_r$ be numbers and $n \ge 0$. Then

$$(x_1 + \dots + x_r)^n = \sum \binom n{k_1, \dots, k_r} x_1^{k_1} \cdots x_r^{k_r} ,$$

where the sum runs over all whole numbers $k_1, \dots, k_r \ge 0$ with the sum $n$, and $x_i^0 = 1$. The same is true for elements of any ring with $1$ in which $x_ix_j = x_jx_i$ for all $i$ and $j$.
:::

For two numbers this is the sum of all $\binom nk x^k y^{n-k}$.

For matrices $A$ and $B$ with $AB \ne BA$ one cannot collect: $(A + B)^2 = AA + AB + BA + BB$. The two products in the middle are different.

If one puts $1$ for every $x_i$, one finds that all these coefficients add up to $r^n$. This is the number of all words, as it must be.

## The fourth number

One of the four ways to choose is still without a number, and it is the one with which we began. How many cups are there with $k$ scoops, if there are $n$ flavours?

Dividing does not help, because the fibres are unequal. So we look for something else to match the cups with. Put the scoops in a row: first all of the first flavour, then all of the second, and so on. Between one flavour and the next put a bar. With three flavours, the picture

$$\star\,\star \mid \;\mid \star$$

says: two scoops of the first, none of the second, one of the third. Each cup gives one row of $k$ stars and $n - 1$ bars, and [from each such row one can read off a cup][^bars]. But such a row is a word of length $n + k - 1$, written with a star and a bar as its letters. It is known when one knows which $k$ of the places hold a star.

[^bars]: ![bars]
  The three cups with two scoops and two flavours. The dark dots are scoops of $a$, the light ones scoops of $b$. The bar has three places to stand.

:::atom comb.count.stars-and-bars | Stars and bars
Let $n \ge 1$ and $k \ge 0$. The number of selections with repetition of $k$ elements from a set with $n$ elements is

$$\binom{n + k - 1}k .$$

It is also the number of solutions of $m_1 + \dots + m_n = k$ in whole numbers $m_i \ge 0$.
:::

For two scoops and two flavours it is $\binom32 = 3$. We did not repair the division. We took another road, and matched the cups with something that we could count already.

:::pause
How many solutions has $m_1 + \dots + m_n = k$ if all $m_i$ must be at least $1$?
+++
Give each $m_i$ its $1$ at once. Then $k - n$ are left to be shared out freely, if $k \ge n$. So there are $\binom{n + (k - n) - 1}{k - n} = \binom{k - 1}{k - n}$ solutions, and none if $k < n$. One can also see it directly: in a row of $k$ stars there are $k - 1$ gaps, and $n - 1$ of them get a bar. This gives $\binom{k - 1}{n - 1}$. Both numbers are the same, for to choose the gaps with a bar is to choose those without.
:::

:::note
*A mean instead of a division.* If nothing is exchanged, all $4$ words stay what they are. If the two places are exchanged, $2$ words stay the same, $aa$ and $bb$. The mean of $4$ and $2$ is $3$, the number of cups. That this is no accident is a [theorem about groups](/read/dev.grp.actions.burnside.counting-orbits).
:::

::drills which-kind

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Ask first: does the order matter, and may a thing be taken twice?
- Multiply when the *number* of ways to go on does not depend on what was done before. The ways themselves may depend on it. Then check that nothing is reached twice.
- To forget something is a map. One may divide by the size of its fibres when they are all equal.
- If equal things are in the way, give them names, and take the names away at the end.
- When dividing fails, look for a matching with something that you can count.
:::

## Problems

:::write mississippi proof | A long river
Eleven letters are given: one M, four letters I, four letters S and two letters P, as in MISSISSIPPI. How many words can be written with exactly these letters? In how many of them are no two letters S next to each other?
+++ hint
For the second question write the other seven letters first. Where may an S be put?
+++
There are $\dfrac{11!}{1!\,4!\,4!\,2!} = 34\,650$ words.

For the second question delete the letters S from such a word. A word with one M, four I and two P remains, and there are $\dfrac{7!}{1!\,4!\,2!} = 105$ of these. It has eight gaps: one before the first letter, six between letters and one after the last. No two letters S are neighbours exactly if each gap held at most one of them. So four of the eight gaps are chosen, in $\binom84 = 70$ ways. Every choice is possible, and the word can be read off from the seven letters and the gaps. So there are $105 \cdot 70 = 7350$ such words.
:::

:::write sums proof | All the ways to write a number as a sum
The number $3$ is a sum of positive whole numbers in four ways, if the order counts: $3$, $2 + 1$, $1 + 2$, $1 + 1 + 1$. In how many ways can $n \ge 1$ be written like this? And how many terms do all these sums have together? For $n = 3$ there are $1 + 2 + 2 + 3 = 8$.
+++ hint
Write $n$ stars in a row, and put bars into some of the gaps.
+++ hint
For the second question give each sum a partner: put bars exactly where there were none.
+++
Between $n$ stars there are $n - 1$ gaps. Put a bar into some of them, and read off the lengths of the pieces. So each subset of the gaps gives one sum, and each sum comes from one subset. There are $2^{n-1}$ sums.

A sum with $j$ bars has $j + 1$ terms. Match it with the sum that has bars exactly in the other $n - 1 - j$ gaps. That one has $n - j$ terms. Together the two have $n + 1$ terms, whatever $j$ is. If we add the terms of every sum and of its partner, we get $(n + 1) \cdot 2^{n-1}$, and we have counted each sum twice, once as itself and once as a partner. So all sums together have $(n + 1) \cdot 2^{n-1} / 2$ terms. For $n = 3$ this is $4 \cdot 4 / 2 = 8$.
:::

:::write prime-power proof | A formula that every beginner believes
Beginners like to write $(x + y)^p = x^p + y^p$. Let $p$ be a prime number. Show that $\binom pk$ can be divided by $p$ for $0 < k < p$. Conclude that the formula is true for the remainders on division by $p$: for all whole numbers $x$ and $y$ the two sides leave the same remainder. Where does the first part fail for $4$ in place of $p$?
+++ hint
Write $\binom pk \cdot k!\,(p - k)! = p!$, and ask which of the factors can be divided by $p$.
+++
We have $\binom pk \cdot k!\,(p-k)! = p!$, and $p$ divides the right side. If a prime divides a product, it divides one of the factors. All factors of $k!$ and of $(p-k)!$ are positive and smaller than $p$, so $p$ divides none of them. So it divides $\binom pk$.

Now $(x + y)^p$ is the sum of all $\binom pk x^k y^{p-k}$. The terms with $0 < k < p$ can be divided by $p$, and the other two are $y^p$ and $x^p$. So $(x + y)^p$ and $x^p + y^p$ leave the same remainder.

For $4$ the number $\binom42 = 6$ cannot be divided by $4$. From $4$ dividing a product it does not follow that $4$ divides one of the factors: $4$ divides $\binom42 \cdot 2! \cdot 2! = 24$, but none of $6$, $2$, $2$.
:::
