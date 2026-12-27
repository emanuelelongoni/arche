---
id: dev.grp.permutations.conjugacy-is-cycle-type.other-names
title: When are two permutations conjugate?
status: draft
commission: the reading "when-two-permutations-conjugate" of the inquiry "cycles" in docs/proposals/levels (issue 1572)
checks: dev.grp.permutations.conjugacy-is-cycle-type.other-names/checks/
mathematics: dev.grp.permutations.conjugacy-is-cycle-type.other-names/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Four people have each watched a shuffle of eight cards, and they say that it was the same one. Anna saw a [perfect shuffle][^shuffle]. She has numbered the places from $0$ at the top to $7$ at the bottom, and she writes down

$$(1\,2\,4)(3\,6\,5) .$$

Ben has numbered them from the bottom, so that his $0$ is her $7$. He writes $(6\,5\,3)(4\,1\,2)$. Look twice: this is the *same* permutation. From what he wrote nobody could tell that he had other numbers.

Clara has numbered the places in some order of her own, and she writes $(0\,1\,2)(3\,4\,5)$. And Dan writes $(0\,1\,2\,3)(4\,5\,6)$.

We do not know how Clara and Dan have numbered the places. But one of them has watched something else.

[^shuffle]: The deck is cut into halves and interleaved, and the top card stays on top. We [followed single cards](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles) and found that every permutation of finitely many points is a product of disjoint cycles. There is only one way to do this, apart from the order of the cycles and the point with which each begins.

:::write guess line
Who has watched something else, and how do you know? And when can two such notes be about the same shuffle? Guess in one line.
:::

## From one name to the other

Suppose that Clara has watched the same shuffle as Anna. Let $\tau$ be Anna's permutation and $\rho$ Clara's. For each place let $\sigma$ send Anna's number to Clara's number. This is a permutation too, of the numbers $0$ to $7$.

Take a place that Anna calls $a$. The shuffle brings its card to the place that Anna calls $\tau(a)$. Clara calls the two places $\sigma(a)$ and $\sigma(\tau(a))$. So [in her numbers the shuffle does this][^square]:

$$\rho \;\text{ sends }\; \sigma(a) \;\text{ to }\; \sigma(\tau(a)) .$$

[^square]: ![square]
  Above Anna's numbers, below Clara's. Both ways from the upper left to the lower right corner lead to the same number.

To find what $\rho$ does with a number of Clara's, translate it back into Anna's, let $\tau$ act, and translate the result. With the first step at the right, this is

$$\rho = \sigma\tau\sigma^{-1} .$$

:::aloud
$\rho = \sigma\tau\sigma^{-1}$ | rho is sigma tau sigma inverse
:::

In any group one says that $\tau$ and $\rho$ are *conjugate* if there is an element $\sigma$ of the group with $\rho = \sigma\tau\sigma^{-1}$. In the group of *all* permutations of the points this only means: the same thing, seen by somebody with other names.

And now the calculation costs nothing. If Anna writes that $a_1$ goes to $a_2$, Clara writes that $\sigma(a_1)$ goes to $\sigma(a_2)$.

:::atom grp.permutations.conjugation-relabels | Conjugating is renaming
For every permutation $\sigma$ and every cycle,

$$\begin{aligned} &\sigma\,(a_1\,a_2\,\dots\,a_k)\,\sigma^{-1} \\ &\quad = (\sigma(a_1)\,\sigma(a_2)\,\dots\,\sigma(a_k)) . \end{aligned}$$

If $\tau$ is a product of cycles, disjoint or not, one obtains $\sigma\tau\sigma^{-1}$ by replacing each entry $a$ in every cycle by $\sigma(a)$.
:::

For a product of two factors this is so because $\sigma\,cd\,\sigma^{-1} = (\sigma c \sigma^{-1})(\sigma d \sigma^{-1})$. In the middle $\sigma^{-1}\sigma$ has cancelled. We shall need this cancelling again.

:::pause
Let $\sigma = (1\,2\,3)$ and $\tau = (1\,2)$. Find $\sigma\tau\sigma^{-1}$ without multiplying. And what is $\sigma^{-1}\tau\sigma$?
+++
$\sigma$ sends $1$ to $2$ and $2$ to $3$, so $\sigma\tau\sigma^{-1} = (2\,3)$. The other product is $\sigma^{-1}\tau(\sigma^{-1})^{-1}$, so here one renames with $\sigma^{-1}$, which sends $1$ to $3$ and $2$ to $1$. It is $(3\,1)$, the same as $(1\,3)$. So it matters on which side the inverse stands.
:::

::drills rename

## The shape, and only the shape

A renaming replaces entries. It does not touch the brackets. Disjoint cycles stay disjoint, because different points have different new names. So conjugate permutations have the same *shape*: [equally many cycles of each length][^shape]. So Dan has watched something else.

[^shape]: The shape is the list of the lengths, where a point that stays in its place counts as a cycle of length $1$. Anna's permutation has the shape $3, 3, 1, 1$, and Dan's has $4, 3, 1$.

And Clara? Her shape is right. But this is not yet a proof that she can have watched the same shuffle. We must find numbers for the places with which her note comes out. So write her note under Anna's, cycle under cycle of the same length, with the points that stay:

$$\begin{array}{l} (1\;2\;4)\,(3\;6\;5)\,(0)\,(7) \\ (0\;1\;2)\,(3\;4\;5)\,(6)\,(7) \end{array}$$

Now read downwards: let $\sigma$ send $1$ to $0$, $2$ to $1$, $4$ to $2$, and so on. Each number stands once in the upper row and once in the lower one, so $\sigma$ is a permutation. And renaming the upper row by $\sigma$ gives the lower row. So [Clara may have numbered the places in this way][^clara].

[^clara]: ![clara]
  The two cycles of the shuffle. Outside stand Anna's numbers, inside Clara's. The two places that stay are not drawn.

::live grp-permutations/rename

Nothing in this was special about the shuffle.

:::atom grp.permutations.conjugacy-is-cycle-type | Conjugate means equal in shape
Two permutations $\tau$ and $\rho$ of $\lbrace 1, \dots, n \rbrace$ are conjugate in the group $S_n$ of all these permutations exactly when they have the same number of cycles of each length, fixed points counted. If they have, write $\rho$ under $\tau$, cycle under cycle of the same length. The $\sigma$ that sends each entry to the one below it satisfies $\sigma\tau\sigma^{-1} = \rho$.
:::

So one can see whether two permutations are conjugate, without looking for $\sigma$. It is not enough that they have the same order: $(1\,2)$ and $(1\,2)(3\,4)$ both have order $2$.

:::note
*Classes.* All elements conjugate to $\tau$, with $\tau$ itself, form its *class*. In $S_n$ there is one class for each shape.
:::

A shape on $n$ points is a way to write $n$ as a sum of positive whole numbers, where the order does not count. For $n = 4$ there are five: $4$, $3 + 1$, $2 + 2$, $2 + 1 + 1$, $1 + 1 + 1 + 1$. So [the $24$ permutations of four points fall into five classes](/atom/grp.permutations.eg-conjugacy-classes-of-s4).

:::pause no
The four permutations $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$, $(1\,4)(2\,3)$ form a group. The second and the third have the same shape. Are they conjugate in this small group?
+++
In $S_4$ they are: $\sigma = (2\,3)$ carries one to the other. But to be conjugate *in the small group* one needs a $\sigma$ from the small group. In it any two elements commute, so $\sigma\tau\sigma^{-1} = \tau$ for all of them. The theorem speaks about the group of *all* permutations, where every renaming is allowed.
:::

::drills shapes

You may know such a formula from linear algebra: $SAS^{-1}$ is the matrix of the same map in another basis. It is the same thing: a map, and somebody else's names for the points. There too one asks what no choice of names can change, for example [the eigenvalues](/read/dev.lin.invariant.field.quarter-turn).

## How many have this shape?

How many permutations of four points have the shape $2, 2$? Take empty brackets $(\,\cdot\;\cdot\,)(\,\cdot\;\cdot\,)$ and fill in the four points. There are $4! = 24$ ways.

:::pause
But several fillings spell the same permutation. How many spell $(1\,2)(3\,4)$?
+++
[Eight.][^fillings] Each bracket can begin with either of its points, which makes $2 \cdot 2$ ways, and the two brackets can be exchanged, which makes twice as many. So $24/8 = 3$ permutations have this shape. The exchange of the brackets is easily forgotten.
:::

[^fillings]: ![fillings]
  The eight ways to write one permutation.

In general let there be $m_i$ cycles of length $i$. A cycle of length $i$ can begin with any of its $i$ points, and the $m_i$ brackets of this length can be put in any order. These choices do not depend on each other, and they are the same in number for every permutation of the shape.

:::atom grp.permutations.count-by-cycle-type | How many permutations have a given shape
Let $1 \cdot m_1 + 2 \cdot m_2 + \dots + n \cdot m_n = n$. The number of permutations of $n$ points with $m_i$ cycles of length $i$, for each $i$, fixed points counted, is

$$\frac{n!}{z}, \qquad z = 1^{m_1}m_1! \cdot 2^{m_2}m_2! \cdots n^{m_n}m_n! \,.$$
:::

Here $0! = 1$, so lengths that do not occur contribute nothing. For the shape of our shuffle $z = 1^2 \cdot 2! \cdot 3^2 \cdot 2! = 36$. So $8!/36 = 1120$ permutations of the eight places have it.

:::aloud
$n!$ | n factorial
$2^{m_2}m_2!$ | two to the m two, times m two factorial
:::

## Renamings that nobody notices

What does the number $z$ itself count? Remember Ben. He had other numbers than Anna, and wrote the same permutation.

A renaming $\sigma$ is not noticed if $\sigma\tau\sigma^{-1} = \tau$. This says $\sigma\tau = \tau\sigma$: the renaming commutes with the shuffle. To find all of them, write $\tau$ with its fixed points under itself, cycle under cycle of the same length, in all ways that spell $\tau$, and read downwards. Each way gives a different $\sigma$. And each $\sigma$ that commutes with $\tau$ is found in this way, because renaming the upper row by it gives a spelling of $\sigma\tau\sigma^{-1} = \tau$. So there are $z$ of them.

:::atom grp.permutations.centraliser-of-permutation | Who commutes with a permutation?
If $\tau$ has $m_i$ cycles of length $i$, for each $i$, fixed points counted, then exactly $z = 1^{m_1}m_1! \cdot 2^{m_2}m_2! \cdots n^{m_n}m_n!$ permutations of the $n$ points commute with $\tau$.
:::

So there are $36$ ways to number the places in which everybody writes what Anna writes. In some of them a cycle is only turned. [Ben's numbers][^ben] exchange the two long cycles, and also $0$ and $7$.

[^ben]: ![ben]
  Ben's number is $7$ minus Anna's. Thin lines join Anna's numbers to Ben's. The renaming carries each cycle to the other, and arrows to arrows.

:::pause
In how many ways can Clara have numbered the places?
+++
In $36$ as well. Each way to spell her permutation $\rho$, written under Anna's, gives one $\sigma$, and $\rho$ too can be spelled in $z = 36$ ways.
:::

The same $z$ appeared in both counts: *(how many are conjugate to $\tau$) times (how many commute with $\tau$) is $n!$*. In every finite group the two numbers have [the order of the group as their product](/read/dev.grp.actions.orbit-counting.conjugates). For $S_n$ one can see why. The $n!$ renamings of $\tau$ are shared out evenly among the permutations of its shape: each is reached by $z$ of them, as we saw for Clara.

::live grp-permutations/rename show=unnoticed

::drills count

## Six cables

The Enigma was a cipher machine. Whoever pressed a letter sent a current through a set of wheels, and a lamp showed another letter. At one position the wheels exchanged the $26$ letters in $13$ pairs. Call this permutation $P$. After each letter the wheels moved on, and at the next position there was another permutation.

Before the current came to the wheels, it went through a board with cables, and [on the way out through the same board again][^cables]. A cable exchanged two letters. Let $S$ be the permutation that the cables make. Doing $S$ twice changes nothing, so $S^{-1} = S$, and it does not matter on which side we write the inverse. The machine does

$$SPS^{-1} .$$

[^cables]: ![cables]
  The way of the current: through the board, through the wheels, and through the board again.

In 1932 [six cables were in use][^source]. There are more than a hundred thousand million ways to plug them. But all these ways do for the wheels is to rename their letters.

[^source]: M. Rejewski, "An application of the theory of permutations in breaking the Enigma cipher", *Applicationes Mathematicae* 16 (1980), and A. Kuhl, "Rejewski's catalog", *Cryptologia* 31 (2007). The number of ways is $26!/(14! \cdot 6! \cdot 2^6) = 100\,391\,791\,500$: a permutation with six cycles of length $2$ and $14$ fixed points.

:::pause no
So the cables cannot change the shape of $P$. Does the shape of what the machine does at one position tell us something about the position of the wheels?
+++
No. $P$ always consists of thirteen exchanges, at every position. The shape is always the same, so it tells nothing. One must look for something else.
:::

Marian Rejewski and his colleagues looked at *two* positions. If the wheels do $P$ at one and $Q$ at the other, then doing both, first $Q$ and then $P$, gives

$$(SPS^{-1})(SQS^{-1}) = S\,(PQ)\,S^{-1} .$$

The cables cancel in the middle, as they did in our proof. So the shape of the product does not depend on the cables. And it is not always the same: for different positions of the wheels $PQ$ can have different shapes. So the shape says something about the wheels alone, whatever the cables are.

How could one know $PQ$ from the messages? Each message began with three letters that had been enciphered twice, one after the other. So the first and the fourth letter of the message came from the same unknown letter, and so did the second and the fifth, and the third and the sixth. On one day all operators began this with the wheels in the same position and with the same cables, so the same six permutations acted on these letters in every message. From about eighty messages of one day one could read off the products for these three pairs of positions. The Polish mathematicians had made a catalogue of the three shapes for all positions of the wheels, and in it they looked up the three shapes of the day.

:::note
*Ask what cancels.* When something unknown is done before and undone after, multiply two such things. The unknown disappears between them.
:::

::drills cables

:::recall guess
This is what you wrote about the four notes. What decides, and how much of it did you see at once?
:::

:::write whole-proof proof | Same shape, with nothing in front of you
Prove that two permutations $\tau$ and $\rho$ of a finite set are conjugate in the group of all permutations of this set if and only if they have equally many cycles of each length, where fixed points count as cycles of length $1$.
+++ hint
What does $\sigma\tau\sigma^{-1}$ do with the point $\sigma(a)$?
+++ hint
For the other direction you have to find a $\sigma$. Write one permutation under the other.
+++
Let $\rho = \sigma\tau\sigma^{-1}$. Then $\rho(\sigma(a)) = \sigma(\tau(a))$ for every point $a$. So if $a_1, \dots, a_k$ is a cycle of $\tau$, with $\tau(a_i) = a_{i+1}$ and $\tau(a_k) = a_1$, then $\rho$ sends $\sigma(a_i)$ to $\sigma(a_{i+1})$ and $\sigma(a_k)$ to $\sigma(a_1)$. These points are different, so $\sigma(a_1), \dots, \sigma(a_k)$ is a cycle of $\rho$ of the same length. This holds for $k = 1$ too. Since $\sigma$ is a bijection and each point lies on one cycle, $\sigma$ carries the cycles of $\tau$ to different cycles of $\rho$, and to all of them. So there are equally many of each length.

Conversely, let there be equally many of each length. Match the cycles of $\tau$ with those of $\rho$, so that matched cycles have the same length. Write matched cycles as $(a_1\,\dots\,a_k)$ and $(b_1\,\dots\,b_k)$, and let $\sigma(a_i) = b_i$. Every point lies in exactly one cycle of $\tau$ and in exactly one of $\rho$, so this defines a bijection $\sigma$. And $\sigma\tau\sigma^{-1}$ sends $b_i = \sigma(a_i)$ to $\sigma(\tau(a_i))$, which is the entry after $b_i$ in its cycle, that is, $\rho(b_i)$. So $\sigma\tau\sigma^{-1} = \rho$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Read $\sigma\tau\sigma^{-1}$ as a sentence: $\tau$, told with the names that $\sigma$ gives.
- Do not multiply a conjugate out. Rename the entries.
- If two things look alike up to names, write one under the other, and the renaming can be read off.
- "Conjugate" always means "in this group". The group says which renamings are allowed.
- When something unknown is done before and undone after, look at products.
- To count things, count their spellings, and divide by the number of spellings of one of them, if this is the same for all.
:::

## Problems

:::write backwards proof | A film run backwards
A film of a shuffle is run backwards. Show that somebody with suitable numbers for the places will write down what Anna wrote for the film run forwards. In other words: every permutation of finitely many points is conjugate to its inverse in the group of all permutations of these points. Is every non-zero real number conjugate to its inverse in the group of all these numbers with multiplication? What makes the difference?
+++ hint
What does undoing do with the cycles?
+++
The inverse runs through every cycle in the opposite direction. So it has a cycle of the same length for each cycle of $\tau$, and the shapes are equal. So $\tau$ and $\tau^{-1}$ are conjugate.

Among the numbers it is false. Multiplication of numbers is commutative, so $sts^{-1} = t$ for all non-zero $s$ and $t$, and each number is conjugate only to itself. But $2 \ne \tfrac12$. In the group of all permutations every renaming of the points is available. In another group there may be too few.
:::

:::write in-pairs proof | What Rejewski could expect
Let $P$ and $Q$ be two permutations of a finite set, each a product of disjoint exchanges, and let neither leave any point in its place. So $P^{-1} = P$ and $Q^{-1} = Q$. Show that the cycles of $PQ$ come in pairs: for each length $k$ the number of cycles of length $k$ is even.
+++ hint
Let $\rho = PQ$. What is $P\rho P^{-1}$?
+++ hint
So $P$ carries each cycle of $\rho$ to a cycle of $\rho$, but turned round. It remains to see that no cycle is carried to itself. Suppose that $a$ and $P(a)$ lie in one cycle, $P(a) = \rho^t(a)$, and look for a point that $P$ or $Q$ leaves in its place. Take $t$ even first.
+++
Let $\rho = PQ$. Then $P\rho P^{-1} = P\,PQ\,P = QP = \rho^{-1}$. So $P$ renames the cycles of $\rho$ into the cycles of $\rho^{-1}$. These are the cycles of $\rho$, run through in the opposite direction. So if $C$ is the set of points of a cycle of $\rho$, then $P(C)$ is the set of points of a cycle of $\rho$ of the same length. And $P(P(C)) = C$. If always $P(C) \ne C$, then $P$ puts the cycles of each length into pairs, and we are done.

Suppose that $P(C) = C$, and let $a$ be in $C$. Then $P(a) = \rho^t(a)$ for some $t \ge 0$. From $P\rho = \rho^{-1}P$ we get $P\rho^j = \rho^{-j}P$, and so $P(\rho^j(a)) = \rho^{t-j}(a)$ for every $j$. If $t = 2j$ is even, $P$ leaves the point $\rho^j(a)$ in its place. If $t = 2j + 1$ is odd, use $Q = P\rho$. So $Q(\rho^j(a)) = P(\rho^{j+1}(a)) = \rho^{t-j-1}(a) = \rho^j(a)$, and $Q$ leaves this point in its place. Both are impossible.
:::

:::write long-cycle proof | Who commutes with a long cycle?
Let $c$ be a cycle through all $n$ points. Show that the permutations that commute with $c$ are exactly the powers of $c$. Why does this fail for $(1\,2)(3\,4)$?
+++ hint
How many permutations commute with $c$? And how many different powers does $c$ have?
+++
Every power of $c$ commutes with $c$. There are $n$ different powers, because $c$ has order $n$. And the permutations that commute with $c$ are $1^0\,0! \cdots n^1\,1! = n$ in number, since there is one cycle, of length $n$. So there are no others.

$(1\,2)(3\,4)$ has only two powers, but it commutes with eight permutations of the four points. Among them are $(1\,2)$ alone, which turns one circle and not the other, and $(1\,3)(2\,4)$, which exchanges the two circles.
:::
