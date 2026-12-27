---
id: grp.actions.orbit-counting
status: draft
reading:
  - id: dev.grp.actions.burnside.counting-orbits
    says: 'The formula found with a grid of marks, beginning with painted squares.'
  - id: dev.grp.actions.orbit-counting.colourings
    says: 'Dice, necklaces and painted cubes: how many colourings a turn leaves unchanged.'
  - id: dev.grp.actions.orbit-counting.commuting
    says: 'How likely is it that two elements of a group commute?'
says: |-
  Let a *finite* group $G$ act on a *finite* set $X$. For $g \in G$ let $\operatorname{Fix}(g)$ be the set of points that $g$ leaves in their place. Then the number of orbits is
  $$\frac1{|G|}\sum_{g \in G} |\operatorname{Fix}(g)| .$$
  It is the *average* number of points that an element of $G$ leaves in place.
needs: 'What it means that a group [acts](/atom/grp.actions.action), and what an [orbit](/atom/grp.actions.orbit) and a [stabiliser](/atom/grp.actions.stabiliser) are. Three of the proofs use that $|G|$ is the size of an orbit times the size of a stabiliser. Two use matrices.'
techniques:
  - atom: tech.count-two-ways
    name: Count the same pairs twice
    says: 'Make a list of all pairs of a group element and a point that it leaves in place. Read it by rows, and then by columns.'
  - name: Give each point a share
    says: 'If each thing consists of $m$ points, let each point carry the weight $\frac1m$. Then one may add over the points, and does not need to know which of them belong together.'
  - name: Average over the group
    says: 'What is made by adding over all elements of a group does not change when the group acts on it. So averages are a way to make things that stay.'
neighbours:
  stronger:
    items:
      - atom: grp.actions.weighted-orbit-counting
        name: Orbits with weights
        says: 'Let each point carry a number that is the same along each orbit. Then the average of the sums over $\operatorname{Fix}(g)$ is the sum of the numbers of the orbits.'
      - atom: grp.actions.polya-enumeration
        name: Pólya’s theorem
        says: 'It counts colourings up to symmetry, sorted by how often each colour occurs. It is the formula with weights, where the weight of a colouring records its colours.'
  weaker:
    items:
      - atom: grp.actions.commuting-pairs
        name: Conjugacy classes
        says: 'A finite group acts on itself by conjugation, and $x$ stays in place under $g$ if the two commute. So the number of classes is the number of commuting pairs, divided by $|G|$.'
      - atom: grp.actions.necklace-count
        name: Necklaces
        says: 'The turn by $j$ places leaves a colouring of $n$ beads unchanged if beads whose distance is a multiple of $\gcd(j, n)$ have the same colour.'
  elsewhere:
    items:
      - atom: grp.actions.double-cosets-by-orbit-counting
        name: Double cosets
        how: this is a case of it
        says: 'Let one subgroup act on the cosets of another. The orbits are the double cosets.'
  confused:
    items:
      - atom: grp.actions.false-orbits-number-size-over-order
        name: The number of points, divided by the order of the group
        says: 'False in general. It counts the orbits correctly if and only if only $e$ leaves a point in place.'
      - atom: grp.actions.false-average-over-class-representatives
        name: The average over one element from each conjugacy class
        says: 'False in general. Conjugate elements leave equally many points in place. But a large class must count more than a small one.'
  next:
    items:
      - atom: grp.actions.derangement-exists
        name: Somebody moves every point
        says: 'If a finite group carries each point of a set with at least two points to each other one, some element leaves no point in place.'
      - atom: grp.actions.orbits-on-pairs
        name: Orbits on pairs
        says: 'The average of $|\operatorname{Fix}(g)|^2$ is the number of orbits on ordered pairs of points.'
---

## A card without a front

:::note
![key-cards]
*One card, four ways to put it in.* The reader sees four patterns, but it is the same card. The light circles are not punched.
:::

A key card has six places, two rows of three, and each place is either punched or not. The card has no marks on it. You can put it into the slot as it is, turned by half a turn, or with the back to the front, in two ways. The door shall open in all four cases. How many cards are there that the doors can tell apart?

There are $2^6 = 64$ patterns. If each card showed four different patterns, there would be $64/4 = 16$ cards. But some cards show fewer. A card on which every place is punched always looks the same. So there are more than $16$ cards. How many more?

One could list the cards with symmetries of their own, sort them, and correct the count. There is a better way. Do not ask what each *card* does. Ask of each *movement* how many patterns it leaves unchanged.

| Movement | what must agree | patterns that stay |
| --- | --- | --- |
| none | nothing | $2^6 = 64$ |
| half a turn | three pairs of places | $2^3 = 8$ |
| turning over, left and right change | the two outer columns, so two pairs; the middle column is free | $2^4 = 16$ |
| turning over, top and bottom change | three pairs of places | $2^3 = 8$ |

The average is $\frac{64 + 8 + 16 + 8}4 = 24$. There are $24$ cards. We have not drawn a single one, and we do not even know which cards were counted how often.

| What is moved | by what | the average counts |
| --- | --- | --- |
| the patterns on a strip of $n$ stripes in $k$ colours | reading it from the other end | strips that can be told apart |
| the elements of a finite group | conjugation | conjugacy classes |
| the $n$ things that a permutation $\sigma$ moves | the powers of $\sigma$ | the cycles of $\sigma$, those of length $1$ included |
| the $64$ graphs on four given points | all permutations of the points | the $11$ kinds of graphs with four points |

::drills apply

## The move it allows

The formula can be read in the other direction. If you know the orbits, you know an average, and averages say something about single elements.

Seven letters are put into seven envelopes at random. How many of them do you expect to be in the right one? The permutations of the seven letters form a group, and it has a single orbit on the letters, since each letter can come into each envelope. So the average number of letters that stay in place is $1$. This holds for seven letters, for seventy, and for a million.

And if a finite group acts on a set with at least two points, with a single orbit, then *some* element moves every point. For the average is $1$, and $e$ is above it, as it leaves all points in place. So some element must lie below the average, and below $1$ there is only $0$.

::drills backwards

## Four proofs

Let $G_x$ be the stabiliser of a point $x$: all $g$ with $gx = x$. The orbit of $x$ has $\frac{|G|}{|G_x|}$ points, because each point of the orbit is reached from $x$ by equally many elements of $G$, namely $|G_x|$.

**A share for each point.** Count the pairs $(g, x)$ with $gx = x$. Sorted by $g$ there are $\sum_g |\operatorname{Fix}(g)|$ of them. Sorted by $x$ there are $\sum_x |G_x|$. If $x$ lies in an orbit with $m$ points, then $|G_x| = \frac{|G|}m$. So each of these $m$ points contributes $\frac{|G|}m$, and the whole orbit contributes $|G|$. Hence the number of pairs is $|G|$ times the number of orbits.

**One orbit at a time.** Each orbit is carried to itself, so $G$ acts on each of them. The points that $g$ leaves in place are distributed over the orbits. So both sides of the formula are sums over the orbits, and it is enough to prove it for a single orbit with $m$ points. There all stabilisers have $\frac{|G|}m$ elements, and we have $m \cdot \frac{|G|}m = |G|$ pairs. The average is $1$.

**On the diagonal.** Write each $g$ as a matrix with a row and a column for each point: in the column of $x$ stands a $1$ in the row of $gx$, and $0$ elsewhere. On the diagonal there is a $1$ exactly at the points that stay. So the trace is $|\operatorname{Fix}(g)|$. Now let $P$ be the average of all these matrices. Its trace is the average that we want. The entry of $P$ on the diagonal at $x$ is the share of the elements that leave $x$ in place, $\frac{|G_x|}{|G|} = \frac1m$ if the orbit of $x$ has $m$ points. So each orbit contributes $m \cdot \frac1m = 1$ to the trace.

**What stays.** Take the same matrix $P$, over the rational numbers, and let it act on columns of numbers, one number for each point. If $h$ is in $G$, then $hP = P$, for $hg$ runs through $G$ when $g$ does. So everything of the form $Pv$ is left unchanged by $G$. And if $v$ is left unchanged by all of $G$, then $Pv = v$. So $P^2 = P$, and the trace of such a projection is the dimension of the space onto which it projects. This space consists of the columns that $G$ leaves unchanged, that is, those that have the same number at all points of an orbit. One can choose one number for each orbit. So the dimension is the number of orbits.

::proofs orbits-four

:::note
*Where is the size of an orbit?* Three of the proofs use it. The last one does not. It only uses that one can add over the group and divide.
:::

The first proof is the shortest, and it is the one to remember. Its trick is that a point does not need to know its orbit. It only carries the share $\frac1m$. The second does the same calculation in another order: first cut the set into orbits, then count. It shows why nothing has to be proved for several orbits at once.

The third looks like something new, but it is the first one again. The entries on the diagonal of $P$ are the shares. A grid of marks has become a matrix.

The fourth is different. It counts the orbits as a *dimension*, without the size of any orbit or stabiliser. So it goes on where there are no points any more. If a finite group acts by matrices on a space over the complex numbers, the average of the traces is the dimension of the space of vectors that stay. The theory of characters begins with this formula.

| | what counts the orbits | what one must know | a group of matrices in place of permutations |
| --- | --- | --- | --- |
| a share for each point | shares that add up to $1$ | the size of an orbit | gives nothing |
| one orbit at a time | the orbits themselves | the size of an orbit | gives nothing |
| on the diagonal | the trace of $P$ | the size of an orbit | gives nothing |
| what stays | the dimension of what stays | traces of projections | holds as it stands |

::drills inside

## No word can be spared

The first proof, line by line. Take a condition away, and say which line falls first.

::bench grp.actions.orbit-counting

One more word is easily lost: the average is taken over all *elements* of the group, not over its different kinds of elements.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write gcd-sum proof | A sum that is always divisible
Let $n \ge 1$ and $a \ge 1$ be whole numbers.

(a) Show that $n$ divides $a^{\gcd(1, n)} + a^{\gcd(2, n)} + \dots + a^{\gcd(n, n)}$.

(b) What does this say if $n$ is prime?
+++ hint
Something with $n$ places and $a$ colours is turned.
+++
(a) Colour $n$ places on a circle with $a$ colours. The turns by $1, 2, \dots, n$ places form a group with $n$ elements. The turn by $j$ places leaves a colouring unchanged exactly when places whose distance is a multiple of $j$ have the same colour. On the circle these are the places whose distance is a multiple of $d = \gcd(j, n)$. So one can choose the colours of $d$ places next to each other, and the others follow. There are $a^d$ such colourings. The sum, divided by $n$, is the number of orbits, and this is a whole number.

(b) For a prime $n$ the terms with $j < n$ are $a$, and the last one is $a^n$. So $n$ divides $a^n + (n - 1)a$, and hence also $a^n - a$. This is Fermat’s little theorem.
:::

:::write variance proof | How far from the average?
Let $n \ge 2$. Among the permutations of $n$ things choose one at random, each with the same chance, and let $F$ be the number of things that stay in place. The average of $F$ is $1$. Show that the average of $(F - 1)^2$ is $1$ too.
+++ hint
$F^2$ counts something as well: pairs of things.
+++
A permutation acts on the ordered pairs $(x, y)$ of things. The pair stays in place exactly when $x$ and $y$ both do. So $F^2$ is the number of pairs that stay, and its average is the number of orbits on pairs. There are two orbits: the pairs with $x = y$, and those with $x \ne y$, for two different things can be carried to any two different things. So the average of $F^2$ is $2$.

The average of $(F - 1)^2 = F^2 - 2F + 1$ is $2 - 2 + 1 = 1$.
:::

::problem x.grp.actions.orbit-counting.15
