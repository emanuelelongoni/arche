---
id: dev.grp.nilpotent.test.two-elements
title: Do two elements suffice to see that a finite group is not nilpotent?
status: draft
commission: the reading "what-group-almost-nilpotent-look" of the inquiry "nilpotent" in docs/proposals/levels/designs/nilpotent.yaml
mathematics: dev.grp.nilpotent.test.two-elements/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Choose two elements $x$ and $y$ of a finite group. Then a machine runs. In each round it replaces $y$ by the commutator $[y, x] = yxy^{-1}x^{-1}$, always with the same $x$. It stops when $y$ becomes $e$.

::live grp-nilpotent/machine

Try it in the group $S_3$ of the symmetries of a triangle. For which choices does the machine never stop?

In a nilpotent group it always stops. For there [nested commutators end after a fixed number of rounds](/read/dev.grp.nilpotent.two-series.eight-lamps), even if one takes a new element in each round. The machine takes the same $x$ again and again. This is a much weaker condition.

:::write guess line
Suppose that in some finite group the machine stops for every choice of $x$ and $y$. Must the group be nilpotent? Write down what you believe, and what a counterexample would have to do.
:::

## The triangle

:::pause
Let $x$ be a reflection and $y$ a turn by $120°$. What is $[y, x]$? What happens then? How many of the $36$ choices of $x$ and $y$ never stop?
+++
A reflection turns $y^{-1}$ round: $xy^{-1}x^{-1} = y$. So $[y, x] = y \cdot xy^{-1}x^{-1} = y^2$. In the next round one gets $y^4 = y$. So the machine goes back and forth between the two turns for ever.

If $y$ is another reflection, $[y, x]$ is a turn other than $e$, and it goes on in the same way. If $y$ is $e$ or $x$, it stops. If $x$ is $e$ or a turn, it stops too: the first commutator is a turn, and it commutes with $x$. So the bad choices are those with a reflection $x$ and $y \notin \{e, x\}$. There are $3 \cdot 4 = 12$.
:::

So two elements show that $S_3$ is not nilpotent. *But why should there be such a pair in every group that is not nilpotent?* There are infinitely many such groups, and most of them nobody has ever written down.

## The smallest ones

Suppose that there is a counterexample: a finite group that is not nilpotent, and in which the machine always stops. Take one with as few elements as possible. In each of its subgroups the machine always stops too. So [every subgroup except $G$ itself is nilpotent][^small]. Is this not already a contradiction?

[^small]: A subgroup $H \ne G$ that is not nilpotent would be a counterexample with fewer elements.

:::atom grp.nilpotent.false-proper-subgroups-nilpotent | From the parts to the whole
If all subgroups of a finite group $G$ except $G$ itself are nilpotent, then $G$ is nilpotent.
:::

This is false. The subgroups of $S_3$ with fewer than six elements are cyclic. In $A_4$ they have one, two, three or four elements, so they are commutative. Such groups just miss being nilpotent. Otto Schmidt found in $1924$ that all of them look alike.

:::atom grp.nilpotent.schmidt-minimal-non-nilpotent | Schmidt's theorem
Let $G$ be a finite group that is not nilpotent, while all its other subgroups are. Then $|G| = p^aq^b$ with two different primes $p$ and $q$. The Sylow subgroup $Q$ for $q$ is normal. Each Sylow subgroup $P$ for $p$ is cyclic and not normal, and $G = PQ$.
:::

So a normal subgroup $Q$ is moved by the powers of a single element $x$. In $S_3$ the group $Q$ consists of the turns, and $x$ is a reflection. In $A_4$ it is $V$ with its four elements, and $x$ is [a cycle of three][^pic]. In the group of the $2q$ symmetries of a polygon with a prime number $q \ge 3$ of corners it is as in $S_3$.

[^pic]: ![carousel]
  In $A_4$ conjugating with $(1\,2\,3)$ moves the three elements of $V$ other than $e$ round.

Most of the proof consists of using one remark again and again. In a finite nilpotent group [two elements commute if their orders have no common prime](/read/dev.grp.nilpotent.finite.orders-that-multiply). So let $A$ be a subgroup of $G$ whose number of elements is a power of one prime, and let $B$ be a *normal* subgroup that belongs to another prime. *If $AB$ is not all of $G$, then $AB$ is nilpotent, and the elements of $A$ commute with those of $B$.*

To begin with one needs a normal subgroup $N$ with a prime index $p$. It exists because [$G$ is solvable][^solv]. As $N$ is nilpotent, its Sylow subgroups are normal in $N$, and then even in $G$. For the primes $r \ne p$ they are the Sylow subgroups of $G$. So only a Sylow subgroup $P$ for $p$ is not normal. For otherwise $G$ would be nilpotent.

[^solv]: [This is a theorem of its own](/atom/grp.nilpotent.proper-subgroups-nilpotent-implies-solvable). The idea: if $G$ were simple, two maximal subgroups would have only $e$ in common, because normalisers grow in nilpotent groups. Then one counts the elements of all conjugates and finds more than $G$ has. If $G$ is not simple, one uses a normal subgroup and its quotient.

:::pause
Suppose that $PR \ne G$ for the Sylow subgroup $R$ of *every* prime $r \ne p$. What does the remark say? Why is this impossible?
+++
Then $P$ commutes with each such $R$, so each $R$ carries $P$ to itself by conjugating. Also $P$ does this. Together these subgroups generate $G$. So $P$ would be normal in $G$. It is not.
:::

So there is a prime $q$ with $PQ = G$. [This gives the two primes.][^count] And why is $P$ cyclic?

[^count]: $|PQ| = |P| \cdot |Q|$, since $P$ and $Q$ have only $e$ in common.

:::pause
Some $x \in P$ does not commute with some element of $Q$. Look at the powers of $x$ and use the remark once more.
+++
Let $A$ be the subgroup of the powers of $x$. If it were smaller than $P$, then $AQ$ would have $|A| \cdot |Q| < |P| \cdot |Q| = |G|$ elements. So $AQ \ne G$, and by the remark $x$ would commute with all of $Q$. It does not. So $A = P$, and $P$ is cyclic.
:::

There is such an $x$, because otherwise $Q$ would carry $P$ to itself, and $P$ would be normal.

:::atom grp.nilpotent.false-schmidt-shape-implies-minimal-non-nilpotent | The other way round?
Every finite group of the shape in Schmidt's theorem that is not nilpotent has only nilpotent subgroups apart from itself.
:::

This is false. In $C_3 \times S_3$ the Sylow subgroup for $3$ is normal with nine elements, and those for $2$ are cyclic. But $S_3$ is a smaller subgroup that is not nilpotent.

::drills smallest

## Now let the machine run

Back to the smallest counterexample. It has the shape $G = PQ$, where $P$ consists of the powers of $x$ and $Q$ is normal. We let the machine run with *this* $x$. The elements of $Q$ that commute with $x$ form a subgroup $C$. It is not all of $Q$.

Take $y \in Q$ outside $C$. All results lie in $Q$, because $Q$ is normal. We assumed that the machine stops at $e$, and $e$ lies in $C$. So at some moment it gets into $C$. Let $v$ be the last result outside $C$, and $c = [v, x]$ the next one, inside $C$. As $v$ does not commute with $x$, we have $c \ne e$.

:::pause
From $c = vxv^{-1}x^{-1}$ one gets $xvx^{-1} = c^{-1}v$. What is $x^kvx^{-k}$? Remember that $c$ commutes with $x$. Then let $k$ be the order of $x$.
+++
Each conjugation with $x$ leaves $c$ alone and puts one more $c^{-1}$ in front of $v$. So $x^kvx^{-k} = c^{-k}v$. If $k$ is the order of $x$, the left side is $v$, so $c^k = e$. But $k$ is a power of $p$, and the order of $c \in Q$ is a power of $q$. So $c = e$. This is a contradiction.
:::

*An element that moves $v$ by $c$ in each round, and does not move $c$, can come back only after so many rounds as the order of $c$ allows.* With two different primes this is impossible. So the machine never gets into $C$, and so never to $e$.

:::atom grp.quiet.one-element-test | A test with two elements
A finite group is nilpotent exactly if for all $x$ and $y$ the sequence $y,\ [y, x],\ [[y, x], x], \dots$ reaches $e$.
:::

Max Zorn, who is known for his lemma on maximal elements, published this in $1936$.

:::recall guess
This was what you believed:
:::

So the weak condition is enough. *It is an unusual kind of proof*: we did not work with a general group at all. We knew the shape of the smallest groups without the property, and we checked only these.

If a group is not nilpotent, then the test gives two elements, and the subgroup that they generate is not nilpotent either.

:::atom grp.nilpotent.two-generator-criterion | Two generators are enough
A finite group $G$ is nilpotent exactly if every two of its elements generate a nilpotent subgroup.
:::

:::pause
Derive this from the test, in two sentences.
+++
Subgroups of nilpotent groups are nilpotent. The other way round, let every two elements generate a nilpotent subgroup: the machine for $x$ and $y$ runs in the subgroup that $x$ and $y$ generate, so it stops, and by the test $G$ is nilpotent.
:::

::drills run

## Without an end

For infinite groups the test fails. For $k = 2, 3, \dots$ let $G_k$ be the group of the symmetries of a polygon with $2^k$ corners. Take a circle, and let $G$ consist of all turns and reflections that map one of these polygons to itself, where all polygons share one corner. So $G_2 \subset G_3 \subset G_4 \subset \cdots$, and $G$ is the union.

Any two elements lie in some $G_k$, and this has $2^{k+1}$ elements, so [it is nilpotent of class $k$](/read/dev.grp.nilpotent.two-series.eight-lamps). So the machine always stops. But $G$ is not nilpotent.

:::atom grp.nilpotent.false-infinite-p-groups-nilpotent | Powers of two without a bound
Every group in which the order of each element is a power of a prime $p$ is nilpotent.
:::

:::pause
Why is $G$ not nilpotent?
+++
If $G$ had class at most $c$, all its subgroups would too. But $G_{c+1}$ has class $c + 1$. The machine always stops, but there is no number of rounds after which one can be sure.
:::

:::write whole-proof proof | Put together, with nothing in front of you
You may use Schmidt's theorem. Show that a finite group in which the machine stops for all $x$ and $y$ is nilpotent.
+++ hint
Take the smallest counterexample. Let $x$ generate $P$, and let $y$ be an element of $Q$ that does not commute with $x$.
+++
Suppose not, and let $G$ be a counterexample with as few elements as possible. In every subgroup the machine stops too, so all subgroups other than $G$ are nilpotent. By Schmidt's theorem $G = PQ$ with a normal Sylow subgroup $Q$ for a prime $q$ and a cyclic Sylow subgroup $P$ for another prime $p$ that is not normal. Let $x$ generate $P$. If all of $Q$ commuted with $x$, then $Q$ and $P$ would both carry $P$ to itself by conjugating, and $P$ would be normal in $G$. So there is a $y \in Q$ that does not commute with $x$.

As $Q$ is normal, all results of the machine for $x$ and $y$ lie in $Q$. The last one, $e$, commutes with $x$, and $y$ does not. So there is a result $v$ that does not commute with $x$, while $c = [v, x]$ does. Then $c \ne e$ and $xvx^{-1} = c^{-1}v$, and so $x^kvx^{-k} = c^{-k}v$ for all $k \ge 0$. For the order $k$ of $x$ this gives $c^k = e$. The order of $c$ is a power of $q$ and divides $k$, a power of $p$. So $c = e$. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A finite group is nilpotent exactly if the machine $y \mapsto [y, x]$ always reaches $e$. So one pair of elements shows that a group is not nilpotent.
- If all smaller subgroups are nilpotent, the group need not be. But then it has two primes, a normal Sylow subgroup $Q$, and one cyclic Sylow subgroup that moves $Q$.
- The way of proving: take the smallest group without the property. If its shape is known, one has to check only this shape.
- If $x$ moves $v$ by $c$ and does not move $c$, then $c^k = e$ for the order $k$ of $x$.
- In infinite groups the machine can always stop, although no number of rounds is enough for all.
:::

*What comes next?* If all commutators commute with everything, the machine stops after two rounds at the latest. [What can one calculate in such groups](/read/dev.grp.nilpotent.heisenberg.ten-thousand)? For matrices with $AB - BA$ in place of the commutator there is a theorem that looks the same, by Friedrich Engel. But [there the proof is another one](/atom/ring.lie.engel), and neither gives the other.

## Problems

:::write in-fitting proof | Those who always stop
Let $G$ be a finite group and $x$ an element of the largest nilpotent normal subgroup $F$. Show that the machine with this $x$ stops for every $y \in G$. How does this explain what the turns do in $S_3$?
+++ hint
Where does the first commutator lie?
+++
As $F$ is normal, $yxy^{-1} \in F$, so $[y, x] = yxy^{-1} \cdot x^{-1}$ lies in $F$. From then on the machine runs in the nilpotent group $F$, with $x \in F$. So it stops.

In $S_3$ the group $F$ consists of the turns. So for a turn $x$ the machine always stops, whatever $y$ is.
:::

::problem x.grp.quiet.games-without-end
