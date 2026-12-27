---
id: comb.order.hall
status: draft
says: |-
  Finitely many people each name the things that would suit them, and each names only finitely many. Everybody can get a suitable thing of their own **if and only if** no group of people is too large for what it wants: for every group $S$ of people, *at least* $|S|$ different things suit somebody in $S$.
needs: 'Finite sets and the number of their elements. Nothing else.'
techniques:
  - atom: tech.choose-an-extremal-object
    name: Take the best partial solution
    says: 'Serve as many people as possible. If somebody is still left over, look at why the solution cannot be improved. The reason is often a proof that nobody else could do better.'
  - name: Move everybody along a path
    says: 'If the thing you want is taken, ask its owner whether something else would do. A chain of such questions that ends at a free thing serves one person more, and nobody loses.'
  - atom: tech.strengthen-the-statement-to-induct
    name: Look where the condition is tight
    says: 'In an induction ask whether some group has exactly as many things as it needs. If there is one, it must be served from its own things, and the problem falls into two smaller ones. If there is none, there is room for a free choice.'
neighbours:
  same:
    items:
      - atom: comb.order.konig
        name: König’s theorem on matchings and covers
        says: 'The largest number of pairs of a person and a suitable thing, in which nobody and nothing occurs twice, equals the smallest number of people and things that together touch all suitable pairs. Each of the two theorems follows from the other in a few lines.'
  stronger:
    items:
      - atom: comb.order.hall-infinite
        name: Infinitely many people
        says: 'It remains true for infinitely many people, if each names only finitely many things. The condition is then needed for the finite groups only.'
      - atom: comb.matroids.rado
        name: Independent representatives
        says: 'Each person wants a vector from a list, and the chosen vectors shall be independent. Replace the number of things by the dimension of what they span.'
      - atom: comb.order.max-flow
        name: The largest flow and the smallest cut
        says: 'Things may be there in several copies, and people may need several. The narrowest place decides how much can pass.'
  weaker:
    items:
      - atom: comb.order.regular
        name: Everybody has $k$ wishes, and everything is wished for $k$ times
        says: 'With $k \ge 1$ the condition holds by itself, and everybody can be served. In this way one fills Latin squares row by row.'
  elsewhere:
    items:
      - atom: comb.order.menger
        name: Menger’s theorem on paths
        how: this is a case of it
        says: 'Join a starting point to all people and all things to an end point. Paths that share nothing between are the same as people with things of their own.'
      - atom: geo.convex.birkhoff
        name: Mixtures of permutations
        how: carried over by looking at which entries are not $0$
        says: 'A square table of numbers that are at least $0$, with all rows and columns adding up to $1$, is a mixture of permutations. Hall’s theorem finds the permutations one after the other.'
  confused:
    items:
      - atom: comb.order.stable
        name: Stable matchings
        says: 'There everybody would take anything, but likes some things better than others. One asks that nobody has a reason to exchange. Here one asks only that everybody gets something that suits them.'
      - atom: comb.order.false-infinite-hall
        name: The condition is enough for infinite lists of wishes
        says: 'False. One person who would take any of the things $1, 2, 3, \dots$, and for each $n$ one person who wants only the thing $n$: this cannot be done.'
  next:
    items:
      - atom: comb.order.dilworth
        name: Dilworth’s theorem
        says: 'The smallest number of chains that cover a finite ordered set is the largest number of elements of which no two can be compared.'
      - atom: comb.order.common-representatives
        name: Common representatives of left and right cosets
        says: 'If a subgroup has finitely many cosets, the same elements can represent the left ones and the right ones.'
---

## Who takes which night?

:::note
![nights]
*Three people, two nights.* Lines lead from each person to the nights that suit them. The three dark dots above have only the two dark dots below.
:::

Five friends want to look after a sick neighbour, one night each, from Monday to Friday. Each says which nights are possible.

| Friend | Nights that suit |
| --- | --- |
| Ada | Monday, Tuesday |
| Bruno | Tuesday |
| Chiara | Monday, Tuesday |
| Dario | Monday, Wednesday, Thursday, Friday |
| Elsa | Tuesday, Thursday |

They try it out for a while. Whatever they do, somebody is left without a night. How can they be sure that they have not just been unlucky?

Look at Ada, Bruno and Chiara. Together they have only Monday and Tuesday. Three people, two nights: it cannot work, and nobody needs to try all possibilities to see it. If you find such a group, everybody is convinced at once.

But must there be such a group? Perhaps there are plans that fail for some hidden reason, through the wishes of all people together, although each group taken by itself has enough. The theorem says: *no*. If it cannot be done, there is a group that is too large for its wishes. The obvious obstacle is the only one.

| Who needs something | What suits them | What one gets |
| --- | --- | --- |
| friends | nights that are possible for them | a plan |
| the $13$ piles into which a pack of cards was dealt | the ranks that occur in a pile | one card from each pile, all of different ranks |
| the columns of a half-filled Latin square | the symbols that are still missing in a column | one more row |
| the left cosets of a subgroup of a finite group | the right cosets that meet them | elements that represent both |
| the subsets of a set of $7$ things that have $3$ elements | the subsets with $4$ elements that contain them | a larger partner for each of them, all different |

::drills apply

## The move it allows

A plan can be checked at a glance. A reason why there is no plan can also be checked at a glance: one names the group. The theorem says that one of the two always exists. So nobody ever has to say “I have tried everything”.

To *use* it in a proof, one shows that no group can be too large. Often one counts lines. Suppose that at a dance each of finitely many women knows exactly three of the men, and each man knows exactly three of the women. Can all women dance at the same time, each with a man she knows?

Take any group $S$ of women, and draw a line for each acquaintance. From $S$ go $3|S|$ lines. They all end at men that somebody in $S$ knows. There are $|N(S)|$ of these, and at each of them end at most three lines. So $3|S| \le 3|N(S)|$, and $|S| \le |N(S)|$. No group is too large, and all can dance. We have not said *how*, and we have not looked at a single acquaintance.

## Three proofs

Write $N(S)$ for the set of all things that suit somebody in the group $S$. One direction is clear: if everybody in $S$ gets a thing of their own, these are $|S|$ different elements of $N(S)$. So let $|N(S)| \ge |S|$ for every group $S$. We want a plan.

**Moving along a path.** Serve as many people as possible, and suppose that somebody, say $a_0$, gets nothing. Everything that suits $a_0$ is taken, or one could serve one person more. Ask the owners of these things what else would suit them. If that is taken too, ask its owners, and so on. Suppose that one of the questions leads to a free thing. Then follow the chain of questions back: each person on it takes the next thing, and passes on their own. Now $a_0$ is served as well, and nobody has lost anything. This contradicts “as many as possible”. So the questions lead only to things that are taken. Let $S$ consist of $a_0$ and all who were asked. All that suits somebody in $S$ is owned by somebody in $S$ other than $a_0$. So $|N(S)| \le |S| - 1$, and the group $S$ is too large.

**Where it is tight.** Use induction on the number of people. If there is nobody, there is nothing to do. *First case:* every group, except the empty one and the group of all, has at least one thing more than it needs. Give some person any suitable thing. Each group of the others loses at most one thing, so none of them becomes too large. By induction the others can be served. *Second case:* some group $S$, neither empty nor everybody, has exactly $|S|$ things. By induction it can be served, and it uses up all of $N(S)$. Is there enough left for a group $T$ of the others? The groups $S$ and $T$ together have at least $|S| + |T|$ things, and only $|S|$ of them are gone. So by induction the others can be served from the rest.

**Crossing out wishes.** Cross out wishes as long as no group becomes too large. We show that one can go on until everybody has exactly one wish left. Then the wishes are all different, since no two people are too many for their wishes, and we have the plan. So let $a$ have two wishes, $x$ and $y$, and suppose that neither can be crossed out. If $x$ is crossed out, some group becomes too large. It must contain $a$, so it consists of $a$ and a group $S$ without $a$. In the same way $y$ gives a group $T$. Let $P$ be what suits somebody in $S$, or $a$ after $x$ is crossed out, and $Q$ the same for $T$ and $y$. So $|P| \le |S|$ and $|Q| \le |T|$. Together $P$ and $Q$ contain all that suits $a$ and the groups $S$ and $T$. In common they have at least all that suits somebody in both $S$ and $T$. So
$$\begin{aligned} |S| + |T| &\ge |P| + |Q| = |P \cup Q| + |P \cap Q| \\ &\ge \left(|S \cup T| + 1\right) + |S \cap T| = |S| + |T| + 1 . \end{aligned}$$
That is impossible.

::proofs hall-three

:::note
*Three uses of one condition.* The first proof uses it once, for a group that it has found. The second uses it for all groups at each step. The third asks which groups are at the limit.
:::

All three use the condition for groups that nobody has named beforehand. They differ in what they do with a group that is *tight*, one that has exactly as many things as people.

*Moving along a path* does not look for tight groups. It improves a plan, step by step. Each round of questions serves one person more or finds a group that is too large. So this proof is a method, and a quick one, also for thousands of people. It is the only one of the three that hands you the reason if there is no plan.

*Where it is tight* explains the structure. A tight group must be served from its own things. It cuts the problem in two, and between two cuts there is freedom.

*Crossing out* uses only one fact about numbers of things, the inequality
$$|N(S \cup T)| + |N(S \cap T)| \le |N(S)| + |N(T)| .$$
The dimension of the span of $N(S)$, if the things are vectors, satisfies the same inequality. So this proof also finds *independent* vectors, one for each person. From the inequality one also sees that, if the condition holds, the union and the intersection of two tight groups are tight again. So the tight groups of the second proof form a family of their own.

| If one asks for … | moving along a path | where it is tight | crossing out |
| --- | --- | --- | --- |
| a plan for a thousand people | finds it in few steps | has to look at very many groups | has to look at very many groups |
| the reason if there is no plan | names a group | does not name one | does not name one |
| independent vectors in place of different things | not as it stands | not as it stands | after a change of one word |
| infinitely many people | “as many as possible” has no clear meaning | the induction does not begin | one may never come to an end |

::drills which-proof

## No word can be spared

Here is the proof with paths, line by line. Take a condition away, and say which line falls first.

::bench comb.order.hall

The condition speaks of *every* group, and this cannot be made weaker in the obvious ways.

| Suppose one only knows … | this can happen |
| --- | --- |
| that everybody has a wish | two people both want only Monday |
| that every *two* people have two things between them | three people have the wishes Monday and Tuesday, and nothing else |
| that all people *together* have enough | two want only Monday, and a third would take Tuesday, Wednesday or Thursday |

::drills careful

::drills sizes

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write missing proof | How many must go without?
Each of finitely many people names finitely many things. Let $d \ge 0$ be a whole number, and let $|N(S)| \ge |S| - d$ for every group $S$. Show that all but at most $d$ people can get a suitable thing of their own.
+++ hint
Buy $d$ more things that suit everybody.
+++
Add $d$ new things, and let each of them suit everybody. A group $S$ that is not empty now has $|N(S)| + d \ge |S|$ things, and the empty group needs none. By Hall’s theorem everybody can get something. At most $d$ people have one of the new things. Take these things away again. All others have a suitable thing of their own.
:::

:::write sizes proof | A partner that is one larger
Let $0 \le k < \frac n2$. Show that one can assign to each subset with $k$ elements of a set with $n$ elements a subset with $k + 1$ elements that contains it, and that different subsets get different partners.
+++ hint
Draw a line from each small subset to each larger one that contains it. How many lines leave a small subset, and how many arrive at a larger one?
+++
Each subset with $k$ elements lies in $n - k$ subsets with $k + 1$ elements, one for each element that can be added. Each subset with $k + 1$ elements contains $k + 1$ subsets with $k$ elements. Let $S$ be a family of subsets with $k$ elements, and $N(S)$ all those larger subsets that contain one of them. The $(n - k)|S|$ lines from $S$ end in $N(S)$, and at each place at most $k + 1$ of them. So $(n - k)|S| \le (k + 1)|N(S)|$.

From $k < \frac n2$ we get $2k + 1 \le n$, so $k + 1 \le n - k$, and hence $|S| \le |N(S)|$. By Hall’s theorem there is such an assignment.
:::

::problem x.comb.order.cards
