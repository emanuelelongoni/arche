---
id: dev.grp.obey.lamps.million-rules
title: Does a group with finitely many generators always need only finitely many rules?
status: draft
commission: the reading "can-finite-list-suffice" of the inquiry "presentations" in docs/proposals/levels
mathematics: dev.grp.obey.lamps.million-rules/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

A street goes on without end in both directions. There is a house for every whole number, and in front of every house stands a lamp. You stand at the house $0$, and you know two commands:

- $t$: walk one house to the right,
- $a$: press the switch of the lamp in front of you.

[A word is a list of commands][^street], read from left to right. So $t^3at^{-3}$ means: walk three houses, press the switch, walk back.

[^street]: ![street]
  The result of $a\,t^2\,a\,t^{-3}\,a$. Three lamps have been switched, and you end at the house $-1$.

Which rules hold in this street? Pressing twice changes nothing, so $a^2 = e$. And whether one first switches the lamp here and then the one $k$ houses further, or the other way round, makes no difference:

$$(R_k) \qquad a \text{ and } t^k a t^{-k} \text{ commute, for } k = 1, 2, 3, \dots$$

These are infinitely many rules.

:::write guess line | Are so many needed?
Suppose you have written down $a^2 = e$ and the rules $R_1$ up to $R_{1\,000\,000}$. Does the next one, $R_{1\,000\,001}$, follow from them?
:::

## What it means that a rule follows

An infinite list proves nothing by itself.

:::pause
Which group has the infinite list $\langle a \mid a^2, \; a^4, \; a^6, \; a^8, \dots \rangle$? Which finite list describes it as well?
+++
All relators are powers of the first one. So they follow from $a^2$, and the group is $\langle a \mid a^2 \rangle$, with two elements.
:::

And in our street too something seems to follow. The rule $R_1$ says that neighbouring lamps do not disturb each other, wherever they stand, and $R_2$ says it for lamps that are two houses apart. Why should lamps that are far apart disturb each other, if near ones do not?

*To show that a rule does not follow from others, one needs a model in which the others hold and this one fails.* For if $R_m$ followed from the others, it would hold in every group in which they hold. So we look for a street in which distant lamps do disturb each other.

## A false street

Two lamps never disturb each other, because each has its own two states. *So let us take something other than lamps.* At every house let three things lie side by side, on the places $1$, $2$ and $3$. The command $t$ shifts everything by one house. The command $a$ exchanges things, but at two houses only:

- at the house $0$ it exchanges the things on the places $1$ and $2$,
- at the house $m$ it exchanges the things on the places $2$ and $3$.

More precisely, $\tau$ and $\alpha$ are permutations of all places. For them the right factor of a product acts first. The permutation $\tau$ sends the place $x$ of the house $i$ to the place $x$ of the house $i + 1$. The permutation $\alpha$ acts [at two houses][^false], and leaves all others as they are.

[^false]: ![false]
  At the top $\alpha$, below it $\tau^k\alpha\tau^{-k}$. The two exchanges of the second one have moved by $k$ houses. Only for $k = m$ do two different exchanges come together at one house.

:::pause
What does $\tau^k\alpha\tau^{-k}$ do, for $k \ge 1$? At which houses do both $\alpha$ and $\tau^k\alpha\tau^{-k}$ do something?
+++
It does the same as $\alpha$, but shifted by $k$. It exchanges $1$ and $2$ at the house $k$, and $2$ and $3$ at the house $m + k$. The permutation $\alpha$ acts at the houses $0$ and $m$. As $k \ge 1$, neither $k$ nor $m + k$ is $0$, and $m + k \ne m$. So a common house exists only if $k = m$, and it is the house $m$.
:::

So for $k \ne m$ the two permutations act on different houses, and they commute. For $k = m$ they meet at the house $m$. There one exchanges $2$ and $3$, and the other $1$ and $2$, and these two exchanges do not commute. Besides, $\alpha^2$ is the identity.

*So in the false street all rules hold except $R_m$ alone.* By [von Dyck's theorem](/read/dev.grp.free.von-dyck.two-short-rules) the group with all the other rules has a homomorphism to this group of permutations, and in it $R_m$ is broken.

::live grp-presentations/lamps

:::atom grp.obey.lamps | No rule follows from the others
For a set $S$ of positive whole numbers let $G_S = \langle a, t \mid a^2, \; R_k \text{ for } k \in S \rangle$. If $m \ge 1$ is not in $S$, then $R_m$ does not hold in $G_S$.
If $S$ is infinite, $G_S$ is not isomorphic to any group given by finitely many generators and finitely many relations.
Among the groups $G_S$ there are uncountably many no two of which are isomorphic.
:::

The first sentence is now proved. It even says more than we wanted. A million rules are not enough, and not even all rules except one are enough.

The rule $a^2 = e$ does not follow from the others either. Let $t$ be $e$, and let $a$ generate an infinite cyclic group. Then all $R_k$ hold, but $a^2 \ne e$.

The two other sentences are still to be shown.

:::recall guess
The next rule does not follow. In the false street with $m = 1\,000\,001$ all rules before it hold, and this one is broken.
:::

::drills street

## Would other letters do better?

Do the rules $a^2 = e$ and all $R_k$ describe the street completely? Put $a_i = t^iat^{-i}$. By the rules any two $a_i$ commute, and each has the square $e$. As $ta_i = a_{i+1}t$, every word can be brought into the form $a_{i_1}a_{i_2} \cdots a_{i_r}t^n$ with $i_1 < i_2 < \dots < i_r$. Here $r = 0$ is allowed. In the street this switches exactly the lamps $i_1, \dots, i_r$ and ends at the house $n$. So different forms do different things, and no rule is missing. This group is called the *lamplighter group*.

Let $G$ be this group, or any $G_S$ with an infinite $S$. With the letters $a$ and $t$, and with these relators, no finite part of the list is enough. *But there are other lists.* Perhaps somebody finds three clever elements that generate the same group, with only five rules among them.

:::atom grp.free.finitely-presented-on-any-generators | A finite list anywhere is a finite list everywhere
Let $G = \langle X \mid R \rangle$ with a finite set $X$ of letters and any set $R$ of relators. If $G$ has some presentation $\langle Y \mid S \rangle$ with finitely many letters and finitely many relators, then finitely many relators in $R$ are enough: all others follow from them.
:::

So one does not have to search. If the given list has no finite part that is enough, there is no finite list at all. A group that has one is called *finitely presented*.

*The proof translates back and forth.* Each letter $y$ is an element of $G$, so it is equal to a word $w_y$ in the letters $X$. Each letter $x$ is equal to a word $v_x$ in the letters $Y$. Now write down these relations between the letters in $X$:

- the relators of $S$, with $w_y$ written for each $y$,
- for each $x$ the relation $x = v_x$, again with $w_y$ written for each $y$.

These are finitely many, and all of them hold in $G$. Each of them follows from $R$. But [a consequence uses only finitely many relators](/read/dev.grp.free.von-dyck.two-short-rules), since it is a product of finitely many conjugates of relators and of their inverses. So there is a finite part $R_0$ of $R$ from which all of them follow.

:::pause
Let $G_0 = \langle X \mid R_0 \rangle$. Show that there is a homomorphism from $G$ to $G_0$ that sends each $x$ to $x$. Why are we finished then?
+++
In $G_0$ the words $w_y$ obey the relators $S$, by the choice of $R_0$. As $G$ is also the group $\langle Y \mid S \rangle$, there is a homomorphism $G \to G_0$ with $y \mapsto w_y$. In $G$ we have $x = v_x$. So $x$ goes to the word $v_x$ with $w_y$ for each $y$, and in $G_0$ this is $x$ again. So every relator in $R$, which is $e$ in $G$, is also $e$ in $G_0$. That is, all of $R$ follows from $R_0$. $\square$
:::

Now let $S$ be infinite. If $G_S$ were finitely presented, then $a^2$ and finitely many rules $R_k$ would be enough. But then every other $R_m$ with $m$ in $S$ would follow from them, and the false street says no. *So the group has no finite list, whichever letters one takes.*

## More groups than lists

So every rule may be demanded or left out for itself. For every set $S$ of distances there is a group $G_S$. There are as many such sets as there are ways to answer infinitely many questions with yes or no, and these cannot be numbered. For if $S_1, S_2, S_3, \dots$ were a list of all of them, the set of all $m$ that are not in $S_m$ would be missing. But perhaps many of these groups are isomorphic?

:::pause
Let $G$ be a group with countably many elements. Why are there only countably many sets $S$ for which $G_S$ is isomorphic to $G$? Use that $a$ and $t$ go to two elements of $G$.
+++
Let $G_S \cong G$. Then $a$ and $t$ correspond to two elements $g$, $h$ of $G$. From this pair one can read $S$. A number $m \ge 1$ belongs to $S$ exactly if $g$ commutes with $h^mgh^{-m}$, for by the false street $R_m$ fails in $G_S$ if $m$ is not in $S$. So different sets need different pairs. But a countable group has only countably many pairs.
:::

Every $G_S$ is countable. For each element is a word in $a$, $t$, $a^{-1}$ and $t^{-1}$, and there are only $4^n$ words of the length $n$. So each group belongs to only countably many sets $S$. There are uncountably many sets, and a countable union of countable sets is countable. *So there are uncountably many groups with two generators, no two of which are isomorphic.*

And how many finite lists are there? The names of the letters do not matter, so call them $x_1, \dots, x_d$. Then a finite list is a finite text, written with a fixed supply of finitely many signs, if one writes the numbers with digits. So up to the names of the letters there are only countably many. *Most groups with two generators have no finite list.* We found them with rules that can hardly look more harmless. For each distance we chose whether two switches so far apart may be exchanged or not.

::drills finite

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a relation does not follow from others, look for a model in which only this one is broken.
- An infinite list may be cut to a finite one or not. That it is infinite proves nothing.
- Whether a group with finitely many generators has a finite list does not depend on the finite set of generators. Take any list for it with finitely many letters. If the group has a finite list at all, finitely many relators of this one are enough.
- The group of the lamps in the street has two generators and no finite list.
- There are uncountably many groups with two generators, but only countably many finite lists, up to the names of the letters.
:::

## Problems

:::write memory proof | From memory
Let $m \ge 1$. Show that in $\langle a, t \mid a^2, \; R_k \text{ for all } k \ge 1 \text{ with } k \ne m \rangle$ the rule $R_m$ does not hold.
+++ hint
Three things at each house, and two exchanges that do not commute.
+++
Let $\tau$ and $\alpha$ be the following permutations of $\mathbb Z \times \{1, 2, 3\}$. Let $\tau(i, x) = (i + 1, x)$. Let $\alpha$ exchange $(0, 1)$ with $(0, 2)$ and $(m, 2)$ with $(m, 3)$, and leave everything else where it is. Then $\alpha^2$ is the identity. For $k \ge 1$ the permutation $\alpha_k = \tau^k\alpha\tau^{-k}$ exchanges $(k, 1)$ with $(k, 2)$ and $(m + k, 2)$ with $(m + k, 3)$.

A house at which both $\alpha$ and $\alpha_k$ do something is one of $0$, $m$ and one of $k$, $m + k$. As $k \ge 1$, this is possible only if $k = m$. So for $k \ne m$ they commute. By von Dyck's theorem there is a homomorphism from the group with $a \mapsto \alpha$, $t \mapsto \tau$.

For $k = m$ both act at the house $m$. First $\alpha$ and then $\alpha_m$ sends $(m, 3)$ to $(m, 2)$ and then to $(m, 1)$. First $\alpha_m$ and then $\alpha$ leaves $(m, 3)$ at first and then sends it to $(m, 2)$. So they do not commute, and $R_m$ does not hold in the group.
:::

:::write ring proof | Lamps round a pond
Let $n \ge 1$. Now $n$ houses stand round a pond, and after $n$ steps one is back again. Show that $\langle a, t \mid a^2, \; t^n, \; R_1, \dots, R_{n-1} \rangle$ has exactly $n \cdot 2^n$ elements.
+++ hint
Put $a_i = t^iat^{-i}$. What does it mean that $t^n = e$ for these elements, and why do any two of them commute?
+++ hint
Show that every element can be written as a product of some of the $a_i$, followed by a power of $t$. For the other direction count what the commands can do in the real street round the pond.
+++
Let $a_i = t^iat^{-i}$. As $t^n = e$, there are at most $n$ of them, $a_0, \dots, a_{n-1}$, and $a_i^2 = e$. For $i < j$ the elements $a_i$ and $a_j$ are the conjugates by $t^i$ of $a$ and $a_{j-i}$, and $1 \le j - i \le n - 1$. So they commute by $R_{j-i}$.

We have $ta_i = a_{i+1}t$, where $a_n = a_0$. So in every word all letters $t$ can be moved to the right. Then the word is a product of some $a_i$ and a power of $t$. As the $a_i$ commute and have the square $e$, each occurs at most once. So there are at most $2^n \cdot n$ elements.

On the other side let the commands act in the street with $n$ houses round the pond. The rules hold there. With a suitable word one can switch any set of lamps and then stop at any house. Different results come from different elements. There are $2^n$ sets of lamps and $n$ houses, so there are at least $2^n \cdot n$ elements.
:::

:::write finite-group proof | A finite group has a finite list
Let $X$ be a finite set and $R$ any set of words such that $G = \langle X \mid R \rangle$ is a finite group. Show that there is a finite part $R_0$ of $R$ with $\langle X \mid R_0 \rangle = \langle X \mid R \rangle$.
+++ hint
It is enough to find any finite list for $G$. Take one letter for each element of the group. Which finite table gives a rule for every two letters?
+++
Take a letter $y_g$ for each element $g$ of $G$, and as rules the whole multiplication table, $y_gy_h = y_{gh}$ for all $g, h$ in $G$. These are finitely many letters and relations. Let $T$ be the group with this list. Every element of $T$ is equal to some $y_g$: a product of two letters is a letter again, $y_e = e$ because $y_ey_e = y_e$, and $y_g^{-1} = y_{g^{-1}}$. So $T$ has at most as many elements as $G$. On the other hand $y_g \mapsto g$ is a homomorphism from $T$ onto $G$. So it is an isomorphism, and $G$ is finitely presented.

By the theorem that a finite list anywhere is a finite list everywhere, finitely many relators in $R$ are enough.
:::
