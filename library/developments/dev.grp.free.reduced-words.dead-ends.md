---
id: dev.grp.free.reduced-words.dead-ends
title: Does it matter in which order one cancels?
status: draft
commission: the reading "what-word-cannot-shortened" of the inquiry "free" in docs/proposals/levels
mathematics: dev.grp.free.reduced-words.dead-ends/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Here are two games with words. In the first one there are the letters $a$ and $b$, and *you may strike out the block $aba$* wherever it stands. What is left closes up.

In the second game each letter has a partner, $a^{-1}$ for $a$ and $b^{-1}$ for $b$. *You may strike out a letter together with its partner* if the two stand side by side, in either order.

Whoever cannot strike out anything any more has finished. Play the first game with $ababa$, twice and in different ways. Then play the second with
$$a\,b\,b^{-1}\,b\,a^{-1}\,a\,b^{-1}\,a^{-1}\,b .$$

:::write guess line | Two players
Two people play the same game with the same word, each as they like. Is there a word with which they can end differently? Is there one with which they can even end with words of different lengths? Say it for both games. You may choose the word.
:::

## The first game

In $ababa$ the block $aba$ stands twice, at the beginning and at the end. Strike out the first one, and $ba$ is left. Strike out the last one, and $ab$ is left. Both players have finished, with different words.

:::atom grp.letters.eg-aba | The order matters
In the game with $aba$ the word $ababa$ can end as $ab$ and as $ba$.
:::

What went wrong? The two blocks share the $a$ in the middle. Whoever takes the one block destroys the other.

In the second game two pairs can share a letter too, as in $a\,a^{-1}\,a$. But here it does not matter which pair one takes, for $a$ is left in both cases. This gives some hope. But a long word can offer many moves, and a move can bring a new pair together. Must one compare all of them? [One can do it that way][^diamond]. There is a view of the game in which nothing has to be compared.

[^diamond]: *Comparing moves.* Suppose that each game ends, and that after any two first moves the two players can come to the same word by further moves, or have it already. Then the end does not depend on the way. This is known as [the *diamond lemma*](/atom/grp.free.confluence-lemma). For the second game it goes by induction on the number of letters. If there is no move, nothing is to be shown. Let two games begin with different first moves. If the two pairs share a letter, the same word is left, as in $a\,a^{-1}\,a$. If they do not, each player can strike out the other pair next, and both have the same word $w'$. Finish $w'$ in some way. The words after the first moves are shorter, so by induction every way to finish them leads to the same end as the way through $w'$. In the first game the two moves in $ababa$ lead to $ba$ and $ab$, and there both games are over.

## A town without round trips

Think of a town in which four roads meet at each crossing. They are called $a$, $a^{-1}$, $b$ and $b^{-1}$. If you walk along a road $a$, then at the other end the same road is called $a^{-1}$, because it leads you back. And there is one more rule: *in this town no walk leads round.* Whoever comes back to a crossing has walked some road back again.

[Such a town is easy to build][^tree]. Its crossings are the words that are finished in the second game, which we call *reduced words*. We begin at the empty word, which we write $\epsilon$. Let $r$ be such a word and $y$ one of the four letters. If $ry$ is reduced, the road $y$ leads from $r$ to $ry$. If it is not, then $r$ ends with the partner of $y$, and the road $y$ leads to $r$ without this last letter. For example, from $ab$ the road $a$ leads to $aba$, and the road $b^{-1}$ leads back to $a$.

[^tree]: ![tree]
  The crossings that can be reached from $\epsilon$ with at most three steps. To the right is $a$, up is $b$. The word $ab^{-1}a$ is marked.

:::pause
Why does the road $y^{-1}$ lead back from the end of the road $y$ to its beginning?
+++
If $ry$ is reduced, it ends with $y$. So the road $y^{-1}$ takes this letter away again. If $r = r'y^{-1}$, the road $y$ has led to $r'$. The word $r'$ does not end with $y$, because $r$ is reduced. So the road $y^{-1}$ leads to $r'y^{-1} = r$.
:::

And why does no walk lead round? On a round trip there would be a crossing whose word has the most letters. The walk would come to it from a shorter word and leave it to another shorter word. But a word has only one shorter neighbour, itself without its last letter.

In mathematics a net of crossings and roads in which any two crossings are joined by a walk and no walk leads round is called a *tree*.

:::atom grp.free.tree-of-reduced-words | The town is a tree
The reduced words in $a$, $b$ and their partners, joined as above, form a tree. Each word except $\epsilon$ has exactly one shorter neighbour. The number of letters of a word is its distance from $\epsilon$.
:::

Now read any word as a walk. Begin at $\epsilon$, and with each letter go along the road with this name. *Then a letter beside its partner is a step out and straight back.* And the walk of a reduced word only ever goes further out. It ends at the crossing that has this word as its name.

::live grp-free/walk

:::write order proof | The end of the walk
Show with this picture that all ways to finish a word leave the same reduced word.
+++ hint
What happens to the end of the walk if a pair is struck out?
+++ hint
Where does the walk of a reduced word end?
+++
Let the word be $p\,y\,y^{-1}q$. After $p$ the walk stands at some crossing $v$. It goes along the road $y$ and comes back to $v$, and then it goes on with $q$. If the pair is struck out, the walk goes from $v$ on with $q$ at once. So it ends at the same crossing.

If a word is reduced, no road is walked back, and its walk ends at the crossing with the name of this word. For after the letters $y_1 \cdots y_{i-1}$ it stands at the word $y_1 \cdots y_{i-1}$, which does not end with $y_i^{-1}$, so the next letter is added.

Each move takes away two letters, so every game ends, and what is left is a reduced word. If a word $w$ has been finished as $r$, the walk of $w$ ends at $r$. It has only one end. So $r$ does not depend on the moves.
:::

:::atom grp.free.reduced-words | One end for each word
From every word one gets exactly one reduced word by striking out pairs, whatever the order. We call it the *reduced form* of the word.
:::

The walk also shows how to finish a word fast. Go through it once from left to right and write down the crossing at which you stand. If the next letter is the partner of the last letter written, take this one away. Otherwise add the next letter. For $a\,b\,b^{-1}\,b\,a^{-1}\,a\,b^{-1}\,a^{-1}\,b$ this gives $a$, $ab$, $a$, $ab$, $aba^{-1}$, $ab$, $a$, $\epsilon$ and $b$. So only $b$ is left.

:::recall guess
In the first game two players can end with different words, as with $ababa$, and even with words of different lengths. From $aababa$ one player comes to the empty word, by way of $aba$, and the other one is stuck at $aab$. In the second game neither can happen.
:::

::drills reduce

## Can one calculate with words?

Take two reduced words, write one after the other, and find the reduced form. For example
$$ab \ast b^{-1}a = a a, \qquad ab^{-1} \ast ba^{-1} = \epsilon .$$
Is this a group? The empty word $\epsilon$ changes nothing. The word $ab^{-1}a$ is undone by $a^{-1}ba^{-1}$, for one reads backwards and takes the partner of each letter. What about $(u \ast v) \ast w = u \ast (v \ast w)$?

One would like to argue as follows. Cancelling happens only at the two places where the words meet, between $u$ and $v$ and between $v$ and $w$. These places have nothing to do with each other, so the order does not matter.

:::pause no
Is this argument right?
+++
No. Take $u = ab$, $v = b^{-1}$, $w = a^{-1}$. From $v$ nothing is left. Then $a$ meets $a^{-1}$, two letters that were not neighbours at first. The two places have become one.
:::

The argument has a gap. For $v$ may vanish completely while letters of $u$ and of $w$ are left, and then these meet. But we need not look at the places any more.

:::write associative short | Without looking at places
Show $(u \ast v) \ast w = u \ast (v \ast w)$ with the theorem on the reduced form.
+++ hint
Write all three words one after the other. How can one finish this long word?
+++
Look at the word $uvw$. If one first plays only in the part $uv$ until it is finished, one has $(u \ast v)w$, and if one goes on, one ends with $(u \ast v) \ast w$. If one plays first in the part $vw$, one ends with $u \ast (v \ast w)$. Both are the reduced form of the *same* word $uvw$, and there is only one.
:::

*Nothing here depends on the two letters $a$ and $b$.* Let $X$ be any set, and give each $x$ in $X$ a new partner $x^{-1}$, whose partner is $x$. The town, the walk and the argument above need only that the partner of the partner is the letter itself. The inverse of a reduced word is the word read backwards with the partner of each letter. This is reduced too, for a pair in it would give a pair in the first word. If one writes the two one after the other, in either order, everything vanishes from the middle outwards. And each reduced word is the product of its letters. So we have shown:

:::atom grp.free.reduced-words-form-a-group | The free group
The reduced words in the letters of a set $X$ and their partners form a group. The product is the reduced form of the one word after the other. The letters generate it, and $x^{-1}$ is the inverse of $x$.
:::

It is called [the *free group* on $X$][^loud], and we write $F(X)$. With $n$ letters it is also called $F_n$. From now on we write $uv$ for the product again.

[^loud]: *Why free?* Between the letters no equation holds except those that hold in every group, whatever elements one takes for the letters. For let two words be equal in $F(X)$. Then they have the same reduced form. Put any elements of any group in the place of the letters, and their inverses in the place of the partners. Striking out a pair does not change the value of the product, so the two words have the same value there too. So $aa^{-1} = e$ holds, but $ab = ba$ does not, since two different reduced words are two different elements.

So in $F(a,b)$ one can see at once whether two products are equal. Finish both words and compare them letter by letter. In [other groups](/read/dev.grp.portrait.false-same-group-same-figure.different-roads) this can be hard.

::drills products

## How often does everything vanish?

Write down four letters by chance. Each time choose one of $a, a^{-1}, b, b^{-1}$ with the probability $\frac14$, independently of what stands there already. Then all words with four letters are equally likely. How often can the whole word be struck out? In the town this means that a walk with four steps ends where it began.

:::pause
How many of the $4^4 = 256$ words are these?
+++
$28$. After two steps the walk either is back, in $4$ of the $16$ cases, or it is at a crossing at distance two, in $12$ cases. In the first case it must go out and back once more, and there are $4 \cdot 4 = 16$ such words. In the second case the last two steps must be the way back, and this gives $12$ words.
:::

With eight letters it is only [$2092$ of $65536$][^eight], about three in a hundred. At each crossing except the first, three of the four roads lead further away and only one leads back. A return is always possible, but the walker [gets lost in the end][^lost], with probability $1$. In [a town with streets like squared paper][^grid] they would come back much more often.

[^eight]: Cut the walk in the middle, and read the second half backwards. Then two walks with four steps lead from the beginning to the same crossing. There are $28$ walks with four steps to the beginning. There is one to each of the $4\cdot3^3 = 108$ crossings at distance four. The other $256 - 28 - 108 = 120$ end at the $12$ crossings at distance two. No such crossing is preferred, because the town looks the same from the beginning if one exchanges the four roads there, or the three further roads at a neighbour. So there are $10$ to each. This gives $28^2 + 12\cdot10^2 + 108\cdot1^2 = 2092$.

[^lost]: Give a walk that ends at the distance $d$ the weight $3^{-d/2}$. It can be continued in four ways. If $d \ge 1$, the weights of these four have the sum $3\cdot3^{-(d+1)/2} + 3^{-(d-1)/2} = 2\sqrt3\cdot3^{-d/2}$. If $d = 0$, the sum is $\frac4{\sqrt3}$, which is less than $2\sqrt3$. So all walks with $n$ steps have together at most the weight $(2\sqrt3)^n$. A walk that ends at a distance of at most $R$ has at least the weight $3^{-R/2}$. So among the $4^n$ walks the part of these is at most $3^{R/2}\bigl(\frac{\sqrt3}2\bigr)^n$. The sum of these numbers over all $n \ge N$ tends to $0$ as $N$ grows. So with probability $1$ the walker leaves each distance $R$ behind for good at some time.

[^grid]: There $a$ and $b$ may be exchanged. With four steps $36$ of $256$ walks come back: $6$ go twice right and twice left in some order, $6$ go twice up and twice down, and $4! = 24$ go once in each direction. If a walker never stops, then with probability $1$ they come back infinitely often. This is *Pólya's theorem*. Here is the reason. The numbers $x+y$ and $x-y$ each change by $1$ or $-1$ with every step, independently of each other. So after $2n$ steps the probability to be back is $\bigl(\binom{2n}n 4^{-n}\bigr)^2$, and by Stirling's formula this is about $\frac1{\pi n}$. The sum over all $n$ is infinite, so the expected number of visits to the beginning is infinite. If the probability $p$ of ever coming back were less than $1$, the expected number would be $1 + p + p^2 + \cdots$, which is finite. So $p = 1$, and after each return the same holds again.

::drills walks

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A word is a walk in a tree. A letter beside its partner is a step out and straight back.
- Striking out does not move the end of the walk. So each word has exactly one reduced form.
- To finish a word, go through it once from left to right.
- The reduced words form the free group. To see that a word is not the identity, finish it, and look whether something is left.
- If a rule seems obvious because two places are far apart, ask what happens when nothing is left between them.
:::

:::write from-memory proof | One end, from memory
Show without looking back that from each word in $a$, $b$ and their partners exactly one reduced word can be reached by striking out pairs.
+++
Build the town whose crossings are the reduced words. The road $y$ leads from $r$ to $ry$, or, if $r$ ends with $y^{-1}$, to $r$ without this letter. The road $y^{-1}$ leads back. Read a word as a walk from $\epsilon$. If a pair $y\,y^{-1}$ is struck out, a step out and straight back is left out, and the end of the walk stays the same. The walk of a reduced word $r$ ends at the crossing $r$, since each letter is only added. So every reduced word that can be reached from $w$ is the end of the one walk of $w$. And one is reached, since each move takes away two letters and the game must stop.
:::

## Problems

:::write mirrors proof | A third game
In this game there are only the letters $a$ and $b$, without partners. *You may strike out $aa$ and $bb$.*

(a) Which words are finished?

(b) Show that the order does not matter here either. How does the town look in which one walks?

(c) The finished words form a group, as before. Find two reflections of the line of numbers $\mathbb R$ that generate a group with the same table.
+++ hint
Each letter is its own partner. How many roads lead away from each crossing?
+++ hint
For (c), let $a$ and $b$ be the reflections in two different points. What is $ab$?
+++
(a) Those in which $a$ and $b$ alternate. For each $n \ge 1$ there are two with $n$ letters, one that begins with $a$ and one that begins with $b$. And there is the empty word.

(b) The crossings are the finished words. From $r$ the road $y$ leads to $ry$, or, if $r$ ends with $y$, to $r$ without its last letter. At each crossing two roads meet, one $a$ and one $b$. So the town is a single endless street, on which roads $a$ and $b$ alternate. If one walks a road $y$ twice, one is back at the same place. So striking out $yy$ does not move the end of the walk, and the walk of a finished word ends at this word. The rest is as before.

(c) Let $a$ be the reflection $x \mapsto -x$ and $b$ the reflection $x \mapsto 2 - x$. Then $aa$ and $bb$ are the identity, so each word has the same value as its finished form. With $b$ first and then $a$ one gets $ab\colon x \mapsto x - 2$, and $(ab)^k$ is $x \mapsto x - 2k$. An alternating word with an even number of letters, not empty, is $(ab)^k$ or $(ba)^k = (ab)^{-k}$ with $k \ge 1$, so it is a translation that moves every number. An alternating word with an odd number of letters is a reflection, since $x$ gets a minus sign. So only the empty word is the identity. If two finished words $u$ and $v$ had the same value, then $uv^{-1}$ would have the value of the identity, so its finished form would be empty, and $u = v$. So the groups have the same table. (This group is called the *infinite dihedral group*. Two mirrors of a regular polygon make [its finite relatives](/read/dev.grp.zoo.dn-two-involutions.two-mirrors).)
:::

:::write own-words proof | Words that move words
Let $R$ be the set of all reduced words in $a, b$ and their partners. For each letter $y$ let $\lambda_y \colon R \to R$ be the map that puts $y$ at the *left* end of a word and strikes out, if a pair has come about.

(a) Show that $\lambda_y$ is a permutation of $R$.

(b) For a word $w = y_1 \cdots y_k$ let $\lambda_w = \lambda_{y_1} \circ \cdots \circ \lambda_{y_k}$, so the last letter comes first. Show that $\lambda_w$ does not change if a pair in $w$ is struck out, and that $\lambda_w(\epsilon)$ is the reduced form of $w$.

(c) Conclude that $F(a,b)$ is isomorphic to a group of permutations of the set $R$.
+++ hint
In (a), what does $\lambda_{y^{-1}}$ do after $\lambda_y$?
+++
(a) If $r$ does not begin with $y^{-1}$, then $\lambda_y(r) = yr$, and $\lambda_{y^{-1}}$ takes the $y$ away again. If $r = y^{-1}r'$, then $\lambda_y(r) = r'$. This word does not begin with $y$, as $r$ is reduced, and so $\lambda_{y^{-1}}(r') = y^{-1}r' = r$. So $\lambda_{y^{-1}} \circ \lambda_y$ is the identity for each letter $y$, also for $y^{-1}$ in place of $y$. So $\lambda_y$ has an inverse.

(b) By (a) the two neighbours $\lambda_y \circ \lambda_{y^{-1}}$ can be left out. So $\lambda_w = \lambda_r$, where $r$ is the reduced form of $w$. If one builds a reduced word $r$ from the right, letter by letter, no pair comes about. So $\lambda_r(\epsilon) = r$.

(c) Send $u \in F(a,b)$ to $\lambda_u$. The product $u \ast v$ is the reduced form of $uv$, so by (b) it goes to $\lambda_{uv} = \lambda_u \circ \lambda_v$. If $\lambda_u = \lambda_v$, apply both to $\epsilon$. Then $u = v$. So this is an injective homomorphism into the group of all permutations of $R$.
:::

:::write lengths short | How many words are there?
How many reduced words with $n \ge 1$ letters are there in $a$, $b$ and their partners? And in $k \ge 1$ letters and their partners? Up to which length must one go in $F(a,b)$ to have more than a million elements?
+++
The first letter can be any of $2k$, and each following one any letter except the partner of the one before. So there are $2k(2k-1)^{n-1}$, and for $k = 2$ this is $4 \cdot 3^{n-1}$. Together with the empty word there are $1 + 4(1 + 3 + \dots + 3^{n-1}) = 2 \cdot 3^n - 1$ words with at most $n$ letters. For $n = 11$ this is $354293$, and for $n = 12$ it is $1062881$. So one must go up to length $12$.
:::
