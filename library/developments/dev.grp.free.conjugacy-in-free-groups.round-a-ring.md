---
id: dev.grp.free.conjugacy-in-free-groups.round-a-ring
title: When are two words the same up to conjugation?
status: draft
commission: the reading "when-two-words-conjugate" of the inquiry "free" in docs/proposals/levels
mathematics: dev.grp.free.conjugacy-in-free-groups.round-a-ring/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Two elements $u$ and $v$ of a group are *conjugate* if $u = g\,v\,g^{-1}$ for some $g$. Is $a^2b^2$ conjugate to $b^{-1}ab^2ab$ in [the free group](/read/dev.grp.free.reduced-words.dead-ends) $F(a,b)$? The first word has four letters and the second one six. And is $abab$ conjugate to $a^2b^2$? They have the same letters equally often.

There are infinitely many $g$ to try. If one finds a good one, all is well. If one does not find one, one knows nothing.

:::write guess line | Without trying
What would you do with a word so that all its conjugates give the same result?
:::

## Two tests that are not enough

*First test.* Add up the exponents of $a$, and those of $b$. In $g\,v\,g^{-1}$ what comes from $g$ and from $g^{-1}$ cancels, so conjugate words have the same sums. This decides many questions at once. But $abab$ and $a^2b^2$ both have the sums $2$ and $2$.

*Second test.* Conjugation puts something in front of the word and its inverse behind it. So take it off again. If the first letter of a word is the inverse of the last one, strike out both, and go on until it is no longer so.

:::pause
Do this with $b^{-1}ab^2ab$. What is left? Compare it with $a^2b^2$.
+++
The first letter $b^{-1}$ and the last one $b$ are struck out. What is left is $ab^2a$. Here the first letter is not the inverse of the last one, so nothing more can be done. And $ab^2a$ is a different word from $a^2b^2$.
:::

Does that mean that they are not conjugate? Look at $ab$ and $ba$. In both nothing can be struck out, and they are different words. Still $ba = a^{-1}(ab)\,a$.

:::atom grp.free.false-cyclically-reduced-conjugates-are-equal | Nothing left to strike out
"If in two conjugate words the first letter is not the inverse of the last one, the words are equal."

No. $ab$ and $ba$ are conjugate.
:::

What happens when $ab$ becomes $ba$? The letter $a$ goes away in front and comes back behind. *As if front and back were the same place.*

## Write the word round a ring

So [write the letters round a ring][^ring], clockwise, and always read them clockwise too. Then there is no first and no last letter. One may begin to read at any bead, but one may not turn the ring over and read it backwards. Neighbours that are inverse to each other are struck out wherever they stand, also over the place where the word began.

[^ring]: ![ring]
  The ring of $a^2b^2$. Read from the top it gives $a^2b^2$, and from the next bead $ab^2a$.

::live grp-free/ring

:::write rotate short | Turning the ring
Show: if two words are read from the same ring, only from different places, they are conjugate. Find the $g$.
+++
The one word is $pq$ and the other one $qp$, where $p$ is the piece between the two places. Then $qp = p^{-1}(pq)\,p$.
:::

:::write strike short | Striking out
Show: a word is conjugate to every word that is left on the ring if one strikes out inverse neighbours round the ring.
+++
If the two neighbours stand side by side in the word, the word does not change as an element. If they are the last and the first letter, the word is $y\,w\,y^{-1}$, and $w$ is left, which is conjugate to it. Do this once for each pair.
:::

So each word is conjugate to a word on a ring on which no letter stands beside its inverse. Such a word is called [*cyclically reduced*][^cyc].

[^cyc]: *Cyclically reduced*: the word is reduced, and its first letter is not the inverse of its last one. The empty word is one too.

For the first question of the opening the two rings agree. For $abab$ and $a^2b^2$ nothing can be struck out, and the rings are different: on the first one letters $a$ and $b$ take turns, on the second one they do not. *But does this prove that they are not conjugate?*

## Peel off the conjugating element

This is the question that matters. If the rings are different, could a long and clever $g$ still carry one word into the other?

Let $c$ and $d$ be cyclically reduced, not empty, and let $d = g\,c\,g^{-1}$ with a reduced word $g$. We want to see that $d$ is on the ring of $c$.

:::pause
Suppose that $g$ is not empty and that in the long word $g\cdot c\cdot g^{-1}$ nothing cancels at the two seams. Why is this impossible?
+++
Then $gcg^{-1}$ is reduced as it is written, so it is the word $d$. But it begins with the first letter of $g$ and ends with its inverse. So $d$ would not be cyclically reduced.
:::

So something cancels at a seam. Let $y$ be the last letter of $g$, say $g = hy$. At the left seam $y$ meets the first letter of $c$, at the right seam the last letter of $c$ meets $y^{-1}$.

:::write peel proof | One letter less
Show that $y\,c\,y^{-1}$, after cancelling, is on the ring of $c$. Finish the proof with it.
+++ hint
If something cancels at the left seam, then $c = y^{-1}c'$. What is $ycy^{-1}$ then?
+++
*Left seam.* Then $c$ begins with $y^{-1}$, say $c = y^{-1}c'$. So $y\,c\,y^{-1} = c'\,y^{-1}$. This is $c$ with its first letter moved to the end.

*Right seam.* Then $c$ ends with $y$, say $c = c'y$. So $y\,c\,y^{-1} = y\,c'$. This is $c$ with its last letter moved to the front.

In both cases $c_1 = ycy^{-1}$ is read from the ring of $c$, and so it is cyclically reduced. And $d = h\,c_1h^{-1}$ with a word $h$ that has one letter less than $g$. Go on in the same way with $h$ and $c_1$. After as many steps as $g$ has letters, nothing of $g$ is left, and $d$ is a word on the ring of $c$.
:::

If $c$ is empty, then $d = geg^{-1} = e$, so $d$ is empty too, and both rings have no bead. So this case is settled as well.

Now take any two conjugate words and cancel each of them round its ring. What is left are two cyclically reduced words, which are conjugate again, so they are on the same ring. And the other way round, if the same ring is left for two words, then both are conjugate to the words on it, and so to each other. Each striking out takes away two letters. So in a conjugacy class the words on the ring are the shortest ones, and there are no others of this length: a word of this length on which something could be struck out would lead to a shorter one.

*However long $g$ is, it only turns the ring.* It may turn it round several times, but it does nothing else.

:::atom grp.free.conjugacy-in-free-groups | Conjugate words
Two words are conjugate in a free group exactly if the same ring, read in the same direction, is left after all cancelling round the ring. The shortest elements of a conjugacy class are the words on this ring.
:::

This is a procedure that always comes to an end: strike out, and compare one word with all turns of the other one. So $abab$ and $a^2b^2$ are not conjugate.

:::pause
Why does the same ring come out in whichever order one strikes out round the ring?
+++
What is left is conjugate to the word one began with. So two results are cyclically reduced and conjugate to each other, and by the theorem they are on the same ring.
:::

:::recall guess
Write the word round a ring and cancel round the ring. The ring that is left is the same for all conjugates.
:::

::drills rings

## Count the rings

The conjugacy classes of $F(a,b)$ are the rings of letters $a, a^{-1}, b, b^{-1}$ in which no letter stands beside its inverse. So one can count classes by counting rings.

With one letter there are four. With two letters there are $4 \cdot 3 = 12$ words, for the second letter may be anything but the inverse of the first one. The words $aa$, $bb$, $a^{-1}a^{-1}$ and $b^{-1}b^{-1}$ look the same after a turn. The other eight belong together in pairs, as $ab$ and $ba$. So there are $4 + 4 = 8$ rings.

:::pause
With three letters there are $28$ such words. How many rings are these?
+++
A word of three letters that looks the same after a turn by one place has three equal letters. There are four of these, and each is alone on its ring. The other $24$ words lie on their rings in threes, for if a turn by two places changed nothing, a turn back by one place would not either. So there are $4 + 8 = 12$ rings.
:::

The number $3$ of letters was convenient, because it is prime. Let a ring have a prime number $p$ of beads, and let it look the same after a turn by $k$ places with $0 < k < p$. Then all beads are equal. For if one goes on by $k$ places again and again, one comes to every bead. [The same idea with beads that may lie anywhere](/read/dev.grp.actions.lucas-congruence.rings-of-beads) gives Fermat's little theorem. Here it gives a sister of it, in the last problem.

::drills count-rings

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Conjugate words have the same sums of exponents. So different sums show quickly that two words are not conjugate. Equal sums need not show that they are, as $abab$ and $a^2b^2$ in $F(a,b)$ tell.
- To decide, write the word round a ring and cancel round the ring. The ring is left, not the word.
- A conjugating element of any length only turns the ring. The proof peels it off letter by letter.
- So in a free group on finitely many letters one can list and count the conjugacy classes whose shortest elements have a given length.
:::

## Problems

:::write decide proof | Which are conjugate?
Decide for each pair, and give a $g$ with $u = g\,v\,g^{-1}$ if there is one.

(a) $u = a^{-1}b\,a\,b\,a$ and $v = b^2a$

(b) $u = a\,b\,a^{-1}b^{-1}$ and $v = b\,a\,b^{-1}a^{-1}$

(c) $u = a\,b\,a^{-1}b^{-1}$ and $v = b^{-1}a\,b\,a^{-1}$
+++
(a) In $u$ one strikes out $a^{-1}$ and $a$ at the ends. This leaves $bab$. On its ring one reads $bab$, $abb$, $bba$. So $v = b^2a$ is on it, and they are conjugate. Move the first letter $b$ of $b^2a$ to the end. This gives $bab = b^{-1}(b^2a)\,b$. So $u = a^{-1}b^{-1}(b^2a)\,b\,a$, with $g = a^{-1}b^{-1}$.

(b) No. Nothing can be struck out. In $u$ the letter after $a$ is $b$, and there is only one letter $a$ on each ring. On the ring of $v$ the letter after $a$ is $b^{-1}$. So the rings are different. Here $v = u^{-1}$, and so this element is not conjugate to its inverse.

(c) Yes. On the ring of $u$, begin with the last letter: $b^{-1}a\,b\,a^{-1}$. So $v = b^{-1}u\,b$ and $u = b\,v\,b^{-1}$.
:::

:::write inverse proof | Only the identity is conjugate to its inverse
Show: if $u \neq e$ in a free group, then $u$ is not conjugate to $u^{-1}$.
+++ hint
Let $g\,u\,g^{-1} = u^{-1}$. What does $g^2$ do with $u$?
+++ hint
[The elements that commute with one element other than $e$ are the powers of a single one.](/read/dev.grp.letters.one-relation.same-twelve)
+++
Suppose $gug^{-1} = u^{-1}$. Then $g^2ug^{-2} = gu^{-1}g^{-1} = u$. So $g^2$ commutes with $u$.

If $g^2 = e$, then $g = e$, for no element except $e$ has finite order. Then $u = u^{-1}$, so $u^2 = e$ and $u = e$, which was excluded.

If $g^2 \ne e$, then $u$ and $g$ both commute with $g^2$. So both are powers of one element, and they commute with each other. Then $u = gug^{-1} = u^{-1}$, and again $u = e$.
:::

::problem x.grp.letters.rings
