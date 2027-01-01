---
id: dev.grp.self.translations.move-from-outside
title: Where do the other symmetries come from?
status: draft
commission: the reading "where-other-symmetries-come-from" of the inquiry "aut" in docs/proposals/levels
mathematics: dev.grp.self.translations.move-from-outside/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A square and one of its diagonals are drawn on paper. On the drawing lies a square of glass.

Turn the glass by $45°$ to the right. Now it does not cover the drawing any more. Reflect it in the line on the paper. Then turn it by $45°$ to the left. [*It covers the drawing again.*][^glass]

So the three moves together are one of the eight motions of the square, although two of them are not.

[^glass]: ![glass]
  The square of glass after each of the three moves. The dot marks one of its corners. The line stays where it is.

:::write guess line
Which one is it? And what do you get if you put another of the eight motions in the place of the reflection?
:::

## Outside and inside

Call the turn by $45°$ to the left $t$ and the reflection $s$. We have made $t\,s\,t^{-1}$, with $t^{-1}$ first. This is the reflection in the line that $t$ makes from the diagonal. The line goes through the middles of two sides.

If one puts the quarter turn $r$ in the place of $s$, one gets $trt^{-1} = r$ again. And for every motion $g$ of the square $tgt^{-1}$ is a motion of the square. It respects products, for $tgt^{-1} \cdot tht^{-1} = t\,gh\,t^{-1}$, and it can be undone. So $g \mapsto tgt^{-1}$ is an isomorphism of the group of the square with itself. This is what we call a *symmetry* of a group. The usual name is *automorphism*. It [exchanges the two kinds of reflections](/read/dev.grp.zoo.d4-automorphisms.corners-and-sides).

Is it a [conjugation](/read/dev.grp.self.no-three.exactly-three) by an element of the group itself?

:::pause
What does conjugation by a motion of the square do with the reflection in a diagonal?
+++
It gives the reflection in the image of the diagonal. A motion of the square carries a diagonal to a diagonal. So a reflection in a diagonal stays one.
:::

So it is not. Conjugation by an element of the square's group leaves every class of this group in its place, and our symmetry moves one. If a symmetry is conjugation by an element of the group itself, we say that it *comes from inside*, and in books it is an *inner automorphism*. Ours is not inner.

:::atom grp.homs.automorphisms-permute-classes | What a symmetry does to the classes
A symmetry carries every conjugacy class to a conjugacy class of the same size, and elements to elements of the same order. A conjugation by an element of the group carries every class to itself.
:::

So *our symmetry of the square's group comes from outside*, it is an *outer* automorphism. It is a conjugation, but by the element $t$, which does not belong to the group. It belongs to a larger group, the one of the regular octagon, in which our group is normal.

:::atom grp.zoo.d4-automorphisms | The eight symmetries of the square's group
The group of the square has eight symmetries. Four of them are conjugations by its own elements. All eight are conjugations by motions of a regular octagon.
:::

## The pentagon has no such neighbour

Perhaps a larger figure always helps. Take the group of the regular pentagon. It has [$20$ symmetries](/read/dev.grp.portrait.visible-automorphisms.new-names), and ten of them come from inside. The regular decagon contains the pentagon as the square lies in the octagon. Does it give the other ten?

It does not. The decagon has only one additional thing to offer, the half turn, and [this commutes with every motion of the decagon][^why]. So conjugation by it changes nothing. No motion of the plane can help. Let $r$ be the turn by $72°$. A symmetry of the group is known if one knows where it carries $r$ and one reflection. The reflection can go only to one of the five reflections. So at most ten symmetries carry $r$ to $r$ or to $r^{-1}$, and the ten from inside already do this. So each of the missing ones carries $r$ to $r^2$ or to $r^{-2}$, a turn by $144°$. But if one moves a turn by a motion, it remains a turn by the same angle, to the left or to the right.

[^why]: The group of the decagon has $20$ elements. It consists of the ten motions of the pentagon and of these ten followed by the half turn.

But look for a *permutation of the corners* in place of a motion. Number the corners by the remainders modulo $5$. Then $r(x) = x + 1$. We need a $u$ with $uru^{-1} = r^2$.

:::pause
Find such a $u$.
+++
$u(x) = 2x$. For $u(r(x)) = 2(x + 1) = 2x + 2 = r^2(u(x))$, so $ur = r^2u$.
:::

This $u$ tears the pentagon apart. Neighbouring corners go to corners that are not neighbours. If one draws the sides again after the move, [one sees a star][^star]. No glass pentagon can do this. But it is a permutation of five points, and the ten motions of the pentagon are permutations of these points, too. In the group of all $120$ permutations of the corners, $u$ is as good as any other element.

[^star]: ![star]
  The corner $x$ goes to the place $2x$. The five sides become the star.

::live grp-aut/stretch

::drills from-outside

## Every group

For the pentagon we had the corners. What can one permute if one has a group and no figure?

*The group itself.* Every element $g$ gives a permutation of the set $G$, namely $\lambda_g(x) = gx$. These permutations [form a copy of $G$](/read/dev.grp.actions.regular.two-translations). And a symmetry $f$ is also a permutation of the set $G$. So both live in the same large group. What is $f\lambda_gf^{-1}$?

:::pause
Apply it to $x$.
+++
$f\bigl(g \cdot f^{-1}(x)\bigr) = f(g) \cdot f\bigl(f^{-1}(x)\bigr) = f(g)\,x$. So $f\lambda_gf^{-1} = \lambda_{f(g)}$.
:::

:::atom grp.self.translations | Every symmetry is a conjugation
Let $f$ be a permutation of the set $G$ with $f(e) = e$. It is a symmetry of the group $G$ exactly if $f\lambda(G)f^{-1} = \lambda(G)$, where $\lambda(G)$ is the group of all $\lambda_g$. Then $f\lambda_gf^{-1} = \lambda_{f(g)}$.

So the copy $\lambda(G)$ of $G$ is a normal subgroup of a group of permutations in which every symmetry of $G$ is conjugation by some element.
:::

This group consists of all permutations $\pi$ of the set $G$ with $\pi\lambda(G)\pi^{-1} = \lambda(G)$. It contains the $\lambda_g$ and all symmetries. If $G$ has only one or two elements, it is $\lambda(G)$ itself. But a symmetry $f$ other than the identity never lies in $\lambda(G)$, for $f$ leaves $e$ alone, and $\lambda_g(e) = g$.

So the answer to our question is almost a joke. *For a symmetry that is not the identity, the thing outside is the symmetry itself.* One has to look at it in the right place.

:::write whole-proof proof | The other direction
Let $f$ be a permutation of the set $G$ with $f(e) = e$ and $f\lambda(G)f^{-1} = \lambda(G)$. Show that $f$ respects products.
+++ hint
For $g$ in $G$ there is an $h$ with $f\lambda_gf^{-1} = \lambda_h$. Which $h$?
+++ hint
Apply both sides to $e$.
+++
Let $g$ be in $G$. By the assumption there is an $h$ with $f\lambda_gf^{-1} = \lambda_h$. Apply both sides to $e$. Since $f^{-1}(e) = e$, the left side gives $f(ge) = f(g)$, the right side $h$. So $h = f(g)$.

Now apply both sides to $f(x)$. The left side gives $f(gx)$, the right side $h\,f(x) = f(g)f(x)$. So $f(gx) = f(g)f(x)$ for all $g$ and $x$. Since $f$ is a permutation, it is a symmetry of $G$.
:::

## A symmetry that moves no class

How does one recognise that a symmetry comes from outside? Up to now by a class that was moved. If no class is moved, does it come from inside?

:::atom grp.self.false-class-preserving | No class moved, so from inside?
"If a symmetry carries every element to a conjugate of this element, it is a conjugation by an element of the group."

No. Take all permutations of $1, 2, 3, \dots$ that move only *finitely many* numbers. Exchange $1$ with $2$, $3$ with $4$, $5$ with $6$, and so on without end. Conjugation by this endless exchange $\pi$ is a symmetry of the group.
:::

Look at a single element $x$ of this group. It moves only numbers up to some $2k$. For $x$ the exchange of $1$ with $2$, and so on up to $2k - 1$ with $2k$, does the same as $\pi$. And this finite exchange belongs to the group. So $x$ goes to a conjugate of $x$. But *no single* element $g$ of the group does it for all $x$ at the same time. If $gxg^{-1} = \pi x\pi^{-1}$ for all $x$, then $g^{-1}\pi$ would commute with every exchange $(a\,b)$ of two numbers. So it would keep every pair $\lbrace a, b \rbrace$, and with $\lbrace a, b \rbrace$ and $\lbrace a, c \rbrace$ also $a$ itself. So it would be the identity. Then $\pi$ would be $g$, but $\pi$ moves infinitely many numbers. For each $x$ there is somebody who can help, and there is nobody who can help everybody.

## What is left over

If one is interested only in what a group cannot do by itself, one counts two symmetries as equal if they differ by a conjugation from inside. The conjugations are a normal subgroup $\operatorname{Inn}(G)$ of the group $\operatorname{Aut}(G)$ of all symmetries, so one can [divide by it](/read/dev.grp.cosets.quotient-group.cosets-form-a-group).

:::atom grp.homs.outer-automorphism-group | What comes from outside
$\operatorname{Out}(G) = \operatorname{Aut}(G)/\operatorname{Inn}(G)$. It is called the *outer automorphism group*.
:::

:::atom grp.homs.outer-automorphism-group-properties | When is it trivial?
Two symmetries $f$, $g$ give the same element of $\operatorname{Out}(G)$ exactly if $g^{-1}f$ is a conjugation from inside. $\operatorname{Out}(G)$ is trivial exactly if all symmetries of $G$ are conjugations from inside. For a commutative group $\operatorname{Out}(G)$ is a copy of $\operatorname{Aut}(G)$.
:::

For the group of the square it has $\frac84 = 2$ elements. For the pentagon it also has two, for [the quaternion group](/read/dev.grp.zoo.q8-automorphisms.names-on-a-cube) $\frac{24}{4} = 6$, for $S_3$ only one.

::drills left-over

:::recall guess
It is the reflection in the drawn diagonal turned by $45°$ to the left. In the figure this is the vertical line, through the middles of the upper and the lower side. The turns do not change, and the reflections change their kind.
:::

## What to take with you

- A symmetry can be a conjugation without being one from inside. The conjugating element lives in a larger group.
- The larger group need not consist of motions. The permutations of the set $G$ itself always suffice, if $G$ acts on it by multiplication from the left.
- $f\lambda_gf^{-1} = \lambda_{f(g)}$. In words: undo the renaming with $f^{-1}$, multiply by $g$ from the left, rename with $f$. This is multiplication by the new name $f(g)$.
- A class that moves proves that a symmetry does not come from inside. If no class moves, every element of the centre stays where it is, but the symmetry need not come from inside.

## Problems

:::write twelve-tones proof | Semitones and fifths
Number the twelve tones of the octave by the remainders modulo $12$, a semitone being one step. Let $D$ be the group of the $24$ maps $x \mapsto x + b$ (moving up) and $x \mapsto -x + b$ (turning over). Let $u(x) = 7x$. Seven semitones are a fifth.

(a) Show that $g \mapsto ugu^{-1}$ is a symmetry of $D$. Where does the step by one semitone go?

(b) Show that it is no conjugation by an element of $D$.

(c) A major chord consists of tones $x, x + 4, x + 7$. Every map in $D$ carries major chords to major or minor chords, where a minor chord is $x, x + 3, x + 7$. Does $u$ do this, too?

(d) The maps $x \mapsto ax + b$ with $a = \pm1, \pm5$ are $48$ permutations of the tones. How many different symmetries of $D$ do they give by conjugation?
+++ hint
For (d): when do two of them give the same symmetry?
+++
(a) $7 \cdot 7 = 49$ leaves the remainder $1$, so $u$ is a permutation and $u^{-1} = u$. For $g(x) = \pm x + b$ we get $u(g(u(x))) = 7(\pm7x + b) = \pm x + 7b$. This lies in $D$. So conjugation by $u$ carries $D$ to itself and respects products. The step $x + 1$ goes to $x + 7$, a fifth.

(b) A conjugation by an element of $D$ carries $x \mapsto x + 1$ to $x \mapsto x + 1$ or to $x \mapsto x - 1$. For $h(x) = \pm x + c$ one gets $h(h^{-1}(x) + 1) = x \pm 1$. The step by $7$ is neither of them.

(c) $\lbrace 0, 4, 7 \rbrace$ goes to $0, 28, 49$, which are $\lbrace 0, 4, 1 \rbrace$. These are the tones $0, 1, 4$, and no two of them are a fifth or a fourth apart, that is $7$ or $5$ steps. In a major or minor chord two are. So it is neither. Every other major or minor chord is the image $gM$ of $M = \lbrace 0, 4, 7 \rbrace$ under some $g$ in $D$, and $u(gM) = (ugu^{-1})(uM)$. By (a) $ugu^{-1}$ lies in $D$, so it keeps the distances between tones. So no major or minor chord goes to such a chord. The group does not notice the change. The ear does.

(d) The four numbers $a$ are exactly the remainders modulo $12$ that have an inverse. So the $48$ maps form a group. For $p(x) = ax + b$ and $g(x) = \varepsilon x + c$ with $\varepsilon = \pm1$ we get $p(g(p^{-1}(x))) = \varepsilon x + ac + (1 - \varepsilon)b$. This lies in $D$, so each $p$ gives a symmetry of $D$.

Two of the maps $p$, $q$ give the same symmetry exactly if $q^{-1}p$ commutes with all elements of $D$. If $x \mapsto ax + b$ commutes with $x + 1$, then $a = 1$. If $x \mapsto x + b$ commutes with $-x$, then $b = -b$, so $b$ is $0$ or $6$. These two commute with all of $D$. So the maps that give the same symmetry as $q$ are $q$ itself and $q$ after $x \mapsto x + 6$. Both are among the $48$. So there are $\frac{48}{2} = 24$ symmetries.
:::

::problem x.grp.self.pentagon
