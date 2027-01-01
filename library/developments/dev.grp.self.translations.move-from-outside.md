---
id: dev.grp.self.translations.move-from-outside
title: Where do the other symmetries come from?
status: draft
commission: the reading "where-other-symmetries-come-from" of the inquiry "aut" in docs/proposals/levels
mathematics: dev.grp.self.translations.move-from-outside/mathematics.yaml
assumes: []
raised: 2027-01-01
mathematics-changed: yes
---

A square and one of its diagonals are drawn on paper. On the drawing lies a square of glass.

Turn the glass by $45°$ to the right. Now it does not cover the drawing any more. Reflect it in the line on the paper. Then turn it by $45°$ to the left. [*It covers the drawing again.*][^glass]

[^glass]: ![glass]
  The square of glass after each of the three moves. The dot marks one of its corners. The line stays where it is.

So the three moves together are one of the eight motions of the square, although two of them are not. This is no accident. Put any of the eight motions between the two turns, and the result is again one of the eight.

:::write guess line
Could one do this without leaving the square? Look for one of the eight motions that can take the place of the turn by $45°$, so that each of the eight motions, put in the middle, gives the same result as before. What do you expect, and why?
:::

## Outside and inside

Call the turn by $45°$ to the left $t$. If $g$ is a motion of the square, the three moves are $tgt^{-1}$, with $t^{-1}$ first. They respect products, for $tgt^{-1} \cdot tht^{-1} = t\,gh\,t^{-1}$, and $g$ can be found again from $tgt^{-1}$. So $g \mapsto tgt^{-1}$ is an isomorphism of the group of the square with itself. We call this a *symmetry* of the group. The usual name is *automorphism*.

It leaves every turn as it is. The reflection in a line becomes the reflection in the line turned by $45°$. So it [exchanges the two kinds of reflections](/read/dev.grp.zoo.d4-automorphisms.corners-and-sides), those in the diagonals and those in the lines through the middles of two sides.

Is it also [conjugation](/read/dev.grp.self.no-three.exactly-three) by one of the eight?

:::pause no
Can conjugation by a motion of the square carry the reflection in a diagonal to one of the other kind?
+++
It gives the reflection in the image of the diagonal. A motion of the square carries corners to corners, so it carries a diagonal to a diagonal.
:::

:::recall guess
None of the eight can take the place of the turn by $45°$. The reflection in a diagonal is enough to see this. The turn by $45°$ makes of it a reflection of the other kind, and no motion of the square does.
:::

If a symmetry is conjugation by an element of the group itself, we say that it *comes from inside*. In books it is an *inner* automorphism, and the others are *outer*. So our symmetry is a conjugation, and it does not come from inside. The element $t$ belongs to a larger group, the one of the regular octagon.

:::atom grp.homs.automorphisms-permute-classes | What a symmetry does to the classes
A symmetry carries every conjugacy class to a conjugacy class of the same size, and elements to elements of the same order. A conjugation by an element of the group carries every class to itself.
:::

:::atom grp.zoo.d4-automorphisms | The eight symmetries of the square's group
The group of the square has eight symmetries. Four of them are conjugations by its own elements.
:::

The octagon gives [all eight](/read/dev.grp.zoo.d4-automorphisms.corners-and-sides). Each is conjugation by one of its motions.

## Does a larger figure always help?

The group of the regular pentagon has [$20$ symmetries](/read/dev.grp.portrait.visible-automorphisms.new-names), and ten of them come from inside. The regular decagon contains the pentagon as the octagon contains the square. It has the ten motions of the pentagon and ten more, and one of these is the half turn.

:::pause no
Do the additional motions of the decagon give the other ten symmetries?
+++
The half turn $z$ commutes with every motion of the decagon. And each of the ten additional motions is $dz$, where $d$ is a motion of the pentagon. So conjugation by $dz$ does the same as conjugation by $d$, and this comes from inside.
:::

[The axes show the difference.][^larger] The square has two kinds of them, which can be exchanged. The pentagon has only one.

[^larger]: ![larger]
  The turn by $45°$ carries the square's axes through corners to the dashed ones. The turn by $36°$ carries the five axes of the pentagon to the same five.

No other motion of the plane can help. Let $r$ be the turn by $72°$. A symmetry of the group is known if one knows where it carries $r$ and one reflection, and the reflection can go only to one of the five reflections. So at most ten symmetries carry $r$ to $r$ or to $r^{-1}$, and the ten from inside already do this. So each of the missing ones carries $r$ to $r^2$ or to $r^{-2}$, a turn by $144°$. But conjugation by a motion carries a turn by $72°$ to a turn by $72°$, to the left or to the right.

So let us give up motions. All that the ten motions do with the corners is to permute them. Number the corners $0, 1, 2, 3, 4$ in their order and calculate modulo $5$. Then $r(x) = x + 1$. We look among *all* permutations of the five corners for a $u$ with $uru^{-1} = r^2$.

Below, an arrow goes from each corner $x$ to the corner $x + 1$. If every corner is in its own place, the arrows show $r$. Now let corners change their places, and call this permutation $u$. At the beginning it exchanges $1$ and $2$. The arrows go with the corners. The arrow from $x$ to $r(x)$ becomes an arrow from $u(x)$ to $u(r(x))$, so the arrows now show $uru^{-1}$. Move the corners until every arrow goes two places on.

::live grp-aut/arrows

:::pause
Leave the corner $0$ at the top. Which formula says to what place the corner $x$ must go?
+++
$u(x) = 2x$. For $u(r(x)) = 2(x + 1) = 2x + 2 = r^2(u(x))$, so $ur = r^2u$. If $0$ need not stay at the top, there are five solutions, the maps $x \mapsto 2x + b$.
:::

This $u$ tears the pentagon apart. The five sides become a star, and no glass pentagon can do this. But conjugation by $u$ carries the reflection $x \mapsto -x + b$ to the reflection $x \mapsto -x + 2b$, and turns to turns. So it is one of the symmetries that were missing. The pentagon and the star [have the same ten motions](/read/dev.grp.portrait.star-polygons.every-second-corner), and $u$ exchanges the two figures.

The last problem shows that the $20$ maps $x \mapsto ax + b$ with $a \ne 0$ give all $20$ symmetries.

:::pause no
Choose six corners above. Can one move them so that every arrow goes two places on?
+++
The turn $r$ is back after six steps and not before, and so is every $uru^{-1}$. But $r^2$ is back after three. With eight corners all arrows can go three places on, for this way reaches every corner.
:::

::drills from-outside

## Every group

What can one do if one has a group and no figure? Look at the pentagon once more. The turn $r^x$ is the one that carries the corner $0$ to the corner $x$. So every corner can be named after a turn.

:::pause
What does the symmetry $g \mapsto ugu^{-1}$ do with the turn $r^x$? Compare this with what $u$ does with the corner $x$.
+++
It carries $r$ to $r^2$, and so $r^x$ to $r^{2x}$. And $u$ carries the corner $x$ to the corner $2x$.
:::

On the turns it is the same map. We looked for something outside the group that produces the symmetry. What we found does with the corners what the symmetry does with the turns.

[^same]: ![same]
  Left, where $u$ carries the corners. Right, where the symmetry carries the turns.

For this one does not need a pentagon. One needs only points that are named after the elements of the group. So let $G$ be any group, and take [*its elements themselves*][^same] as the points.

Then every $g$ in $G$ permutes the points, by $\lambda_g(x) = gx$. These permutations [form a copy $\lambda(G)$ of $G$](/read/dev.grp.actions.regular.two-translations). This is *Cayley's theorem*. And a symmetry $f$ of $G$ permutes the same points. So one can calculate $f\lambda_gf^{-1}$.

:::pause
What does $f\lambda_gf^{-1}$ do with a point $x$?
+++
$f\bigl(g \cdot f^{-1}(x)\bigr) = f(g) \cdot f\bigl(f^{-1}(x)\bigr) = f(g)\,x$.
:::

So $f\lambda_gf^{-1} = \lambda_{f(g)}$. Take the new names away, multiply by $g$, give the new names again. This is multiplication by the element that is now called $f(g)$.

:::atom grp.self.translations | Every symmetry is a conjugation
Let $f$ be a permutation of the set $G$ with $f(e) = e$. It is a symmetry of the group $G$ exactly if $f\lambda(G)f^{-1} = \lambda(G)$, where $\lambda(G)$ is the group of all $\lambda_g$. Then $f\lambda_gf^{-1} = \lambda_{f(g)}$.

So the copy $\lambda(G)$ of $G$ is a normal subgroup of a group of permutations in which every symmetry of $G$ is conjugation by some element.
:::

*For a symmetry that is not the identity, the symmetry itself can be the thing outside.* It does not lie in $\lambda(G)$, for $f$ leaves $e$ alone, and $\lambda_g(e) = g$.

One needs [the condition $f(e) = e$][^holomorph]. If $g \ne e$, then $\lambda_g$ also carries $\lambda(G)$ to itself by conjugation, but it is no symmetry, since it moves $e$.

[^holomorph]: Let $\pi$ be any permutation with $\pi\lambda(G)\pi^{-1} = \lambda(G)$, and let $g = \pi(e)$. Then $\lambda_g^{-1}\pi$ leaves $e$ alone, so it is a symmetry $f$, and $\pi = \lambda_gf$. All these $\pi$ form the [*holomorph*](/atom/grp.products.holomorph-as-normaliser) of $G$.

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

## Glass with enough room

For the pentagon we gave up motions. The permutation $u$ carries a side to a diagonal, and in the plane the diagonal is longer. What if all points had the same distance from one another?

For four points there is room in space. Let $G = \lbrace e, a, b, c \rbrace$ be the group in which $a$, $b$ and $c$ have order two and the product of any two of them is the third. Put its elements at the corners of [a regular tetrahedron][^tetrahedron] of glass.

[^tetrahedron]: ![tetrahedron]
  The four elements of the group. Each red line goes through the middles of two opposite edges.

:::pause
Multiplication by $a$ exchanges $e$ with $a$ and $b$ with $c$. So it is the half turn about one of the red lines. Let $f$ be the symmetry that carries $a$ to $b$, $b$ to $c$ and $c$ to $a$. Which motion of the tetrahedron is $f$, and what does it do with the red lines?
+++
It is a turn by $120°$ about the line through $e$ and the middle of the opposite face. It carries the line of $\lambda_a$ to the line of $\lambda_b$, this one to the line of $\lambda_c$, and this one to the first. So one sees that $f\lambda_af^{-1} = \lambda_b$.
:::

Five points at equal distances have no place in space. But take five coordinates, and the points $(1,0,0,0,0)$, $(0,1,0,0,0)$ and so on. Any two of them have the distance $\sqrt2$. They lie where the sum of the coordinates is $1$, and this part has four dimensions. Every permutation of the five points is a motion there, because it only permutes the coordinates. So $u$ is a motion, too. It carries the five sides to the five lines of the star, and all ten are equally long.

Three dimensions are not enough for this. A motion of space that has order five is a turn about an axis, by $72°$ or by $144°$. Its square has the other of the two angles, and conjugation by a motion keeps the angle.

A group with $n$ elements finds its place in the same way in $n - 1$ dimensions. Its elements are the corners, all at equal distances, and every symmetry of the group is a motion that leaves the corner $e$ alone. *So for every finite group the trick with the glass gives all symmetries, if there is room enough.*

## Is it enough to look at the classes?

The symmetry of the square's group moved a class, and this showed that it does not come from inside. Now suppose that a symmetry $f$ moves no class. Then for every $x$ there is a $g$ in the group with $f(x) = gxg^{-1}$.

:::pause
Does $f$ come from inside? What would one still have to know?
+++
One would have to know that the same $g$ can be taken for all $x$. So far every $x$ may have its own.
:::

:::atom grp.self.false-class-preserving | No class moved, so from inside?
"If a symmetry carries every element to a conjugate of this element, it is a conjugation by an element of the group."

No. Take all permutations of $1, 2, 3, \dots$ that move only *finitely many* numbers. Exchange $1$ with $2$, $3$ with $4$, $5$ with $6$, and so on without end. Conjugation by this endless exchange $\pi$ is a symmetry of the group.
:::

Look at a single element $x$ of this group. It moves only numbers up to some $2k$. For $x$ the exchange of $1$ with $2$, and so on up to $2k - 1$ with $2k$, does the same as $\pi$. And this finite exchange belongs to the group. So $x$ goes to a conjugate of $x$.

But *no single* element $g$ of the group does it for all $x$. Far out $g$ moves nothing any more. Take there an odd number $n$, so that $g$ leaves $n$ and $n + 2$ alone, and let $x$ be the exchange of $n$ with $n + 2$. Conjugation by $g$ leaves this $x$ as it is. Conjugation by $\pi$ makes of it the exchange of $n + 1$ with $n + 3$.

For each $x$ there is somebody who can help, and there is nobody who can help everybody. This happens in [finite groups](/atom/grp.self.false-class-preserving.witness), too. [Burnside found the first ones][^burnside] in 1913. We do not prove this here.

[^burnside]: W. Burnside, [*On the outer isomorphisms of a group*](https://doi.org/10.1112/plms/s2-11.1.40), Proceedings of the London Mathematical Society 11 (1913), 40–42.

## How much comes from outside?

Back to the glass. The turn by $135°$ also gives a symmetry from outside, and so do six more motions of the octagon besides the turn by $45°$. Must one study all of them?

:::pause
The turn by $135°$ is $tr$, where $r$ is now the quarter turn. What is conjugation by $tr$, if one knows conjugation by $t$?
+++
$(tr)g(tr)^{-1} = t\,(rgr^{-1})\,t^{-1}$. First comes conjugation by $r$, and this is from inside. Then comes conjugation by $t$.
:::

Every motion of the octagon that is no motion of the square is $t$ times a motion of the square. So whatever the octagon gives from outside is conjugation by $t$, after one from inside. There is *only one* new thing.

So we count two symmetries as equal if they differ by a conjugation from inside. The conjugations from inside are a normal subgroup $\operatorname{Inn}(G)$ of the group $\operatorname{Aut}(G)$ of all symmetries, so one can [divide by it](/read/dev.grp.cosets.quotient-group.cosets-form-a-group).

:::atom grp.homs.outer-automorphism-group | What comes from outside
$\operatorname{Out}(G) = \operatorname{Aut}(G)/\operatorname{Inn}(G)$. It is called the *outer automorphism group*.
:::

:::atom grp.homs.outer-automorphism-group-properties | When is it trivial?
Two symmetries $f$, $g$ give the same element of $\operatorname{Out}(G)$ exactly if $g^{-1}f$ is a conjugation from inside. $\operatorname{Out}(G)$ is trivial exactly if all symmetries of $G$ are conjugations from inside. For a commutative group $\operatorname{Out}(G)$ is a copy of $\operatorname{Aut}(G)$.
:::

For the group of the square it has $\frac84 = 2$ elements, the class of the identity and the class of the turn by $45°$. For the pentagon it has $\frac{20}{10} = 2$, and the new one is the star. For [the quaternion group](/read/dev.grp.zoo.q8-automorphisms.names-on-a-cube) it has $\frac{24}{4} = 6$, and for $S_3$ only one. There every symmetry comes from inside.

::drills left-over

## What to take with you

- If you need something that produces a symmetry by conjugation, let the symmetry itself move the elements of the group.
- To show that a symmetry does not come from inside, find a class that it moves. An element of the centre that it moves is enough.
- "For every $x$ there is a $g$" says less than "there is a $g$ for every $x$ at once". If no class moves, one knows only the first.

## Problems

:::write twelve-tones proof | Semitones and fifths
Number the twelve tones of the octave by the remainders modulo $12$, a semitone being one step. Let $D$ be the group of the $24$ maps $x \mapsto x + b$ (moving up) and $x \mapsto -x + b$ (turning over). Let $u(x) = 7x$. Seven semitones are a fifth.

(a) Show that $g \mapsto ugu^{-1}$ is a symmetry of $D$. Where does the step by one semitone go?

(b) Show that it is no conjugation by an element of $D$.

(c) The maps $x \mapsto ax + b$ with $a = \pm1, \pm5$ are $48$ permutations of the tones. How many different symmetries of $D$ do they give by conjugation?

(d) Halfway between any two neighbouring tones put another one, which no piano has. The new tones have the numbers $\frac12, 1 + \frac12, \dots$, and the maps of $D$ move them by the same formulas. Let $h$ move each of the $24$ tones up by half a semitone. Show that $g \mapsto hgh^{-1}$ is a symmetry of $D$, and that no permutation of the twelve old tones gives it by conjugation.
+++ hint
For (c): when do two of them give the same symmetry?
+++ hint
For (d): how many of the twelve old tones does $x \mapsto -x$ leave alone? And $x \mapsto -x + 1$?
+++
(a) $7 \cdot 7 = 49$ leaves the remainder $1$, so $u$ is a permutation and $u^{-1} = u$. For $g(x) = \pm x + b$ we get $u(g(u(x))) = 7(\pm7x + b) = \pm x + 7b$. This lies in $D$. So conjugation by $u$ carries $D$ to itself and respects products. The step $x + 1$ goes to $x + 7$, a fifth. The group does not notice the change. The ear does, for the major chord $0, 4, 7$ becomes $0, 4, 1$. A problem beside [the star](/read/dev.grp.portrait.star-polygons.every-second-corner) follows all the chords.

(b) A conjugation by an element of $D$ carries $x \mapsto x + 1$ to $x \mapsto x + 1$ or to $x \mapsto x - 1$. For $h(x) = \pm x + c$ one gets $h(h^{-1}(x) + 1) = x \pm 1$. The step by $7$ is neither of them.

(c) The four numbers $a$ are exactly the remainders modulo $12$ that have an inverse. So the $48$ maps form a group. For $p(x) = ax + b$ and $g(x) = \varepsilon x + c$ with $\varepsilon = \pm1$ we get $p(g(p^{-1}(x))) = \varepsilon x + ac + (1 - \varepsilon)b$. This lies in $D$, so each $p$ gives a symmetry of $D$.

Two of the maps $p$, $q$ give the same symmetry exactly if $q^{-1}p$ commutes with all elements of $D$. If $x \mapsto ax + b$ commutes with $x + 1$, then $a = 1$. If $x \mapsto x + b$ commutes with $-x$, then $b = -b$, so $b$ is $0$ or $6$. These two commute with all of $D$. So the maps that give the same symmetry as $q$ are $q$ itself and $q$ after $x \mapsto x + 6$. Both are among the $48$. So there are $\frac{48}{2} = 24$ symmetries.

(d) We have $h(x) = x + \frac12$, a permutation of the $24$ tones. It commutes with the maps $x \mapsto x + b$. For $g(x) = -x + b$ we get $h(g(h^{-1}(x))) = -(x - \frac12) + b + \frac12 = -x + b + 1$. So conjugation by $h$ carries $D$ to itself and respects products. This is the trick with the glass, with twelve corners in place of four.

Now look only at the twelve old tones. The map $x \mapsto -x$ leaves $0$ and $6$ alone. Its image $x \mapsto -x + 1$ leaves none alone, since $2x = 1$ has no solution among the remainders modulo $12$. If $p$ is a permutation of these twelve, then $pgp^{-1}$ leaves $p(x)$ alone exactly if $g$ leaves $x$ alone. So $g$ and $pgp^{-1}$ leave equally many tones alone, and no $p$ carries $-x$ to $-x + 1$.
:::

::problem x.grp.self.pentagon
