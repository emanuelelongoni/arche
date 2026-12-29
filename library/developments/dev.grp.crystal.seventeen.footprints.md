---
id: dev.grp.crystal.seventeen.footprints
title: How many patterns can fill the plane?
status: draft
commission: the reading "how-many-patterns-fill-plane" of the inquiry "rotations" in docs/proposals/levels
mathematics: dev.grp.crystal.seventeen.footprints/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Somebody has walked through fresh snow, in a straight line and without end: left, right, left, right. Beside this track there are many others, each a copy of the first, pushed straight sideways. [The whole field][^field] is covered with footprints.

[^field]: ![field]
  A piece of the field. All tracks go to the right.

Each left foot becomes the next right foot by a reflection in the middle line of the track, *followed by* a shift along the track by one step. This motion carries the whole field to itself. So the pattern uses a reflection. But is there a line in which the field is its own mirror image?

:::write guess line
Look for such a line. And how many different ways are there to fill the plane, if one looks only at the symmetries? Give a number.
:::

The answer to the last question is seventeen. To keep things apart: *we find eight of the seventeen, with the help of one quoted theorem. The other nine are quoted altogether.*

## Which part is new?

Let $\Gamma$ be the group of all motions that carry a pattern to itself, and let it be [crystallographic](/read/dev.grp.centres.two-centres.paper-on-the-table). The shifts in $\Gamma$ form a lattice $L$. The linear parts of its elements form a finite group $P$, the *point group*. Both facts are Bieberbach's theorem, which we quote. If one forgets the shifts, $\Gamma$ becomes $P$.

Now $P$ may contain reflections. A motion with a reflection as its linear part turns the plane over. It is a reflection in a line, or [a *glide*](/read/dev.geo.motions.centre.impossible-brooch): a reflection in a line, followed by a shift along this line.

:::pause
Let $\Gamma^+$ consist of the elements that do not turn the plane over. How large a part of $\Gamma$ is it?
+++
All of it or half. The determinant of the linear part is $1$ or $-1$, and this is a homomorphism. $\Gamma^+$ is its kernel, so it is normal and has the index $1$ or $2$.
:::

:::atom grp.centres.turning-half | The half that does not turn over
$\Gamma^+$ is again a crystallographic group, with the same shifts as $\Gamma$. As a group it is one of five, called p1, p2, p3, p4 and p6. The number is the order of its largest turn.
:::

Why is $\Gamma^+$ crystallographic? Fewer motions are still not too many near each point. But are there enough? The shifts are all still there, and with their images of $0$ one already comes near every point.

And why are there only five? [The turns of a lattice](/read/dev.grp.reflections.crystal.five-arrows) have the order $n = 1$, $2$, $3$, $4$ or $6$. It remains to show that $n$ tells everything.

:::write five proof | One group for each $n$
Let $\Gamma$ consist of shifts and turns, let $n$ be $3$, $4$ or $6$, and let $\varrho$ be the turn by $\frac{360°}n$ in $P$.

(a) Let $v$ be a shortest vector of $L$ other than $0$. Show that $v$ and $\varrho v$ form a basis of $L$.

(b) Let $\gamma$ in $\Gamma$ have the linear part $\varrho$. Show that $\gamma^n = 1$.

(c) Conclude that two such groups with the same $n$ are isomorphic.
+++ hint
For (a): $v$ is a shortest vector, and $\varrho v$ is equally long and not on the line of $v$. This was [the situation of the proof](/read/dev.grp.centres.two-centres.paper-on-the-table) with a shortest shift and a next one.
+++ hint
For (b): what kind of motion is $\gamma$?
+++
(a) $\varrho v$ lies in $L$, is as long as $v$ and does not lie on the line of $v$. No vector of $L$ other than $0$ is shorter. So $v$ is a shortest vector and $\varrho v$ a shortest one that is not on its line. Such a pair is a basis.

(b) A motion with a turn other than $1$ as its linear part is a turn about some point. So $\gamma$ is a turn by $\frac{360°}n$, and $\gamma^n = 1$.

(c) Every element of $\Gamma$ is $\tau_w\gamma^i$ with exactly one $w$ in $L$ and one $i$ from $0$ to $n - 1$. One calculates with the rules $\gamma\tau_w\gamma^{-1} = \tau_{\varrho w}$ and $\gamma^n = 1$. In the basis $v, \varrho v$ the map $\varrho$ carries $v$ to $\varrho v$ and $\varrho v$ to $\varrho^2v$. This is $-v - \varrho v$ for $n = 3$, $-v$ for $n = 4$ and $\varrho v - v$ for $n = 6$. So the whole calculation depends only on $n$.
:::

For $n = 2$ the rule is $\gamma\tau_w\gamma^{-1} = \tau_{-w}$ in every basis, and for $n = 1$ there are only shifts. In all five cases $\Gamma^+$ is [a semidirect product](/read/dev.grp.products.semidirect.conjugation-twist) of the shifts with the turns about one point.

::drills parts

## No reflection to be found

So with turns alone the point group *sits inside* the pattern group. One takes the turns about one centre. Surely that is so with reflections, too?

:::atom grp.centres.false-point-group-inside | Does a pattern group contain its point group?
"Let $\Gamma$ be a crystallographic group of the plane. Then it has a subgroup that the map to the linear part carries isomorphically onto the point group $P$."

No. The footprints are a counterexample.
:::

:::write footprints proof | The field of footprints
Let a step have the length $\frac12$, and let the tracks have the distance $1$. The symmetries of the field are the shifts $\tau_{(k, m)}$ with whole $k$ and $m$, and the motions
$$(x, y) \mapsto \bigl(x + k + \tfrac12,\ m - y\bigr) .$$
Show that none of the latter has order $2$. Why does the claim fail?
+++ hint
Do such a motion twice.
+++
Done twice, it carries $(x, y)$ to $(x + 2k + 1,\ m - (m - y)) = (x + 2k + 1,\ y)$. This is the shift by $2k + 1$, and an odd number is not $0$. So the square is not the identity.

$P$ consists of $1$ and a reflection $s$ with $s^2 = 1$. A subgroup that is carried isomorphically onto $P$ would contain an element with the linear part $s$ and the square $1$. There is none.
:::

So the field has no mirror line, because a reflection would be such an element. *The point group knows of a reflection, and the pattern has none.* Each time one tries to do the reflection twice, one ends some steps further along the track. This is [one more way](/read/dev.grp.products.complements.no-copy-inside) in which a quotient can fail to sit inside a group.

::drills glide

## One reflection

Now find *all* patterns whose point group consists of $1$ and one reflection $\sigma$. There are two questions. How does $\sigma$ act on the shifts? And how can a motion with the linear part $\sigma$ look?

Let $a$ be a shortest vector of $L$ on the line of $\sigma$, and $b$ a shortest one perpendicular to it. [Both exist][^exist].

[^exist]: If $v$ is in $L$, then $v + \sigma v$ lies in $L$ and on the line, and $v - \sigma v$ lies in $L$ and is perpendicular to it. Since $L$ contains two independent vectors, neither is always $0$.

:::write two-lattices proof | Two ways to lie
Show that $L$ either has the basis $a, b$, or consists of all $\frac{ka + lb}2$ with whole numbers $k, l$ that are both even or both odd. In the second case find a basis that $\sigma$ exchanges.
+++ hint
For $v$ in $L$ look at $2v = (v + \sigma v) + (v - \sigma v)$.
+++ hint
Can $\frac a2$ lie in $L$?
+++
For $v$ in $L$ the vector $v + \sigma v$ is a vector of $L$ on the line of $\sigma$, so it is $ka$ with a whole number $k$, because $a$ is a shortest one there. In the same way $v - \sigma v = lb$. So $2v = ka + lb$.

Subtract whole multiples of $a$ and $b$ from $v$. If $k$ is odd and $l$ even, $\frac a2$ is left, and this is shorter than $a$. So this does not happen, and neither does the case with $k$ even and $l$ odd. So $k$ and $l$ are both even or both odd. If they are even for all $v$, then $a, b$ is a basis. Otherwise $\frac{a + b}2$ lies in $L$, and all the vectors described do.

In the second case $c = \frac{a + b}2$ and $d = \frac{a - b}2$ form a basis, since $\frac{ka + lb}2 = \frac{k + l}2c + \frac{k - l}2d$. And $\sigma c = d$.
:::

So the shifts form upright rectangles or a rhombus. Now take any motion $\gamma$ in $\Gamma$ with the linear part $\sigma$.

:::write three-groups proof | At most three
(a) $\gamma^2$ is a shift by some vector $e$. Show that $e$ is a whole multiple of $a$.

(b) Replace $\gamma$ by $\tau_v\gamma$. How does $e$ change?

(c) Show that one can choose $\gamma$ so that $e = 0$ or $e = a$ for the rectangles, and $e = 0$ for the rhombus.
+++ hint
For (a): $\gamma$ commutes with $\gamma^2$.
+++ hint
For (c): which vectors $v + \sigma v$ are there in each of the two cases?
+++
(a) The linear part of $\gamma^2$ is $\sigma^2 = 1$, so $\gamma^2 = \tau_e$ with $e$ in $L$. Since $\gamma$ commutes with $\gamma^2$, we have $\tau_e = \gamma\tau_e\gamma^{-1} = \tau_{\sigma e}$. So $\sigma e = e$, and $e$ lies on the line of $\sigma$. The vectors of $L$ there are the multiples of $a$.

(b) $(\tau_v\gamma)^2 = \tau_v\,\gamma\tau_v\gamma^{-1}\,\gamma^2 = \tau_{v + \sigma v + e}$. So $e$ becomes $e + v + \sigma v$.

(c) For the rectangles, $v = ka + lb$ gives $v + \sigma v = 2ka$. So $e$ can be changed by even multiples of $a$, and $0$ or $a$ is left. For the rhombus, $v = c$ gives $c + d = a$. So $e$ can be changed by every multiple of $a$, and one reaches $0$.
:::

If $e = 0$, then $\gamma^2 = 1$, and $\gamma$ is a real mirror. If $e = a$ and no choice gives $0$, there is no mirror at all, and we are in the field of footprints. The group $\Gamma$ is known as soon as one knows the lattice, the action of $\sigma$ and $e$. So there are at most three groups.

:::atom grp.crystal.rotations-and-one-reflection | Three groups with one reflection
If the point group is generated by one reflection, the group is isomorphic to exactly one of these:

pm, with rectangles and mirrors,

pg, with rectangles and without a mirror,

cm, with a rhombus and mirrors.
:::

They are really different. Here we quote [one more part of Bieberbach's theorem](/atom/grp.crystal.bieberbach): an isomorphism between two such groups carries shifts to shifts. So it also keeps the point group and the way in which it acts on the shifts. This separates the three from the five groups without reflections, too. Only pg has no element of order $2$. And in pm the lattice has a basis of one shift that the reflection keeps and one that it reverses. In cm it has none, by the last proof but one. [All three occur][^three].

[^three]: ![three]
  Three patterns of flags, from left to right with the groups pm, pg and cm. Only the mirrors are drawn. In the third the rows are moved against each other.

::live grp-centres/patterns

::drills one-mirror

## Seventeen

What is left? $P$ is $1$ and turns, or $P$ contains reflections, too. For each of the turning groups with $n = 1, 2, 3, 4, 6$ there is a point group $D_n$ with $n$ turns and $n$ reflections. We have done all without reflections, and $D_1$. The others go in the same way: find the possible lattices, and then find out what the squares of the motions can be. There are more cases, and one must take care that none is counted twice.

:::atom grp.crystal.seventeen | The seventeen groups
Up to isomorphism there are exactly $17$ crystallographic groups of the plane.

| point group | number of groups |
|---|---|
| turns only, $n = 1, 2, 3, 4, 6$ | $1 + 1 + 1 + 1 + 1$ |
| one reflection, $D_1$ | $3$ |
| $D_2$ | $4$ |
| $D_3$ | $2$ |
| $D_4$ | $2$ |
| $D_6$ | $1$ |
:::

The first two rows, $5 + 3 = 8$ groups, are proved, if one grants Bieberbach's theorem. The last four, $4 + 2 + 2 + 1 = 9$ groups, are quoted here. Evgraf Fedorov proved the list in 1891, and George Pólya found it again in 1924.

"Seventeen patterns" means that two patterns count as one if their groups are isomorphic. The flags may be exchanged for lilies or lizards. So there are infinitely many wallpapers, and seventeen ways to repeat them.

:::recall guess
No line of the field is a mirror. The motion that carries a left foot to a right one always takes a step along the track, too, and doing it twice never leads back. The number is seventeen.
:::

## What to take with you

- Every pattern group consists of shifts, a finite point group, and an answer to the question how the two are glued together.
- Half of it, or all, does not turn the plane over. For this half there are five groups, one for each order of a turn.
- A reflection in the point group need not come from a reflection of the pattern. It may come from glides only.
- With one reflection there are two lattices and three groups. The square of a motion decides.
- Eight of the seventeen are derived here from Bieberbach's theorem. Nine are quoted.

## Problems

:::write molecules proof | Left hands only
Many molecules differ from their mirror images as a left hand differs from a right one. Such molecules lie on a flat surface and form a layer that repeats in two directions. All lie with the same side up. Its group $\Gamma$ consists of the motions of the plane that carry each molecule of the layer to a molecule.

(a) The layer contains left-handed molecules only. Which of the seventeen groups are possible?

(b) Another layer contains left-handed and right-handed ones, and $\Gamma$ carries each molecule to each other one. Show that there are equally many of both kinds in the following sense: $\Gamma^+$ has exactly two orbits on the molecules, and an element outside of $\Gamma^+$ exchanges them.

(c) A chemist finds a layer of type pg. Can it consist of left-handed molecules only? Which observation in the picture would decide between pg and pm, if there is only one molecule for each element of the group?
+++ hint
What does a motion that turns the plane over do with a left hand?
+++
(a) A motion that turns the plane over carries a left-handed molecule to a right-handed one. There are none, so $\Gamma = \Gamma^+$. The groups p1, p2, p3, p4 and p6 are left, five of seventeen.

(b) Elements of $\Gamma^+$ keep the handedness, the others change it. Let $m$ be a left-handed molecule. By assumption all molecules are $\gamma m$ with $\gamma$ in $\Gamma$. The left-handed ones are those with $\gamma$ in $\Gamma^+$, so they are one orbit of $\Gamma^+$. Since there are right-handed ones, some $\delta$ lies outside of $\Gamma^+$. The right-handed ones are $\gamma\delta m$ with $\gamma$ in $\Gamma^+$, because the elements outside of $\Gamma^+$ are the $\gamma\delta$. This is the second orbit, and $\delta$ exchanges the two, because $\Gamma^+$ is normal and $\delta^2$ lies in it.

(c) No. The group pg contains glides, and they turn the plane over. In pm the two molecules on both sides of a mirror stand directly opposite each other. In pg a left-handed one and the next right-handed one are moved against each other along the track, by half of the shift.
:::

::problem x.grp.centres.hidden-glides
