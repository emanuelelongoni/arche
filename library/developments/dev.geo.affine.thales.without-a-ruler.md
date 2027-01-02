---
id: dev.geo.affine.thales.without-a-ruler
title: What can be measured without a ruler?
status: draft
commission: the reading "ratios" of the inquiry "affine" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.affine.thales.without-a-ruler/checks/
mathematics: dev.geo.affine.thales.without-a-ruler/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A stick stands upright on level ground, in the sun. Its shadow is two paces long. At the same moment the shadow of a tree is nine paces long. [How high is the tree?][^shadows] It is four and a half sticks high. For the sun is far away, and its rays are parallel. Nobody has climbed the tree, and there was no ruler.

[^shadows]: ![shadows]
  The stick, the tree, and their shadows, in paces. It is told that Thales found the height of a pyramid in this way.

You counted the shadows in *paces*, and you got the height in *sticks*. That is a little strange.

:::write guess line
You know the lengths of the two shadows, and nothing else. Can one find from them how many paces high the tree is? Guess in one line, with a reason.
:::

## Pull the picture upwards

Draw the scene on a sheet of rubber. Then [pull the sheet upwards][^stretch] until everything on it is twice as high. The ground stays as it was, so the shadows are still two and nine paces long. The rays of the sun are steeper now, but they are still parallel. The tree is still four and a half sticks high. But the tree, like the stick, is now twice as many paces high as before.

[^stretch]: ![stretch]
  The same two shadows under two different suns.

So the two shadows fit both pictures. Whoever knows only the shadows cannot know which picture is the true one, and cannot find the height in paces. It is not that the calculation is difficult. There is none.

What was not changed by the pull is the number of sticks. It compares two shifts of which one is a multiple of the other. Let $v$ be a shift that is not $0$. Every multiple of $v$ is $tv$ for exactly one number $t$.

:::atom geo.affine.ratio | The ratio
Let $v \neq 0$ be a shift, and let $w = tv$ be a multiple of it. The number $t$ is called the *ratio* of $w$ to $v$, and one writes $t = \frac wv$. For three points of a line, with $A \neq B$,

$$\frac{C - A}{B - A} = t \quad\text{means}\quad C = (1 - t)A + tB .$$

An affine map $f$ keeps the ratio, if $f(A) \neq f(B)$. If $w$ is not a multiple of $v$, it has no ratio to $v$.
:::

The ratio is kept because [the linear part $L$][^linear] sends $tv$ to $tL(v)$. It is negative when the two shifts have opposite directions. And pulling the sheet upwards is an affine map. It keeps the shifts along the ground, and it sends every upright shift $u$ to $2u$. If affine maps kept a number that says how many paces $u$ is long, it would be the same number for $u$ and for $2u$.

[^linear]: An affine map $f$ moves shifts by a linear map: $f(P + v) = f(P) + L(v)$. In a plane, [three points that are not on one line](/read/dev.geo.affine.determined.three-points), and their images, decide which map it is.

::drills compare

::live geo-affine/rubber

## Sunlight forgets one direction

But why is the tree as many sticks high as its shadow is stick-shadows long? Let $u$ be the shift from the foot of the stick to its top, and $s$ the shift from the foot to the tip of the shadow. There are [two ways from the foot to this tip][^ways]. One goes along the ground. The other goes up the stick and then down along a ray. So $s - u$ is a shift along the rays.

[^ways]: ![ways]
  Along the ground, or up the stick and down with the light.

For the tree let $u'$ and $s'$ be the corresponding shifts, and let $u' = tu$. We want to show that $s' = ts$.

Now comes the idea. *Call two shifts the same if they differ only by a shift along the rays.* Write $v \sim w$ for this. The light makes no difference between such shifts: a stick and its own shadow are the same, $u \sim s$. One can still calculate. If $v \sim w$, then $tv \sim tw$, for a multiple of a shift along the rays is again one. And two shifts that are the same as a third are the same as each other. So

$$s' \;\sim\; u' \;=\; tu \;\sim\; ts .$$

This says that $s' - ts$ is a shift along the rays. But it is also a shift along the ground, as $s'$ and $s$ are. No ray runs along the ground, since the sun is above the horizon. So $s' - ts = 0$, and $s' = ts$.

To forget a direction like this is to form a [*quotient*][^quotient]. In the picture, one looks exactly along the parallels. Then every parallel line is seen as a single point, and of the whole plane only a line is left. On this line the two rows of points are one row. That is the reason for the theorem.

[^quotient]: ![forget]
  Three parallels across the lines $\ell$ and $\ell'$, and at the right what is left if one looks along them. On a clock we also forget something: $3$ and $15$ are the same, as they differ by $12$. In a vector space one can forget [any subspace](/atom/lin.spaces.quotient).

:::atom geo.affine.thales | Thales, with three parallels
Let three parallel lines of a plane cross a line $\ell$ in $A$, $B$, $C$ and a line $\ell'$ in $A'$, $B'$, $C'$, where $A \neq B$. Then $A' \neq B'$, and

$$\frac{C - A}{B - A} = \frac{C' - A'}{B' - A'} .$$

In space the same is true with three parallel planes.
:::

The proof is the one for the sun. The shift $B' - A'$ is the same as $B - A$, up to a shift along the parallels, and $C' - A'$ is the same as $C - A$. And $B - A$ is not a shift along the parallels, so neither is $B' - A'$. In particular it is not $0$. The place of the lines plays no part. That is why the tree may stand anywhere, and not only behind the stick.

:::pause
Now let the stick lean, and point it exactly at the sun. What is its shadow, if the stick is thin? What becomes of the proof?
+++
The shadow is one point, so $s = 0$. For a second stick with the same direction, $u' = tu$, the proof is still right, and it says $0 = t \cdot 0$. This is true for every $t$, so the shadows no longer tell us anything about $t$. That is why the theorem speaks of parallels that *cross* the lines.
:::

::drills parallels

## Move the stick

Here is another proof, for those who like to move things. Carry the stick into the shadow of the tree, and stop when [the tips of the two shadows are one point][^tips] $O$. The ray that ends in $O$ now passes both the top of the tree and the top of the stick.

[^tips]: ![tips]
  $A$, $A'$ are the foot and the top of the stick, $B$, $B'$ those of the tree. The tree is drawn smaller than in the story.

Forget the old $t$, and look at everything from $O$. Let $t$ now be the number that compares the ways to the two feet: $B = O + t(A - O)$. Consider the map that does this with every point,

$$h(P) = O + t(P - O) .$$

It is called the *homothety* with the centre $O$ and the ratio $t$. It is affine, and its linear part multiplies every shift by $t$. So, if $t \neq 0$, it sends every line to [a parallel one][^same]. It sends $A$ to $B$. So it sends the upright line through $A$ to the upright line through $B$, and it sends the ray through $O$ to itself. So it sends the top $A'$ of the stick to the top $B'$ of the tree. The tree *is* the stick, seen larger from $O$. We get $B' - B = t(A' - A)$, so the heights have the same ratio as the shadows.

[^same]: We call a line parallel to itself, too. This happens for the lines through $O$.

This proof can be read backwards. Suppose we know that $B$ and $B'$ are both reached from $O$ with the same $t \neq 0$. Then $h$ sends the line $AA'$ to the line $BB'$, and so the two are parallel.

:::atom geo.affine.thales | Thales, with a common point
Let $\ell$ and $\ell'$ be two different lines through $O$. Let $A$, $B$ be points of $\ell$ and $A'$, $B'$ points of $\ell'$, all different from $O$. The lines $AA'$ and $BB'$ are parallel exactly when

$$\frac{B - O}{A - O} = \frac{B' - O}{A' - O} .$$

Then $B' - B = t(A' - A)$, where $t$ is this ratio.
:::

::proofs two-proofs

The two proofs know different things. The first one forgets a direction. It needs no common point, and it works in space with planes. The second one finds a map. It needs the common point $O$, but it tells us in addition how the parallel pieces compare, and it gives the converse.

::drills homotheties

## Is there a converse?

With a common point, equal ratios gave parallels. Do they always? Take two straight fences, not on one line, with three posts each. In both fences the second post stands exactly in the middle between the first and the third. Now stretch a string from the first post of one fence to the first of the other, one from the second to the second, and one from the third to the third.

:::pause no
Must the three strings be parallel?
+++
No. Let the posts of one fence be $(0,0)$, $(1,0)$, $(2,0)$, and those of the other $(0,1)$, $(2,1)$, $(4,1)$. The strings have the directions $(0,1)$, $(1,1)$, $(2,1)$, and [no two of these are parallel][^fences]. The two fences are even parallel, and this does not help.
:::

[^fences]: ![fences]
  In each fence the ratio is $2$. The strings do not care.

Equal ratios compare the posts of each fence with one another. They say nothing about how the first gap in one fence compares with the first gap in the other. So the strings need not be parallel. What is missing? With $C = (1 - t)A + tB$ and $C' = (1 - t)A' + tB'$ we can calculate the third string from the other two:

$$C' - C = (1 - t)(A' - A) + t(B' - B) .$$

So if the first two strings are multiples of one shift, the third is a multiple of it, too. The same holds for any two of the strings, if $t$ is not $0$ or $1$. *One pair of parallels is missing, and no more.*

And how could we do without it when the lines had a common point? There, $O$ is a post of both fences. The string from $O$ to $O$ is the shift $0$, and this is a multiple of every shift. The common point was the missing condition.

::drills backwards

::live geo-affine/strings

## Among lengths, none is one

A ratio is not a length. To have lengths in one direction, choose a unit there, that is, a shift $e \neq 0$, and call the shift $v$ by the name $\frac ve$. Somebody else may take [another unit][^units]. The names change, but they are all multiplied by the same number, and so the ratio of any two names is the same for both people.

[^units]: ![units]
  One rope, in two units. It is $4$ of one and $3$ of the other.

You have seen this before, with points. Compare:

| points of a space | shifts $\neq 0$ along one line |
|---|---|
| exactly one shift $Q - P$ leads from $P$ to $Q$ | exactly one number $\frac wv$ leads from $v$ to $w$ |
| $(R - Q) + (Q - P) = R - P$ | $\frac wv \cdot \frac vu = \frac wu$ |
| choose an origin | choose a unit |

Among points, none is zero. Among lengths, none is one. The shifts $\neq 0$ along one line are a [torsor](/atom/grp.actions.torsor), and the group that moves them is that of the numbers $\neq 0$, with multiplication.

In each direction one must choose a unit anew, and nothing in an affine space joins the upright one to the one on the ground. The sun does join them. As long as it is above the horizon, and not straight overhead, it sends each height to its shadow, and this is a linear map that is not $0$. An hour later it is another one. All of them keep ratios, and that is why the hour did not matter for the tree.

To compare the height with the pace once and for all, one must *turn* the stick until it lies on the ground. Which maps are turns is one more thing that somebody has to tell us.

::drills units

:::recall guess
This was your guess about the height in paces. What would you say now to somebody who thinks that a cleverer calculation could find it?
:::

:::write whole-proof proof | Three parallels, from memory
Let three parallel lines of a plane cross a line $\ell$ in $A$, $B$, $C$ and a line $\ell'$ in $A'$, $B'$, $C'$, where $A \neq B$. Prove that $A' \neq B'$ and that the ratio of $C - A$ to $B - A$ is that of $C' - A'$ to $B' - A'$.
+++ hint
By what kind of shift do $B - A$ and $B' - A'$ differ?
+++ hint
Let $C - A = t(B - A)$, and compare $C' - A'$ with $t(B' - A')$. Show that their difference is a shift along the parallels, and also a shift along $\ell'$.
+++
Write $v \sim w$ if $v - w$ is a shift along the parallels. Since $A' - A$ and $B' - B$ are such shifts, $(B' - A') - (B - A) = (B' - B) - (A' - A)$ is one, too. So $B' - A' \sim B - A$, and in the same way $C' - A' \sim C - A$.

The line $\ell$ crosses the parallels, and $A \neq B$, so $B - A$ is not a shift along them: $B - A \not\sim 0$. So $B' - A' \not\sim 0$, and in particular $A' \neq B'$.

Let $C - A = t(B - A)$. Then $C' - A' \sim t(B - A) \sim t(B' - A')$. So the difference $(C' - A') - t(B' - A')$ is a shift along the parallels. It is also a shift along $\ell'$. Since $\ell'$ crosses the parallels, only the shift $0$ is both. So $C' - A' = t(B' - A')$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To see that something cannot be known, change it, and leave everything that is known as it is.
- If some differences do not matter, call things the same that differ by them. If sums and multiples of such differences do not matter either, one can go on calculating.
- To show that a shift is $0$, find two reasons for its direction that do not agree.
- Look for one map that sends the small figure to the large one. It often gives the converse as well.
- Equal ratios speak about each line alone. To join two lines one needs something more, such as one pair of parallels.
:::

## Problems

::problem x.geo.affine.trapezium

:::write speed proof | What are sixty kilometres per hour?
Let $D$ be the shifts along a straight road, and $T$ the shifts of time, such as "one hour later". Both are real vector spaces of dimension $1$. A distance and a time have no ratio in the sense above, for they are not even in the same space. And yet one writes $\frac{60\,\text{km}}{1\,\text{h}}$.

1. Let $\tau \neq 0$ be in $T$ and $d$ in $D$. Show that there is exactly one linear map $T \to D$ that sends $\tau$ to $d$. Call this map $\frac d\tau$, and call every linear map $T \to D$ a *speed*.
2. Show that $\frac{td}{t\tau} = \frac d\tau$ for every number $t \neq 0$, and that $\frac d\tau + \frac{d'}\tau = \frac{d + d'}\tau$.
3. Show that any two speeds, the second not $0$, have a ratio, and that this is a number. What is the ratio of $\frac{60\,\text{km}}{1\,\text{h}}$ to $\frac{100\,\text{m}}{1\,\text{min}}$? Does it depend on units?
4. At one moment the sun sends each upright shift to its shadow. Write this map as a fraction in the same way. What does the theorem of Thales say about it?
+++ hint
A linear map is known from its values on a basis. How large is a basis of $T$?
+++ hint
For the third part, look at where the two maps send one and the same time.
+++
1. Since $T$ has dimension $1$, the vector $\tau$ is a basis of it. A linear map can be prescribed on a basis, and it is determined by this. It sends $r\tau$ to $rd$.

2. The map $\frac d\tau$ sends $t\tau$ to $td$. The only map that does this is $\frac{td}{t\tau}$. The sum of the maps $\frac d\tau$ and $\frac{d'}\tau$ sends $\tau$ to $d + d'$.

3. Fix a time $\tau \neq 0$. By the first part, speeds correspond to distances: the speed $p$ to $p(\tau)$. This correspondence respects sums and multiples, so the speeds form a vector space of dimension $1$, too. So a speed $p$ is a multiple of a speed $q \neq 0$, by exactly one number. In one hour the first speed gives $60$ km. The second gives $60 \cdot 100$ m, which is $6$ km. So the ratio is $10$. No unit was chosen for this: names in units are only a way to find it.

4. It is the linear map $\frac su$ from the upright shifts to the shifts along the shadows, where $u$ is the stick and $s$ its shadow. So it is like a speed, with height in place of time. The stick and the tree give the same map, $\frac{s'}{u'} = \frac{ts}{tu} = \frac su$. This is what the theorem says: it does not matter which upright thing one looks at.
:::
