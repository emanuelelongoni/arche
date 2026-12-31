---
id: dev.mod.glue.six.spiral-staircase
title: What stops a map from being lifted?
status: draft
commission: the reading "what-stops-map-from-lifting" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.six.spiral-staircase/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Count modulo $4$, and send $k$ to $\frac k4$ of a full turn: nothing, a quarter turn, a half turn, three quarters. Whole turns do not count. So this is a homomorphism from $\mathbb Z/4$ to $\mathbb Q/\mathbb Z$, the group of the turns by a fraction, modulo $1$.

Can one lift it to the fractions? One would like a homomorphism $\mathbb Z/4\to\mathbb Q$ that sends $k$ to some fraction that is $\frac k4$ up to a whole number. This fails at once. Four times the image of $1$ would have to be $0$, so the image of $1$ would be $0$, and not $\frac14$ or $\frac54$.

But do not stop here. *Build what one would need.* Over each $k$ put a point at every height $\frac k4+n$ with a whole number $n$. This is [a spiral staircase][^one] with four steps on each floor.

[^one]: ![one]
  The lowest four points are marked with their $k$. The numbers on the left are the heights. One step up is a quarter.

:::write guess line
What do you get if $k$ goes to $\frac k2$ of a turn? And if every $k$ goes to $0$? Describe the two buildings.
:::

## The staircase is a group

The points of the staircase are the pairs $(q,k)$, where $k\in\mathbb Z/4$ and $q$ is a fraction that differs from $\frac k4$ by a whole number. The pair $(0,0)$ is one of them, and the difference of two such pairs is again such a pair. So the staircase is a group, a subgroup of $\mathbb Q\oplus\mathbb Z/4$. The points over $0$ are the whole floors, and they form a copy of $\mathbb Z$. *It is an extension of $\mathbb Z/4$ by $\mathbb Z$.*

:::pause
Which rule belongs to it? Take $x=(\frac14,1)$ over $1$.
+++
$4x=(1,0)$. So the rule is $4x=1$, and $x$ generates the group: go up one step after the other.
:::

For half turns take $x=(\frac12,1)$. Now $4x=(2,0)$, and the rule is $4x=2$. [Here are all three buildings][^stairs].

[^stairs]: ![stairs]
  Three buildings over the four elements of $\mathbb Z/4$. The heights over $k$ are $\frac k4+n$ on the left, $\frac k2+n$ in the middle, and $n$ on the right. The thick line is the staircase that begins at the height $0$ over $k=0$.

:::recall guess
For $\frac k2$ there are *two* staircases, one inside the other. Each has two steps on a floor. One goes from $(0,0)$ to $(\frac12,1)$, $(1,2)$, $(\frac32,3)$, $(2,0)$ and so on. The other one contains $(0,2)$, a point at the height $0$, and its double is $0$. For the zero map one may take $(1,0)$ as the step. Then there are four staircases, one over each $k$, and each goes straight up. On each floor the four points form a flat ring.
:::

::live mod-glue/stairs

Nothing here depends on turns. Let $B$ be a module with a submodule $A$, and let $g:B\to B/A$ be the projection. Let $f:M\to B/A$ be a linear map. The pairs $(b,m)$ with $g(b)=f(m)$ form a module. We write $Bf$ for it, which is one name and not a product. For $\mathbb Z$ in $\mathbb Q$ it is the staircase. It is an extension of $M$ by $A$, and [it splits exactly if $f$ can be lifted](/read/dev.mod.glue.sum.where-did-they-go) to a linear map $M\to B$. For to split means that there is a linear map $M\to Bf$ that sends each $m$ to a pair over $m$, a *section*. Such a pair is $(h(m),m)$ with $g(h(m))=f(m)$, and then $h$ is a lift of $f$.

So we know what stops a map: *an extension that does not split*.

:::pause no
"The reduction $f:\mathbb Z/4\to\mathbb Z/2$ is not $0$. So the extension that it gives does not split." Take $B=\mathbb Z/4$ with $A=\{0,2\}$ and $B/A=\mathbb Z/2$. Is this right?
+++
No. Here $f$ can be lifted, for $M=B=\mathbb Z/4$, and the identity lies over $f$. So the extension splits. That $f$ is not $0$ does not matter. What matters is whether it comes from a map to $B$.
:::

::drills lift

## Failures can be added

Which maps fail in the same way? Let us look at how one finds the extension from $f$.

Write $M=P/K$, where $P$ has a basis, and call the projection $\pi$. The map $f$ need not have a lift. But $f\pi:P\to B/A$ always has one, since on a basis one may choose. Let $w:P\to B$ be such a lift.

:::pause
Where does $w$ send the relations? What does this have to do with $Bf$?
+++
For $k\in K$ we have $g(w(k))=f(\pi(k))=0$. So $w(k)$ lies in $A$. And $p\mapsto(w(p),\pi(p))$ lifts the generators of $M$ to $Bf$. A relation $k$ becomes $(w(k),0)$ there. So $w$, restricted to $K$, describes the extension $Bf$.
:::

We write $\delta(f)$ for the class of $Bf$ in $\operatorname{Ext}(M,A)$. [Classes of extensions are added](/read/dev.mod.glue.sum.where-did-they-go) if one adds the maps $K\to A$ that describe them. If $w$ lifts $f\pi$ and $w'$ lifts $f'\pi$, then $w+w'$ lifts $(f+f')\pi$. So $\delta(f+f')=\delta(f)+\delta(f')$. *Two maps give equivalent extensions exactly if their difference can be lifted.*

Let $C=B/A$, and write $\operatorname{Hom}(M,A)$ for the group of the linear maps from $M$ to $A$. Composing with $A\to B\to C$ gives

$$\begin{aligned}0\to\operatorname{Hom}(M,A)&\to\operatorname{Hom}(M,B)\\ &\to\operatorname{Hom}(M,C) .\end{aligned}$$

The last map need not be surjective, for it reaches only the maps that have a lift. So far the sequence broke off here. Now it goes on, for $\delta$ leads from $\operatorname{Hom}(M,C)$ to $\operatorname{Ext}(M,A)$. And from there one goes on by composing once more. A map $K\to A$ is also a map $K\to B$, and a map $K\to B$ composed with $g$ is a map $K\to C$. For the extensions this means that [the bottom is changed](/read/dev.mod.glue.sum.where-did-they-go), first from $A$ to $B$ and then from $B$ to $C$.

:::atom mod.glue.six | The sequence goes on with extensions
Let $A$ be a submodule of $B$ and $C=B/A$. For every module $M$ this sequence is exact:
$$\begin{aligned}0\to\operatorname{Hom}(M,A)&\to\operatorname{Hom}(M,B)\\ &\to\operatorname{Hom}(M,C)\\ \xrightarrow{\ \delta\ }\operatorname{Ext}(M,A)&\to\operatorname{Ext}(M,B)\\ &\to\operatorname{Ext}(M,C) .\end{aligned}$$
If the relations of $M$ form a module with a basis, the last map is surjective.
:::

[Exact](/read/dev.mod.sequences.ends.twice-on-four-hours) means here, for example: an extension of $M$ by $A$ comes loose when $A$ is enlarged to $B$ exactly if it is equivalent to $Bf$ for some map $f:M\to B/A$. So an extension that comes loose in a larger bottom comes from a map.

:::pause
Take $M=\mathbb Z/2$, and let $A=2\mathbb Z$ in $B=\mathbb Z$. Find all six groups. Then find the maps, without calculating them.
+++
$\operatorname{Hom}(\mathbb Z/2,\mathbb Z)=0$, twice, and $\operatorname{Hom}(\mathbb Z/2,\mathbb Z/2)$ has two elements. The rules $2x=a$ give $\operatorname{Ext}(\mathbb Z/2,\mathbb Z)\cong\mathbb Z/2$, twice, and $\operatorname{Ext}(\mathbb Z/2,\mathbb Z/2)\cong\mathbb Z/2$. So the sizes are $1,1,2,2,2,2$.

$\delta$ is injective, because $0$ stands before. So it is an isomorphism. Then the next map is $0$, and so the last one is injective and an isomorphism too.
:::

:::write six-exact proof | Every place in the sequence
Write $M=P/K$, where $P$ has a basis. An element of $\operatorname{Ext}(M,A)$ is a map $u:K\to A$, up to those that extend to $P$. Show that the sequence is exact

1. at $\operatorname{Hom}(M,C)$,
2. at $\operatorname{Ext}(M,A)$,
3. at $\operatorname{Ext}(M,B)$,

and that the last map is surjective if $K$ has a basis.
+++ hint
In (1) two maps $w$ and $v$ on $P$ agree on $K$. So their difference is a map on $M$.
+++ hint
In (2) let $u:K\to A$ be the restriction of a map $w:P\to B$. What does $gw$ do with $K$?
+++ hint
In (3) let $u:K\to B$ become $0$ in $\operatorname{Ext}(M,C)$. Then $gu$ extends to a map $P\to C$. Lift this extension to $B$ and subtract it.
+++
1. $\delta(f)=0$ says that $w|_K=v|_K$ for some $v:P\to A$, where $w$ lifts $f\pi$. Then $w-v$ vanishes on $K$, so it is $h\pi$ for a linear map $h:M\to B$. As $v$ has its values in $A$, we have $gh\pi=g(w-v)=gw=f\pi$. So $gh=f$, and $h$ is a lift of $f$. Conversely, if $f$ has a lift $h:M\to B$, take $w=h\pi$. It vanishes on $K$, so $\delta(f)=0$.

2. Let $u:K\to A$ become $0$ in $\operatorname{Ext}(M,B)$. So $u=w|_K$ for some linear $w:P\to B$. Then $gw$ kills $K$, and so $gw=f\pi$ for some $f:M\to C$. By definition $\delta(f)$ is the class of $w|_K=u$. Conversely $\delta(f)$ is given by $w|_K$, and this extends to $P\to B$, so it becomes $0$.

3. Let $u:K\to B$, and let $gu$ extend to a map $v:P\to C$. As $P$ has a basis, $v$ has a lift $w:P\to B$. Then $u-w|_K$ is killed by $g$, so it has its values in $A$. It gives the same class in $\operatorname{Ext}(M,B)$ as $u$, and it comes from $\operatorname{Ext}(M,A)$. Conversely a map $K\to A\to B\to C$ is $0$.

If $K$ has a basis, every map $K\to C$ can be lifted to $K\to B$. So each class in $\operatorname{Ext}(M,C)$ comes from $\operatorname{Ext}(M,B)$.
:::

And if the relations have relations among themselves? Then the last map may miss something, and [three layers with two given joints](/read/dev.mod.glue.towers.three-layers) need not fit into one building.

The beginning of the sequence is quickly checked: a map to $B$ that $g$ kills has its values in $A$. One can also get the whole sequence at once from [the snake lemma](/atom/mod.exact.snake). In the upper row stand the maps from $P$ to $A$, $B$ and $C$, in the lower row the maps from $K$, and one goes down by restricting a map to $K$. The kernels are the maps from $M$, and the lower row modulo what is reached gives the groups of extensions.

::drills six

## All ways to stand on the whole numbers

Back to the staircases. Let $M$ be an abelian group in which each element has finite order. The sequence with $\mathbb Z$ in $\mathbb Q$ is

$$\begin{aligned}\operatorname{Hom}(M,\mathbb Q)&\to\operatorname{Hom}(M,\mathbb Q/\mathbb Z)\\ &\xrightarrow{\delta}\operatorname{Ext}(M,\mathbb Z)\to\operatorname{Ext}(M,\mathbb Q) .\end{aligned}$$

On the left stands $0$. This is the argument of the first lines: an element of finite order can only go to $0$ in $\mathbb Q$. And on the right stands $0$ too. We show it for finite $M$. For the others it holds [because $\mathbb Q$ is divisible](/atom/mod.lost.divisible-injective).

:::pause
Let $M=P/K$ be finite with $n$ elements. Show that every homomorphism $u:K\to\mathbb Q$ extends to $P$. How do you have to define it?
+++
For $p\in P$ the element $np$ lies in $K$, because $n$ kills $M$. If $v$ extends $u$, then $n\,v(p)=v(np)=u(np)$. So put $v(p)=\frac{u(np)}n$. This is additive, and for $p\in K$ it is $u(p)$. *In $\mathbb Q$ one may divide, and this is all that was missing.*
:::

:::atom mod.glue.characters | Extensions by the integers are characters
Let $M$ be an abelian group in which each element has finite order. For a homomorphism $\chi:M\to\mathbb Q/\mathbb Z$ let $E_\chi$ be the group of all pairs $(q,m)$ where the fraction $q$ lies over $\chi(m)$.

- Each extension of $M$ by $\mathbb Z$ is equivalent to $E_\chi$ for exactly one $\chi$, and $\chi+\chi'$ belongs to the sum.
- The elements of finite order in $E_\chi$ are the $(0,m)$ with $\chi(m)=0$.
- If $M$ is finite, $E_\chi$ is isomorphic to $\mathbb Z\oplus\ker\chi$.
:::

Such a homomorphism into the turns is called a *character* of $M$. The first claim is what we have just seen: between two zeros $\delta$ is an isomorphism, and it sends $\chi$ to the class of $E_\chi$.

:::pause
Prove the second claim. What does it say for the quarter turns and for the half turns?
+++
If a multiple $r\,(q,m)$ with $r\ge1$ is $0$, then $rq=0$, so $q=0$, and $q$ lies over $\chi(m)$. So $\chi(m)=0$. Conversely $(0,m)$ has the order of $m$.

For quarter turns $\ker\chi=0$, and there is one staircase. For half turns $\ker\chi=\{0,2\}$, and there are two. *The kernel counts the staircases*, if $M$ is finite.
:::

For the third claim look at the heights that occur. The heights $q$ form a group of fractions that contains $\mathbb Z$. If $M$ is finite, they all have a common denominator $N$. So their $N$-folds form a subgroup of $\mathbb Z$, and this consists of the multiples of one number. As $1$ is one of the heights, the heights are the multiples of some $\frac1d$. Choose a point $x$ at the height $\frac1d$. Then each point is in exactly one way a multiple of $x$ plus a point at the height $0$. So $E_\chi\cong\mathbb Z\oplus\ker\chi$.

If you know [the lifting of paths to a covering](/read/dev.top.coverings.homotopy-lifting.ant-and-shadow), you know this staircase already. The line lies over the circle like a spiral, and for the quarter turns $E_\chi$ consists of the points of the spiral over four points of the circle. There the lift of a closed path may end on another floor. Here a sum that should be $0$ may end on another floor.

::drills characters

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a map to $B/A$ cannot be lifted to $B$, collect for each $m$ the pairs $(b,m)$ with a candidate $b$ for the image of $m$. They form an extension of $M$ by $A$. It splits exactly if there is a lift.
- Two maps give equivalent extensions exactly if their difference can be lifted.
- So the sequence of the maps from $M$ goes on with three groups of extensions. An extension comes loose in a larger bottom $B$ exactly if it comes from a map to $B/A$.
- For an abelian group $M$ whose elements have finite order, the abelian extensions by $\mathbb Z$, up to equivalence, correspond to the homomorphisms $M\to\mathbb Q/\mathbb Z$. If the group is finite, the kernel counts the staircases.
:::

## Problems

::problem x.mod.glue.staircase

:::write loss proof | What is lost, and what is not reached
Let $m\ge1$. For an abelian group $A$ let $A[m]$ be the group of all $a$ with $ma=0$. Let $A$ be a subgroup of $B$, and $C=B/A$.

We look for an exact sequence
$$\begin{aligned}0&\to A[m]\to B[m]\to C[m]\\ &\to A/mA\to B/mB\\ &\to C/mC\to0 .\end{aligned}$$

1. For $c\in C[m]$ choose $b\in B$ over $c$. Show that $mb\in A$, and that the class of $mb$ in $A/mA$ does not depend on the choice of $b$. This is the map in the middle.
2. Show that the sequence is exact, first by the theorem on six groups, and then at $C[m]$ and at $A/mA$ once more by hand.
3. Let $A$ and $C$ be finite. Show that $|B[m]|=|B/mB|$, and find out what this says about the product of the sizes in the sequence.
+++ hint
A homomorphism from $\mathbb Z/m$ to $A$ is an element of $A[m]$, and a rule $mx=a$ is an element of $A/mA$.
+++
1. $mb$ is over $mc=0$, so it lies in $A$. Another choice is $b+a$ with $a\in A$, and $m(b+a)=mb+ma$ has the same class.

2. Take $M=\mathbb Z/m$. The homomorphisms from $\mathbb Z/m$ are given by the image of $1$, and this is any element that $m$ kills. The extensions are given by $A/mA$. The relations $m\mathbb Z$ have a basis, so the last map is surjective. Indeed $B\to C$ is surjective. The map in the middle is $\delta$: for $c\in C[m]$ let $f$ send $1$ to $c$. In $Bf$ take $x=(b,1)$ with $b$ over $c$. Then $mx=(mb,0)$, so the rule is $mx=mb$. In particular the map respects sums.

By hand at $C[m]$: if $mb\in mA$, say $mb=ma$, then $b-a$ lies in $B[m]$ and is over $c$. Conversely, if $c$ comes from $b\in B[m]$, then $mb=0$. At $A/mA$: if $a=mb$ with $b\in B$, then the image $c$ of $b$ satisfies $mc=0$, and $c$ goes to the class of $a$. Conversely, the class of $mb$ is $0$ in $B/mB$.

3. $B$ is finite as well. The map $b\mapsto mb$ from $B$ to itself has the kernel $B[m]$ and the image $mB$. So $|B|=|B[m]|\cdot|mB|$, and $|B/mB|=|B[m]|$. The same holds for $A$ and $C$. In an exact sequence of finite groups between zeros the product of the sizes at the odd places [equals the product at the even places](/read/dev.mod.sequences.short.lock-and-counter): $|A[m]|\cdot|C[m]|\cdot|B/mB|=|B[m]|\cdot|A/mA|\cdot|C/mC|$. By the equalities both sides are $|B[m]|\cdot|A/mA|\cdot|C/mC|$ anyway. So this equality tells nothing new. *But the single sizes tell how large the image of the middle map is:* by exactness it has $|A[m]|\cdot|C[m]|/|B[m]|$ elements.
:::

:::write more-ways proof | More ways than fractions
In how many ways can $\mathbb Q$ stand on top of $\mathbb Z$?

1. Show that a homomorphism $\mathbb Q\to\mathbb Q$ is a multiplication by a fraction. So there are only countably many.
2. Show that a homomorphism $f:\mathbb Q\to\mathbb Q/\mathbb Z$ is the same as a sequence $y_1,y_2,y_3,\ldots$ in $\mathbb Q/\mathbb Z$ with $n\,y_n=y_{n-1}$ for all $n\ge2$. How many choices does one have for $y_n$, if $y_{n-1}$ is known?
3. Conclude that $\operatorname{Ext}(\mathbb Q,\mathbb Z)$ is not countable. In particular there is an extension of $\mathbb Q$ by $\mathbb Z$ that does not split.
+++ hint
$y_n$ is the image of $\frac1{n!}$.
+++ hint
In the third part use that the sequence is exact at $\operatorname{Hom}(\mathbb Q,\mathbb Q/\mathbb Z)$.
+++
1. Let $h(1)=c$. For $q=\frac ab$ with $b\ge1$ we have $b\,h(q)=h(a)=ac$, and in $\mathbb Q$ this gives $h(q)=qc$.

2. Given $f$, let $y_n=f(\frac1{n!})$. As $n\cdot\frac1{n!}=\frac1{(n-1)!}$, we have $n\,y_n=y_{n-1}$. Conversely let such a sequence be given. Each fraction is $\frac a{n!}$ for some $n$, for example for its denominator $n$. Put $f(\frac a{n!})=a\,y_n$. If one writes the same fraction as $\frac{a(n+1)}{(n+1)!}$, one gets $a(n+1)y_{n+1}=a\,y_n$, so nothing changes. Two fractions can be written with the same $n!$, so $f$ respects sums.

Let $y_{n-1}$ be the class of the fraction $q$. Then $y_n$ must be the class of a fraction $r$ for which $nr-q$ is a whole number. So $r=\frac{q+j}n$ with a whole number $j$, and up to whole numbers there are exactly $n$ of these. *So at each step one has $n$ choices.*

3. At each step there are at least two choices, and so the sequences are not countable, by the argument of Cantor with zeros and ones. By the theorem $\delta(f)=\delta(f')$ exactly if $f-f'$ comes from a homomorphism $\mathbb Q\to\mathbb Q$. So at most countably many $f$ give the same class. If there were only countably many classes, there would be only countably many $f$. So $\operatorname{Ext}(\mathbb Q,\mathbb Z)$ is not countable, and in particular it is not $0$.
:::
