---
id: dev.set.match.two-parts.disc-and-square
title: How are two injections turned into a bijection?
status: draft
commission: the reading "how-two-injections-turned-into" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.match.two-parts.disc-and-square/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

A disc and a square, drawn on paper. The disc fits into the square, and if one makes the square smaller, it fits into the disc. Can one cut the disc into two parts, and the square into two parts, so that each part of the disc is [a copy of one part of the square][^copy], perhaps on another scale?

[^copy]: *What is allowed.* A part may be moved and may be made larger or smaller as a whole. That is what "on another scale" means. If one had to keep the sizes, the question would be another one, and much harder. Alfred Tarski asked it in 1925 for a disc and a square with equal areas. Miklós Laczkovich [proved in 1990](https://doi.org/10.1515/crll.1990.404.77) that finitely many parts are enough, but his proof needs an enormous number of them. We quote this.

The parts may be as ragged as you like, and they may consist of many pieces. But there are only two of each. And the square has corners, while the disc has none.

:::write guess line | Corners from a disc
What do you believe? If it cannot be done, what stands in the way? If it can, where do the corners come from?
:::

We shall need a theorem that knows nothing of discs. It speaks of any two sets, and it can be found by repairing one mistake after another.

## Two sets that fit into each other

Let $X$ and $Y$ be sets. Let $f:X\to Y$ be [injective](/read/dev.set.maps.composite.the-way-back), so that $X$ fits into $Y$, and let $g:Y\to X$ be injective, so that $Y$ fits into $X$. Do $X$ and $Y$ then have the same size?

For finite sets this is clear, because one can count. For infinite sets one cannot argue like this: "$X$ is not larger than $Y$, and $Y$ is not larger than $X$, so they are equal". What is *asked for* is a bijection, and we have two maps, neither of which need be one.

So let us build a bijection $h:X\to Y$ from what we have. For each $x$ there are at most two natural partners: $f(x)$, and, if $x$ is a value of $g$, the $y$ with $g(y)=x$. Let us call it $g^{-1}(x)$ and say that $x$ *goes back*.

*First attempt.* Whoever can go back goes back. The others, who are not values of $g$, must use $f$.

Then every $y$ gets a partner, since $g(y)$ goes back to it. But $f(x)$ gets two for every $x$ that is not a value of $g$: both $x$ and $g(f(x))$ come to it. Try it with the simplest example: $X$ and $Y$ are two copies of $0,1,2,\dots$, and both maps lead from $n$ to $n+1$. All go back except $0$. So $1$ goes to $0$, $2$ to $1$, $3$ to $2$. But $0$ has to use $f$ and goes to $1$ too. Press any number above except $0$, and it takes its other partner. Can you get rid of the clash?

::live set-size/repairs

*One repair after another.* We cannot send $0$ anywhere else, so $2$ must give way. It has another partner, $f(2)=3$. But $4$ goes back to $3$. So $4$ must give way as well, and goes to $5$. Then $6$ must give way.

:::pause
This never ends. Is that bad?
+++
No. We need not carry out the repairs one after the other. We can say at once who is concerned: $0,2,4,6,\dots$ They all use $f$, and all others go back. Now $h$ exchanges $0$ with $1$, $2$ with $3$, $4$ with $5$, and nobody clashes any more.
:::

So [the repaired map][^ladder] is very simple, although the way to it had no end. Do the same for any two maps. Let $A_0$ be the set of all $x$ that are not values of $g$. They must use $f$. This drives away those who wanted to go back to the same partners, and these are the elements $g(f(x))$ with $x\in A_0$. Call their set $A_1$. They drive away the elements $g(f(x))$ with $x\in A_1$, and so on. Let
$$X_1=A_0\cup A_1\cup A_2\cup\dots$$
be the set of all who are ever forced to use $f$, and let $X_2$ contain all others. *Whoever is in $X_1$ uses $f$, and whoever is in $X_2$ goes back.*

[^ladder]: ![ladder]
  Above $X$, below $Y$. Falling lines are $f$, rising ones $g$. Strong are those that are used in the end: the even numbers use $f$, and the odd ones go back.

Is this a bijection? Everybody in $X_2$ can go back, since $A_0$ lies in $X_1$. Now take any $y\in Y$ and look for its partners. One candidate is $g(y)$, who may go back to $y$. If $y$ is a value of $f$, say $y=f(x)$, then $x$ is a candidate too, and it may be the same element. There are no others.

- If $y=f(x)$ with $x\in X_1$, then $x$ uses $f$ and comes to $y$. The candidate $g(y)=g(f(x))$ has been driven away. It lies in $X_1$, uses $f$, and comes to a different place, unless it is $x$ itself.
- If $y$ is not of this form, then $g(y)$ is not in $A_0$, and it is in no later $A_{n+1}$ either. For then $g(y)=g(f(x))$ with some $x\in A_n$, and as $g$ is injective, $y=f(x)$. So $g(y)$ lies in $X_2$ and goes back to $y$. Nobody else comes to $y$.

In both cases $y$ has exactly one partner. So $h$ is a bijection. We have found more than that, namely how it is made. Let $Y_1=f(X_1)$, and let $Y_2$ contain all other elements of $Y$. The two cases say that $f$ leads from $X_1$ onto $Y_1$, and that the elements of $X_2$ go back exactly to those of $Y_2$. (Here and below, one of two parts may be empty.)

:::atom set.match.two-parts | Two maps, two cuts
Let $f:X\to Y$ and $g:Y\to X$ be injective. Then $X$ can be divided into two parts $X_1$, $X_2$ and $Y$ into two parts $Y_1$, $Y_2$ such that $f$ maps $X_1$ onto $Y_1$ and $g$ maps $Y_2$ onto $X_2$.
:::

:::atom set.size.schroeder-bernstein | The theorem of Cantor, Schröder and Bernstein
If $|X|\le|Y|$ and $|Y|\le|X|$, then $|X|=|Y|$. In words: two sets that fit into each other have the same size.
:::

:::note
*Three names, and a fourth.* Cantor stated the theorem without a proof. The proof of Ernst Schröder had a gap. Felix Bernstein found a correct one in 1897, as a young student. Richard Dedekind had written one down ten years before, and had not published it.
:::

From now on nobody has to write down a matching in order to show that two sets have the same size. Two injective maps are enough, and they are often easy to find. And nothing has been chosen anywhere: the parts are given by a rule.

::drills repairs

## The disc and the square

Back to the figures. Let $X$ be the disc of radius $1$ around the point $0$, and let $Y$ be the square around it with the side $2$. The disc lies in the square. So let $f$ move nothing: $f(p)=p$. And let $g$ shrink the square [until its corners lie on the circle][^inside]. The corners of the square have the distance $\sqrt2$ from $0$, so $g(p)=c\,p$ with $c=\frac1{\sqrt2}$.

[^inside]: ![inside]
  The square, the disc in it, the square in the disc, and so on. Each figure is $c$ times the one two steps before.

Who is in $A_0$? Those points of the disc that are not in the small square: four round segments. Then $A_1=g(f(A_0))$ consists of four smaller segments, $A_2$ of still smaller ones, and so on. So $X_1$ consists of the round segments of all sizes. By the theorem these stay where they are. All other points of the disc go back, that is, they are *enlarged* by the factor $\sqrt2$.

:::figure cut
On the left the disc, on the right the square. The dark parts are equal. The light part of the square is the light part of the disc, enlarged to twice its area. The drawing stops after some steps. In the cut itself they have no end, and both centres are light.
:::

What is the light part of the disc? It consists of the [four-cornered frames][^frames] between each square and the disc inside it, and of the point $0$. Enlarge it, and every frame moves to the place of the next larger one. The outermost frame of the disc becomes the corners of the square. So *the corners come from the inside*. They were in the disc all the time, in endless supply.

Go once from the square to the disc, and it is the old trick of a hotel with endlessly many rooms, in which every room is taken. The four large corners are a new guest. So every frame moves inwards by one size and makes [room for one more](/read/dev.set.size.square.blind-to-the-plane). As there is no smallest frame, nobody is left without a place.

[^frames]: Each frame consists of four corner pieces. Between two neighbouring ones lies only the point at which the disc touches the square, and this point belongs to the disc. All squares and discs are taken with their edges. So a circle is dark, except for the four corners of the square in it, and the edge of a square is light, except for the four points at which the disc in it touches.

:::recall guess
Were the corners what stood in the way? The square needs four large corners, and the disc has none of this size. But each part may be moved from size to size, and there the small corners help.
:::

:::pause
Check it with areas. The disc has the area $\pi$ and the square $4$. How large are the parts?
+++
The four outermost segments have together the area $\pi-2$, because the square in the disc has the area $c^2\cdot4=2$. Each following group has half the area of the one before. So the dark part has the area $(\pi-2)(1+\frac12+\frac14+\dots)=2\pi-4$. For the light part of the disc remain $\pi-(2\pi-4)=4-\pi$. Enlarged by the factor $\sqrt2$, it has twice the area, $8-2\pi$. And $(2\pi-4)+(8-2\pi)=4$.
:::

The picture shows more than one example. Take any two injective maps $f:X\to Y$ and $g:Y\to X$. Then the sets
$$X\supseteq g(Y)\supseteq g(f(X))\supseteq g(f(g(Y)))\supseteq\dots$$
lie inside one another, like disc, square, disc, square. What is in the first set but not in the second is $A_0$. Now apply $g\circ f$ to both. It is injective, so it sends no element of $g(Y)$ to the same place as an element outside. Hence what is in the third set but not in the fourth is exactly $g(f(A_0))=A_1$. In the same way the next such difference is $A_2$, and so on. These are the dark rings, and they use $f$. All the rest goes back. *So whoever remembers the picture remembers the proof.*

What was special about discs and squares? Only that each can be fitted into the other. Choose two figures of your own.

::live set-size/own-figures

::drills figures

## Asking the ancestors

If somebody gives us one element $x$ and asks to which part it belongs, must we compute all the sets $A_n$? Often it is enough to ask $x$ itself. Let us keep $X$ and $Y$ apart, also if they have common elements: whoever lies in both occurs twice, once in $X$ and once in $Y$. Call $y$ the *parent* of $g(y)$, and $x$ the parent of $f(x)$. Everybody has at most one parent, because the maps are injective. So follow [the line of ancestors][^lines]: from $x$ back to its parent in $Y$, from there to the parent in $X$, and so on. To the whole *line* of $x$ belong all whom one reaches from $x$ by finitely many steps, to parents or to children.

[^lines]: ![lines]
  Three kinds of lines, with $X$ on the left and $Y$ on the right of each: one begins in $X$, one begins in $Y$, one has no beginning. (A line may also run in a circle. Then it has no beginning either.)

- *The line begins in $X$*, with somebody who has no parent. Then $x$ lies in some $A_n$, and uses $f$. So every member in $X$ meets the member in $Y$ just after it. Going back would be impossible for the first one.
- *The line begins in $Y$*. Then $x$ has a parent, and goes back to it. So every member in $X$ meets the member in $Y$ just before it, and nobody in $Y$ is left alone.
- *The line has no beginning.* Then both maps would do. On such lines $f$ alone is a bijection, and so is going back.

If one comes to somebody without a parent, one knows the part after finitely many steps. If one never does, one may ask for ever, and has to find out in another way that the line has no beginning.

This is a second proof of the theorem. Each line of ancestors is a world of its own, with its own bijection, and one puts them together. It [makes the same cut][^same], up to the lines without a beginning, about which one may decide as one likes.

[^same]: Our rule sends them back, since they are in no $A_n$. The same must be decided for all members of one line.

::proofs two-ways

:::pause
Which points of the disc have a line without a beginning?
+++
Only the centre. The centre of the disc is the parent of the centre of the square, and the other way round. Any other point is enlarged by $\sqrt2$ on every second step back and stays where it is on the others. So its line leaves one of the figures after finitely many steps.
:::

## What the bijection forgets

The theorem is so convenient that one would like to have it for more than sets. Take the numbers between $0$ and $1$, once without the ends and once with them: $(0,1)$ and $[0,1]$. Each fits into the other, and one can even keep the order. The first lies in the second. And $x\mapsto\frac{1+x}3$ squeezes the second [into the middle third][^third] of the first. So there is a bijection.

[^third]: From $0$ to $1$ the values run from $\frac13$ to $\frac23$. Both lie strictly between $0$ and $1$.

:::pause no
Is there a bijection from $(0,1)$ to $[0,1]$ that keeps the order, so that a larger number always goes to a larger one?
+++
The second set has a smallest element, $0$. The element that goes to $0$ would have to be the smallest one of $(0,1)$, and there is none: half of it is smaller still.
:::

Where does the proof stop? The bijection $h$ is made of two pieces, and each piece keeps the order. But if $x$ lies in $X_1$ and $x'$ in $X_2$, then $x$ has moved by one map and $x'$ by another one, and nothing is known about the two together. The same happens with addition. Even if $x$ and $x'$ use the same map, their sum may use the other one. Let $X$ and $Y$ be two copies of the integers, and let $f$ and $g$ both double each number. Then $1$ and $5$ are not values of $g$ and go to $2$ and $10$. But $6$ goes back to $3$, and not to $12$. (For readers who know groups: here $X$ and $Y$ are isomorphic all the same. But [two commutative groups](/atom/set.match.false-embed-both-ways) can each be isomorphic to a subgroup of the other without being isomorphic.)

So on the one part the bijection is as good as $f$, and on the other as good as $g$ *read backwards*. What can be checked for one element at a time survives, if it holds for $f$ and for the way back along $g$. If neither $f$ nor $g$ moves anybody by more than $1$, then $h$ does not either. But if both move everybody upwards, $h$ need not do so, since the way back along $g$ leads down. What connects *several* elements survives if $f$ and the way back along $g$ both keep it and all these elements lie in the same part. For a sum these are three, $x$, $x'$ and $x+x'$. For the figures this was enough, because there each part by itself had to be a copy. Between elements of different parts it need not survive.

::drills structure

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that two sets have the same size, find an injective map in each direction.
- If a repair causes the next mistake, and so on without end, collect everything that is ever concerned and repair it at once.
- To find out to which part an element belongs, follow its line of ancestors back. If it begins in $X$, the element uses $f$. If it begins in $Y$ or has no beginning, the element goes back.
- The bijection consists of two pieces, one of each map. It keeps what can be checked for each element by itself, if $f$ and the way back along $g$ both have it. It need not keep an order or a sum.
:::

## Problems

:::write memory proof | From memory
Two sets $X$ and $Y$ and two injective maps $f:X\to Y$ and $g:Y\to X$ are given. Prove that there is a bijection $X\to Y$.
+++ hint
Who must use $f$ in any case? Who must then use $f$ as well?
+++
Let $A_0$ be the set of all elements of $X$ that are not values of $g$, let $A_{n+1}=g(f(A_n))$, and let $X_1$ be the union of all $A_n$. Let $h(x)=f(x)$ for $x\in X_1$, and $h(x)=g^{-1}(x)$ for all other $x$. This makes sense, because an $x$ outside $X_1$ is not in $A_0$, so it is $g(y)$ for exactly one $y$.

*Every $y$ is a value.* If $y=f(x)$ with $x\in X_1$, then $y=h(x)$. Otherwise $g(y)\notin X_1$: it is not in $A_0$, and if it were $g(f(x))$ with $x\in A_n$, then $y=f(x)$. So $h(g(y))=y$.

*No $y$ is a value twice.* On $X_1$ and outside of it $h$ is injective, since $f$ and $g^{-1}$ are. Suppose $h(x)=h(x')$ with $x\in X_1$ and $x'\notin X_1$. Then $f(x)=g^{-1}(x')$, so $x'=g(f(x))$. With $x\in A_n$ we get $x'\in A_{n+1}$, a contradiction.
:::

:::write room proof | Room at both ends
Take the maps $f(x)=x$ from $(0,1)$ to $[0,1]$ and $g(x)=\frac{1+x}3$ from $[0,1]$ to $(0,1)$. For which numbers does the bijection go back? And what does it do with the numbers that go to $0$ and to $1$?
+++ hint
It is easier to ask who has a line of ancestors that begins in $[0,1]$. Which elements of $[0,1]$ have no parent?
+++
Elements of $[0,1]$ without a parent are those that are not in $(0,1)$, that is, $0$ and $1$. So going back is needed only for those whose line begins with $0$ or $1$. These are
$$g(0)=\tfrac13,\quad g(\tfrac13)=\tfrac49,\quad g(\tfrac49)=\tfrac{13}{27},\ \dots$$
and
$$g(1)=\tfrac23,\quad g(\tfrac23)=\tfrac59,\quad g(\tfrac59)=\tfrac{14}{27},\ \dots$$
So $\frac13$ goes to $0$, $\frac49$ to $\frac13$, and so on, and $\frac23$ goes to $1$, $\frac59$ to $\frac23$, and so on.

There is one line without a beginning, that of $\frac12$, since $g(\frac12)=\frac12$. Our rule sends $\frac12$ back, and so it stays where it is, as it does with $f$. All other numbers use $f$ and do not move. Why has no other number such a line? A step back along $g$ leads from $x$ to $3x-1$, and this is three times as far from $\frac12$ as $x$. Steps back along $f$ move nothing. In the two intervals no number is farther from $\frac12$ than $\frac12$. So if $x\ne\frac12$, one comes after finitely many steps to somebody without a parent.
:::

::problem x.set.match.two-bodies
