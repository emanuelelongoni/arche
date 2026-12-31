---
id: dev.grp.renaming.three-cycle.hundred-cards
title: What can be made of a single permutation?
status: draft
commission: the reading "how-one-three-cycle-bring" of the inquiry "alternating" in docs/proposals/levels
mathematics: dev.grp.renaming.three-cycle.hundred-cards/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A hundred cards lie in a row. One move is allowed: the first card changes places with the second, the third with the fourth, and so on, all fifty pairs at once.

You may also use the move after the places have been given other numbers, as long as [the renumbering is even][^even]. Then other pairs may change places, but again there are fifty of them.

Can you make three cards change places in a circle, and leave the other $97$ where they are?

[^even]: The move consists of fifty exchanges, so it is an [even permutation](/read/dev.grp.permutations.sign.twenty-five-exchanges). A circle of three is even too. We want to see how far one gets without ever leaving the even permutations.

:::write guess line
Every use of the move touches all hundred cards. So is it possible? Guess, and give the reason that speaks most strongly for or against it.
:::

## Undo it under other names

Write $x = (1\,2)(3\,4)\cdots(99\,100)$ for the move. If $g$ is a renumbering of the places, then the move under the new numbers is $gxg^{-1}$: [the same cycles, with every entry $a$ replaced by $g(a)$][^rename]. It has the same shape as $x$. So no single use will ever leave a card in its place.

[^rename]: This is what [conjugating](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names) means: the same permutation, told by somebody with other names. As always, in a product the factor on the right acts first.

And two uses? If you do the move twice, nothing has happened. This looks like a waste, but it is the best idea we shall have. Do the move, and then undo it, *under slightly different names*.

Let $g = (1\,2\,3)$. Under the new names the pairs are $(2\,3)(1\,4)(5\,6)(7\,8)\cdots$. From the fifth place on, nothing has changed. So if we first do $x$ and then $gxg^{-1}$, [the cards from the fifth on are exchanged and exchanged back][^cancel]. Only the first four places can tell the two apart, and there

$$(2\,3)(1\,4)\cdot(1\,2)(3\,4) = (1\,3)(2\,4) .$$

Two uses, each of which moves a hundred cards, have together moved four.

[^cancel]: ![cancel]
  Above the move, below the move under other names. Where the arcs agree, everything comes back. Full dots mark the four places that are left over.

What has made this happen? For any permutations $g$ and $x$ look at the product

$$w = g\,x\,g^{-1}x^{-1} .$$

It can be read in two ways, and both are needed. As $(gxg^{-1})\cdot x^{-1}$ it is the move under other names, after the move undone. As $g\cdot(xg^{-1}x^{-1})$ it is a renaming, after the same renaming undone and carried along by $x$. If $g$ moves only three points, then so does $xg^{-1}x^{-1}$, and the product of the two [cannot move more than six][^six].

[^six]: *Bracket it twice.* The brackets change nothing in the product, but each way of placing them shows something that the other hides. The first shows what $w$ is made of, the second how small it is.

:::atom grp.permutations.commutator-shrinks-support | What is left over is small
Let $g$ and $x$ be permutations of the same points, and let $w = gxg^{-1}x^{-1}$. A point that $w$ moves is moved by $g$, or is the image under $x$ of a point that $g$ moves. So if $g$ moves $m$ points, $w$ moves at most $2m$, however many $x$ moves.
:::

The product $gxg^{-1}x^{-1}$ is called the *commutator* of $g$ and $x$. It is $e$ exactly when $gx = xg$, that is, when the renaming goes unnoticed.

::drills left-over

## From four to three

Now $w = (1\,3)(2\,4)$ moves four cards of the hundred, and $w$ was made of the move alone. So we may do with $w$ what we did with $x$: undo it under slightly different names.

The names should be chosen so that one of the two exchanges cancels. Leave $2$ and $4$ alone, and bring in a place that $w$ does not move. With $h = (1\,3\,5)$ the exchange $(1\,3)$ becomes $(3\,5)$, and

$$hwh^{-1}w^{-1} = (3\,5)(2\,4)\cdot(1\,3)(2\,4) = (3\,5)(1\,3) = (1\,5\,3) .$$

There is the circle of three. How many uses of the move are in it? Two in $w$ and two in $hwh^{-1}$, so [four altogether][^moves].

[^moves]: ![moves]
  The first six cards after each of the four uses. In all four the seventh card changes places with the eighth, the ninth with the tenth, and so on, so in the end these are back.

:::recall guess
Each use moves everything. But what two uses do *differently* can be as small as the difference between their names.
:::

Take it in hand. Below there are eight places. You choose the renaming, a circle of three. The move is first undone and then done again under the new names, and you see what is left. Then you can go on with what is left.

::live grp-renaming/own-use

## For every permutation

Was it important that the move consists of pairs? Let $n \ge 5$, and let $x$ now be any even permutation of $n$ points, only not $e$. We shall see where the fifth point is needed. By a *use* of $x$ we mean $gxg^{-1}$ or $gx^{-1}g^{-1}$ with an even $g$. (For the cards we did not need the second kind, because the move is its own inverse.)

We want a renaming $g$ that moves few points and does not go unnoticed. Since $x \ne e$, some point $a$ is moved. Let $b = x(a)$, and let $g = (a\,b\,c)$ with a third point $c$. Then

$$w = g\cdot(xg^{-1}x^{-1})$$

is a product of two circles of three. The second runs, backwards, through $x(a)$, $x(b)$, $x(c)$. And because $x(a) = b$, [they share a point][^five]. So $w$ moves at most five points.

[^five]: ![five]
  One circle is the renaming $g$, the other is its image $xgx^{-1}$. In $w$ the second one is run through against its arrows, from $b = x(a)$ to $x(c)$, to $x(b)$ and back to $b$. The point $b$ lies on both.

:::pause
Could $w$ be $e$ after all? Then the renaming would have been unnoticed, $xgx^{-1} = g$. Where do the two sides send $b$? How must one choose $c$ so that the two sides send $b$ to different points?
+++
$g$ sends $b$ to $c$. And $xgx^{-1}$ sends $b = x(a)$ to $x(b)$. So we need $c \ne x(b)$. Together with $c \ne a$ and $c \ne b$ this excludes at most three points. If there are at least four, there is such a $c$, and then $w \ne e$.
:::

So two uses of $x$ give an even permutation $w \ne e$ that lives on five points. And there are not many of these. [It is a circle of three, or a double exchange, or a circle of five.][^even-five] In the first case we have what we wanted. For the other two we undo $w$ once more.

[^even-five]: The shapes on five points are $5$, $4{+}1$, $3{+}2$, $3{+}1{+}1$, $2{+}2{+}1$, $2{+}1{+}1{+}1$ and $1{+}1{+}1{+}1{+}1$. A cycle of even length is odd. So $4{+}1$, $3{+}2$ and the single exchange fall out.

- *A double exchange* $w = (p\,q)(r\,s)$. Let $f$ be a fifth point, and rename by $h = (p\,q\,f)$. The exchange of $r$ and $s$ cancels, and $hwh^{-1}w^{-1} = (q\,f)(p\,q) = (p\,f\,q)$.
- *A circle of five* $w = (p\,q\,r\,s\,t)$. Rename by $h = (p\,q\,r)$. Then $hwh^{-1} = (q\,r\,p\,s\,t)$, and $hwh^{-1}w^{-1} = (p\,q\,s)$. Follow the five points once to see it.

:::atom grp.renaming.three-cycle | Four uses are enough
Let $n \ge 5$, and let $x \ne e$ be an even permutation of $n$ points. Then some product of at most four uses of $x$ is a cycle of length three.
:::

::drills second-step

## From one circle to everything

We have one cycle of length three. Any other can be reached from it by a renaming, but we have allowed only even renamings. Is there always an even one?

Say that $\sigma$ carries $(a\,b\,c)$ to another circle, and that $\sigma$ is odd. Two points $p$ and $q$ [only look on][^spare]. Exchange them first: $(p\,q)$ does nothing to $(a\,b\,c)$, so $\sigma\,(p\,q)$ carries $(a\,b\,c)$ to the same place as $\sigma$. And it is even.

[^spare]: ![spare]
  Whether the two onlookers have changed places makes no difference to the circle. But it changes odd into even.

:::atom grp.permutations.three-cycles-conjugate-in-an | One cycle of three is as good as another
Let $n \ge 5$. For any two cycles $y$ and $z$ of length three there is an even $g$ with $gyg^{-1} = z$.
:::

If a circle of three is a product of four uses of $x$, then so is every circle of three: rename all four factors in the same way. And [every even permutation is a product of cycles of length three](/read/dev.grp.permutations.transposition-graph.five-chairs). So we have found much more than we were looking for. [The one move of the hundred cards makes every even arrangement][^bound], and so does every other even permutation except $e$.

[^bound]: One needs at most $n - 2$ cycles of length three for an even permutation of $n$ points, by [[grp.permutations.an-generated-by-3-cycles]]. So $4 \cdot 98 = 392$ uses are enough for the hundred cards.

::drills spare-points

## Nothing in between

Let us say the same thing about subgroups. The even permutations of $n$ points form the group $A_n$. A subgroup $N$ of $A_n$ is *normal* if it contains with every $x$ also $gxg^{-1}$, for all $g$ in $A_n$. So [a normal subgroup contains with $x$ all uses of $x$][^normal], and all products of them. If $n \ge 5$ and $x \ne e$, this is everything.

[^normal]: Normal subgroups are those by which one can [divide](/read/dev.grp.cosets.quotient-group.cosets-form-a-group). A group with more than one element is called [*simple*](/read/dev.grp.actions.n-factorial.small-index) if it has no normal subgroups except $\lbrace e \rbrace$ and itself.

:::atom grp.permutations.an-simple | The alternating groups are simple
Let $n \ge 5$. The only normal subgroups of $A_n$ are $\lbrace e \rbrace$ and $A_n$.
:::

For five points this can be seen without any renaming, by [adding up the sizes of the classes](/read/dev.grp.actions.class-equation.conjugating-itself). A normal subgroup consists of whole classes, and for $A_5$ no sum of some of the sizes, with $1$ for $e$, is a proper divisor of $60$ except $1$. This works just as well for [six, seven and eight points][^six-seven-eight]. [For nine it stops][^nine]: there are classes that together have exactly a third of all elements. They do not form a subgroup, but the count cannot know that. Our proof does not mind how many points there are.

[^six-seven-eight]: For each even shape one [counts the permutations of this shape](/atom/grp.permutations.count-by-cycle-type). This number [falls into two equal halves](/atom/grp.permutations.class-splitting-in-an) if all lengths, with a $1$ for each point that stays, are odd and different. Otherwise it is the size of one class. So the $144$ circles of five on six points give two classes of $72$. The sizes of the classes other than that of $e$ are, for six points, $40, 40, 45, 72, 72, 90$. For seven points they are $70, 105, 210, 280, 360, 360, 504, 630$. For eight points they are $105$, $112$, $210$, $1120$, $1260$, three times $1344$, $1680$, $2520$, twice $2880$ and $3360$. One forms all sums of $1$ and some of these numbers and keeps the divisors of $360$, of $2520$ and of $20160$. Each time only $1$ and the whole group are left.

[^nine]: The classes are listed at [[grp.renaming.false-class-sums]]. A sum of sizes can only show that something is impossible.

::drills what-follows

## Three ways up

There are other ways from $x$ to a circle of three, and it is instructive to hold them side by side.

One can **look at the shape of $x$**. If $x$ has a cycle $(a\,b\,c\,d\,\dots)$ with at least four points, take $g = (a\,b\,c)$. Then $gxg^{-1}x^{-1} = (a\,b\,c)(b\,d\,c) = (a\,b\,d)$ is already a circle of three. If $x$ has two cycles $(a\,b\,c)$ and $(d\,e\,f)$, take $g = (a\,b\,d)$. Then $gxg^{-1}x^{-1} = (a\,b\,d)(b\,e\,c) = (a\,b\,e\,c\,d)$ is a circle of five, and the first case goes on from there. If there is one of length three and otherwise only exchanges, then $x^2$ is a circle of three. And if there are only exchanges, one goes the way of the cards. This is longer, but it says for every $x$ what to do.

Or one can **go down by one point**. The first commutator $w$ moves at most five points. So if there are six or more, it leaves some point $i$ where it is. The even permutations that leave $i$ alone form a copy $H$ of $A_{n-1}$, and $w$ lies in $N$ and in $H$. The elements that lie in both form a normal subgroup of $H$, since conjugation by an element of $H$ leads out of neither. It is not $\lbrace e \rbrace$. If $A_{n-1}$ is already known to be simple, it is all of $H$. So $N$ contains $H$, and in it a circle of three. In this way everything is carried back to $A_5$, and there one can count.

Our way did not need to know the shape of $x$, nor the case of five points.

::proofs three-ways

:::note
*What they share.* All three need an even permutation that is a product of uses and moves few points, and, except where $x^2$ is already a circle of three, they get it in the same way. They differ in what they do with it.
:::

## Four points

Every use of the number $5$ should worry us. Would four points not be enough? Go through the argument with $x = (1\,2)(3\,4)$ in $A_4$.

:::pause
Which is the first step that asks for a point that is not there?
+++
The first commutator is still there: $w \ne e$ needs only four points. And $w$ is again a double exchange. To make a circle of three of it, we took a fifth point $f$ into the renaming. This is the step that fails. The two onlookers are missing too, but we do not even come so far.
:::

It is not only the proof that fails. Among four points there are three double exchanges, [one for each way to divide the points into two pairs][^pairings]. A renaming carries each of them to one of them. And the product of two different ones is the third. So whoever begins with $(1\,2)(3\,4)$ and has only four points never gets anything but these three and $e$.

[^pairings]: ![pairings]
  The three ways to divide four points into pairs. The group $V$ of the three double exchanges and $e$ is the [kernel of the action on these three pictures](/read/dev.grp.actions.coset-spaces.kernel-is-the-core).

:::atom grp.permutations.false-a4-is-simple | Four points are enough?
"$A_n$ is simple for every $n \ge 4$."

No. The four permutations $e$, $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$ form a normal subgroup $V$ of $A_4$, which has twelve elements.
:::

With three points there are only $e$ and two circles, a group of order $3$. It has no subgroups except $\lbrace e \rbrace$ and itself, so it is simple, for a much poorer reason.

::drills four-points

So four points are an exception. From $S_4$ one can go down in steps, to $A_4$, to $V$ and to $\lbrace e \rbrace$, and each group divided by the next is commutative. From five points on one gets stuck at $A_n$, because [every circle of three is a commutator of two circles of three][^perfect]. If one divides $A_n$ by a normal subgroup and the result is commutative, then all commutators become $e$, and with them all of $A_n$. For a polynomial in one variable that is not constant, over a field of characteristic $0$, this decides [whether all its zeros can be written with roots](/atom/fld.galois.radicals): they can exactly if one can go down like this from its Galois group to $\lbrace e \rbrace$.

[^perfect]: For example $(1\,2\,4)$ is $ghg^{-1}h^{-1}$ with $g = (1\,2\,3)$ and $h = (1\,4\,5)$. The two circles that one needs for it can be written in the same way, and so on without end. See [[grp.solvable.an-perfect]].

:::write whole-proof proof | The theorem from memory
Let $n \ge 5$, and let $N$ be a normal subgroup of $A_n$ that contains some $x \ne e$. Prove that $N$ contains a cycle of length three. You need not show that $N$ is then all of $A_n$.
+++ hint
Take a point $a$ that $x$ moves, and look at $w = gxg^{-1}x^{-1}$ for a circle $g$ through $a$ and $x(a)$.
+++ hint
How many points can $w$ move? How must one choose the third point of $g$ so that $g$ and $xgx^{-1}$ send $x(a)$ to different points? Which shapes can $w$ have then?
+++
Let $x(a) = b \ne a$. As $n \ge 4$, there is a point $c$ different from $a$, $b$ and $x(b)$. Let $g = (a\,b\,c)$ and $w = gxg^{-1}x^{-1}$. Since $N$ is normal and $g$ is even, $gxg^{-1}$ is in $N$, and so is $w = (gxg^{-1})x^{-1}$.

Also $w = g\,(xgx^{-1})^{-1}$, and $xgx^{-1} = (x(a)\,x(b)\,x(c))$. So $w$ moves only points among $a, b, c, x(a), x(b), x(c)$, and these are at most five, because $x(a) = b$. If $w = e$, then $g = xgx^{-1}$. But $g$ sends $b$ to $c$, and $xgx^{-1}$ sends $b = x(a)$ to $x(b) \ne c$. So $w \ne e$.

As $w$ is even and moves at most five points, it is a cycle of length three, a double exchange $(p\,q)(r\,s)$, or a cycle $(p\,q\,r\,s\,t)$. In the first case we are done. In the second there is a fifth point $f$, because $n \ge 5$. With $h = (p\,q\,f)$ we get $hwh^{-1}w^{-1} = (q\,f)(r\,s)(p\,q)(r\,s) = (p\,f\,q)$. In the third case let $h = (p\,q\,r)$. Then $hwh^{-1}w^{-1} = (q\,r\,p\,s\,t)(t\,s\,r\,q\,p) = (p\,q\,s)$. Both lie in $N$ for the same reason as $w$.
:::

## What to take with you

- To get something small out of something large, do it and undo it, with a small change in between.
- Place the brackets in more than one way. Each way shows something else.
- If a renaming has the wrong sign, look for something that may be exchanged without anybody noticing.
- Ask of every number in a theorem where the proof uses it. Then try the next smaller one.
- If a normal subgroup of $G$ contains $x$, it contains everything that can be made of $x$ and $x^{-1}$ under all names that the elements of $G$ give.

## Problems

:::write one-shape proof | Only one shape allowed
Let $n \ge 5$. Show that every even permutation of $n$ points is a product of double exchanges, that is, of permutations $(a\,b)(c\,d)$ with four different points. Then show the same for any other even shape in place of double exchanges, only not the shape of $e$. Is it true for double exchanges of four points?
+++ hint
Which subgroup consists of all products of permutations of this shape?
+++
Fix an even shape other than that of $e$, and let $N$ be the set of all products of permutations of this shape. The inverse of a permutation has the same shape, so $N$ is a subgroup of $A_n$. A renaming does not change the shape. So $g(y_1\cdots y_k)g^{-1} = (gy_1g^{-1})\cdots(gy_kg^{-1})$ is again such a product, and $N$ is normal. It contains some $x \ne e$. As $n \ge 5$, $N = A_n$.

For four points it is false. There the double exchanges and $e$ form the group $V$ with four elements, and $A_4$ has twelve.
:::

:::write voting proof | A strange rule for a vote
A committee has $n \ge 5$ members. Each votes yes or no, and a rule says for each list of $n$ votes whether the proposal is accepted. About the rule we know only this: if Anna and Ben exchange their ballots, and at the same time Clara and Dan exchange theirs, the result never changes. And the same is true for any other four members in place of these. Show that the result depends only on the *number* of votes for yes.
+++ hint
Which permutations of the ballots leave the result of every vote unchanged? They form a group.
+++ hint
You have now all even permutations. For a given list of votes, two of the members have voted alike.
+++
The permutations of the ballots that never change the result form a subgroup $H$ of $S_n$. It contains all double exchanges. As $n \ge 5$, every even permutation is a product of these, by the problem before. So $A_n \subseteq H$.

Now let two lists of votes have the same number of yes. Then some permutation $\sigma$ carries one to the other. If $\sigma$ is even, the results agree. If it is odd, choose two members who have voted alike in the first list. There are such, since there are more than two members and only two possible votes. Exchange their ballots first. This does not change the list, and then $\sigma$ carries it to the second. Together this is an even permutation. So the results agree again.

The last step is the exchange of the two onlookers once more.
:::

Four uses made a circle of three out of the fifty pairs. Would three have been enough?

::problem x.grp.renaming.three-uses
