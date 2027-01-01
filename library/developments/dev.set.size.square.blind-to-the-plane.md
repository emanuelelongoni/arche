---
id: dev.set.size.square.blind-to-the-plane
title: Are two copies of an infinite set more than one?
status: draft
commission: the reading "are-two-copies-more-than-one" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.size.square.blind-to-the-plane/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

Somebody knows the points of the plane only by their sums. They have a name for every point, and for any two points $p$ and $q$ they may ask for the name of $p+q$. They may ask as often as they like. But they do not see the plane: no distances, no directions, no picture.

Somebody else knows the numbers of the line in the same way.

Here is a beginning. To a point $(a,b)$ whose coordinates are fractions give the number $a+b\sqrt2$.

::live set-size/only-sums

Move the two points. The sum always goes to the sum. And different points go to different numbers, [since $\sqrt2$ is no fraction][^root]. So as long as only these points are asked for, nobody can find out from sums whether they live in the plane or on the line.

The numbers jump about in a strange way, however. Try to bring $p$ very near to $0$ on the line, while it stays away from $0$ in the plane.

[^root]: If $a+b\sqrt2=a'+b'\sqrt2$ with fractions and $b\neq b'$, then $\sqrt2=\frac{a-a'}{b'-b}$ would be a fraction. So $b=b'$, and then $a=a'$.

:::write guess line | Blind to the plane
Can one match *all* points of the plane with *all* numbers of the line, so that sums always go to sums? Or is there something in the sums by which one can tell the two apart?
:::

## Only multiples by fractions

What can one get from sums? From $p$ one gets $p+p=2p$, then $3p$, and so on. Other points one finds by solving equations, and this is allowed too, since the whole table of sums may be asked for. The point $0$ is the only $r$ with $r+p=p$, and $-p$ is the only $r$ with $r+p=0$. And $\frac12p$ is the only point $r$ with $r+r=p$. In the same way one finds every multiple $\frac mn\,p$. But if $p\ne0$, then $\sqrt2\,p$ is none of these multiples.

So let us take sums seriously, and allow only multiples *by fractions*. Then the line and the plane are both vector spaces over $\mathbb Q$. Every vector space has a [basis](/read/dev.lin.bases.existence.always-a-basis). So there is a set $B$ of real numbers such that each real number can be written in exactly one way as a finite sum
$$q_1b_1+\dots+q_kb_k$$
with different $b_i$ in $B$ and fractions $q_i\neq0$. (For the number $0$ the sum is empty.) Nobody has ever seen such a set $B$. That it exists follows from the axiom of choice.

What about the plane? Write both coordinates in this way. Then the points $(b,0)$ and $(0,b)$, for all $b\in B$, form a basis of the plane over $\mathbb Q$. It consists of [two copies of $B$][^copies].

[^copies]: ![copies]
  The line has the basis $B$, and the plane has one copy of $B$ on each axis.

[A linear map may take any values on a basis](/read/dev.lin.bases.maps.any-values). So if $B$ can be matched with two copies of $B$, line and plane are matched, and all sums with them. This has become a question about sizes:

> Is the set $B$ as large as two copies of itself?

$B$ is not empty, since the line has other points than $0$. If $B$ were a finite set, the answer would therefore be no. But $B$ is infinite.

:::pause
Why is $B$ infinite?
+++
If $B$ had $n$ elements, every real number would be known from $n$ fractions. Such lists of $n$ fractions [fit into one list](/read/dev.set.match.next-fraction.no-fraction-twice), and the real numbers [do not](/read/dev.set.match.missing-set.never-on-the-list). In the same way one sees that $B$ is not even countable.
:::

::drills fractions

## Cut it into lists

For the natural numbers two copies are as many as one: take turns. For the set of *all* endless rows of zeros and ones it is easy too: put one more sign in front of each row, which says from which copy it comes. But about $B$ we know only that it is infinite. Its elements are real numbers, and they have digits. Yet if we weave the digits of two elements of $B$, the result [need not belong to $B$][^digits].

[^digits]: There need not even be an element of $B$ near the result, and if there is one, two different pairs may get the same element.

So let $X$ be *any* infinite set. What can one do with it? One can take an element $x_0$ out of it, then another one $x_1$, then another one $x_2$. One never has to stop, because $X$ is not finite. To get the endless list itself and not only its beginnings, we use the axiom of choice: for every finite part $F$ of $X$ let an element outside $F$ be chosen beforehand, and always take the one that belongs to the elements taken so far. So *every infinite set contains a list* $x_0,x_1,x_2,\dots$ of different elements. (From now on, the members of an endless list are always different from each other. We also say "list" for the set of its members.) This is enough to make room [for one more element $y$][^shift]: send $y$ to $x_0$, each $x_n$ to $x_{n+1}$, and leave everybody else in place.

[^shift]: ![shift]
  Only the members of the list move. All other elements of $X$ stay where they are.

:::atom set.size.countable-subset | Every infinite set contains a list
Let $X$ be an infinite set. There is an injective map $\mathbb N\to X$. One more element does not make $X$ larger. And $X$ can be matched with a part of $X$ that is not the whole. No finite set has one of these properties.
:::

One list makes room for one more element, and even for a whole list of them. For a second copy of $X$ it is not enough, if $X$ is uncountable. But if one list helps a little, why not take more?

:::pause
How would you show that $X$ has as many elements as two copies of $X$? Suppose first that $X$ has been cut completely into endless lists.
+++
Two copies of a list can be matched with the one list, by taking turns. Do this with every list at the same time, and two copies of $X$ are matched with $X$. Nobody has to know how many lists there are. In the same way [two maps were turned into a bijection](/read/dev.set.match.two-parts.disc-and-square), separately on each line of ancestors.
:::

It remains to cut $X$ into lists. Take one list out of $X$. If infinitely many elements are left, take another list out of the rest. And so on, *as far as possible*. Consider all ways to take separate endless lists out of $X$. Among them there is one that cannot be continued, that is, no further list can be added. This is [Zorn's lemma][^zorn], the same tool that gave us a basis. What is left over cannot be infinite, for an infinite rest would contain one more list. So only finitely many elements are left. Put them in front of one of the lists, and everything is cut into lists.

[^zorn]: Suppose that we have a collection of systems of lists, and of any two systems one contains the other. Then all their lists together form a system of separate lists again. In this situation Zorn's lemma gives a system that is contained in no larger one. It is one of the forms of the axiom of choice.

> Two copies of an infinite set are as many as one.

So $B$ can be matched with two copies of $B$.

:::atom set.match.line-and-plane | Sums cannot tell the plane from the line
There is a bijection $h:\mathbb R\to\mathbb R^2$ with $h(x+y)=h(x)+h(y)$ for all $x$ and $y$. But no such bijection is continuous.
:::

:::recall guess
One can match them. If the names are chosen well, *the line and the plane have the same table of sums*, and so has space. Somebody who may only ask for sums can never find out where they live.
:::

::drills lists

## What the matching cannot respect

Let us see what such an $h$ looks like. Let $v=h(1)$. Then $h(2)=2v$ and $h(\frac12)=\frac12v$, and for each fraction $q$ we get $h(q)=qv$. If $h$ were continuous, then $h(x)=xv$ for all real $x$, since every real number is a limit of fractions. But then all values would lie on one straight line through $0$, and $h$ would miss most of the plane.

So $h$ sends the fractions [evenly along one line][^dense]. The other numbers are scattered over the rest of the plane, and over those points of this line that the fractions leave free. The same happened with the first points above. Tiny numbers belong to points that are far from $0$: $(7,-5)$ goes to $7-5\sqrt2=-0.071\dots$

[^dense]: The fractions come near every real number, and $h$ keeps them on the line through $v$. An irrational number may go to a point far away from this line, although fractions as near as you like stay on it.

What tells the line from the plane is therefore *not* the sums. It can be distance, or nearness, or the multiples by *all* real numbers. If these multiples are allowed, the line has dimension $1$ and the plane has dimension $2$, and [no bijection respects](/read/dev.lin.dimension.equal.two-for-one) both the sums and them.

:::pause
Is there at least a *continuous* injective map from the plane to the line, if it need not respect sums?
+++
No. In the plane two points can change places without meeting, and a continuous map would carry their walk over to the line. There [they would have to meet](/read/dev.set.size.continuum.weaving-two-decimals), and at that moment two different points would go to one number. In the other direction there are many, for example $t\mapsto(t,0)$.
:::

:::note
*Where choice was used.* We used it for the basis, for the lists, and for the system that cannot be continued. (For the lists weaker forms of it are enough.) That it was used somewhere is no clumsiness. Without the axiom of choice one cannot prove that there is a bijection between line and plane that respects sums, provided that the other axioms are free of contradictions. (We quote this. Saharon Shelah showed in 1984 that one may then add to the other axioms that every set of real numbers is, in a certain sense, almost an open set. And from this it follows that every map from the line to the plane that respects sums is continuous.) So nobody will ever write one down by a rule and prove from these axioms alone that it is one.
:::

::drills respect

## And pairs?

Two copies are no more than one, and so three are not, and a hundred are not. And as many copies of $X$ as $X$ has elements? This is the set $X\times X$ of all pairs.

With lists one comes no further. If $X$ is cut into lists, a pair of elements belongs to a pair of *lists*, and the question is the same again. And if $X$ is uncountable, one cannot walk through the whole table of pairs along slanting lines, because such a walk is a list. We need the other idea once more: *match a part, and let it grow as far as possible.*

So consider the parts $Y$ of $X$ that are infinite and for which there is a bijection $f$ from $Y$ to $Y\times Y$. There are such parts: every list in $X$ is one. If $Y$ with $f$ is given, one may try to continue: to enlarge $Y$, and to extend $f$. By Zorn's lemma there is again a $Y$ with an $f$ that [cannot be continued][^unite].

[^unite]: What has to be checked is that one can unite a growing collection of such sets $Y$, each with its map $f$, where the larger ones continue the smaller ones. (If the collection is empty, any list in $X$ will do.) Let $Y^*$ be the union of all $Y$. Each element gets its pair from any $f$ that knows it, and they all agree. No pair is used twice, since two elements lie together in one of the sets $Y$. And every pair is used: its two members lie together in one $Y$, and the $f$ of this $Y$ reaches the pair.

:::pause no
Must this $Y$ be the whole of $X$?
+++
No. Let $X=\mathbb N$ and let $Y$ consist of all numbers except $0$. Take any bijection $f$ from $Y$ to $Y\times Y$. If we add $0$, then infinitely many pairs are added, $(0,1),(0,2),(0,3),\dots$, and only one element that could be matched with them. So $f$ cannot be continued. But $Y$ has the *size* of $X$, and this is all we need.
:::

We show that a $Y$ which cannot be continued has the size of $X$. Suppose that it is smaller. Then the rest of $X$ [is at least as large as $Y$][^rest]. So there is a set $Z$ in the rest that has exactly the size of $Y$. Now look at the square over $Y\cup Z$.

[^rest]: Of two sets, one always fits into the other. (This is quoted here. It is a consequence of the axiom of choice.) If the rest fitted into $Y$, then $X$ would fit into two copies of $Y$, and so into $Y$. Then $X$ would not be larger.

:::figure border
The square over $Y\cup Z$. The dark part $Y\times Y$ is matched with $Y$ already. The border consists of three pieces, $Y\times Z$, $Z\times Y$ and $Z\times Z$.
:::

Each piece of the border has the size of $Y\times Y$, and so the size of $Y$. Three copies of $Y$ have the size of $Y$, which is also the size of $Z$. So *the new elements can be matched with the new pairs*. This continues $f$ from $Y$ to $Y\cup Z$, although it could not be continued. So $Y$ was not smaller than $X$.

Now $X$ has the size of $Y$, this has the size of $Y\times Y$, and this has the size of $X\times X$.

:::atom set.size.square | An infinite set has the size of its square
Let $X$ be infinite. Then $X\times X$ has the size of $X$. If $Y$ is not larger than $X$ and not empty, then $X$ and $Y$ together, and the set $X\times Y$ of pairs, also have the size of $X$. The set of all finite subsets of $X$ has the size of $X$ too.
:::

In the box $Y$ may be any set that is not empty and not larger than $X$. Then $X$ and $Y$ together fit into two copies of $X$, and these are not more than one. The set $X\times Y$ fits into $X\times X$, and it contains a copy of $X$, since $Y$ has at least one element. The last assertion follows from the others too. With one fixed bijection from $X\times X$ to $X$ one turns two letters of a word into one, again and again. So for each $n\ge1$ the words of $n$ letters are not more than the letters. [All finite words together][^words] are then not more than $\mathbb N\times X$. And each finite subset is known from a word that lists its elements. (Choose one such word for each.) So these subsets are not more than $X$, and because of the sets $\lbrace x\rbrace$ they are not fewer.

[^words]: Here it matters that *one* bijection serves for all lengths. Otherwise one would have to choose a new one for each length. The empty word is one more element, and this changes nothing.

For infinite sets, then, adding and multiplying sizes means only to take the larger one. Something new can come from *subsets* and from *sequences*: the set of all subsets is [always larger](/read/dev.set.match.missing-set.never-on-the-list), and the set of all sequences [sometimes](/read/dev.set.size.konig-sum.tower-of-sets).

:::note
That every infinite set has the size of its square is not only a consequence of the axiom of choice. Alfred Tarski proved in 1924 that, conversely, the axiom of choice follows from it. This is quoted without proof.
:::

::drills pairs

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Every infinite set contains a list. Along a list there is room for one more.
- Every infinite set can be cut into endless lists. So two copies of it are as many as one.
- The line and the plane have bases over the fractions of the same size. So they can be matched in such a way that sums go to sums. But not continuously.
- To find something large, take a partial solution that cannot be continued. Then show that it is large enough, for otherwise it could be continued.
- For an infinite set $X$ the pairs, the finite words and the finite subsets are as many as the elements.
:::

## Problems

:::write memory proof | From memory
Let $X$ be an infinite set. Prove that two copies of $X$ have as many elements as $X$. You may use Zorn's lemma, and that every infinite set contains an endless list of different elements.
+++ hint
For a set that is cut into endless lists it is easy.
+++ hint
How many elements can be left over, if no further list can be taken out?
+++
Consider the systems of endless lists of different elements of $X$, such that no element occurs in two lists of the system. If of any two systems in a collection one contains the other, all their lists together form such a system: two of these lists lie together in one system, so they have no common element. By Zorn's lemma there is a system $S$ that is contained in no larger one.

Let $R$ be the set of the elements of $X$ that occur in no list of $S$. If $R$ were infinite, it would contain an endless list, and this could be added to $S$. So $R$ is finite. As $X$ is infinite, $S$ contains at least one list. Put the elements of $R$ in front of it. Now $X$ is cut completely into endless lists.

Match two copies of each list $x_0,x_1,x_2,\dots$ with this list: $x_n$ of the first copy with $x_{2n}$, and $x_n$ of the second copy with $x_{2n+1}$. All this together is a bijection from two copies of $X$ to $X$.
:::

:::note
![wild]
For the next problem: some points of the graph of such a function $f$. The large dots belong to fractions, and they lie on one straight line. The small ones belong to numbers $a+b\sqrt2$ with $b\neq0$.
:::

:::write wild proof | How wild a function of sums can be
With a basis over the fractions [one finds a function](/read/dev.lin.bases.maps.any-values) $f:\mathbb R\to\mathbb R$ with $f(x+y)=f(x)+f(y)$ for all $x,y$ and with $f(1)=1$ and $f(\sqrt2)=0$. Show that its graph comes near *every* point of the plane: for any numbers $u$ and $v$ and any small $\varepsilon>0$ there is an $x$ with $|x-u|<\varepsilon$ and $|f(x)-v|<\varepsilon$.
+++ hint
What is $f(a+b\sqrt2)$ for fractions $a$ and $b$?
+++ hint
First choose $a$, then $b$.
+++
For fractions $a$ and $b$ we have $f(a+b\sqrt2)=a\,f(1)+b\,f(\sqrt2)=a$.

Between $v-\varepsilon$ and $v+\varepsilon$ there is a fraction $a$. Between $\frac{u-\varepsilon-a}{\sqrt2}$ and $\frac{u+\varepsilon-a}{\sqrt2}$ there is a fraction $b$. Then $x=a+b\sqrt2$ lies between $u-\varepsilon$ and $u+\varepsilon$, and $f(x)=a$ lies between $v-\varepsilon$ and $v+\varepsilon$.

So $f$ is continuous nowhere, and in every interval of positive length, however short, it takes values as large as you like.
:::

::problem x.set.match.generators
