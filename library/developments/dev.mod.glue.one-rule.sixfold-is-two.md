---
id: dev.mod.glue.one-rule.sixfold-is-two
title: What do you get if you add to the integers a new number $x$ with $6x=2$?
status: draft
commission: the reading "what-new-element-may-obey" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.one-rule.sixfold-is-two/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take the whole numbers and add one new element $x$. We ask for only one thing:

$$6x=2 .$$

Now one can calculate with sums like $x+x+5$ or $4x-1$. All the usual laws of adding hold, and the rule $6x=2$ may be used. Nothing else is given.

:::write guess line
Is $x$ one third? What is $3x$? Guess, and say how you would find out.
:::

## Nothing else is given

Each element can be written as $n+kx$ with whole numbers $n$ and $k$. Two of these expressions mean the same if the rule makes them equal, and *only* then. So $n+kx=n'+k'x$ holds exactly if the difference is a multiple of $6x-2$.

Because of the rule one can always bring $k$ into the range $0,1,\ldots,5$. After that nothing more can be done, since a multiple of $6x-2$ is $0$ or contains at least six $x$, with plus or minus. So *each element is written in exactly one way as $n+kx$ with $0\le k\le5$.*

:::pause
Let $t=3x-1$. Calculate $2t$. Is $t=0$?
+++
$2t=6x-2=0$. But $t=-1+3x$ is one of our expressions with $0\le k\le5$, and it is not the expression $0$. So $t\ne0$. It is an element that gives $0$ if one doubles it.
:::

:::recall guess
So $x$ is not one third, and $3x$ is not $1$ but $1+t$. We know $6x=2$ and would like to divide by $2$. But in a group one can only add, and from $2t=0$ one may not conclude $t=0$. *The element $t$ is exactly what the division would have thrown away.*
:::

What does the new group look like? It contains the multiples of $x$, and it contains $t$. That is all, because $1=3x-t$. So $n+kx=(3n+k)x-nt$, and since $-t=t$, we may write each element as $jx$ or $jx+t$ with a whole number $j$. The group is $\mathbb Z\oplus\mathbb Z/2$, where [one writes $\oplus$ for the pairs][^oplus].

[^oplus]: $A\oplus B$ consists of the pairs $(a,b)$, added in each place. Here $jx$ stands for $(j,0)$ and $t$ for $(0,1)$. The sum $jx+t=0$ is impossible: twice it is $2jx=0$, so $j=0$, and then $t=0$.

One can also [see the element $t$][^plane]. Draw $n+kx$ as the point $(n,k)$ of the plane. The rule says that the vector $(2,-6)$ counts as $0$. Halfway there is another point with whole coordinates, $(1,-3)$. Twice this point is $0$, but the point itself is not.

[^plane]: ![plane]
  The element $n+kx$ stands $n$ steps to the right of $0$. Each step down takes away one $x$. Below stand $0-6x$, $1-6x$, up to $5-6x$. Each of the six rules $6x=a$ says that one of these points counts as $0$. The hollow dots on the way to it are elements that become $0$ if one multiplies them.

::live mod-glue/rules

## When is a rule new?

Now ask for $6x=8$ in place of $6x=2$. This is nothing new: if $6x=2$, then $6(x+1)=8$. One has only given the name $x$ to another element.

To say this exactly, let $A$ be an abelian group and $m\ge1$. Let $E_a$ be the group that arises from $A$ by a new element $x$ with the only rule $mx=a$. It contains the old elements $A$, and no two of them become equal: a multiple of $mx-a$ in which no $x$ is left is $0$ times it, since $m\ne0$. If one counts all old elements as $0$, only the multiples of $x$ are left, with $mx=0$. So this quotient is $\mathbb Z/m$. We say that an element of $E_a$ *stands over* its image in the quotient. So $x$ stands over $1$, and the old elements stand over $0$. Thus we have a [short exact sequence](/read/dev.mod.sequences.short.lock-and-counter)

$$0\to A\to E_a\to\mathbb Z/m\to0 .$$

Such a sequence is called [an *extension* of $\mathbb Z/m$ by $A$][^by]. The group $A$ lies below, and $\mathbb Z/m$ stands on top. *On this page the group in the middle is always commutative too*, and extensions are counted up to equivalence, as follows. *Two extensions are called equivalent if there is an isomorphism between the groups in the middle that leaves each old element where it is and does not change what an element stands over.*

[^by]: Some authors name the two groups the other way round and say "extension of $A$ by $\mathbb Z/m$". For groups that are not commutative this is common, and some pages here do so too. What lies below is always the subgroup.

:::pause
Let $6x=a$ in one group and $6y=b$ in another one, with whole numbers $a$ and $b$. An equivalence sends $x$ to an element that stands over $1$, as $y$ does. Which elements are these? When does this work?
+++
$x$ must go to $y+k$ with an old number $k$. The rule must remain true, so $a=6(y+k)=b+6k$. This is possible exactly if $6$ divides $a-b$. Then $x\mapsto y+k$ respects the rule, and $y\mapsto x-k$ leads back.
:::

So there are six ways, one for each remainder of $a$ modulo $6$.

:::pause no
"If $6x=1$, then $x$ generates the whole group, since $1=6x$. So the group is $\mathbb Z$. If $6y=5$, the element $g=1-y$ satisfies $6g=1$, and again the group is $\mathbb Z$, generated by $g$. So both are the same way." Is this right?
+++
No. Both groups are $\mathbb Z$, and in both the old numbers are the multiples of $6$. But $5-1$ is not a multiple of $6$, so there is no equivalence. The difference lies in what the elements are over. In the first group the element with the sixfold $1$ stands over $1$. In the second one it is $g=1-y$, and it stands over $-1$.
:::

*The group in the middle does not tell which way it was built.* So one does not count groups here, but groups together with the two maps.

:::atom mod.glue.one-rule | One new element and one rule
Let $A$ be an abelian group, $m\ge1$ and $a\in A$. Let $E_a$ arise from $A$ by a new element $x$ with the only rule $mx=a$.

- $E_a$ is an extension of $\mathbb Z/m$ by $A$.
- Every extension of $\mathbb Z/m$ by $A$ with an abelian group in the middle is equivalent to some $E_a$. Two of them, $E_a$ and $E_b$, are equivalent exactly if $a-b=mc$ for some $c\in A$.
- If $A=\mathbb Z$, then $E_a\cong\mathbb Z\oplus\mathbb Z/g$, where $g$ is the greatest common divisor of $a$ and $m$, with $g=m$ for $a=0$.
:::

:::write every-extension proof | Every extension comes from a rule
Let $0\to A\to E\to\mathbb Z/m\to0$ be any extension of abelian groups. Find $a\in A$ and an equivalence between $E_a$ and $E$.
+++ hint
Take an element of $E$ over $1$. What is $m$ times this element?
+++ hint
Call this element $e$. Every element of $E$ can be written as an old element plus $ke$ with $0\le k<m$. In how many ways?
+++
Let $e\in E$ stand over $1$. Then $me$ stands over $m\cdot1=0$, so $me$ lies in $A$. Call it $a$. Send $c+kx$ to $c+ke$. This is well defined, because exactly the multiples of $mx-a$ count as $0$ in $E_a$, and $mx-a$ goes to $me-a=0$. So we have a homomorphism $E_a\to E$ that leaves $A$ alone and sends $x$ to $e$. It does not change what an element is over.

It is bijective. For let an element of $E$ stand over $k$ with $0\le k<m$. Then it differs from $ke$ by an old element. So it is $c+ke$ with exactly one $k$ and exactly one $c\in A$. In $E_a$ the elements are written as $c+kx$ in the same way.
:::

For the third part one needs the plane again. Let $a=ga'$ and $m=gm'$. Then $a'$ and $m'$ are coprime.

:::pause
The vector $w=(a',-m')$ counts as something that gives $0$ if one multiplies it by $g$. Find a second vector $w'$ such that each whole vector is a combination of $w$ and $w'$ in exactly one way. For this the determinant of the two must be $1$ or $-1$. Begin with $a=4$ and $m=6$. In general use that there are whole numbers $r,s$ with $ra'+sm'=1$.
+++
For $a=4$, $m=6$ we have $w=(2,-3)$. With $w'=(-1,2)$ the determinant is $2\cdot2-(-3)(-1)=1$. In general take $w'=(s,r)$. The determinant is $a'r+m's=1$.

In the basis $w,w'$ the rule says only that $gw=0$. So the group is $\mathbb Z/g\oplus\mathbb Z$.
:::

This gives the list:

| rule | the group |
|---|---|
| $6x=0$ | $\mathbb Z\oplus\mathbb Z/6$ |
| $6x=1$ or $6x=5$ | $\mathbb Z$ |
| $6x=2$ or $6x=4$ | $\mathbb Z\oplus\mathbb Z/2$ |
| $6x=3$ | $\mathbb Z\oplus\mathbb Z/3$ |

*Six ways, and only four groups.*

::drills rules

## Any module on top of any other

What if there are more new elements, and more rules? And what if one may multiply by other things than whole numbers? The idea remains the same. We tell the example once more, in words that fit every case.

On top stands $C=\mathbb Z/6$. It has one generator, so we send $P=\mathbb Z$ onto it. What goes to $0$ are the *relations*, and here they are $K=6\mathbb Z$. Over the generator $1$ we have chosen $x$, so over $k$ we have $w(k)=kx$. In $C$ the relation $6$ is $0$. In $E$ it is $w(6)=6x=a$. *This need not be $0$, but it lies in $A$.*

Now let $R$ be any ring, and let $C$ be an $R$-module that is to stand on top of an $R$-module $A$. An extension is now a short exact sequence of $R$-modules, and all its maps are linear. For an equivalence the isomorphism between the modules in the middle has to be linear too: it also respects multiplication by the elements of $R$. Again [there are two rows][^rows].

- *The upper row.* Take a module $P$ [with a basis](/read/dev.mod.free.basis.exactly-one-way), one basis element for each generator of $C$. It is mapped onto $C$. The relations are what goes to $0$. They form a submodule $K$ of $P$.
- *The way down.* Let $E$ be any extension of $C$ by $A$. For each generator of $C$ choose an element of $E$ over it, a *lift*. As $P$ has a basis, this gives a linear map $w:P\to E$.
- *What becomes of the relations.* A relation is $0$ in $C$. So $w$ sends it to an element over $0$, and this lies in $A$. So one gets a linear map
$$u:K\to A .$$

[^rows]: ![rows]
  Above: the relations $K$, the module $P$ with its basis, and $C$. Below: an extension. The map $w$ chooses lifts, and $u$ tells what has become of the relations. For our rule $u$ sends $6$ to $a$.

:::pause
What happens to $u$ if one chooses other lifts?
+++
Another lift of the same generator differs from the first one by an element of $A$. So in place of $w$ one has $w+v$ with a linear map $v:P\to A$, and any $v$ can occur. Then $u$ becomes $u+v|_K$. *Only a map that comes from all of $P$ may be added.*
:::

:::atom mod.exact.extensions | How many ways there are
Let $0\to K\to P\to C\to0$ be a short exact sequence, where $P$ has a basis. The extensions of $C$ by $A$, up to equivalence, correspond to the elements of
$$\begin{aligned}\operatorname{Ext}(C,A)=\ &\{\text{linear maps }K\to A\}\\ &\big/\,\{\text{those that extend to }P\} .\end{aligned}$$
The extension that belongs to $0$ is the one that [splits](/read/dev.mod.sequences.sections.two-small-clocks).
:::

The name $\operatorname{Ext}$ comes from *extension*. Linear maps can be added, so $\operatorname{Ext}(C,A)$ is a group. That $E$ splits means that $C$ stands in it a second time, as a submodule beside $A$, so that $E$ consists of the pairs.

The proof uses only one property of $P$: whenever $M\to N$ is a surjective linear map between any two modules, every linear map $P\to N$ can be lifted to a linear map $P\to M$. Modules with this property are called *projective*, and the theorem holds for them too.

:::write back proof | From the relations back to an extension
Let $u:K\to A$ be linear. In $A\oplus P$ let $U$ be the set of all $(u(k),-k)$ with $k\in K$, and let $E_u=(A\oplus P)/U$.

1. Show that $E_u$ is an extension of $C$ by $A$, and that lifts can be chosen in it that give back $u$.
2. Show that every extension $E$ with lifts that give $u$ is equivalent to $E_u$.
+++ hint
For one rule we took the pairs $c+kx$ and let $mx-a$ count as $0$. Here it is the same: each relation $k$, written with the new elements, shall be $u(k)$.
+++ hint
For the second part send $(a,p)$ to $a+w(p)$. Which pairs go to $0$?
+++
1. If $(a,0)=(u(k),-k)$, then $k=0$ and $a=0$. So $A\to E_u$, $a\mapsto[(a,0)]$, is injective. The map $[(a,p)]\mapsto$ (class of $p$ in $C$) is well defined, as each $k\in K$ goes to $0$, and it is surjective. If $p$ goes to $0$, then $p\in K$, and $[(a,p)]=[(a+u(p),0)]$ comes from $A$. So $E_u$ is an extension. The lifts $p\mapsto[(0,p)]$ send $k\in K$ to $[(0,k)]=[(u(k),0)]$, that is, to $u(k)$.

2. Let $w:P\to E$ be the lifts. The map $A\oplus P\to E$, $(a,p)\mapsto a+w(p)$, leaves $A$ alone and does not change what an element is over. If $a+w(p)=0$, then $p$ goes to $0$ in $C$, so $p\in K$ and $a=-u(p)$. This says that $(a,p)$ lies in $U$. Conversely each element of $U$ goes to $u(k)-w(k)=0$. So we get an injective linear map $E_u\to E$. It is surjective: for $e\in E$ choose $p$ over the same element of $C$. Then $e-w(p)$ lies in $A$.
:::

The theorem follows. Two extensions with the same $u$ are equivalent. If their maps differ by some $v|_K$, one changes the lifts in one of them, and then the maps are the same. Conversely, an equivalence carries lifts to lifts and, as it is linear and leaves $A$ alone, it does not change $u$. And $u=0$ for some choice of the lifts means that all relations of $C$ hold for the lifts. *Then $C$ itself is there inside $E$.*

:::pause
Let $C=\mathbb Z/4\oplus\mathbb Z/6$ and let $A$ be any abelian group. Describe $\operatorname{Ext}(C,A)$. And what comes out if $C$ has a basis?
+++
The relations are $4e_1$ and $6e_2$, and they form a basis of $K$. So $u$ is a pair $(a,b)$ of elements of $A$, two rules $4x=a$ and $6y=b$. New lifts change $a$ by some $4c$ and $b$ by some $6d$. So $\operatorname{Ext}(C,A)\cong A/4A\oplus A/6A$.

If $C$ has a basis, take this basis as the generators. Then there are no relations, that is $P=C$ and $K=0$. So every extension splits.
:::

::drills lifts

## As many ways as maps

Put $\mathbb Z/4$ on top of $\mathbb Z/2$. The rules are $4x=0$ and $4x=1$, so there are two ways. Now exchange the two groups, and put $\mathbb Z/2$ on top of $\mathbb Z/4$. The rules are $2x=a$ with $a$ modulo $2$, and there are again two ways. And there are two homomorphisms from $\mathbb Z/4$ to $\mathbb Z/2$, and two from $\mathbb Z/2$ to $\mathbb Z/4$.

:::pause
Let $A$ be a finite abelian group. Show that there are as many ways to put $\mathbb Z/m$ on top of $A$ as there are homomorphisms $\mathbb Z/m\to A$.
+++
The ways are the elements of $A/mA$. A homomorphism sends $1$ to an element $a$ with $ma=0$. So compare the image and the kernel of the map $a\mapsto ma$ from $A$ to itself. Each element of the image comes from as many elements as the kernel has. So $|A|=|mA|\cdot|\{a:ma=0\}|$, and $|A/mA|=|A|:|mA|$ is the size of the kernel.
:::

*For a homomorphism from a finite abelian group to itself, the kernel is as large as the group modulo the image.* The general case is the same.

:::atom mod.glue.as-many | As many extensions as maps
Let $C$ and $A$ be finite abelian groups. Then there are as many extensions of $C$ by $A$ with an abelian group in the middle, up to equivalence, as homomorphisms $C\to A$.
:::

For let $C$ have $n$ generators. Then $P=\mathbb Z^n$, and $K$ [has a basis with $n$ elements as well][^rank]. So the linear maps from $P$ to $A$ and those from $K$ to $A$ are both given by $n$ elements of $A$. Restricting from $P$ to $K$ is a map between two groups with $|A|^n$ elements. It kills the maps that vanish on $K$, that is, the maps from $C$. So its image has $|A|^n:|\operatorname{Hom}(C,A)|$ elements, where $\operatorname{Hom}(C,A)$ is the group of these maps. And $\operatorname{Ext}(C,A)$ is the target modulo the image. So it has $|\operatorname{Hom}(C,A)|$ elements.

[^rank]: Every subgroup of $\mathbb Z^n$ [has a basis with at most $n$ elements](/atom/mod.pid.submodule-free). If $C$ has $c$ elements, $K$ contains $c\,\mathbb Z^n$, and this has $n$ independent elements. So the number is $n$.

But one cannot leave out that $A$ is finite. For $\mathbb Z/6$ on top of $\mathbb Z$ there are six ways, and the only homomorphism $\mathbb Z/6\to\mathbb Z$ is $0$. (There is a twin of this theorem in linear algebra, where one counts dimensions in place of elements. [There the rule is the corner of a block matrix](/read/dev.mod.glue.corner.find-the-shear).)

::drills count

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A new element obeys the rule that one gives it, the laws of adding and what follows from these, and nothing else. From $6x=2$ one cannot conclude $3x=1$.
- To know an extension, lift the generators of the top and write down what the relations have become. They have become elements of the bottom.
- Only the choice of the lifts may change them. For one rule $mx=a$ this changes $a$ by multiples of $m$ in $A$.
- Extensions are counted with their maps. Different ways may have the same group in the middle.
- For finite abelian groups there are as many extensions of $C$ by $A$ as homomorphisms $C\to A$.
:::

## Problems

::problem x.mod.glue.rules

:::write two-halves proof | Two halves of one
Add to $\mathbb Z$ two new elements $x$ and $y$ with $2x=1$ and $2y=1$, and nothing else.

1. Is $x=y$? Which group do you get?
2. Find all extensions of $\mathbb Z/2\oplus\mathbb Z/2$ by $\mathbb Z$ with a commutative group in the middle, up to equivalence, and the groups in the middle.
3. Conclude that no subgroup of $\mathbb Q$ that contains $\mathbb Z$ has a quotient by $\mathbb Z$ that is isomorphic to $\mathbb Z/2\oplus\mathbb Z/2$.
+++ hint
Look at $x-y$.
+++ hint
The rules are $2x=a$ and $2y=b$. How many are really different?
+++
1. No. Let $t=x-y$. Then $2t=0$. As in the text every element is written in exactly one way as $n+kx+ly$ with $k,l\in\{0,1\}$, and $t=x-y=x+y-1$ is not $0$. We have $1=2x$ and $y=x-t=x+t$. So the group consists of the $jx$ and $jx+t$, and it is $\mathbb Z\oplus\mathbb Z/2$.

2. The rules are $2x=a$ and $2y=b$, and only $a$ and $b$ modulo $2$ count. So there are four ways. For $a=b=0$ the extension splits, and the group is $\mathbb Z\oplus\mathbb Z/2\oplus\mathbb Z/2$. For $a=1$, $b=0$ the element $x$ generates a copy of $\mathbb Z$ that contains the old numbers, and $y$ has the double $0$. So we get $\mathbb Z\oplus\mathbb Z/2$, and the same for $a=0$, $b=1$. For $a=b=1$ this is the first part.

3. Such a subgroup would be the middle of an extension of $\mathbb Z/2\oplus\mathbb Z/2$ by $\mathbb Z$. In each of the four there is an element other than $0$ whose double is $0$. In $\mathbb Q$ there is none.
:::

:::write solvable proof | Every equation gets a solution
Let $A$ be an abelian group. In $A$ the equation $mx=a$ may have no solution.

1. Show that $A$ is a subgroup of an abelian group in which $mx=a$ has a solution, for a given $m\ge1$ and $a\in A$.
2. Show the same for finitely many equations $m_1x_1=a_1,\ldots,m_rx_r=a_r$ at once.
3. When can one find the solution of $mx=a$ in $A$ itself? Express it by the extension $E_a$.
4. Where does this fail if one asks for $0\cdot x=a$?
+++ hint
The only danger is that old elements become equal.
+++
1. Take $E_a$. It contains $A$, for if $(c,0)$ is a multiple $k\,(a,-m)$, then $km=0$, so $k=0$ and $c=0$. So different old elements remain different. And $mx=a$ holds in it.

2. Do it one after the other. Or take $A\oplus\mathbb Z^r$ modulo the combinations of the $(a_i,-m_ie_i)$. If such a combination has the form $(c,0)$, all its coefficients are $0$, since all $m_i\ne0$. So $c=0$.

3. Exactly if $a\in mA$, that is, if $E_a$ is equivalent to $E_0$. So exactly if the extension splits. For $a=mc$ the element $x-c$ has the $m$-fold $0$ and stands over $1$. So its multiples are a copy of $\mathbb Z/m$ beside $A$.

4. The rule $0\cdot x=a$ says $a=0$. If $a\ne0$, an old element is lost. In the first part we used $m\ne0$ when we concluded $k=0$ from $km=0$.
:::
