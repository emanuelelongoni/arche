---
id: dev.mod.glue.among-groups.commutative-sum
title: What do groups have more than modules?
status: draft
commission: the reading "what-common-extensions-modules-groups" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.among-groups.commutative-sum/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Up to isomorphism there are [exactly two groups with $8$ elements](/atom/grp.classification.nonabelian-order-8) that are not commutative. One consists of the symmetries of a square, and we call it $D$. The other one is the quaternion group, and we call it $H$. Its elements are $\pm1,\pm i,\pm j,\pm k$ with $i^2=j^2=k^2=-1$ and $ij=k=-ji$.

Both have the same structure from far away. In the middle there is a centre with two elements. In $D$ these are the identity and the half turn, and in $H$ they are $1$ and $-1$. If one does not distinguish elements that differ by the centre, four elements are left, and there every square is trivial. So both groups are extensions of the same group $Q=\mathbb Z/2\oplus\mathbb Z/2$ by the same centre with two elements.

For modules [one can add extensions](/read/dev.mod.glue.sum.where-did-they-go). Do the same here: take pairs of an element of $D$ and an element of $H$ that lie over the same element of $Q$, and let the centre count the same in both places.

:::write guess line
The result is a *commutative* group. And $H$ added to itself gives the group in which every square is trivial. How can two groups that are not commutative have a commutative sum? Guess.
:::

## Three signs

From now on we fix a subgroup $\{1,z\}$ with two elements in the centre. For $D$ and $H$ it is the whole centre, but in a commutative group the centre is larger. Let $E$ be a group with $z$ in its centre, $z^2=1\ne z$, and let $E/\{1,z\}$ be $Q$. Call the two generators of $Q$ the first and the second one. Choose $a\in E$ over the first and $b\in E$ over the second.

:::pause
Where do $a^2$, $b^2$ and the commutator $[a,b]=aba^{-1}b^{-1}$ lie? What happens to them if one takes $az$ in place of $a$?
+++
In $Q$ every square is trivial and all elements commute. So all three lie in $\{1,z\}$. And $(az)^2=a^2z^2=a^2$. In the commutator the factor $z$ cancels, since it commutes with everything. *So the three signs do not depend on the choice. They belong to the extension.*
:::

The three signs also determine the multiplication, for with them one can bring each product to the form $a^rb^sz^t$. So there are at most eight extensions up to equivalence.

:::pause
Find a group for each choice of the three signs. Which one is $H$, and which ones are $D$? The square of $ab$ helps.
+++
$(ab)^2=a\,(ba)\,b$, and $ba=ab$ or $ba=z\,ab$. So $(ab)^2=a^2b^2[a,b]$.

If $[a,b]=1$, the group is commutative. For $a^2=b^2=1$ all squares are trivial, and it is $\mathbb Z/2\oplus\mathbb Z/2\oplus\mathbb Z/2$. In the other three cases some square is $z$, and it is $\mathbb Z/4\oplus\mathbb Z/2$. All three cases occur there. Write this group additively, and let $u=(1,0)$, $v=(0,1)$ and $z=2u$. Take $u,v$ for $a,b$, or $v,u$, or $u,u+v$. Modulo $z$ each of these pairs generates four elements, and the doubles are $z,0$, then $0,z$, and then $z,z$.

If $[a,b]=z$ and $a^2=b^2=z$, then $(ab)^2=z$ too, and this is $H$ with $a=i$, $b=j$. If $a^2=b^2=1$, take two reflections of the square whose product is a quarter turn. This is $D$. If exactly one of the squares is $z$, then $(ab)^2=1$, and it is $D$ again, with a quarter turn and a reflection.
:::

So there are exactly eight, and we can think of them as [the corners of a cube][^cube]. Four are commutative and lie on one side.

[^cube]: ![cube]
  The eight extensions. To the right $a^2$ changes, upwards $b^2$ changes, and to the back $[a,b]$ changes. Full dots: the group is commutative. At the corner behind, above on the right stands $H$.

Now add. In the sum the pair $(a,a')$ lies over the first generator, and its square is $(a^2,a'^2)$. As the two copies of $\{1,z\}$ count as one, this is the product of the two signs. The same holds for the commutator, because it too is calculated in each place alone.

:::recall guess
The commutators are added as well. In $D$ and in $H$ the commutator of $a$ and $b$ is $z$. In the sum it is $z\cdot z=1$. *Two times "not commutative" cancels.* And $H+H$ has all three signs equal to $z^2=1$.
:::

::live mod-glue/cube

Here one must read exactly. If one looks at $H$ as an extension of a group with two elements by the *cyclic subgroup* $\{1,i,-1,-i\}$, there is [another table](/read/dev.grp.extensions.group-from-cocycle.one-equation-is-enough) and another sum. Here the lower group always lies in the centre.

::drills signs

## Two kinds of information

Now let $Q$ and $A$ be any abelian groups, and let $E$ be a group with $A$ in its centre and $E/A=Q$. This is called [a *central extension* of $Q$ by $A$][^by]. We write $A$ and $Q$ additively, and choose an element $s(x)\in E$ over each $x\in Q$, with $s(0)=1$. Then the products have [errors](/read/dev.grp.sections.cocycle.square-roots):

$$s(x)\,s(y)=f(x,y)\cdot s(x+y)$$

with $f(x,y)\in A$.

[^by]: Many authors say "extension of $A$ by $Q$" for groups. We keep the order of the modules: $A$ lies below, and $Q$ stands on top.

The table $f$ knows everything on $E$. How does one see in it whether $E$ is commutative?

:::pause
Calculate the commutator of $s(x)$ and $s(y)$ from the table.
+++
$s(x)s(y)=f(x,y)\,s(x+y)$ and $s(y)s(x)=f(y,x)\,s(x+y)$. So $[s(x),s(y)]=f(x,y)-f(y,x)$, written additively.
:::

We call this $\beta(x,y)$. As the factors from the centre cancel in a commutator, $\beta(x,y)$ is the commutator of *any* elements over $x$ and $y$. So it does not depend on $s$.

:::atom grp.extensions.commutator-pairing | The commutators of lifts
Let $E$ be a central extension of an abelian group $Q$ by $A$. The commutator of two elements of $E$ depends only on the elements $x,y\in Q$ below them. Call it $\beta(x,y)\in A$. Then
$$\begin{aligned}\beta(x+x',y)&=\beta(x,y)+\beta(x',y) ,\\ \beta(x,y+y')&=\beta(x,y)+\beta(x,y') ,\\ \beta(x,x)&=0 .\end{aligned}$$
The group $E$ is commutative exactly if $\beta=0$.
:::

:::write bilinear proof | Why it is bilinear
Let $g,g',h\in E$, and let all commutators lie in the centre. Show that $[gg',h]=[g,h]\,[g',h]$.
+++
$gg'h=g\,[g',h]\,hg'=[g',h]\,gh\,g'=[g',h]\,[g,h]\,hgg'$. In the second step $[g',h]$ was moved to the front, because it lies in the centre. So $[gg',h]=[g',h][g,h]$, and both factors commute.
:::

A map $\beta$ with these three properties is called *alternating*. From $\beta(x+y,x+y)=0$ one gets $\beta(y,x)=-\beta(x,y)$. So a central extension contains two kinds of information. The map $\beta$ says how far the *sequence* of the factors matters. And two extensions with the same $\beta$ differ by an extension of modules, which says [what becomes of the relations](/read/dev.mod.glue.one-rule.sixfold-is-two) of $Q$.

:::pause no
"If the table is symmetric, $f(x,y)=f(y,x)$, then nothing is wrong with the extension. So it splits." Is this right?
+++
No. If the table is symmetric, $E$ is commutative, and that is all. The remainders modulo $4$ are an extension of $\mathbb Z/2$ by $\mathbb Z/2$ with a symmetric table, and it does not split.
:::

::drills commutators

## Which commutators are possible?

Every commutative extension comes from the world of modules, since abelian groups are modules over $\mathbb Z$. The other ones are seen by $\beta$. Does each alternating map $\beta$ occur?

One needs a table $f$ with $f(x,y)-f(y,x)=\beta(x,y)$. A bilinear $f$ is always allowed as a table of errors, for a table has to satisfy only two things: $f(0,y)=f(x,0)=0$, and $f(x,y)+f(x+y,z)=f(y,z)+f(x,y+z)$.

:::pause
Check this. Then try $f=\frac12\beta$. When does it work?
+++
For bilinear $f$ we have $f(0,y)=f(x,0)=0$, and both sides of the equation are $f(x,y)+f(x,z)+f(y,z)$.

Let $h$ be bilinear with $2h=\beta$. Then $h(x,y)-h(y,x)=\beta(x,y)=2h(x,y)$ holds exactly if $h(y,x)=-h(x,y)$. If each element of $A$ has exactly one half, then there is such an $h$ for *every* $\beta$, namely $\frac12\beta$, which is again bilinear, and $\beta(y,x)=-\beta(x,y)$. This is so, for example, if $A$ is finite with an odd number of elements. In other groups it may work for some $\beta$, such as $\beta=2h$ with an alternating $h$. In $\mathbb Z/2$ all doubles are $0$, so no $\beta\ne0$ has a half, and $D$ and $H$ are just there.
:::

What can one do without dividing? Do not take half of every value. *Take all of one half of the values.*

:::write order-the-summands proof | One half of the table
Let $Q=Q_1\oplus Q_2$ with cyclic groups $Q_1$ and $Q_2$, and let $\beta$ be alternating on $Q$. For $x=(x_1,x_2)$ and $y=(y_1,y_2)$ let $f(x,y)=\beta(x_2,y_1)$.

1. Show that $\beta(x_1,y_1)=0$ for $x_1,y_1\in Q_1$.
2. Show that $f(x,y)-f(y,x)=\beta(x,y)$.
3. What would you do if $Q$ is a direct sum of three or more cyclic groups?
+++ hint
In a cyclic group both elements are multiples of the same one.
+++
1. Let $g$ generate $Q_1$, $x_1=rg$ and $y_1=sg$. Then $\beta(rg,sg)=rs\,\beta(g,g)=0$. In the same way $\beta$ is $0$ on $Q_2$.

2. $\beta(x,y)=\beta(x_1,y_1)+\beta(x_1,y_2)+\beta(x_2,y_1)+\beta(x_2,y_2)=\beta(x_1,y_2)+\beta(x_2,y_1)$. And $f(x,y)-f(y,x)=\beta(x_2,y_1)-\beta(y_2,x_1)=\beta(x_2,y_1)+\beta(x_1,y_2)$.

3. Put the summands in an order, and let $f(x,y)$ be the sum of all $\beta(x_i,y_j)$ with $i>j$. The same calculation works: the terms with $i=j$ are $0$, and each pair $i\ne j$ occurs exactly once. It works for infinitely many summands too, since each element has only finitely many components that are not $0$.
:::

:::atom mod.glue.among-groups | What groups have more than modules
Let $Q$ and $A$ be abelian groups. Let $H^2(Q,A)$ be the group of the central extensions of $Q$ by $A$, up to equivalence.

- The extensions as modules over $\mathbb Z$ form the subgroup $\operatorname{Ext}(Q,A)$ of $H^2(Q,A)$. It consists of the classes with $\beta=0$.
- If $Q$ is a direct sum of cyclic groups, each alternating map $\beta:Q\times Q\to A$ occurs.
- So for finite $Q$ and $A$ the number of the central extensions is $|\operatorname{Ext}(Q,A)|$ times the number of alternating maps $Q\times Q\to A$.
:::

The last claim uses that [a finite abelian group is a direct sum of cyclic groups](/atom/mod.pid.structure), and that all $\beta$ are hit equally often, because the map from the class to $\beta$ respects sums.

:::pause
Check the number for our eight extensions. Then count the central extensions of $\mathbb Z/n$ by any $A$ that are not commutative.
+++
There are four rules $2x=a$, $2y=b$ with $a,b\in\mathbb Z/2$, so $|\operatorname{Ext}(Q,A)|=4$. An alternating map is known from its value at the two generators, so there are $2$. And $4\cdot2=8$.

For a cyclic $Q$ the only alternating map is $0$. So there are none. *If a group is cyclic modulo a part of its centre, it is commutative.* [For the whole centre](/atom/grp.cosets.quotient-by-centre-cyclic) this is a well-known exercise.
:::

::drills count

## Where the sum needs a commutative floor

The sum of extensions is one construction, for modules and for groups. It consists of three steps: take pairs over the same element, divide by all $(a,a^{-1})$, and read off what has become of the errors. For modules nobody asks whether this is allowed. For groups one has to look.

:::pause
Let the lower group $A$ be any group, not in the centre and perhaps not commutative. When do the pairs $(a,a^{-1})$ form a subgroup of $A\times A$?
+++
The product of $(a,a^{-1})$ and $(b,b^{-1})$ is $(ab,a^{-1}b^{-1})$. It is of the same form exactly if $a^{-1}b^{-1}=(ab)^{-1}=b^{-1}a^{-1}$. For this to hold for all $a$ and $b$, $A$ must be commutative.
:::

*One can add on the upper floors only because one can add on the ground floor without minding the order.* If $A$ is commutative but not central, the construction works if $Q$ [acts on $A$ in the same way](/atom/grp.cohomology.baer-sum.comparison) in both extensions. In our case nothing acts.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a central extension of an abelian group the commutators of lifts depend only on the elements below. They form an alternating map $\beta$, and it is $0$ exactly if the group is commutative.
- If one adds extensions, the maps $\beta$ are added. So two groups that are not commutative may have a commutative sum.
- The extensions with $\beta=0$ are those of modules over $\mathbb Z$. They need not split.
- If $Q$ is a direct sum of cyclic groups, every alternating map occurs. Put the summands in an order, and let $f(x,y)$ be the sum of the $\beta(x_i,y_j)$ with $i>j$ for the components of $x$ and $y$.
- The sum uses that the lower group is commutative.
:::

## Problems

::problem x.mod.glue.groups

:::write integer-grid proof | Where modules have nothing to say
Let $Q=\mathbb Z\oplus\mathbb Z$ and $A=\mathbb Z$. For $n\in\mathbb Z$ let $H_n$ be the set of all triples $(c;x_1,x_2)$ with $c,x_1,x_2\in\mathbb Z$ and the multiplication
$$\begin{aligned}(c;x_1,x_2)\,&(d;y_1,y_2)=\\ (c+d&+n\,x_2y_1;\\ &x_1+y_1,\,x_2+y_2) .\end{aligned}$$

1. Show that $H_n$ is a central extension of $Q$ by $A$, and find its map $\beta$.
2. Show that every central extension of $Q$ by $A$ is equivalent to exactly one $H_n$.
3. What is the sum of $H_m$ and $H_n$? How many extensions as modules are there?
4. For which $n$ does $H_n$ contain two elements whose commutator is $(1;0,0)$?
+++ hint
For the second part choose lifts $a$ and $b$ of the two generators, and look at the elements $a^{x_1}b^{x_2}$.
+++
1. The table $f(x,y)=n\,x_2y_1$ is bilinear, so the multiplication is associative. The neutral element is $(0;0,0)$, and $(c;x_1,x_2)$ has the inverse $(-c+n\,x_1x_2;-x_1,-x_2)$. The $(c;0,0)$ commute with everything and form $A$. The projection to $(x_1,x_2)$ has the kernel $A$. And $\beta(x,y)=f(x,y)-f(y,x)=n(x_2y_1-x_1y_2)$.

2. An alternating map on $\mathbb Z^2$ is determined by $\beta((0,1),(1,0))$, and for $H_n$ this is $n$. Equivalent extensions have the same $\beta$, so different $H_n$ are not equivalent. Now let $E$ be any central extension, let $a$ and $b$ lie over $(1,0)$ and $(0,1)$, and let $[b,a]=n$, an element of $A=\mathbb Z$. Each element of $E$ is $c\,a^{x_1}b^{x_2}$ with exactly one $c\in A$ and exactly one $(x_1,x_2)$. As $\beta$ is bilinear, $b^{x_2}a^{y_1}=(n\,x_2y_1)\,a^{y_1}b^{x_2}$. So
$$\begin{aligned}c\,a^{x_1}b^{x_2}\cdot d\,&a^{y_1}b^{y_2}=\\ &(c+d+n\,x_2y_1)\,a^{x_1+y_1}b^{x_2+y_2} .\end{aligned}$$
This is the multiplication of $H_n$.

3. The tables are added, so the sum is $H_{m+n}$. $Q$ has a basis, so as a module it has only one extension up to equivalence, the one that splits. It is $H_0$. *All others are invisible for modules.*

4. The commutators are the numbers $n(x_2y_1-x_1y_2)$, so the multiples of $n$. The number $1$ is among them exactly for $n=1$ and $n=-1$.
:::

:::write three-generators proof | Squares know the rest
Let $Q$ be a vector space of dimension $n$ over the field with two elements, and let $E$ be a central extension of $Q$ by $A=\{0,1\}$. For $x\in Q$ let $q(x)\in A$ be the square of an element over $x$.

1. Show that $q$ is well defined, and that $q(x+y)=q(x)+q(y)+\beta(x,y)$.
2. How many central extensions of $Q$ by $A$ are there up to equivalence? How many of them are commutative? Calculate both numbers for $n=2$ and $n=3$.
3. Show that two of them with the same $q$ are equivalent.
+++ hint
For the second part count the rules $2x_i=a_i$ and the values $\beta(e_i,e_j)$ with $i<j$.
+++ hint
For the third part look at the sum of the two extensions.
+++
1. Two elements over $x$ differ by some $c\in A$, and $(gc)^2=g^2c^2=g^2$. The square lies in $A$, since $2x=0$ in $Q$. Let $g$ and $h$ be over $x$ and $y$. Then $(gh)^2=ghgh=g\,(hg)\,h$, and $hg=[h,g]\,gh$. So $(gh)^2=[h,g]\,g^2h^2$. Written additively this is the claim, since $\beta(y,x)=-\beta(x,y)=\beta(x,y)$ in $A$.

2. $\operatorname{Ext}(Q,A)$ is given by $n$ rules $2x_i=a_i$ with $a_i\in\{0,1\}$, and nothing may be changed, since $2A=0$. So there are $2^n$ commutative ones. An alternating map is given by the values at the pairs $i<j$ of basis elements, and all values are possible. So there are $2^{n(n-1)/2}$ of them, and $2^{n(n+1)/2}$ central extensions. For $n=2$ these are $8$ and $4$, for $n=3$ they are $64$ and $8$.

3. In the sum of the two extensions the squares are added. As $A$ has two elements, $q+q=0$. So in the sum every square is trivial. A group in which every square is trivial [is commutative](/read/dev.grp.foundations.exponent-two-abelian.which-rules). So the sum is given by the rules $2x_i=a_i$, and here $a_i=0$. It splits. So $E+E'=0$. The same argument with $E$ in both places gives $E+E=0$. So $E'=E$ as classes.
:::
