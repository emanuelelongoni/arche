---
id: dev.mod.glue.sum.where-did-they-go
title: Can one add two ways of sticking modules together?
status: draft
commission: the reading "what-pair-extensions-add-up" of the inquiry "extensions-modules" in docs/proposals/levels/designs/extensions-modules.yaml
mathematics: dev.mod.glue.sum.where-did-they-go/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Add to the whole numbers an element $x$ with $6x=2$. In this group $t=3x-1$ is not $0$, but $2t=0$. In a second copy of the whole numbers add an element $y$ with $6y=3$. There $s=2y-1$ is not $0$, but $3s=0$.

Now put both together. Let $z$ be the pair of $x$ and $y$. A whole number shall count the same in the first place and in the second: $(1,0)=(0,1)$. Keep only what $z$ and the whole numbers generate. Then

$$6z=(6x,6y)=(2,3)=5 .$$

This is the group of the rule $6z=5$. It is $\mathbb Z$, [as we know](/read/dev.mod.glue.one-rule.sixfold-is-two). No element of it except $0$ becomes $0$ if one multiplies it by $1,2,3,\dots$

:::write guess line
There was an element that gives $0$ if one doubles it, and one that gives $0$ if one takes it three times. Where have they gone?
:::

## Two repairs

Let $E$ and $E'$ be two extensions of $C$ by $A$. So $A$ lies in both of them, and each element of $E$ or $E'$ is over an element of $C$. The pairs $(e,e')$ form the module $E\oplus E'$. But with the maps that it has, it is an extension of $C\oplus C$ by $A\oplus A$. We want one of $C$ by $A$.

:::pause
What does $E\oplus E'$ contain too often? What would you do about it?
+++
It has two copies of $A$ below and two copies of $C$ on top. On top keep only the pairs $(e,e')$ in which *both are over the same element of $C$*. Below, let $(a,0)$ and $(0,a)$ count as the same. So divide by all $(a,-a)$.
:::

:::atom mod.homological.baer-sum | The sum of two extensions
Let $E$ and $E'$ be extensions of $C$ by $A$. The pairs $(e,e')$ over the same element of $C$, modulo the pairs $(a,-a)$ with $a\in A$, form an extension of $C$ by $A$. It is called the *Baer sum*. If one describes extensions by what the relations of $C$ become in $A$, then for the sum the two descriptions are added.

So the classes of extensions form an abelian group, and its zero is the extension that splits.
:::

:::write sum-is-extension proof | The sum is an extension, and the rules are added
Write $[e,e']$ for the class of a pair.

1. Show that $a\mapsto[a,0]$ is injective, and that the classes over $0$ are exactly the $[a,0]$.
2. Let $C=P/K$, where $P$ has a basis, and let $w:P\to E$ and $w':P\to E'$ be lifts. They send $k\in K$ to $u(k)$ and $u'(k)$ in $A$. Find lifts for the sum, and what they do to $K$.
+++ hint
For the second part take the pair of the two lifts.
+++
1. If $[a,0]=0$, then $(a,0)=(b,-b)$ for some $b\in A$. So $b=0$ and $a=0$. A pair over $0$ has the form $(a,a')$ with $a,a'\in A$, and $(a,a')=(a+a',0)-(a',-a')$. So its class is $[a+a',0]$. For each element of $C$ there is a pair over it, since there are elements over it in $E$ and in $E'$.

2. Take $p\mapsto[w(p),w'(p)]$. Both entries are over the same element. A relation $k$ goes to $[u(k),u'(k)]=[u(k)+u'(k),0]$. So the sum is described by $u+u'$.
:::

Now to the lost elements.

:::pause
In the first group $t=3x-1$ is over $3\in\mathbb Z/6$. Which partners does it have in the second group? Double the pair.
+++
The partners are the elements over $3$, that is, $3y+k$ with whole numbers $k$. Twice the pair is $[0,\,6y+2k]=[0,3+2k]$, and this is the whole number $3+2k$. It is odd, so it is never $0$.
:::

:::recall guess
They have not gone, but none of them finds a partner that becomes $0$ with it. An element of finite order in the sum would need a pair in which the two numbers that are left over cancel. For $s=2y-1$, which is over $2$, the partners are $2x+k$, and three times the pair is $2+3k$. This is never $0$ either.
:::

## Heights are added

For $A=\mathbb Z$ there is a picture. In the group of the rule $6x=a$ put the element $n+kx$ over $k$, at the height $n+\frac{ka}6$. This is what one gets if one treats $x$ as if it were the fraction $\frac a6$. Over each $k\in\mathbb Z/6$ there is now [one step on each floor][^steps]. In the sum of two such groups one takes steps over the same $k$ and *adds their heights*.

[^steps]: ![steps]
  The rules $6x=2$, $6y=3$ and $6z=5$. Over each $k$ the lowest step at a height from $0$ on is drawn, and the next one a floor above. Full dots stand at the height $0$.

Let $n+kx$ stand at the height $h$. Then $6(n+kx)=6n+ka=6h$, and this is a whole number. If $h=0$, then the sixfold is $0$. If $h\ne0$, then the sixfold is a whole number other than $0$, and it has infinite order. So *the elements of finite order are exactly those at the height $0$*. For $6x=2$ this happens over $0$ and over $3$. For $6y=3$ it happens over $0$, $2$ and $4$. For $6z=5$ it happens over $0$ only.

::live mod-glue/floors

:::pause no
"The group for $6x=1$ is $\mathbb Z$, and the group for $6y=5$ is $\mathbb Z$ too. So it does not matter which of the two one adds to $6x=1$." Is this right?
+++
No. $1+1=2$ and $1+5=6$. The rule $6z=2$ gives $\mathbb Z\oplus\mathbb Z/2$. The rule $6z=6$ is as good as $6z=0$, and it gives $\mathbb Z\oplus\mathbb Z/6$. *What is added are the extensions with their maps, and not the groups in the middle.*
:::

::drills pairs

## Minus an extension

In a group each element has an opposite. What is the opposite of an extension? It should turn the rule $6x=2$ into $6x=-2$.

:::pause
Do not change the group $E$. Change only the names of the old elements. How?
+++
Let the old element that was called $a$ now be called $-a$. The element $x$ remains where it is, and it still has the same sixfold. But this sixfold was called $2$, and now it is called $-2$.
:::

So for $-E$ one takes the same module and the same projection to $C$, and $A$ is put in by $a\mapsto-a$. Then $E+(-E)$ must split. One can see it without any rule. Take an element $c$ of $C$ and *any* $e$ over it, and look at the pair $[e,e]$.

:::write diagonal proof | The diagonal is a section
Show that $[e,e]$ in $E+(-E)$ does not depend on which $e$ over $c$ one takes, and that $c\mapsto[e,e]$ is a section.
+++
Another choice is $e+a$ with $a\in A$. Then $[e+a,e+a]=[e,e]+[a,a]$. The first $a$ is the old element $a$. The second one stands in $-E$, and there it is the old element $-a$. So together they are $a+(-a)=0$.

If $e$ is over $c$ and $e_1$ over $c_1$, then $e+e_1$ is over $c+c_1$, and $[e,e]+[e_1,e_1]=[e+e_1,e+e_1]$. Multiples behave in the same way. So the map is linear, and $[e,e]$ is over $c$.
:::

*What depends on a choice in $E$ depends on it in the opposite way in $-E$.*

## Change the bottom, change the top

There are two more things that one can do to an extension. One can replace $A$ below by another module, along a linear map $h:A\to A'$. Then every relation that has become $a$ becomes $h(a)$. Or one can replace $C$ on top, along a linear map $k:C'\to C$: over $c'$ one puts the elements that were over $k(c')$.

:::atom mod.glue.move | Change the bottom or the top
Let $E$ be an extension of $C$ by $A$, with the projection $p:E\to C$. Let $h:A\to A'$ and $k:C'\to C$ be linear maps of modules over the same ring.

- For $h$ let $hE$ consist of the pairs $(a',e)$ in $A'\oplus E$, modulo all $(h(a),-a)$. It is an extension of $C$ by $A'$. If $u$ describes $E$, then $hu$ describes $hE$.
- For $k$ let $Ek$ consist of the pairs $(e,c')$ in $E\oplus C'$ with $p(e)=k(c')$. It is an extension of $C'$ by $A$.
- $hE$ splits exactly if $h$ can be extended to a linear map $E\to A'$.
- $Ek$ splits exactly if $k$ can be lifted to a linear map $C'\to E$.
- Over a commutative ring let $r$ be a scalar. If one multiplies by $r$ below, or if one multiplies by $r$ on top, one gets $r$ times the class of $E$.
:::

:::pause
Take $6x=2$, and multiply by $3$ on top: over $k\in\mathbb Z/6$ put what was over $3k$. Which rule holds for an element over $1$?
+++
Such an element is a pair $x'=(3x+n,1)$ with an old number $n$, and $6x'=(6+6n,0)$, which is the old number $6+6n$. This is as good as $6x'=6$, that is, as $6x'=0$. It is the old rule times three. And it splits: with $n=-1$ the pair $(t,1)$ with $t=3x-1$ is over $1$, and its sixfold is $0$. So $1\mapsto(t,1)$ gives a section.
:::

The first two claims are checked like those for the sum. The next two are worth a proof, because later everything rests on them.

:::write split-lift proof | A section is a lift
Show: $Ek$ splits exactly if there is a linear map $g:C'\to E$ with $pg=k$. And $hE$ splits exactly if there is a linear map $E\to A'$ that is $h$ on $A$.
+++ hint
For the first claim, write a section in the form $c'\mapsto(g(c'),c')$.
+++ hint
For the second claim use a retraction $hE\to A'$. Put the map $E\to hE$, $e\mapsto[0,e]$, before it. Where does $a\in A$ go?
+++
A section $C'\to Ek$ sends $c'$ to a pair with the second entry $c'$. So it has the form $c'\mapsto(g(c'),c')$, and $g$ is linear. The pair lies in $Ek$ exactly if $p(g(c'))=k(c')$. So the sections of $Ek$ are the lifts of $k$.

An extension splits exactly if there is a retraction $\rho:hE\to A'$, a linear map with $\rho[a',0]=a'$. Given $\rho$, let $g(e)=\rho[0,e]$. For $a\in A$ we have $[0,a]=[h(a),0]$, so $g(a)=h(a)$. Conversely let $g:E\to A'$ be $h$ on $A$. Then $[a',e]\mapsto a'+g(e)$ is well defined, because $(h(a),-a)$ goes to $h(a)-g(a)=0$. And it is a retraction.
:::

*So an extension is what stands in the way of a map.* [A spiral staircase](/read/dev.mod.glue.six.spiral-staircase) is built from this thought.

::drills change

## Coprime parts never stick

A clock with nine hours on top of one with four hours: is there anything but the pairs? The rules are $9x=a$ with $a$ modulo $4$. As $a=9a-8a$ and $8a=0$, each $a$ is a ninefold. So everything splits. Here is the reason without a calculation.

:::pause
Let $E$ be an extension of $C$ by $A$, abelian groups with $4A=0$ and $9C=0$. What is four times the class of $E$? What is nine times the class?
+++
Four times the class one gets by multiplying by $4$ below. But this is the map $0$ on $A$, and it can be extended to $E$ by $0$. So the result splits. Nine times the class one gets by multiplying by $9$ on top. This is $0$ on $C$ and can be lifted by $0$, so it splits too. And $1=9-2\cdot4$. *So the class is $0$ itself.*
:::

:::atom mod.glue.coprime | Coprime parts never stick
Let $R$ be a commutative ring, and let $A$ and $C$ be $R$-modules. If there are $i,j\in R$ with $i+j=1$, $iA=0$ and $jC=0$, then every extension of $C$ by $A$ splits.
:::

For example let $m$ and $n$ be coprime. Then every extension of an abelian group with $n$ elements by one with $m$ elements splits, if the group in the middle is abelian too. The same holds for polynomials with coefficients in a field. [If $p(t)$ kills one part and $q(t)$ the other one](/read/dev.lin.canonical.primary.four-derivatives), and $p$ and $q$ have no common factor except constants, then $up+vq=1$ for some polynomials $u$ and $v$. So the parts do not stick.

And even without coprime numbers we have learnt something. If $C$ has $n$ elements, then $n$ times each class is $0$. *So however one puts a group with $n$ elements on top of $A$, after $n$ copies it comes loose.*

All this was about abelian groups. The recipe with the pairs works for [groups with a common centre](/read/dev.mod.glue.among-groups.commutative-sum) too, and there it holds a surprise.

::drills coprime

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To add two extensions, take pairs over the same element, and let the bottom count the same in both places. The rules are then added.
- The zero is the extension that splits. For the opposite one takes the same module and puts $-a$ where $a$ was.
- The middle groups alone do not tell what the sum is.
- Changing the top along $k$ gives something that splits exactly if $k$ can be lifted. Changing the bottom along $h$ gives something that splits exactly if $h$ can be extended.
- Over a commutative ring, multiplying below or on top by $r$ multiplies the class by $r$. So parts that are killed by coprime numbers never stick.
:::

## Problems

::problem x.mod.glue.sum

:::write over-itself proof | An extension splits over itself
Let $E$ be an extension of $C$ by $A$, with $A\subseteq E$ and the projection $p:E\to C$.

1. Change the top along $p$, so that $E$ itself stands on top. Show that the new extension of $E$ by $A$ splits.
2. Change the bottom along the inclusion $i:A\to E$. Show that the new extension of $C$ by $E$ splits.
3. Do both for $6x=2$ in a concrete way: give the lift and the extended map.
4. Let $k:C'\to C$ be any linear map such that $Ek$ splits. Show that $k$ factors through $p$. In what sense is $p$ the best map with this property?
+++ hint
Use the theorem on changes. Which map is to be lifted, and which one is to be extended?
+++
1. $Ep$ splits exactly if $p:E\to C$ can be lifted to a linear map $E\to E$. The identity is such a lift.

2. $iE$ splits exactly if $i:A\to E$ can be extended to a linear map $E\to E$. The identity is such a map.

3. Both times it is the identity of the group with $6x=2$. On top there stands now the group itself, with its elements $x$ and $t=3x-1$. The section sends them to the pairs $(x,x)$ and $(t,t)$ in the new group in the middle. Below there is now a copy of the whole group, and the rule becomes $6y=2$, where $2=6x$ is a sixfold in the new bottom. So $y-x$ has the sixfold $0$.

4. $Ek$ splits exactly if there is $g:C'\to E$ with $pg=k$. This is the claim. So $p$ itself makes $E$ split, and every other map with this property goes through $p$: *first to $E$, and then down.*
:::

:::write order-of-a-rule proof | The order of a way
Let $m\ge1$, and let $a$ be a whole number.

1. Take $r\ge1$ copies of the extension with the rule $mx=a$ and add them. What is the smallest $r$ for which the sum splits?
2. Let $E$ be the group of the rule $mx=a$. Show that the answer in (1), times the number of elements of finite order in $E$, is $m$.
3. Show without any rule: if $C$ is a finite abelian group with an element $c$ of order $d$, and if $E$ is an extension of $C$ by $\mathbb Z$ in which no element except $0$ has finite order, then $d$ copies of $E$ are needed at least.
+++ hint
For the last part assume that the sum of $r\ge1$ copies splits. Then multiplying by $r$ on $C$ can be lifted to $E$.
+++
1. After $r$ copies the rule is $mx=ra$, and this splits exactly if $m$ divides $ra$. Let $g$ be the greatest common divisor of $a$ and $m$, with $g=m$ for $a=0$. As $\frac mg$ and $\frac ag$ are coprime, $m$ divides $ra$ exactly if $\frac mg$ divides $r$. So the number is $\frac mg$.

2. $E\cong\mathbb Z\oplus\mathbb Z/g$, and there $g$ elements have finite order. The product is $m$.

3. Let $r\ge1$. If $r$ times the class is $0$, then multiplication by $r$ on $C$ can be lifted to a linear map $g:C\to E$. All elements of $C$ have finite order, so all $g(c)$ have finite order, and so $g=0$. Then $rC=0$. In particular $rc=0$, so $d$ divides $r$, and $r\ge d$.
:::
