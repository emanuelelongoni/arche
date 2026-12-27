---
id: dev.top.sheaves.sheaf.near-each-point
title: Which properties can be checked near each point?
status: draft
commission: the reading "what-sheaf" of the inquiry "sheaves" in docs/proposals/levels, asked for in issue 1582
checks: dev.top.sheaves.sheaf.near-each-point/checks/
mathematics: dev.top.sheaves.sheaf.near-each-point/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: top.built.patching, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
---

Take the function $x$ on the open interval from $-1$ to $1$. It is bounded: no value is larger than $1$ or less than $-1$. Take the same function from $-2$ to $2$, then from $-3$ to $3$, and so on. Each of these functions is bounded, and any two of them [agree where both are defined][^glue]. So we can put them all together. The result is the function $x$ on the whole line, and it is not bounded.

[^glue]: ![glue]
  The first three pieces, drawn side by side. Each stays between two horizontal lines, but the lines move apart.

Now say *continuous* in place of *bounded*. Then this cannot happen. If continuous functions on open sets agree wherever two of the sets meet, together they are [one continuous function](/read/dev.top.built.patching.cut-and-join).

:::write guess line
What is the difference between the two words? Name a third property of functions, and guess to which side it belongs.
:::

## What one sees from near by

Somebody walks along the line and looks at a function. They see only what is near them, though they may go wherever they like. At each point we ask them: is the function continuous here? If the answer is always yes, it is continuous. Now we ask: is it bounded here, near you? For the function $x$ the answer is yes at every point. But this does not make it bounded on the whole line.

Let us make this precise. Let $P$ be a property that functions on open sets of a space $X$ can have. We always suppose that a function which has $P$ on $U$ also has it on every open set $V \subseteq U$. We say that $f$ has $P$ *near* the point $a$ if there is an open set around $a$ on which $f$ has $P$.

We call $P$ *local* if one of the following two statements holds. Then the other one holds as well.

1. If a function has $P$ near each point of $U$, then it has $P$ on $U$.
2. If functions with $P$ on open sets agree wherever two of the sets meet, then together they are a function with $P$ on the union.

Why do they mean the same? Suppose the first, and put pieces together. Each point lies in one of the open sets, and there the whole function is one of the pieces. So it has $P$ near each point, and hence on the union. Now suppose the second, and let $f$ have $P$ near each point of $U$. Then $U$ is covered by open sets on which $f$ has $P$. The restrictions of $f$ agree, and together they are $f$.

:::pause
Finitely many bounded pieces always give a bounded function. Why does this not make *bounded* a local property?
+++
For finitely many pieces one can take the largest of the bounds. But if a function is bounded near each point, one may need infinitely many of these open sets to cover the whole. Then there need not be a largest bound.
:::

::drills local

There is a cheap way to make local properties. Take any $P$, and call a function *locally $P$* if it has $P$ near each point. This new property is always local: if $f$ is locally $P$ near each point, then each point has an open set on which $f$ is $P$. Every continuous function is locally bounded, so for continuous functions the word *locally bounded* says nothing new.

## A property that looks harmless

So let us be careful and use only conditions that we can check from near by. Here is one that seems to be of this kind. The space is the plane of the complex numbers without $0$, and $U$ is an open set in it. Which continuous functions on $U$ can be written [in the form][^exp] $e^g$, with a continuous function $g$ from $U$ to the complex numbers?

[^exp]: For real $u$ and $v$ the number $e^{u + iv}$ has the absolute value $e^u$ and the angle $v$, measured in radians. It is never $0$, and $e^{g + h} = e^g e^h$. So $g$ says at each point how large the value is and at which angle it lies.

Such a function has no zeros. Conversely, let $f$ be continuous without zeros on $U$, and let $a$ be a point of $U$. Near $a$ the values of $f$ lie in a [disc around $f(a)$ that does not reach $0$][^disc]. In this disc one can measure angles without a jump. Let $\ell$ be the logarithm of the absolute value of $f$, and let $\alpha$ be the angle of $f$ in radians. Then $g = \ell + i\alpha$ is continuous near $a$, and $f = e^g$ there.

[^disc]: ![disc]
  Seen from $0$, all points of the disc lie between the two lines that touch it, less than a quarter of a turn away from the direction of its centre. So each of them has one angle in this range, and it changes without a jump.

:::pause
Take $f(z) = z$ on the plane without $0$. It has the form $e^g$ near each point. Has it this form on the whole? Walk once around $0$ and watch the angle.
+++
It has not. If one follows the angle once around $0$ and does not allow it to jump, it has grown by a full turn when one returns. But $g$ would have to give one angle to each point.

Here is a proof. If $z = e^{g(z)}$ with a continuous $g$, then $e^{g(z)/2}$ is a continuous function whose square is $z$. But already on the circle [there is no continuous choice of square roots](/read/dev.grp.sections.cocycle.square-roots).
:::

So this property is not local, although it seemed to speak of nothing far away. Where did the distance creep in? Look at the words: *there is* a function $g$. Near one point we take one $g$, and near another point another $g$. Nobody says that they agree. If we ask for the functions $g$ themselves, all is well: continuous functions $g$ that agree can be put together.

This is worth remembering. A condition that says "there is" can hide a choice, and choices need not fit together.

## Rules that are not made of functions

Our question makes sense for other things than functions. To ask it we need only two things: to each open set there belong certain objects, and they can be restricted to smaller open sets. But for functions we have also used, without saying so, that pieces which agree are together exactly *one* function. For other objects this can go wrong.

Go back to the bounded functions. Suppose that we want to ignore them. For an open set $U$ of the line, take the continuous real functions on $U$, and count two of them as the same if their difference is bounded. In other words, $Q(U)$ is the [quotient][^quotient] of the group of continuous functions on $U$ by the subgroup of the bounded ones. Restriction still makes sense, since a bounded function remains bounded on a smaller set.

[^quotient]: The elements are the cosets of a normal subgroup $A$, and two elements $g$ and $h$ lie in the same coset if $gh^{-1}$ lies in $A$. Here one adds, so $g - h$ has to lie in $A$. [When can cosets be multiplied?](/read/dev.grp.cosets.quotient-group.cosets-form-a-group)

:::pause
In $Q$, compare the function $x$ on the whole line with the function $0$. Are they the same near each point? Are they the same?
+++
Near each point the difference is bounded, so there they count as the same. On the whole line the difference is $x$, which is not bounded. So they are different.
:::

With functions this could not happen. Two functions that agree near each point are equal, because they have the same values. Here we have two different objects that nobody can tell apart by looking near points. Now we give our rules a name. For the good case we have to ask for two things: pieces that agree come from a whole, *and from only one*.

:::atom top.sheaves.sheaf | Rules that can be put together
Let $X$ be a space. A *presheaf* $F$ of abelian groups gives to each open set $U$ an abelian group $F(U)$, and for open sets $V \subseteq U$ a homomorphism $F(U) \to F(V)$, the restriction. Restricting from $U$ to $U$ changes nothing, and restricting in two steps is the same as in one.

It is a *sheaf* if the following holds whenever open sets $U_i$ with the union $U$ and elements $s_i$ of $F(U_i)$ are given. If $s_i$ and $s_j$ have the same restriction to $U_i \cap U_j$ for all $i$ and $j$, then exactly one $s$ in $F(U)$ has the restriction $s_i$ to $U_i$ for each $i$.

The elements of $F(U)$ are called the *sections* of $F$ over $U$.
:::


:::aloud
$F(U)$ | F of U, the sections over U
$U_i \cap U_j$ | U i intersected with U j
$s_a$ | s at a, the germ of s at a
$F_a$ | F at a, the stalk at a
:::
:::note
*Over nothing.* The empty set is the union of no open sets at all. So the condition says that exactly one section over $\varnothing$ exists. For a sheaf, $F(\varnothing)$ is the group with one element.
:::

Continuous real functions form a sheaf. So do the continuous functions without zeros, with multiplication. The bounded continuous functions on open sets of the line do not, because a section can be missing. The functions $e^g$ on open sets of the plane without $0$ do not, for the same reason. And $Q$ does not, because there can be more than one.

::drills uniqueness

## What a section is made of

For a function we can speak of its value at a point. Has a section of a sheaf something like it? Take all that can be seen near the point. Let $F$ be a presheaf. Two sections, each over some open set around $a$, have the same *germ* at $a$ if they [agree on some open set around $a$][^germ]. It may be smaller than both. We write $s_a$ for the germ of $s$ at $a$. To add two germs, restrict the sections to a common open set around $a$ and add them there. So the germs at $a$ form a group $F_a$, the *stalk* of $F$ at $a$.

[^germ]: ![germ]
  These two functions have the same germ at $a$, although they part on both sides, farther away. At $b$ they have the same value, but not the same germ.

For continuous functions the germ knows more than the value. The functions $x$ and $0$ have the same value at $0$, but they agree on no open set around $0$. The germ does not know everything either. It does not say how the function goes on.

::live top-sheaves/own-germs

::drills germs

:::pause
Let $s$ and $t$ be two sections of a *sheaf* over $U$, and let them have the same germ at each point of $U$. Show that $s = t$. What does this say about $Q$?
+++
Around each point of $U$ there is an open set on which $s$ and $t$ agree. These sets cover $U$. So $s$ and $t$ both come from the same pieces. In a sheaf there is only one section that does, and so $s = t$.

In $Q$ each section is $0$ near each point, so all germs are $0$. All stalks of $Q$ consist of one element, though $Q$ over the whole line does not. So $Q$ is not a sheaf. Its germs have forgotten everything.
:::

:::note
*For those who know prime ideals.* For a prime ideal $\mathfrak p$ of a commutative ring $R$ one takes [the fractions whose denominator is not in $\mathfrak p$](/read/dev.ring.points.near.around-a-prime). They are germs in our sense. The prime ideals are the points of a space. What is given near each point by one fraction forms [a sheaf](/atom/top.sheaves.spec) on it, and its stalk at $\mathfrak p$ is this ring of fractions.
:::

So a section of a sheaf is known if all its germs are known. With this we can turn round what we did at the beginning. There we made rules from functions. Now let $F$ be any sheaf and $s$ a section over $U$. Then $a \mapsto s_a$ is a function on $U$. Its value at $a$ is a germ. Different sections give different functions. So every sheaf consists of functions after all, only with values that are different things at different points.

## From one sheaf to another

The map $g \mapsto e^g$ takes continuous complex functions to continuous functions without zeros. It turns sums into products, and it does not matter whether one restricts before or after. In general a *map of sheaves* $\varphi \colon F \to G$ consists of homomorphisms $F(U) \to G(U)$, one for each open set $U$, that respect restriction. It also takes germs to germs, by homomorphisms $\varphi_a \colon F_a \to G_a$. Maps of presheaves are defined in the same way.

When shall we call $\varphi$ surjective? For $g \mapsto e^g$ the function $z$ on the plane without $0$ is a warning. Each germ is the germ of some $e^g$, but not each section has the form $e^g$. One agrees to look at the germs.

:::atom top.sheaves.stalks | What the germs decide
Let $\varphi \colon F \to G$ be a map between sheaves of abelian groups on $X$.

- All maps $\varphi_a$ on germs are one-to-one if and only if all maps $F(U) \to G(U)$ are one-to-one.
- All maps $\varphi_a$ are onto if and only if each section of $G$ is, *near each point*, the image of a section of $F$. Then $\varphi$ is called *surjective*.
- All maps $\varphi_a$ are bijective if and only if all maps $F(U) \to G(U)$ are bijective.
:::

::drills maps

The first two lines have a different form, and the third seems to put them together. If all $\varphi_a$ are onto, a section $t$ of $G$ has preimages $s_i$ on the sets of some cover. To join them, they would have to agree. If $\varphi$ is one-to-one as well, they do, and nothing is lost. You can show this below. If it is not, two preimages can differ by something that $\varphi$ sends to $0$. Can one always correct them so that they agree? For $e^g$ and the function $z$ one cannot, and [the differences](/read/dev.top.sheaves.exact.around-the-lamp) will tell us why.

## Repairing a rule

A presheaf that is not a sheaf can be repaired, and we have seen how in two steps. We made a property local by asking for it only near each point. And we found that the sections of a sheaf are functions whose values are germs. So for any presheaf $F$ let $F^+(U)$ consist of all families that give to each point $a$ of $U$ a germ in $F_a$, such that near each point the family comes from one section of $F$.

:::atom top.sheaves.sheafify | The nearest sheaf
Let $F$ be a presheaf of abelian groups. Then $F^+$ is a sheaf, and $s \mapsto (s_a)$ is a map $F \to F^+$ that is bijective on all germs. Every map from $F$ to a sheaf goes through it, in exactly one way.
:::

It is a sheaf because the condition on the families is asked near each point only, and because a family is a function. For the last sentence let $\varphi \colon F \to G$ be a map to a sheaf. Near each point a family comes from a section of $F$. Its images under $\varphi$ have the same germs where two of them meet, so they agree there, and in $G$ they are joined to one section. There is no other way to do it. So $F^+$ is the [best solution](/read/dev.cat.universal.unique.whole-euros) of the task to turn $F$ into a sheaf, and any two best solutions are isomorphic.

:::pause
Repair four rules: the constant real functions; the bounded continuous functions; the functions of the form $e^g$ with $g$ continuous, all on open sets of the plane without $0$; and $Q$ on the line. What do you get each time?
+++
For a rule made of functions, the families of germs are again functions, namely those that belong to the rule near each point. So from the constant functions one gets the functions that are constant near each point, the *locally constant* ones. On two separate discs they can have [two different values][^family].

From the bounded continuous functions one gets all continuous functions, since each of them is bounded near each point. From the functions $e^g$ one gets all continuous functions without zeros. All germs of $Q$ are $0$, and so the repaired rule has only the section $0$ over each open set.

In the first three cases something was added. In the last one something was taken away.
:::

[^family]: ![family]
  Germs of constant functions, on two intervals. On the left all come from the constant $1$, on the right from the constant $3$. No single constant gives all of them.

::drills repair

:::recall guess
On which side does your property stand? If it is not local, what does one get when one asks for it only near each point?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find out whether a property can be checked near each point, ask whether pieces that have it and agree always give a whole that has it. Try two separate pieces, and also infinitely many.
- When a condition says "there is", ask who chooses, and whether the choices fit together.
- Putting together can fail in two ways: there is no whole, or there is more than one.
- Two sections of a sheaf with the same germs are equal. So equations between sections can be proved near each point. The existence of a section need not follow in this way.
- If a rule cannot be put together, replace its sections by families of germs that near each point come from one section.
:::

:::write whole-proof proof | One-to-one and onto on germs
Let $\varphi \colon F \to G$ be a map between sheaves of abelian groups, and let all maps $\varphi_a \colon F_a \to G_a$ be bijective. Show that $F(U) \to G(U)$ is bijective for each open set $U$. You may use that two sections of a sheaf with the same germs are equal.
+++ hint
Begin with one-to-one. Look at a section $s$ with $\varphi(s) = 0$ and at its germs.
+++ hint
For onto, take preimages near each point. Why do two of them agree where both are defined?
+++
*One-to-one.* Let $s$ and $s'$ be sections of $F$ over an open set $V$ with $\varphi(s) = \varphi(s')$. For each $a$ in $V$ we have $\varphi_a(s_a) = \varphi_a(s'_a)$, so $s_a = s'_a$. Hence $s = s'$. This holds for each open set $V$.

*Onto.* Let $t$ be a section of $G$ over $U$. For each $a$ in $U$ the germ $t_a$ is $\varphi_a$ of some germ, and this is the germ of a section $s$ on some open set around $a$. The germs of $\varphi(s)$ and of $t$ at $a$ are equal, so $\varphi(s)$ and $t$ agree on some open set around $a$, contained in $U$. Restrict $s$ to it. In this way we get open sets $U_i$ with the union $U$ and sections $s_i$ of $F$ over $U_i$ such that $\varphi(s_i)$ is the restriction of $t$. On $U_i \cap U_j$ the restrictions of $s_i$ and $s_j$ have the same image, the restriction of $t$. By the first part they are equal. Since $F$ is a sheaf, there is a section $\hat s$ over $U$ with the restrictions $s_i$. Now $\varphi(\hat s)$ and $t$ have the same restriction to each $U_i$. Since $G$ is a sheaf, $\varphi(\hat s) = t$.
:::

## Problems

:::write polynomials proof | Is a polynomial seen from near by?
A real function on an open set $U$ of the line is called *polynomial* if one polynomial gives all its values on $U$. Suppose that a function $f$ on the whole line is polynomial near each point. Is it a polynomial function? Is the property *polynomial*, for functions on open sets of the line, local?
+++ hint
Two polynomials that agree at infinitely many points are equal.
+++ hint
Let $p$ be the polynomial that gives $f$ near $0$. How far to the right does $f = p$ hold?
+++
Yes, it is, and nevertheless the property is not local.

Let $f = p$ near $0$ with a polynomial $p$. Let $T$ be the set of all $t > 0$ such that $f = p$ on the interval from $0$ to $t$. It is not empty. Suppose that $T$ is bounded, and let $m$ be its least upper bound. Then $f(x) = p(x)$ for $0 \le x < m$. Near $m$ the function $f$ is given by some polynomial $q$, say between $m - r$ and $m + r$ with $0 < r < m$. Between $m - r$ and $m$ both $p$ and $q$ give $f$, and these are infinitely many points. So $q = p$, and $f = p$ holds from $0$ up to $m + r$. Then $m + \frac r2$ lies in $T$, which is a contradiction. So $f(x) = p(x)$ for all $x \ge 0$. For $x \le 0$ one argues in the same way.

On the union of two open intervals without a common point take $0$ on the one and $x$ on the other. Near each point this function is polynomial, but no polynomial gives both parts. So the property is not local. On the whole line it helped that the line is in one piece.
:::

:::write two-points proof | The sheaves on two points
The space $S$ has the [two points][^sierpinski] $0$ and $1$ and the open sets $\varnothing$, $\lbrace 1 \rbrace$ and $S$. Show that a sheaf of abelian groups on $S$ is the same as a homomorphism $r \colon A \to B$ of abelian groups. What are the stalks at $0$ and at $1$? What is a map of sheaves in this language, and is a surjective one always surjective on the sections over $S$?
+++ hint
In which ways can $S$ be a union of open sets?
+++
Let $A = F(S)$ and $B = F(\lbrace 1 \rbrace)$, and let $r$ be the restriction. The group $F(\varnothing)$ has one element, and so the restrictions to $\varnothing$ are known. Conversely, let $r \colon A \to B$ be any homomorphism. With the group of one element over $\varnothing$ we get a presheaf. It is a sheaf, for the following reason. If $S$ is a union of open sets, then one of them is $S$ itself, since only $S$ contains $0$. So the piece over $S$ is the whole, and it is the only possible one. The other pieces are its restrictions, because they agree with it. For a cover of $\lbrace 1 \rbrace$ it is the same, since one of the sets is $\lbrace 1 \rbrace$. For $\varnothing$ there is only one section.

The only open set around $0$ is $S$. So the stalk at $0$ is $A$. The smallest open set around $1$ is $\lbrace 1 \rbrace$, so the stalk at $1$ is $B$. The map $r$ takes the germ of a section at $0$ to its germ at $1$. So the first determines the second, but not every germ at $1$ need come from one at $0$.

A map of sheaves from $r \colon A \to B$ to $r' \colon A' \to B'$ consists of homomorphisms $\alpha \colon A \to A'$ and $\beta \colon B \to B'$ with $r' \circ \alpha = \beta \circ r$. It is surjective if $\alpha$ and $\beta$ are onto. Then it is onto on the sections over $S$, because these are the germs at $0$. On this space nothing can get lost between near and everywhere, because one point has the whole space near it.
:::

[^sierpinski]: Here $0$ has only one open set around it, the whole space. [What do maps to two points say?](/read/dev.top.sierpinski.restore.two-point-maps)
