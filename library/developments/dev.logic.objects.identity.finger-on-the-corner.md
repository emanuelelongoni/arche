---
id: dev.logic.objects.identity.finger-on-the-corner
title: In how many ways can two things be equal?
status: draft
commission: the reading "identity" of the inquiry "proof-objects" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.objects.identity.finger-on-the-corner/checks/
mathematics: dev.logic.objects.identity.finger-on-the-corner/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Put a square sheet of paper on the table, and a finger on one of its corners. Now turn the sheet by a quarter, and let your finger go with it. The sheet lies exactly where it lay before. (It stays flat on the table all the time. We do not turn it over.)

Put it back, and this time do nothing at all. Again the sheet lies exactly where it lay before.

"The place of the sheet is equal to the place of the sheet." Both times we have checked this, and both times it was right. *Was it the same fact both times?* Your finger says no. The first time it has moved to another corner.

:::write guess line
In how many ways can the place of the sheet be equal to itself, if the sheet is only turned, and not turned over? And in how many ways can the number $3$ be equal to the number $3$?
:::

This sounds like a play on words. An equation is true or false, and that seems to be all. But we have begun to take [proofs as objects](/read/dev.logic.objects.evidence.name-the-numbers), and to look at what one has in one's hand after a proof. So let us ask the same about equations. *What does a proof of $a = a'$ consist of, and what can one do with it?*

## One way to make, one way to use

For two elements $a$ and $a'$ of a type $A$ there shall be a type $a = a'$, whose elements are the proofs that they are equal. How are such proofs made? There is one honest way to begin: everything is equal to itself. This proof is called $\operatorname{refl}$, for "reflexive".

And how are they used? If $a$ and $a'$ are equal, then whatever has been shown of $a$ and $a$ should also hold of $a$ and $a'$. This is the whole rule. We say it with a family $C$ of types that may depend on the two elements *and on the proof*.

:::atom logic.typed.equations | The type of an equation
For $a, a' : A$ there is a type $a = a'$.

*Making.* For each $a : A$ there is $\operatorname{refl}_a : a = a$.

*Using (the rule J).* Let $C(x, y, q)$ be a type for all $x, y : A$ and $q : x = y$. Suppose that an element $d(x)$ of $C(x, x, \operatorname{refl}_x)$ is given for every $x : A$. Then there is an element $J(d, q)$ of $C(a, a', q)$ for all $a, a' : A$ and all $q : a = a'$. And $J(d, \operatorname{refl}_a)$ is $d(a)$.
:::

:::aloud
$\operatorname{refl}_a$ | refl of a
$q : a = a'$ | q proves that a equals a prime
:::

("Is" means here: by the way it is made. One may write the one for the other, and nobody asks for a proof.)

*To prove something about all $x$, all $y$ and all proofs $q$ that they are equal, it is enough to prove it for $x$, $x$ and $\operatorname{refl}_x$.*

Whoever uses the rule has to say two things: which $C$, and which $d$. Take the simplest question. From $q : a = a'$ we want an element of $a' = a$. So let $C(x, y, q)$ be the type $y = x$. Now put $x$ for $y$ and $\operatorname{refl}_x$ for $q$. The type becomes $x = x$, and there we have $d(x) = \operatorname{refl}_x$. Done. *An equation may be turned round, and this is not a new rule, but a use of the one rule.*

:::pause
Let $f : A \to B$. From $q : a = a'$ make an element of $f \, a = f \, a'$. What are $C$ and $d$?
+++
$C(x, y, q)$ is the type $f \, x = f \, y$. With $x$ for $y$ it is $f \, x = f \, x$, and we take $d(x) = \operatorname{refl}_{f x}$.

With this one can prove $0 + n = n$ for all natural numbers $n$, if addition is defined by $m + 0 = m$ and $m + s(n) = s(m + n)$, where $s(n)$ is the number after $n$. For $n = 0$ take $\operatorname{refl}$. And from a proof of $0 + n = n$ one gets, with $s$ for $f$, a proof of $s(0 + n) = s(n)$, and this is $0 + s(n) = s(n)$. (It is [induction](/read/dev.set.numbers.recursion.postman), as always with these numbers.)
:::

## Paths

There is a picture for all this, and it is so good that one can hardly think without it any more. Think of the type $A$ as a landscape, and of a proof $p : a = b$ as [a path][^path] from $a$ to $b$. Then $\operatorname{refl}_a$ is the path that stays at $a$.

[^path]: ![path]
  Above, two paths, $p$ from $a$ to $b$ and $q$ from $b$ to $c$. Joined, they lead from $a$ to $c$. Below, the types $B(a)$ and $B(b)$ with their elements as dots. The green element of $B(a)$ is carried along $p$ to the green one of $B(b)$.

:::atom logic.typed.paths | Backwards, one after the other, and carrying
1. For $p : a = b$ there is $p^{-1} : b = a$, and for $q : b = c$ also $p \cdot q : a = c$.
2. The following types have elements, for $p : a = b$, $q : b = c$ and $r : c = d$:
$$p \cdot \operatorname{refl}_b = p, \qquad p \cdot p^{-1} = \operatorname{refl}_a, \qquad p^{-1} \cdot p = \operatorname{refl}_b,$$
$$(p \cdot q) \cdot r = p \cdot (q \cdot r) .$$
3. Let a type $B(x)$ be given for each $x : A$. For $p : a = b$ there is a function $p_* : B(a) \to B(b)$, the *transport* along $p$. Along $\operatorname{refl}_a$ nothing changes, and along $p \cdot q$ one is carried first along $p$ and then along $q$.
:::

:::aloud
$p^{-1}$ | p inverse
$p\cdot q$ | p, then q
$p_*$ | p lower star
:::

Look at the second part. There stand equations between *proofs*. Since $a = b$ is a type like any other, one may ask of two of its elements whether they are equal. In the picture: whether one path can be pushed over into the other.

The third part is the old rule that equals may be put for equals. Only that now it is a function, and it knows along which path it goes.

:::pause
Everything follows from J. Show it for the transport: what are $C$ and $d$? Then for $p^{-1} \cdot p = \operatorname{refl}_b$. (Let $\operatorname{refl}_x^{-1}$ be $\operatorname{refl}_x$, and $\operatorname{refl}_x \cdot q$ be $q$.)
+++
*Transport.* $C(x, y, p)$ is the type $B(x) \to B(y)$. With $x$ for $y$ and $\operatorname{refl}_x$ for $p$ it is $B(x) \to B(x)$, and $d(x)$ is the function that does nothing.

*Back and forth.* $C(x, y, p)$ is the type $p^{-1} \cdot p = \operatorname{refl}_y$. With $x$ for $y$ and $\operatorname{refl}_x$ for $p$ it says $\operatorname{refl}_x \cdot \operatorname{refl}_x = \operatorname{refl}_x$. The left side is $\operatorname{refl}_x$. So we take $\operatorname{refl}$ of it.
:::

To join $p$ and $q$ one pulls in $p$ and leaves $q$ alone. How, is the first question below. And all the other lines are proved in the same way: *pull the path together until nothing is left of it, and then there is nothing to show.*

::drills paths

## Is refl the only one?

Now this rule seems to answer our question. Every proof is *made* by $\operatorname{refl}$. And to show something for all proofs, it is enough to show it for $\operatorname{refl}$. So let us show that every proof is $\operatorname{refl}$. For $\operatorname{refl}$ this is certainly true!

:::atom logic.typed.false-one-proof | Pulled together
"Wherever the rule J holds, every element $q$ of $a = a$ is equal to $\operatorname{refl}_a$."
:::

:::pause
Try to carry it out. Which $C(x, y, q)$ do you need? Write it down exactly.
+++
We want $q = \operatorname{refl}$. So $C(x, y, q)$ should be the type $q = \operatorname{refl}_x$. But $q$ is a proof of $x = y$, and $\operatorname{refl}_x$ is a proof of $x = x$. They lie in different types, and between elements of different types there is no equation. *One cannot even write $C$ down.*

The rule wants a statement about *all* $x$ and $y$. This $C$ has a meaning only where both ends are tied to the same place, and so the argument breaks down.
:::

[A string with a loose end][^string] can always be pulled in. If both ends are tied to the same nail, it may have gone round a post on the way, and then it cannot.

[^string]: ![string]
  Left, one end is loose: the string can be pulled in to the nail. Right, both ends are at the nail, and the string goes round a post, the large dot.

That one attempt fails does not show that the claim is false. For this we need a world in which the rule holds, and in which there are more proofs than one. The sheet of paper is such a world.

## The sheet

Let us read a type as a collection of things with *arrows* between them. An arrow from $a$ to $a'$ is a proof that they are equal. What do we have to ask of the arrows? What the laws of paths say: they can be put one after the other, where brackets do not matter. Each thing has an arrow to itself that changes nothing. And for each arrow there is one back that undoes it. Such a world is called a *groupoid*. If it has only one thing, then its arrows form [a group](/read/dev.grp.foundations.units-of-a-monoid.undo).

And a type $B(x)$ that depends on $x$ is a set for each thing $x$, and for each arrow from $x$ to $y$ a map $B(x) \to B(y)$, so that composed arrows give composed maps, and the arrow that changes nothing gives the map that does nothing. An *element of the family* chooses a $b(x)$ in each $B(x)$, and the choices must fit together: the map along an arrow from $x$ to $y$ takes $b(x)$ to $b(y)$. For functions, in this world, *have to respect equality*, and equality means here: every arrow.

:::atom logic.typed.groupoids | J holds among arrows
Read a type as a groupoid, its elements as things, and $a = a'$ as the set of arrows from $a$ to $a'$, with $\operatorname{refl}_a$ as the arrow that changes nothing.

1. The rule J holds in this world, for families of sets.
2. If $A$ has a single thing $*$, and its arrows form a group $G$ with more than one element, then $* = *$ has as many elements as $G$. So some of them are different from $\operatorname{refl}_*$.
:::

*Why does J hold?* Here, too, there is a path that is pulled in. Take the triples $(x, y, q)$ with an arrow $q$ from $x$ to $y$ as the things of a new world. [An arrow in it][^square] from $(x, y, q)$ to $(x', y', q')$ is a pair: an arrow $u$ from $x$ to $x'$ and an arrow $v$ from $y$ to $y'$, such that it does not matter whether one goes first along $q$ and then $v$, or first along $u$ and then $q'$.

[^square]: ![square]
  An arrow from $q$ to $q'$. The two ways from $x$ to $y'$ are the same.

:::pause
Find an arrow in this world from $(x, x, \operatorname{refl}_x)$ to $(x, y, q)$. What does it have to do with J?
+++
Let $x$ stay where it is, and move the second end along $q$: $u = \operatorname{refl}_x$ and $v = q$. Both ways are $q$, so the condition holds.

So every triple can be reached from one with $\operatorname{refl}$. The family $C$ gives a map along this arrow, from $C(x, x, \operatorname{refl}_x)$ to $C(x, y, q)$. It carries $d(x)$ to where we need it. And since an element of the family has to fit with all arrows, there is no other choice.

Does this choice fit? Let $(u, v)$ be an arrow from $q$ to $q'$. First $q$ and then $v$ is the same as first $u$ and then $q'$. So to carry $d(x)$ along the second end by $q$, and then by $(u, v)$, is the same as to carry it by $(u, u)$, which gives $d(x')$ since $d$ fits, and then along the second end by $q'$. And for $q = \operatorname{refl}_x$ nothing is moved, so there the choice is $d(x)$, as the rule promises.
:::

Notice what has *not* been said: that $q$ is $\operatorname{refl}$. The triple $(x, y, q)$ is joined to $(x, x, \operatorname{refl}_x)$, with one end moving. In the picture of the string it was the left one, whose loose end slides.

And now the paper. Take one thing $*$, the place of the sheet, and as arrows the four turns that bring the sheet back to its place: by $0, 1, 2$ and $3$ quarters. (Two turns count as the same if they take every point of the sheet to the same place. So a full turn is the turn by $0$, and a quarter back is the turn by $3$ quarters.) They are a group. So $* = *$ has *four* elements. Let $B(*)$ be the set of the four corners. [The transport][^corners] along a proof is the turn itself. The turn by $0$ quarters leaves your finger where it is, and each of the other three moves it.

[^corners]: ![corners]
  The transport along the turn by one quarter. The place stays the same, and the corner under the finger moves on.

This is the answer to the beginning. Both times the place was equal to itself. But there were two proofs, and one sees that they are different when one carries something along them. *Whoever only asks whether two things are equal does not see the difference. Whoever asks what becomes of the things that hang on them does.* (One meets it again and again. [A space can be like the space of columns in many ways](/read/dev.lin.dimension.equal.two-for-one), and it matters which one uses.)

::drills sheet

::live log-objects/turned-sheet

## And the number 3?

The place of the sheet is equal to itself in four ways. In how many ways is $3 = 3$? One would be surprised if there were more than one. But the rule J alone cannot show it, as we know now. What is different about numbers?

*One can find out whether two numbers are equal.* [In the sense of the page before](/read/dev.logic.objects.dependent.each-its-own) there is a function that decides: for any two numbers $x$ and $y$ it returns a proof of $x = y$ or a proof of $\neg(x = y)$. (How it is made we shall see [when we prove $0 \ne 1$](/read/dev.logic.objects.constructors.a-world-of-points).) And this alone is enough.

> **Theorem.** Where equality can be decided, there is only one proof. More exactly: suppose that there is a function that gives for all $x, y : A$ an element of $(x = y) + \neg(x = y)$. Then any two elements of $a = a'$ are equal, for all $a, a' : A$.

Is this not strange? Why should it matter for the number of proofs whether somebody can decide?

*Proof.* Let $x, y : A$, and let $q : x = y$. The function returns for $x$ and $y$ something in $(x = y) + \neg(x = y)$. It cannot be on the right side, since $q$ would contradict it. So it is on the left side, and there lies a proof of $x = y$. Call it $k(x, y)$. *It does not depend on $q$*, for the function has seen only $x$ and $y$. It is the official proof, so to speak. Now we claim that for every $q : x = y$

$$q = k(x, x)^{-1} \cdot k(x, y) .$$

:::pause
Prove the claim with J. Then finish the proof of the theorem.
+++
$C(x, y, q)$ is the claim itself. This time nothing keeps us from writing it down, since both sides are proofs of $x = y$. With $x$ for $y$ and $\operatorname{refl}_x$ for $q$ it says $\operatorname{refl}_x = k(x, x)^{-1} \cdot k(x, x)$, and this is one of the laws of paths, turned round.

So every $q : a = a'$ is equal to one and the same proof $k(a, a)^{-1} \cdot k(a, a')$, in which $q$ does not occur. Hence any two are equal.
:::

(More exactly, $k(x, y)$ exists only if there is a proof of $x = y$, and $C(x, y, q)$ has to be written with the case distinction in it. The idea stays the same. The theorem is due to [Michael Hedberg](https://doi.org/10.1017/S0956796898003153).)

So $3 = 3$ in exactly one way. And we can turn it round: in a world with many proofs of an equation, as with the sheet of paper, there can be no function that decides equality. Why not simply always answer $\operatorname{refl}$, if there is only one thing? Because a function has to respect every arrow. If one end is turned and the other is not, $\operatorname{refl}$ becomes another proof. *Where things can be told apart by a procedure, there is no room for turning.*

:::recall guess
The place of the sheet is equal to itself in four ways, one for each turn. The number $3$ is equal to $3$ in one way only, because one can decide whether numbers are equal.
:::

:::write whole-proof proof | Pull the path in
1. State the rule J in your own words, and get from it a proof of $a' = a$ from a proof of $a = a'$.
2. Show that $(p \cdot q)^{-1} = q^{-1} \cdot p^{-1}$ for $p : a = b$ and $q : b = c$. You may use that $\operatorname{refl}^{-1}$ is $\operatorname{refl}$, that $\operatorname{refl} \cdot q$ is $q$, and the laws of paths.
3. Somebody says: "By J every $q : a = a$ is equal to $\operatorname{refl}_a$, for this is clear if $q$ is $\operatorname{refl}_a$." Say what is wrong, and give a world in which the claim is false.
+++ hint
Each time name $C(x, y, q)$ and $d(x)$. In the second part pull in only $p$, and let $C$ speak about all $q$ that begin at $y$.
+++
1. To give an element of $C(x, y, q)$ for all $x, y$ and $q : x = y$, it is enough to give one of $C(x, x, \operatorname{refl}_x)$ for all $x$. Let $C(x, y, q)$ be $y = x$, and $d(x) = \operatorname{refl}_x$.

2. Let $C(x, y, p)$ say: for every $q : y = c$ we have $(p \cdot q)^{-1} = q^{-1} \cdot p^{-1}$. With $x$ for $y$ and $\operatorname{refl}_x$ for $p$ the left side is $q^{-1}$, and the right side is $q^{-1} \cdot \operatorname{refl}_x$. These are equal by the first law of paths, turned round. So $d(x)$ gives for each $q$ this proof.

3. For J one needs a type $C(x, y, q)$ for all $x$, $y$ and $q : x = y$. The equation $q = \operatorname{refl}_x$ has a meaning only if $y$ is $x$. So this $C$ cannot be written down, and the argument breaks down. In the world with one thing and the four turns of a square as arrows J holds, and there are four proofs of $* = *$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Equations have proofs, and proofs are objects. So one can ask how many there are.
- One rule for all: what is shown for $x$, $x$ and $\operatorname{refl}_x$ holds for all $x$, $y$ and $q : x = y$. Whoever uses it says which $C$ and which $d$.
- Equals may be put for equals, and this is a function that can depend on the proof.
- The rule does not say that there is only one proof. If both ends are tied to the same place, the path need not pull in.
- Where equality can be decided, each equation has at most one proof.
:::

## Problems

::problem x.logic.typed.pairs

:::write two-ways-to-join proof | Two ways of joining
Four sheets of paper lie in a square and shall become one. One can glue first the rows and then the two halves, or first the columns.

Let $M$ be a set with two operations $\cdot$ and $\circ$, and with an element $e$ such that $e \cdot x = x \cdot e = x$ and $e \circ x = x \circ e = x$ for all $x$. And let it not matter in which order one joins four things that lie in a square:
$$(x \cdot y) \circ (z \cdot w) = (x \circ z) \cdot (y \circ w) .$$

1. Show that $x \circ y = x \cdot y$ for all $x$ and $y$.
2. Show that $x \cdot y = y \cdot x$.
3. For $x, y : a = a$ there is in general no second way of joining that fits $x \cdot y$ as above. But for proofs that a proof is equal to itself, elements of $\operatorname{refl}_a = \operatorname{refl}_a$, there is a second way of joining, side by side, and it fits the first as above. What follows? And why does a group in which the order matters not contradict it?
+++ hint
Put $e$ for two of the four letters.
+++
1. Put $y = z = e$: $(x \cdot e) \circ (e \cdot w) = (x \circ e) \cdot (e \circ w)$, that is, $x \circ w = x \cdot w$.

2. Put $x = w = e$: $(e \cdot y) \circ (z \cdot e) = (e \circ z) \cdot (y \circ e)$, that is, $y \circ z = z \cdot y$. By the first part the left side is $y \cdot z$.

3. Two elements of $\operatorname{refl}_a = \operatorname{refl}_a$ can always be exchanged, whatever the type is. For elements of $a = a$ there is in general no second way of joining that fits the first in this way (to join in the other order, $y \cdot x$, does not), and there the order can matter: every group is the group of the arrows of a world with one thing, also a group in which $x \cdot y \ne y \cdot x$. One storey higher there is more room, and two things can go round each other.

(The first two parts are an observation of Eckmann and Hilton. It explains why the order does not matter for spheres in a space, though it may for loops.)
:::
