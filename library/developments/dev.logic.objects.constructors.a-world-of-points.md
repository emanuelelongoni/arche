---
id: dev.logic.objects.constructors.a-world-of-points
title: Which types can be given by saying how their elements are made?
status: draft
commission: the reading "constructors" of the inquiry "proof-objects" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.logic.objects.constructors.a-world-of-points/checks/
mathematics: dev.logic.objects.constructors.a-world-of-points/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Zero is not one.

Prove it.

You have quite a lot in your hands by now: functions and pairs, equations with their one rule, recursion and induction for the natural numbers. With these you can define addition and multiplication, and prove that $0 + n = n$. So this little thing should not be hard.

:::write guess line
Assume that there is a proof $p$ of $0 = 1$. How would you get from it to something impossible, that is, to an element of $\mathbf{0}$?
:::

"But they are *different* numbers!" That is what we want to prove. "We begin with $0$, and $1$ comes after it." Certainly, but where do the rules say that the number after is a new one? Try for a while. You will not succeed. And the best thing about it is that one can *see* why.

## A world of points

Let us build a world in which all these rules are obeyed. It is a very poor world. *Every type is either empty, or a single point.* So we need to know only one thing about each type: is there something in it or not?

- $\mathbf{0}$ is empty. The type $\mathsf{N}$ of the natural numbers is a point.
- A type of pairs, $\sum_{x : A} B(x)$, is a point if $A$ is one and $B$ over it is one. Otherwise it is empty.
- A type of functions, $\prod_{x : A} B(x)$, is empty if $A$ is a point and $B$ over it is empty: then there is a question and no answer. Otherwise it is a point.
- A type $A + B$ is empty if both are empty, and otherwise a point.
- An equation $a = a'$ is a point, always.

The last line is honest: two elements of a type with a single point are equal.

:::pause
Check the rules for numbers and for equations in this world. What are $0$ and $s(n)$, the number after $n$? And why may one still do induction: if $C(0)$ has an element, and from one of $C(n)$ one always gets one of $C(s(n))$, why has every $C(n)$ an element?
+++
$0$ is the point, and the number after it is the point again. There is no other. Since there is only one number, $C(n)$ is the same for all $n$, and it has an element because $C(0)$ has one. The second condition is not even needed.

It is the same with an equation. The rule J asks for an element of $C(x, x, \operatorname{refl}_x)$ and promises one of $C(a, a', q)$. But these are the same type, for a type cannot notice a difference between things that are not different.
:::

The rules for pairs, for $A + B$ and for functions one can read off from the list. For example: a function and something to feed it with, both there, give a value that is there. And for $\mathbf{0}$ there is nothing to show, since nothing is in it.

So whoever only follows the rules can live in this world and never find anything wrong with it. All that has been proved with them is true here. And what about $0 = 1$?

:::atom logic.typed.one-point | What cannot be proved
Take the rules for functions, pairs, equations, numbers and $\mathbf{0}$, and nothing else. With them no element of
$$(0 = 1) \to \mathbf{0}$$
can be written down without assumptions.
:::

*Proof.* In the world of points $0 = 1$ is a point and $\mathbf{0}$ is empty. So the type of functions from one to the other is empty. But what can be written down with the rules and without assumptions has its place in this world, since all the rules hold there. $\blacksquare$

It is the old art of [showing with a world that something does not follow](/read/dev.logic.sentences.rules.every-number-is-zero). [A clock][^clock] is a close relation of this world.

[^clock]: On a clock with three hours, too, one comes from $0$ to every number by going on. So what holds for $0$, and with each number also for the next one, holds for all. There $s(2)$ is $0$. But recursion fails on it: no function can have the values $P(0) = 0$ and $P(s(n)) = n$. If the clock shrinks to a single hour, all the rules hold.

## What was missing

What would one have to add? Look at the world once more. It could not tell the numbers apart because *no type could tell them apart*: each $C(n)$ was the same for all $n$. So let us look for a family of types that *is* different over $0$ and over $1$. The most different that two types can be is full and empty.

Let $\mathbf{1}$ be the type with a single element $\star$. We want

$$F(0) = \mathbf{1}, \qquad F(s(n)) = \mathbf{0} \quad \text{for every } n .$$

This is a recursion! Only that its values are not numbers, but types. So we need a type whose elements are types. Such a type is called a *universe* and written $\mathsf{U}$. We shall look at it more closely on another page. Here it is enough that $\mathbf{0}$ and $\mathbf{1}$ are in it.

:::pause
Now you have $F$, and somebody gives you a $p : 0 = 1$. Make an element of $\mathbf{0}$ from them. (You know a way to bring something from a type over $0$ to the type over $1$.)
+++
[The transport](/read/dev.logic.objects.identity.finger-on-the-corner) along $p$ is a function $p_* : F(0) \to F(1)$. Here $F(0)$ is $\mathbf{1}$ and $F(1)$ is $\mathbf{0}$. So $p_* \star$ is an element of $\mathbf{0}$.
:::

[*Something is carried from a full place to an empty one.*][^carry] This is the whole proof that $0 \ne 1$, and it is a machine. Feed it with any two things that a family can tell apart.

[^carry]: ![carry]
  Over $0$ lies one element, over $1$ none. A path from $0$ to $1$ would carry the element to where nothing can be.

:::atom logic.typed.disjoint | Telling things apart
Let $\mathsf{U}$ be a universe that contains $\mathbf{0}$ and $\mathbf{1}$. Then there are elements of the following types.

1. $(\mathsf{tt} = \mathsf{ff}) \to \mathbf{0}$, where $\mathsf{tt}$ and $\mathsf{ff}$ are the two elements of the type $\mathbf{2}$;
2. $(0 = s(n)) \to \mathbf{0}$, for every number $n$;
3. $(\operatorname{inl} a = \operatorname{inr} b) \to \mathbf{0}$, for all $a : A$ and $b : B$;
4. $(s(m) = s(n)) \to (m = n)$, for all numbers $m$ and $n$.
:::

:::aloud
$(\mathsf{tt}=\mathsf{ff})\to\mathbf{0}$ | t t equals f f, arrow zero
$\operatorname{inl}a$ | in left of a
$\operatorname{inr}b$ | in right of b
:::

For the first three the same proof works, with a family that is $\mathbf{1}$ over the first thing and $\mathbf{0}$ over the second.

:::pause
The fourth is different. It even holds in the world of points, and no universe is needed. Prove it. (What undoes "the number after"?)
+++
Let $P$ be the function with $P(0) = 0$ and $P(s(n)) = n$. From $s(m) = s(n)$ one gets $P(s(m)) = P(s(n))$, for functions respect equations. And this is $m = n$.
:::

So *zero comes after no number*, and *different numbers have different numbers after them*. Usually these two sentences stand among [the axioms for the natural numbers](/read/dev.set.numbers.recursion.postman). Here they are theorems.

And with them a promise is kept. We had claimed that [there is a function that decides whether two numbers are equal](/read/dev.logic.objects.identity.finger-on-the-corner).

:::pause
Make this function by recursion on the first number, for all second numbers at once. What does it answer for $0$ and $0$, for $0$ and $s(n)$, for $s(m)$ and $0$, and for $s(m)$ and $s(n)$?
+++
For $0$ and $0$: yes, by $\operatorname{refl}$. For $0$ and $s(n)$: no, for zero comes after no number. For $s(m)$ and $0$ also no, by the same and an equation turned round.

For $s(m)$ and $s(n)$ it asks about $m$ and $n$ first. If the answer is a proof of $m = n$, then $s(m) = s(n)$, since functions respect equations. If it is a proof of $\neg(m = n)$, then $s(m) = s(n)$ is impossible as well, for different numbers have different numbers after them.
:::

::drills apart

::live log-objects/own-family

## One rule for all

We have used the types $\mathbf{0}$, $\mathbf{1}$, $\mathbf{2}$, $A + B$ and $\mathsf{N}$, and each time there was a rule for using their elements. Must one invent a new rule for each new type?

Look at how these types were given: by a list of ways to *make* elements. Such a way is called a *constructor*.

| Type | Constructors |
|---|---|
| $\mathbf{0}$ | none |
| $\mathbf{1}$ | $\star$ |
| $\mathbf{2}$ | $\mathsf{tt}$ and $\mathsf{ff}$ |
| $A + B$ | $\operatorname{inl} a$ for $a : A$, and $\operatorname{inr} b$ for $b : B$ |
| $\mathsf{N}$ | $0$, and $s(n)$ for $n : \mathsf{N}$ |
| lists over $A$ | $\operatorname{nil}$, and $\operatorname{cons}(a, l)$ for $a : A$ and a list $l$ |

Here $\operatorname{nil}$ is the empty list, and $\operatorname{cons}(a, l)$ is the list $l$ with $a$ put in front. And the rule for using an element can be read off from the constructors.

:::atom logic.typed.inductive | Given by constructors
An *inductive type* $T$ is given by a list of constructors, that is, of functions with values in $T$. Their arguments may be of types that one has already, and also of the type $T$ itself, or of the type $K \to T$, where $K$ is a type that one has already. (These types may depend on the arguments before.) The arguments of the last two kinds are called *recursive*.

*The rule.* Let $C(t)$ be a type for each $t : T$. To get an element of $C(t)$ for every $t : T$, it is enough to do this for each constructor: give an element of $C(t)$ for the $t$ that it makes. In doing so one may use the arguments, and for each recursive argument what one has already found for it: for an argument $t : T$ an element of $C(t)$, and for an argument $f : K \to T$ an element of $C(f(k))$ for every $k : K$.

The function that one gets does on each constructor what was given for it.
:::

*Whoever can answer for each way of making has answered for everything that is made.* For $\mathbf{2}$ and $A + B$ this is a proof by cases, for $\mathsf{N}$ it is induction.

:::pause
Read off the rule for $\mathbf{0}$, for $\mathsf{N}$, and for lists. Then define with it the length of a list.
+++
*$\mathbf{0}$.* There is no constructor, so there is nothing to do: one has an element of $C(t)$ for every $t : \mathbf{0}$. Out of the impossible follows everything.

*$\mathsf{N}$.* Give an element of $C(0)$. And for each $n$ give one of $C(s(n))$, where the one found for $C(n)$ may be used.

*Lists.* Give an element of $C(\operatorname{nil})$. And for all $a$ and $l$ give one of $C(\operatorname{cons}(a, l))$, where the one for $C(l)$ may be used.

The length: $0$ for $\operatorname{nil}$. For $\operatorname{cons}(a, l)$ take the number after the length of $l$.
:::

What is the type $K \to T$ good for? With it a constructor can take *many* recursive arguments at once, one for each element of $K$. Let $K(a)$ be a type for each $a : A$. [A *tree*][^tree] is made by the constructor $\operatorname{node}(a, f)$: a root with the label $a$, and for each $k : K(a)$ a branch $f(k)$, which is again a tree.

[^tree]: ![tree]
  Here there are two labels. A node with the label *leaf* has no branches, one with the label *fork* has two. The root is at the bottom.

:::pause
Let there be two labels, *leaf* with $K = \mathbf{0}$ and *fork* with $K = \mathbf{2}$. Prove that each such tree has one leaf more than it has forks.
+++
For a *leaf*: one leaf and no fork. For a *fork* with the branches $f(\mathsf{tt})$ and $f(\mathsf{ff})$ we may use the claim for both. If they have $v$ and $w$ forks, they have ${v + 1}$ and ${w + 1}$ leaves. The whole tree has ${v + w + 1}$ forks and ${v + w + 2}$ leaves.

(In the same way one sees that in a knock-out tournament with $k$ players there are always ${k - 1}$ games, however it is drawn up, if after each game the loser goes home and the winner plays on.)
:::

::live log-objects/own-recursion

## A list that knows its length

[On an earlier page](/read/dev.logic.objects.dependent.each-its-own) there was a function that answers $n$ with a list of exactly $n$ names. The types $L(n)$ of these lists can now be made. Let $A$ be the type of names, and let the universe contain $A$, and with two types also the type of their pairs. Then it is a recursion:
$$L(0) = \mathbf{1}, \qquad L(s(n)) = A \times L(n) .$$
An element of $L(3)$ is $(a_1, (a_2, (a_3, \star)))$.

For ordinary lists the question "what is the first element?" is awkward, since the list may be empty. For these lists it is not. $\pi_1$ is a function from $L(s(n))$ to $A$, and the empty list has not the type $L(s(n))$. *A question that has no answer cannot be asked.*

But one pays for it. Put a list $v$ from $L(n)$ in front of a list from $L(m)$. One does it by recursion on $n$, for all $v$ in $L(n)$ at once, and the result lies in $L(m + n)$, since $m + s(n)$ is made as $s(m + n)$. Now let the second list be the empty one, $m = 0$. What comes out should be $v$ again. But it lies in $L(0 + n)$.

:::pause
Why can one not simply write "the joined list $= v$"? What does one have to write?
+++
$v$ lies in $L(n)$ and the joined list in $L(0 + n)$. An equation compares two elements of *one* type. And for a variable $n$ the sum $0 + n$ is not made as $n$: addition was defined by recursion on the second number. That $0 + n$ and $n$ are equal is a theorem, with a proof $p : 0 + n = n$ by induction. So the list has to be carried first: what one can write is $p_*(\text{the joined list}) = v$.

The transport looked like a subtlety, something for [turning sheets of paper](/read/dev.logic.objects.identity.finger-on-the-corner). Here it appears in the first program with lists.
:::

## What harm can there be in giving names?

Now we have a machine for types. One writes down some constructors, and the rule comes for free. Is every list of constructors allowed? One only gives names to the things that can be made, it seems, and claims nothing.

:::atom logic.typed.false-constructors | Everything goes?
"Whatever constructors one writes down, with arguments of whatever types: one may add a type with these constructors and with the rule for proofs by cases, and there is still no element of $\mathbf{0}$."
:::

Try a single constructor. It makes an element of $D$ from a function that goes from $D$ to $\mathbf{0}$:
$$c \, f : D \qquad \text{for } f : D \to \mathbf{0} .$$

What is made with $c$ can be taken apart again. By cases there is a function $r$ with $r(c \, f) = f$.

:::pause
So an element $x$ of $D$ is at the same time, by way of $r \, x$, a function that can be fed with elements of $D$. Also with $x$ itself. Make an element of $\mathbf{0}$ from this.
+++
Let $w = \lambda x. \, (r \, x) \, x$. For $x : D$ the function $r \, x$ goes from $D$ to $\mathbf{0}$, so $(r \, x) \, x : \mathbf{0}$, and hence $w : D \to \mathbf{0}$. So $c \, w$ is an element of $D$. Feed $w$ with it:
$$w \, (c \, w) : \mathbf{0} .$$
Nothing was assumed.
:::

What happens if one lets this term run?

$$w \, (c \, w) \; = \; \bigl( r \, (c \, w) \bigr) (c \, w) \; = \; w \, (c \, w) \; = \; \dots$$

It never comes to an end. It promises an element of $\mathbf{0}$ and does not deliver one.

Where was the mistake? An element of $D$ was to be made from something that is there *already*. But a function $f : D \to \mathbf{0}$ has to have an answer for *every* element of $D$, also for those that will only be made with the help of $f$. In $K \to T$ this cannot happen. There one collects finished elements of $T$, and asks nothing of the unfinished ones. *The new type may stand only as an argument itself, or as the goal of functions from a type that one has already.* This is why the definition is so exact about the arguments.

A thing that is applied to itself: this is how [the barber](/read/dev.logic.sentences.rules.every-number-is-zero) gets into trouble, who shaves exactly those who do not shave themselves. He too has to answer for everybody, and he is one of them.

::drills constructors

:::recall guess
One needs a family of types that is full over $0$ and empty over $1$. The transport along $p$ carries the element from the one to the other. Without a type of types there is no such family, and no proof.
:::

:::write whole-proof proof | Full and empty
1. Describe the world in which every type is empty or a point. Say what $\mathsf{N}$, $0$, the number after, and $0 = 1$ are in it. Why can $(0 = 1) \to \mathbf{0}$ not be proved with rules that hold there?
2. Let there be a universe that contains $\mathbf{0}$ and $\mathbf{1}$. Show that $\operatorname{inl} a = \operatorname{inr} b$ leads to an element of $\mathbf{0}$.
3. A type $D$ has the constructor $c \, f : D$ for $f : D \to (D \to \mathbf{0})$, and one may define by cases. Write down an element of $\mathbf{0}$.
+++ hint
In the second part: which family over $A + B$? In the third: this time an element can be fed twice.
+++
1. $\mathsf{N}$ is a point. $0$ and every number after a number is this point. Each equation is a point too. The rules for numbers and equations hold, since a type that depends on an element of a point is the same everywhere. For functions and pairs one reads it off, and for $\mathbf{0}$ there is nothing to show. So a type that can be proved without assumptions is a point in this world. But the functions from the point $0 = 1$ to the empty type form an empty type.

2. By cases let $F(\operatorname{inl} a) = \mathbf{1}$ and $F(\operatorname{inr} b) = \mathbf{0}$, for all $a$ and $b$. If $p : \operatorname{inl} a = \operatorname{inr} b$, then $p_*$ goes from $\mathbf{1}$ to $\mathbf{0}$, and $p_* \star : \mathbf{0}$.

3. Let $r$ be the function with $r(c \, f) = f$, and $w = \lambda x. \, \lambda y. \, (r \, x) \, x \, x$. Then $w : D \to (D \to \mathbf{0})$, so $c \, w : D$, and $w \, (c \, w) \, (c \, w) : \mathbf{0}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To see that something cannot be proved, look for a world in which the rules hold and it does not. A very poor world may do.
- To tell two things apart, find a family that is full over the one and empty over the other, and carry something along.
- Such families need a type of types. With the other rules alone $0 \ne 1$ cannot be proved.
- Say how the elements are made, and you know how to use them. Recursion, induction and proof by cases are one rule.
- A constructor may take finished elements of the new type. It must not take functions that have to answer for all of them.
:::

## Problems

::problem x.logic.typed.two

:::write which-constructors proof | Three suspicious constructors
In each part $D$ is a type with a single constructor $c$, and one may define functions and prove things by cases. There is a universe that contains $\mathbf{0}$ and $\mathbf{1}$.

1. $c \, f : D$ for $f : D \to \mathbf{2}$. In this definition nothing impossible occurs, only yes and no. Derive a contradiction all the same.
2. $c \, f : D$ for $f : \mathbf{2} \to D$. This one is allowed, so the whole rule for inductive types holds. How many elements has $D$?
3. $c \, g : D$ for $g : (D \to \mathbf{2}) \to \mathbf{2}$. Here $D$ is demanded by somebody who is himself demanded, so to speak. By cases one gets $g$ back from $c \, g$, so different $g$ give different elements. Show that there is no *set* $D$ like this: no set $D$ with a map from the set of all maps $g$ to $D$ that sends different $g$ to different elements. (Use Cantor's theorem: no set $X$ has a map *onto* the set of all maps $X \to \mathbf{2}$. The reason is the one of the first part.)
+++ hint
In the first part look for an $h : D \to \mathbf{2}$ that on each $x$ says the opposite of what $x$ says about itself.
+++ hint
In the third part write $P(X)$ for the set of the maps $X \to \mathbf{2}$. Given an $s$ in $P(D)$, which map in $P(P(D))$ says yes to $s$ alone?
+++
1. Let $r(c \, f) = f$, and let $\operatorname{not} : \mathbf{2} \to \mathbf{2}$ exchange $\mathsf{tt}$ and $\mathsf{ff}$. Let $h = \lambda x. \, \operatorname{not}((r \, x) \, x)$. For $x = c \, h$ one gets $h(c \, h) = \operatorname{not}(h(c \, h))$. So $b = \operatorname{not} b$ for some $b : \mathbf{2}$. In both cases this is $\mathsf{tt} = \mathsf{ff}$, or the same turned round. And this leads to $\mathbf{0}$, as we have shown with the universe.

2. None. Use the rule with $C(t) = \mathbf{0}$: given $f : \mathbf{2} \to D$ and elements of $\mathbf{0}$ already found for $f(\mathsf{tt})$ and $f(\mathsf{ff})$, give an element of $\mathbf{0}$. Take the first one. So there is a function $D \to \mathbf{0}$. A tree in which every node has two branches can never be finished.

3. Let $c : P(P(D)) \to D$ send different things to different elements. For $s$ in $P(D)$ let $e_s$ be the map in $P(P(D))$ that says yes to $s$ and no to every other. So $s \mapsto c(e_s)$ sends different $s$ to different elements of $D$. Then one can go back: send $c(e_s)$ to $s$, and every other element of $D$ to some fixed map. This is a map from $D$ onto $P(D)$, and there is none.

(So if there is to be such a set, it is not enough that $D$ is not demanded directly. The definition excludes this constructor too: $(D \to \mathbf{2}) \to \mathbf{2}$ is not a type that one has already, for $D$ occurs in it, and it is neither $D$ nor of the form $K \to D$.)
:::
