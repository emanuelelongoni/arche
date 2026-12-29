---
id: dev.fld.power.longest-sequence.five-cards
title: How long can a rule with a short memory go on before it repeats?
status: draft
commission: the reading "how-long-can-short-rule-run" of the inquiry "finite-fields" in docs/proposals/levels
mathematics: dev.fld.power.longest-sequence.five-cards/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.power.one-field, capability: apply}
  - {atom: ring.splitting.quotient, capability: apply}
  - {atom: grp.abelian.finite-subgroup-of-field-cyclic, capability: apply}
---

I have a pack of $31$ cards. You may cut it as often as you like. Then five people take a card each from the top, one after the other, and look at it.

"I see nothing yet," I say. "Those with a red card, please stand up."

The second and the fifth stand up. And I name all five cards.

There are no marks on the cards, and nobody helps me. The pack has [a certain order][^ring], and it is not even hard to keep in mind. The colours follow a rule that looks back five places: *a card is red exactly if one of the cards three and five places before it is red and the other one is not.* After the last card one goes on with the first. Cutting the pack does not disturb this. It only changes where one begins on the ring.

[^ring]: ![ring]
  The $31$ cards on a ring, read clockwise from the top. The red ones are filled in light colour. One window of five cards is marked. No other window looks like it.

So five answers, red or black, tell me the place on the ring. For this, no two windows of five neighbouring cards may look alike.

:::write guess line
There are $2^5=32$ patterns of five colours. Why do I have $31$ cards and not $32$? Guess.
:::

## The rule is a machine

Write $1$ for red and $0$ for black. Then the rule is a sum modulo $2$:

$$u_{k+5}=u_{k+2}+u_k .$$

What is needed to go on? Only the last five colours. So think of a machine with a window that shows five colours. At each step the first colour leaves the window at the left, and a new one comes in at the right. There are only $32$ windows. So sooner or later one of them comes again, and from there on everything repeats.

:::pause
Could the sequence run into a circle without the first window being part of it, as in $1,0,0,1,1,1,1,\dots$? Try to go *backwards*: which colour stood before a window?
+++
The rule can be solved for the oldest term: $u_k=u_{k+5}+u_{k+2}$ modulo $2$. So a window determines the one before it. Two different windows never lead to the same next window. So the first window that comes a second time is the first one of all.
:::

The window $00000$ leads to itself. A pack that contains it consists of black cards only. So a pack with a red card never shows it. There remain $31$ windows. *That is why there are at most $31$ cards.*

This is true for every rule of this kind. Let $F$ be a field with $q$ elements, and let the rule be

$$u_{k+n}=c_{n-1}u_{k+n-1}+\dots+c_1u_{k+1}+c_0u_k ,\qquad c_0\ne0 .$$

The condition $c_0\ne0$ says that the oldest term is really used. Then each sequence repeats from its beginning, after at most $q^n-1$ steps.

But is this number reached? It must be so for my pack, or the trick would fail. Let us try smaller ones.

:::pause
Take the rule $u_{k+3}=u_{k+1}+u_k$ modulo $2$ and begin with $0,0,1$. After how many steps does it repeat? And the rule $u_{k+3}=u_{k+2}+u_{k+1}+u_k$, with the same beginning?
+++
The first gives $0,0,1,0,1,1,1$ and then $0,0,1$ again. The period is $7=2^3-1$, the largest possible. The second gives $0,0,1,1$ and then $0,0,1$ again. The period is $4$.
:::

::drills machine

## One question instead of many windows

What distinguishes the good rules from the bad ones? To the rule belongs a polynomial. One replaces the term $u_{k+j}$ by $X^j$ and brings everything to one side:

$$f=X^n-c_{n-1}X^{n-1}-\dots-c_1X-c_0 .$$

For my pack it is $X^5-X^2-1$, or $X^5+X^2+1$ modulo $2$. The short rule with the period $4$ has $X^3+X^2+X+1=(X+1)^3$. It falls apart. The rule with the period $7$ has $X^3+X+1$, which is irreducible. So a reasonable guess is: the rule is good if the polynomial is irreducible.

:::pause no
Test the guess with $u_{k+4}=u_{k+3}+u_{k+2}+u_{k+1}+u_k$ modulo $2$. The polynomial $X^4+X^3+X^2+X+1$ is irreducible. Is the period $15$?
+++
Begin with $0,0,0,1$. The next terms are $1,0,0,0,1,1,\dots$. The sequence repeats after $5$ steps. So an irreducible polynomial is not enough.
:::

Look for other rules, good and bad:

::live fld-finite/rule

Something else must decide. Let us see what an irreducible polynomial gives us: [a field][^adjoin]. Let $K$ be the field that arises from $F$ when one adjoins a root $a$ of $f$. It has $q^n$ elements, and $1,a,\dots,a^{n-1}$ is a basis over $F$. In $K$ we have

[^adjoin]: The remainders of polynomials modulo $f$, with $a$ for the class of $X$. [How does one adjoin a root?](/read/dev.ring.quotient.kill.adjoin-root)

$$a^{k+n}=c_{n-1}a^{k+n-1}+\dots+c_1a^{k+1}+c_0a^k .$$

This is our rule. *The powers $1,a,a^2,\dots$ obey the rule.* Only they are not in $F$, but in the larger field $K$. How does one get a sequence in $F$ out of them?

:::pause
Let $\lambda:K\to F$ be a linear map over $F$, for example the one that reads off one coordinate. Show that $u_k=\lambda(a^k)$ obeys the rule. Do all sequences with this rule arise in this way?
+++
Apply $\lambda$ to the equation for the powers. As $\lambda$ is linear and the $c_j$ are in $F$, the equation remains true for the $u_k$.

All of them arise. Let $u$ obey the rule. As $1,a,\dots,a^{n-1}$ is a basis, there is exactly one linear $\lambda$ with $\lambda(a^k)=u_k$ for $k=0,\dots,n-1$. The two sequences $u_k$ and $\lambda(a^k)$ have the same first $n$ terms and the same rule. So they are equal.
:::

So every sequence is a *shadow* of the powers of $a$. The powers run round in the field, and $\lambda$ lets us see one coordinate of the journey.

If $a^r=1$, then the powers repeat after $r$ steps, and so does the shadow. Could the shadow repeat sooner? A shadow often shows less than the thing.

Suppose that $u_{k+r}=u_k$ for all $k$, and $u$ is not zero everywhere. Then $\lambda(a^{k}(a^r-1))=0$ for all $k$. The powers $a^k$ span $K$. So $\lambda$ vanishes on *all multiples* of the element $z=a^r-1$.

:::pause
What are the multiples of an element $z$ in a field, if $z\ne0$? What follows for $\lambda$?
+++
All elements: every $y$ is $\frac yz\cdot z$. So $\lambda$ would vanish everywhere, and the sequence would be zero everywhere. This was excluded. So $z=0$, that is, $a^r=1$.
:::

Here one sees what the irreducible polynomial is good for. In a field [there is no room][^ideals] for a small set that contains all multiples of its members. So the shadow is as long as the thing itself.

[^ideals]: In other words, a field has no ideals except $0$ and itself. For $f=(X+1)^3$ the remainders modulo $f$ form a ring with more ideals, and there the shadow can indeed be shorter than the period of the powers.

:::atom fld.power.longest-sequence | The period is an order
Let $F$ have $q$ elements, let $f=X^n-c_{n-1}X^{n-1}-\dots-c_0$ be irreducible over $F$ with $c_0\ne0$, and let $a$ be a root of $f$ in $K=F(a)$. Let $u$ be a sequence in $F$ with $u_{k+n}=c_{n-1}u_{k+n-1}+\dots+c_0u_k$ that is not zero everywhere.

(a) There is exactly one linear map $\lambda:K\to F$ with $u_k=\lambda(a^k)$ for all $k\ge0$.

(b) The least period of $u$ is the order of $a$, that is, the least $r\ge1$ with $a^r=1$.

(c) If this order is $q^n-1$, then among the windows $(u_k,\dots,u_{k+n-1})$ with $0\le k<q^n-1$ every word of length $n$ over $F$ occurs exactly once, except $00\ldots0$.
:::

For (c): the first $q^n-1$ windows are all different. For if two were equal, the sequence would repeat too soon. None of them is zero, and there are only $q^n-1$ words that are not zero.

Now the failure is explained. The root of $X^4+X^3+X^2+X+1$ satisfies $a^5=1$, because $(X-1)(X^4+X^3+X^2+X+1)=X^5-1$. So the period is $5$. The root of $X^4+X+1$ has the order $15$, and that rule is good.

::drills period

## A good rule for every length

Is there always a rule that reaches $q^n-1$? We need an element $a$ in a field with $q^n$ elements whose powers are all nonzero elements. [There is one][^generator], for the group of the nonzero elements is cyclic. Its minimal polynomial over $F$ has degree $n$, and this is the polynomial of a good rule.

[^generator]: [Why are the units modulo a prime cyclic?](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime) The proof holds for every finite field.

For $n=5$ and $q=2$ one does not even have to search. The order of $a$ divides $31$. As $31$ is a prime and $a\ne1$, the order is $31$. So *every* irreducible polynomial of degree $5$ modulo $2$ gives a pack of cards. For $n=4$ the number $15$ is not a prime, and there one has to look.

:::pause
$X^5+X^2+1$ must still be shown to be irreducible modulo $2$. A factor would have degree $1$ or $2$. Finish it.
+++
It has the value $1$ at $0$ and at $1$, so it has no factor of degree $1$. The only irreducible polynomial of degree $2$ is $X^2+X+1$. Modulo this polynomial $X^3=1$, so $X^5=X^2$ and $X^5+X^2+1=1\ne0$. So it is no factor.
:::

## Back to the cards

Here is the pack from the top, with $1$ for red:

$$0000100101100111110001101110101 .$$

There are $16$ red cards, for $16$ of the $31$ windows begin with a red card. That the second and the fifth person stood up means $01001$. This window occurs once.

For the trick I have to know the *names* of the cards. Let each window name its first card. The first colour is the colour of the card, red or black. The second one tells which of the two suits of this colour. The last three tell one of eight values. So $01001$ is a black card, of the second black suit, with the value $001$. This gives $32$ names. The name that belongs to $00000$ is not in the pack. A pack for a common card game with eight values has just $32$ cards, and one of them stays in my pocket.

And the next four cards? I calculate them. The rule gives me the next colours, and so the next windows: from $01001$ comes $0+0=0$, so the next window is $10010$, then $00101$, and so on.

:::pause yes
Is it possible to put the black card from my pocket back, somewhere, so that all $32$ windows of the ring are different?
+++
Yes. Somewhere on the ring stand four black cards in a row. Put the fifth among them. Then the window $00000$ occurs once. All the other windows are still there, each once. But now the rule is broken twice. After $10000$ it demands red, and after $00000$ it demands black for ever. So I must keep two exceptions in mind.
:::

Can one see without the field that five answers never agree at two places? Yes. If they did, the pack would be the same after a rotation by fewer than $31$ places. As $31$ is a prime, all cards would then have the same colour. All black is excluded, and all red breaks the rule. But this does not tell why such a pack exists. The field does.

::drills cards

:::recall guess
This was your guess about $31$ and $32$. How many cards would a pack have with *three* colours and a memory of four places, if the rule is as good as possible?
:::

:::write whole-proof proof | The shadow is as long as the thing, with nothing in front of you
Let $F$ be a finite field, $f=X^n-c_{n-1}X^{n-1}-\dots-c_0$ irreducible over $F$ with $c_0\ne0$, $K=F(a)$ with $f(a)=0$. Let $u$ be a sequence in $F$, not zero everywhere, with $u_{k+n}=c_{n-1}u_{k+n-1}+\dots+c_0u_k$ for all $k\ge0$. Prove that for $r\ge1$ the equation $u_{k+r}=u_k$ holds for all $k\ge0$ if and only if $a^r=1$.
+++ hint
Write $u_k=\lambda(a^k)$ with a linear map $\lambda:K\to F$.
+++ hint
If the sequence repeats after $r$ steps, on which elements does $\lambda$ vanish?
+++
The elements $1,a,\dots,a^{n-1}$ form a basis of $K$ over $F$. So there is a linear $\lambda:K\to F$ with $\lambda(a^k)=u_k$ for $0\le k<n$. From $f(a)=0$ we get $a^{k+n}=c_{n-1}a^{k+n-1}+\dots+c_0a^k$ for all $k\ge0$. So the sequence $\lambda(a^k)$ satisfies the same rule as $u$, and it has the same first $n$ terms. So $u_k=\lambda(a^k)$ for all $k\ge0$.

If $a^r=1$, then $u_{k+r}=\lambda(a^{k}a^r)=\lambda(a^k)=u_k$.

Conversely let $u_{k+r}=u_k$ for all $k\ge0$. Put $z=a^r-1$. Then $\lambda(za^k)=u_{k+r}-u_k=0$ for all $k\ge0$. As the $a^k$ span $K$, $\lambda(zy)=0$ for all $y\in K$. If $z\ne0$, every element of $K$ is of the form $zy$, and $\lambda=0$. Then $u$ would be zero everywhere, which is excluded. So $z=0$ and $a^r=1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear rule that looks $n$ places back over a field with $q$ elements, and really uses the oldest term, repeats after at most $q^n-1$ steps.
- If its polynomial is irreducible, each sequence is a linear shadow of the powers of a root $a$. The period is the order of $a$.
- So an irreducible polynomial is not enough for the longest period. The root must generate the whole group.
- To show that a shadow hides nothing, ask whether it can vanish on all multiples of one element $z$. In a field, if $z\ne0$, these multiples are everything.
:::

## Problems

::problem x.fld.power.memory

:::write fair-and-balanced proof | What chance would do
Let $u$ be a sequence modulo $2$ with a rule that looks $n$ places back and with the largest period $N=2^n-1$.

(a) How many ones and how many zeros are there in one period?

(b) Show that for each $s$ with $1\le s<N$ the sequence $v_k=u_{k+s}+u_k$ modulo $2$ is again $u$, only begun at another place.

(c) Lay the ring of $u$ upon itself, turned by $s$ places, where $1\le s<N$. At how many of the $N$ places do the two agree?
+++ hint
For (b): $v$ satisfies the same rule. Can it be zero everywhere?
+++
(a) By (c) of the theorem the windows of length $n$ in one period are all words of length $n$ except $00\ldots0$. So if $n\ge1$, the first digits of these windows are the $N$ terms of one period. There are $2^{n-1}$ words that begin with $1$, so there are $2^{n-1}$ ones. There remain $N-2^{n-1}=2^{n-1}-1$ zeros. (The theorem may be used, because the polynomial of a rule with the largest period is irreducible. One can also see it directly: the $N$ windows are different and not zero.)

(b) The rule is linear, so $v$ satisfies it. If $v$ were zero everywhere, then $u_{k+s}=u_k$ for all $k$, against the period $N$. So the first window of $v$ is not $00\ldots0$. So it occurs among the windows of $u$, say at the place $t$. Then $v_k=u_{k+t}$ for all $k$, because a window determines all that follows.

(c) They agree where $v_k=0$. By (b) and (a) there are $2^{n-1}-1$ such places in a period. They differ at $2^{n-1}$ places. So the number of agreements is as near to a half as possible, whatever $s$ is. This is used when one wants to find a weak echo in a noise.
:::

:::write differences proof | A set with all differences
Let $u$ be a sequence modulo $2$ with a rule that looks $3$ places back and with the period $7$. Let $D$ be the set of the places $k$ from $0$ to $6$ with $u_k=0$.

(a) Show that $D$ has $3$ elements.

(b) Show that every number from $1$ to $6$ is the difference of two elements of $D$ modulo $7$ in exactly one way.

(c) Take the seven remainders modulo $7$ as points and the seven sets $D+j$ as lines. Show that through any two different points there is exactly one line, and that any two different lines have exactly one point in common.
+++ hint
For (b), at how many places $k$ is $u_k=u_{k+s}=0$? Look at the pairs $(u_k,u_{k+s})$, and use the last problem.
+++
(a) In one period there are $2^{3-1}-1=3$ zeros.

(b) Let $1\le s\le6$. Let $x$ be the number of places with $u_k=u_{k+s}=0$ and $y$ the number with $u_k=u_{k+s}=1$. By the last problem the two agree at $3$ places, so $x+y=3$. There are $4$ places with $u_k=1$ and $4$ with $u_{k+s}=1$. There are $4$ places at which they differ, and at each of them exactly one of the two is $1$. So $4+4=2y+4$, hence $y=2$ and $x=1$. So there is exactly one $k$ with $k\in D$ and $k+s\in D$, that is, $s$ is a difference in exactly one way.

(c) Let $i\ne j$ be points. The line $D+t$ contains both exactly if $i-t$ and $j-t$ are in $D$. Their difference is $j-i=s\ne0$. By (b) there is exactly one pair $(k,k+s)$ in $D$, and so exactly one $t=i-k$. So there is exactly one line through $i$ and $j$. Now let $D+s$ and $D+t$ be two lines with $s\ne t$. A common point is $k+s=l+t$ with $k,l\in D$, so $k-l=t-s\ne0$, and by (b) there is exactly one such pair.
:::
