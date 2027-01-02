---
id: dev.cat.products.arrows.one-after-another
title: What must maps do before one can reason with nothing else?
status: draft
commission: the reading "what-maps-must-do" of the inquiry "through-maps" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.products.arrows.one-after-another/checks/
mathematics: dev.cat.products.arrows.one-after-another/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes: []
---

A lamp is red or blue, and it has two buttons. Each button says, for each state of the lamp, which state comes next. It can also leave a state as it is.

*The last press wins* is easy to build. The red button leads from both states to red, and the blue one from both to blue.

Now wire the lamp for a quiz, where *the first press wins*. After one press, a second press of either button must change nothing any more. This must hold in whatever state the lamp was at the start. And the two buttons must not do the same.

::live cat-products/own-lamp

:::pause
Red and blue alone are not enough. Why not, however one wires them? And what could a third state be good for?
+++
Look at a state to which some button leads. It was made by a press, so no press may change it any more.

If this is true of both states, then neither button ever changes anything, and the two do the same. If it is true of only one state, then both buttons lead to it from everywhere, and again they do the same.

So there must be a state to which no button leads. It means that nobody has pressed yet.
:::

Two states are not enough. A state to which some button leads may not change any more. So the two buttons can differ only at a state to which no button leads, and from there they lead to two different states. That makes three.

With a third state the quiz is easy. [From *dark*, red leads to red and blue leads to blue][^buzzer]. Nothing leads back to dark, and in red and in blue both buttons do nothing.

[^buzzer]: ![buzzer]
  The lamp for the quiz.

Both of our lamps obey a rule. It says which one button does the work of two, pressed one after the other. Can every such rule be built, if one may take as many states as one likes?

:::write guess line
Whatever it is that is done, "first this, then that" should obey some rules. Guess one or two of them in one line.
:::

## Three presses

Take three buttons $r$, $p$, $s$, for rock, paper, scissors. Rock beats scissors, scissors beat paper, and paper beats rock. Two different buttons, pressed one after the other, are to do what the winner does alone. The same button pressed twice is to do what it does once. This looks easier than the quiz, for now it does not even matter who was first.

:::pause
Press $p$, then $s$, then $r$. Which single button does the same?
:::

Scissors beat paper, so the first two presses do what $s$ does. Then comes $r$, and rock beats scissors. So the three presses do what $r$ does.

Now begin at the other end. The last two presses, $s$ and then $r$, do what $r$ does. Before them comes $p$, and paper beats rock. So the three presses do what $p$ does.

[But it was the same three presses.][^presses] From each state of the lamp they lead to one state and not to two. So $r$ and $p$ do the same in every state. Then $s$ does the same too: $s$ after $p$ does what $s$ does, $s$ after $r$ does what $r$ does, and we have just seen that it makes no difference whether $p$ or $r$ was pressed before. *No lamp has three different buttons that obey this rule, not even one with a million states.*

[^presses]: ![presses]
  Above, the first two presses are replaced first. Below, the last two.

What has the lamp against this game? Write $g \circ f$ for the button that does the work of first $f$, then $g$. Press $f$, $g$ and $h$, one after the other. A state $x$ becomes $f(x)$, then $g(f(x))$, and then $h(g(f(x)))$. The lamp knows nothing of brackets. So $h \circ (g \circ f)$ and $(h \circ g) \circ f$ do the same in every state, and if different buttons do different things, then

$$h \circ (g \circ f) = (h \circ g) \circ f .$$

:::recall guess
The brackets must not matter. You wrote:
:::

Two other guesses are tempting. That the order of two presses does not matter? It does in the quiz, which can be built, and it does not [in this game][^game], which cannot. That each press can be undone? In the quiz no press leads back to dark.

[^game]: So the law about brackets does not follow from $x \circ y = y \circ x$ and $x \circ x = x$. [How one shows such a thing in general](/read/dev.alg.laws.derivation.rock-scissors-paper).

## A rule builds its own lamp

Now turn it round. Somebody hands you a rule, perhaps for a thousand buttons. For any two buttons $f$ and $g$ it names a button $g \circ f$, and the brackets never matter. There is no lamp, and nobody tells you about any states. Can you build one?

:::pause
Look at the lamp for the quiz once more. What does it remember? Where could you take the states from, if you have nothing but buttons?
+++
It remembers what has been done so far: red first, or blue first, or nothing. So the buttons themselves can serve as states, together with one more for "nothing yet".
:::

*A state is what has been done so far.* Take the buttons as states, and one more state, dark, for nothing. In the dark, $f$ leads to the state $f$. If $u$ is what has been done so far, then $f$ leads from $u$ to $f \circ u$.

Does this lamp obey the rule? Start in the state $u$. First $f$ and then $g$ lead to $g \circ (f \circ u)$. The button $g \circ f$ leads to $(g \circ f) \circ u$. These are equal, because the brackets do not matter. From dark, both ways lead to $g \circ f$. And different buttons do different things, for in the dark they already part.

> A rule that names one button for every two can be carried out by a lamp in which different buttons do different things exactly if the brackets do not matter.

::live cat-products/own-rule

Only one thing is special in this lamp, the dark. Let us give it a name too. Add a button $1$ that does nothing, with $1 \circ f = f = f \circ 1$. The brackets still do not matter, because a $1$ among three buttons can simply be left out. Now the buttons are all the states there are, and dark is the state $1$: nothing has been done.

## Arrows with two ends

A button leads from the states of a lamp to the states of the same lamp. Most maps lead from one set to another, for example from words to letters, if each word goes to its first letter, and from letters to numbers, if each letter goes to its place in the alphabet. These two can be done one after the other, but only in this order. So for maps in general one has to say where each of them begins and where it ends. And each set needs its own map that does nothing.

:::atom cat.products.arrows | Categories
A *category* consists of *objects* and of *arrows*, also called *morphisms*, each from one object to one object. We write $f : A \to B$ if $f$ goes from $A$ to $B$. Moreover

- for any two arrows $f : A \to B$ and $g : B \to C$ there is an arrow $g \circ f : A \to C$, their *composite*, read "first $f$, then $g$";
- for each object $A$ there is an arrow $1_A : A \to A$, its *identity*.

Two laws hold. For all $f : A \to B$, $g : B \to C$ and $h : C \to D$ [the brackets do not matter][^brackets]:

$$h \circ (g \circ f) = (h \circ g) \circ f ,$$

and $1_B \circ f = f = f \circ 1_A$ for every $f : A \to B$.
:::

[^brackets]: ![brackets]
  Whichever bow one takes, one has done first $f$, then $g$, then $h$. The law is called *associativity*.

All [sets][^sets] with all maps between them form a category. But the definition does not say what an object is made of, nor what an arrow does. It only says which arrow does the work of two. Samuel Eilenberg and Saunders Mac Lane [introduced categories in 1945][^paper].

[^paper]: In their paper "General theory of natural equivalences".

[^sets]: All sets together [do not form a set](/atom/cat.size.russell). So we speak of "the objects" and do not ask for a set of them.

An identity is known only by what it does to other arrows. Could an object have two of them?

:::pause yes
Let $i : A \to A$ be an arrow with $i \circ f = f$ for every arrow $f$ that ends at $A$. Must $i$ be $1_A$?
+++
Yes. Among the arrows that end at $A$ there is $1_A$ itself, and this one is enough.
:::

Press $i$ in the dark, that is, take $f = 1_A$. Then $i \circ 1_A = 1_A$. But $i \circ 1_A = i$, because $1_A$ changes nothing either. [So $i = 1_A$.][^met]

:::atom cat.iso.identity-unique | One object, one identity
If an arrow $i : A \to A$ satisfies $i \circ f = f$ for every arrow $f$ that ends at $A$, then $i = 1_A$.
:::

[^met]: *The same argument* shows that [a group has only one identity](/read/dev.grp.foundations.units-of-a-monoid.undo): let the two candidates meet in one product. There every two elements can be multiplied. Here one needs that $i$ and $1_A$ begin and end at the same object.

::drills laws

## A switch and an alarm

Suppose that you have a list of all objects and all arrows, with their beginnings and ends, and that you know which arrows are the identities. Do you know the category?

:::pause
Take a single object and two arrows from it to itself, the identity $1$ and another arrow $a$. Which of the four composites are forced, and what can the others be?
+++
$1 \circ 1 = 1$, $1 \circ a = a$ and $a \circ 1 = a$ are forced. Only $a \circ a$ is open. It is an arrow of the list, so it is $1$ or $a$.
:::

:::atom cat.group.composition-is-data | Is a list of arrows enough?
*"Whoever knows the objects, the arrows with their ends, and the identities knows the category."*

Take one object with the arrows $1$ and $a$. [Both $a \circ a = 1$ and $a \circ a = a$ give a category][^switch], for both are the rules of a lamp that is dark or lit. In the first, $a$ is a light switch, and pressing it twice is as good as nothing. In the second, $a$ is an alarm button. It lights the lamp, and a second press leaves it lit. So the same list belongs to two categories.
:::

[^switch]: ![switch]
  The button $a$ as a switch, and as an alarm.

So how arrows are composed is part of the category, like the arrows themselves.

If a category has a single object, all its arrows can be composed with each other. If they also form a set, this is a [monoid][^monoid]: the buttons of one lamp, with the button $1$.

[^monoid]: A set with an operation such that $(ab)c = a(bc)$, and with an element $e$ such that $ea = a = ae$. [For example](/read/dev.grp.foundations.units-of-a-monoid.undo) the whole numbers with multiplication.

::drills data

## What do they move?

Suppose that somebody shows you arrows and a way to compose them, and claims that this is a category. Must you test the brackets for all triples? There may be infinitely many. The lamp shows a shorter way. *Look for something that the arrows move.* Suppose that composites do the work of two arrows, one after the other, that the identities do nothing, and that different arrows from $A$ to $B$ do different things. Then both laws hold by themselves, because their two sides do the same.

**Sets with structure.** Often the arrows are maps from the start. Then no equation can go wrong. The only thing that can go wrong is that an arrow is *missing*.

:::atom cat.examples.concrete-laws | Two checks are enough
Let some objects be given, and for each a set. For any objects $A$ and $B$ let it be said which maps from the set of $A$ to the set of $B$ are *allowed*. Suppose that

1. the identity map of each object is allowed from it to itself;
2. if $f$ is allowed from $A$ to $B$ and $g$ from $B$ to $C$, then $g \circ f$ is allowed from $A$ to $C$.

Then the objects form a category, with the allowed maps as arrows. An arrow is a map together with its two objects, so the same map between other objects is another arrow.
:::

The second check takes one line. For homomorphisms of groups, the maps with $f(xy) = f(x)f(y)$, it is

$$\begin{aligned} g(f(xy)) &= g(f(x)f(y)) \\ &= g(f(x))\,g(f(y)) , \end{aligned}$$

and for ordered sets with the maps that keep the order, $x \le y$ gives $f(x) \le f(y)$, and this gives $g(f(x)) \le g(f(y))$. Linear maps between vector spaces and [continuous maps](/read/dev.top.limits.continuity.open-sets-only) between spaces [pass both checks][^zero] as well. In each of these subjects that line is among the first exercises, and it looks like a formality. It is what allows one to reason with arrows there.

[^zero]: The first check can fail and there may still be a category. On the real numbers, the map $x \mapsto 0$ alone is a category with one arrow. It is its own identity, though it is not the identity map.

::drills checks

**Tables of numbers.** A birthday takes $2$ cakes and $1$ loaf of bread, a picnic $1$ cake and $3$ loaves. So $x$ birthdays and $y$ picnics take

$$\begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}\begin{pmatrix} x \\ y \end{pmatrix} = \begin{pmatrix} 2x + y \\ x + 3y \end{pmatrix}$$

cakes and loaves. In this way a table of numbers, a *matrix*, moves columns. With $m$ columns and $n$ rows it makes a column of $n$ numbers out of a column of $m$ numbers, and we write $A : m \to n$.

:::pause
A cake takes $3$ eggs and $2$ cups of flour, a loaf takes $1$ egg and $4$ cups. Which one table leads from birthdays and picnics directly to eggs and cups?
+++
One birthday takes $3 \cdot 2 + 1 \cdot 1 = 7$ eggs and $2 \cdot 2 + 4 \cdot 1 = 8$ cups. This is the first column. One picnic takes $3 \cdot 1 + 1 \cdot 3 = 6$ eggs and $2 \cdot 1 + 4 \cdot 3 = 14$ cups. So

$$\begin{pmatrix} 3 & 1 \\ 2 & 4 \end{pmatrix}\begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix} = \begin{pmatrix} 7 & 6 \\ 8 & 14 \end{pmatrix} .$$
:::

[Every way from a birthday to the eggs counts][^party], the one through the cakes and the one through the loaves. That is why one multiplies "rows times columns" and adds.

[^party]: ![party]
  Two ways lead from a birthday to eggs, with $2 \cdot 3$ and $1 \cdot 1$ eggs.

:::atom cat.examples.matrices | The product of two tables
Let $A : m \to n$ and $B : n \to p$ be tables of real numbers. There is exactly one table $BA : m \to p$ that does the work of first $A$ and then $B$. Its entry in row $i$ and column $j$ is

$$b_{i1}a_{1j} + b_{i2}a_{2j} + \cdots + b_{in}a_{nj} .$$
:::

There is no choice. Put in $1$ at place $j$ and $0$ elsewhere, and out of a table comes its column $j$. So column $j$ of $BA$ is what $B$ makes of column $j$ of $A$. This gives the formula, and it shows that different tables of the same shape do different things. The table found in this way is right for every other column too, since tables turn sums into sums and multiples into multiples.

So the numbers $1, 2, 3, \dots$ are the objects of a category, with tables as arrows. With the formula the law about brackets is a calculation with double sums. Now it costs nothing.

:::write whole-proof proof | The laws for tables, without a sum
Two tables of the same shape that do the same work are equal, and for tables $A : m \to n$ and $B : n \to p$ the table $BA$ does the work of first $A$, then $B$. Use only this, and the table $I_n$ that leaves every column of $n$ numbers as it is. Prove that $C(BA) = (CB)A$ for $C : p \to q$, and that $I_nA = A = AI_m$. Say each time what comes out for a column that is put in.
+++
Let $v$ be a column of $m$ numbers. The table $C(BA)$ first does the work of $BA$, which is first $A$ and then $B$. So out of $v$ comes first $Av$, then $B(Av)$, and then $C(B(Av))$. The table $(CB)A$ first makes $Av$, and then does the work of $CB$, which makes $C(B(Av))$. Both do the same to every $v$, and they have the same shape, with $q$ rows and $m$ columns. So they are equal.

$I_nA$ makes $Av$ and then leaves it as it is. $AI_m$ leaves $v$ as it is and then makes $Av$. So both do the work of $A$, and have its shape.
:::

Tables of the same shape could also be multiplied entry by entry. There too the brackets do not matter, and the table full of ones changes nothing. So the tables with two rows and two columns, as arrows from one object to itself, also belong to two categories. Here even the arrow that does nothing is another one each time. But entry by entry does not say how many eggs one needs.

::drills tables

**Relations.** Some people speak some languages, and some languages are spoken in some towns. [Who can talk to somebody in which town?][^languages] A *relation* from a set $A$ to a set $B$ is a choice of pairs $(a, b)$, with any number of pairs for one $a$, or none.

[^languages]: ![languages]
  The first person can talk to somebody in the town $u$ through $p$ and through $q$. The second speaks only $r$, which nobody speaks in these towns.

:::atom cat.examples.relations | Relations one after another
Let $R$ be a relation from $A$ to $B$, and $S$ a relation from $B$ to $C$. The composite $S \circ R$ consists of all pairs $(a, c)$ for which there is some $b$ in $B$ with $(a, b)$ in $R$ and $(b, c)$ in $S$. With the pairs $(a, a)$ as identities, sets and relations form a category.
:::

:::pause
A relation is not a map. One person may speak three languages, or none. What does a relation from $A$ to $B$ move nevertheless?
+++
It moves *sets* of people to sets of languages: a group of people to all the languages that somebody in the group speaks.
:::

So let $R$ send each part $U$ of $A$ to the set of all $b$ that belong to some $a$ in $U$. Composites do the work of two: somebody in $U$ speaks a language that is spoken in the town. The pairs $(a, a)$ change no part. And different relations do different things, already to the parts with a single element. So the laws hold.

Compare this with the cakes. There one goes through everything in the middle, multiplies along each way and adds the ways up. Here one says *and* along each way and *or* between the ways. Write a relation between finite sets as a table, with a column for each $a$ and a row for each $b$, with $1$ for a pair of the relation and $0$ elsewhere. Then the product, with the table of $S$ on the left, counts the ways through the middle. The composite keeps only whether there is one.

**Orders.** Take the numbers $1, 2, 3, \dots$, with one arrow from $a$ to $b$ if $a \le b$, and none otherwise. Such an arrow is just the fact that $a \le b$.

:::atom cat.order.thin | An order is a category
Let $\preccurlyeq$ be a relation on some objects. Take one arrow from $a$ to $b$ if $a \preccurlyeq b$, and no other arrows. These are the arrows of a category exactly when

- $a \preccurlyeq a$ for every $a$;
- if $a \preccurlyeq b$ and $b \preccurlyeq c$, then $a \preccurlyeq c$.
:::

Such a relation is called a *preorder*. Two different objects may each stand before the other. The first condition provides the identities and the second the composites. And two arrows from $a$ to $d$ are always equal, because there is at most one. So every equation between them holds by itself.

Conversely, the objects of any category are ordered in this loose sense by the words "there is an arrow from $A$ to $B$". An order knows *whether* one gets from $A$ to $B$. A category knows *in which ways*.

::drills not-maps

## Arrows move arrows

Maps move elements, tables move columns, relations move parts of sets. An arrow $a \le b$ moves nothing. Or does it?

:::pause
In the lamp that a rule builds, what do the buttons move? Do the same in any category. What does an arrow $f : A \to B$ move, and where to?
+++
The buttons move the states, and the states are the buttons themselves. So $f$ moves arrows. It can be put after an arrow $u$ exactly if $u$ ends at $A$, and then $f \circ u$ ends at $B$.
:::

Over each object $A$ put [all arrows that end at $A$][^over], and let $f : A \to B$ send $u$ to $f \circ u$. What does this need? Three equations, and each has a job of its own.

- $(g \circ f) \circ u = g \circ (f \circ u)$: the composite does the work of two.
- $1_A \circ u = u$: the identity does nothing.
- $f \circ 1_A = f$: different arrows from $A$ to $B$ do different things, for they send $1_A$ to different arrows.

These are the laws of a category, and nothing else.

[^over]: ![over]
  The arrow $f$ carries $u$, $v$ and $1_A$, which end at $A$, to $f \circ u$, $f \circ v$ and $f$, which end at $B$.

> In a category let the arrows that end at each object form a set. Then every arrow $f : A \to B$ is a map, from the set of arrows that end at $A$ to the set of arrows that end at $B$. Composites become composites of maps, identities become identity maps, and different arrows from $A$ to $B$ become different maps.

So nobody chose the two laws by taste. Arrows that form sets obey them exactly if they can be read as maps. *And what an arrow moves is always at hand: the arrows before it.*

For a group this is [Cayley's theorem](/read/dev.grp.actions.regular.two-translations). Carried further, the same idea is the [*Yoneda lemma*](/read/dev.cat.natural.power-maps.a-rule-for-everyone).

:::pause
Can one of the three equations be spared? Take two different arrows $1$ and $a$ from one object to itself. Compose them first by the rule $x \circ y = x$, and then by the rule $x \circ y = y$. Which equation fails each time, and what do the buttons of the lamp do?
+++
With $x \circ y = x$ only the second equation fails: $1 \circ a = 1$. Each button resets the lamp to its own state, whatever has been before, and so does the button $1$.

With $x \circ y = y$ only the third fails: $a \circ 1 = 1$. No button does anything, and so $a$ and $1$ do the same.
:::

None can be spared. The rule $x \circ y = x$ breaks only the second equation, and $x \circ y = y$ only the third. And rock, paper, scissors, with a button $1$ added, breaks only the first.

What becomes of an order? Take the divisors of $6$, with an arrow from $a$ to $b$ if $a$ divides $b$. Over $b$ stand the arrows that end at $b$, one for each divisor of $b$. So [$2$ becomes $\{1, 2\}$, and $6$ becomes $\{1, 2, 3, 6\}$][^divisors]. And the arrow from $2$ to $6$ sends each divisor of $2$ to itself, as a divisor of $6$. The arrow that seemed to move nothing has become the map that puts one set into the other.

[^divisors]: ![divisors]
  Each divisor of $6$, as the set of its own divisors. An arrow puts one set into another.

## No equation is missing

Round a number down, and round the result down again. The second time nothing happens. Why? Rounding down means going from the real numbers to the whole numbers, by a map $l$, and back among the real numbers, by the map $f$ that leaves each whole number as it is. Whole numbers are not changed by rounding, so $l \circ f = 1$.

:::pause
Let $f : A \to B$ and $l : B \to A$ be arrows of any category with $l \circ f = 1_A$, and let $e = f \circ l$. Show that $e \circ e = e$. Where do you use the laws?
+++
$e \circ e = (f \circ l) \circ (f \circ l) = f \circ \bigl((l \circ f) \circ l\bigr) = f \circ (1_A \circ l) = f \circ l = e$. The second step moves brackets, and the last but one uses the identity.
:::

In $f \circ l \circ f \circ l$ the two in the middle cancel, and $f \circ l$ is left. This is no longer about rounding. Write a number together with its double, and then keep only the difference:

$$F = \begin{pmatrix} 1 \\ 2 \end{pmatrix} , \qquad L = \begin{pmatrix} -1 & 1 \end{pmatrix} .$$

Here $LF = -1 + 2 = 1$. So without multiplying you know that the table

$$E = FL = \begin{pmatrix} -1 & 1 \\ -2 & 2 \end{pmatrix}$$

satisfies $EE = E$, and that its hundredth power is $E$ too.

Was it luck that the two laws were enough here? Perhaps there is some other equation that all maps obey, and that does not follow from the laws. Then one day a proof with arrows would stop, for want of a third law.

> Suppose that some equations between composites of arrows force another one whenever the objects are sets and the arrows are maps. Then they force it in every category.

*Why.* Let the given equations hold for some arrows of a category. Over each object $A$ put only those arrows that end at $A$ and are composites of the named ones, and $1_A$. They form a set, however large the category is. Each named arrow now moves these arrows, as before, and so it is a map. For these maps the given equations hold, since composites become composites. So the last equation holds for them too: its two sides, $p$ and $q$, do the same to every arrow. Let them do it to $1_A$. Then $p = p \circ 1_A = q \circ 1_A = q$.

So for equations one may think of elements in every category, even where there are none. And whoever doubts an equation need not look further than sets for a counterexample. Does $l \circ f = 1$ force $f \circ l = 1$? No, for $3.7$ is rounded down to $3$.

**The delete key.** Would finite sets be enough too? Take a keyboard with the letters $a$ and $b$ and a delete key $d$. [Its states are the texts on the screen][^texts], of any length. A letter adds itself at the end. Delete takes the last letter away, and does nothing if there is none. So $d \circ a = 1$ and $d \circ b = 1$: each letter can be taken back at once. But first delete and then $a$ turns $bb$ into $ba$.

[^texts]: ![texts]
  Each letter leads up to a longer text. Delete, in red, leads back down. On the empty text it does nothing.

A real telephone has room for only so much.

:::pause
Is there a lamp with only finitely many states that has such buttons, with $d \circ a = 1$ and $d \circ b = 1$, where $a$ and $b$ do different things?
:::

There is none. The button $a$ leads from different states to different states, since $d$ brings each of them back. If there are only finitely many, then $a$ leads to every state. So each state is $a(x)$ for some $x$, and there delete leads to $x$, and then $a$ leads back. This means that $a \circ d = 1$ as well, and now the brackets do the rest:

$$b = (a \circ d) \circ b = a \circ (d \circ b) = a .$$

*If the memory is finite and delete takes back every letter in every state, then all letters do the same.* So with a finite memory and two different letters there is always a state in which delete does not take back what was typed. Suppose that there is room for a hundred letters. When it is full, the next letter does not appear, and delete then takes away an older one.

So finite sets are not enough. For maps of a finite set to itself, $d \circ a = 1$ and $d \circ b = 1$ force $a = b$. The laws do not, and to see it one needs an infinite set.

:::pause no
Between two sets there is always a map, at least in one of the two directions. Is there always an arrow, in at least one direction, between two objects of a category?
+++
Take the positive whole numbers, with an arrow from $a$ to $b$ if $a$ divides $b$. Neither of $2$ and $3$ divides the other.

(For sets it is true. If $B$ is not empty, send all of $A$ to one element of $B$. If $B$ is empty, the empty map leads from $B$ to $A$.)
:::

This is the border. The theorem speaks of arrows that are given, and of when they are equal. It does not say that an arrow *exists*. Take divisibility again, now for all positive whole numbers. No arrow leads from $2$ to $3$, and none from $3$ to $2$. There are maps between the set of arrows over $2$ and the set of arrows over $3$, but no arrow of the category belongs to them.

::drills transfer

One question of this kind is asked everywhere. When does an arrow have another one that leads back and undoes it on both sides? Then its two ends are [the same, as far as arrows can tell](/read/dev.cat.iso.concrete.there-and-back).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find out whether a rule can be true of maps, do any three things one after the other, and set the brackets in two ways.
- If nothing is there to be moved, let the arrows move the arrows before them. A state is what has been done so far.
- To see that the laws hold, look for something that the arrows move: composites one after the other, identities not at all, and different arrows from $A$ to $B$ differently. For sets with structure, check only that identities and composites are allowed.
- An order says whether one gets from $A$ to $B$. A category says in which ways, and which ways are the same.
- How arrows are composed is part of a category. The list of arrows need not decide it.
- What equations between composites force for all sets and maps, they force in every category. Finite sets are not enough for this. That an arrow exists is another matter.
:::

## Problems

:::write chances proof | Tables of chances
Call a table with real entries a *table of chances* if no entry is negative and the numbers in each column add up to $1$. For example, the columns stand for today's weather, the rows for tomorrow's, and the entries for the chances. Show that the numbers $1, 2, 3, \dots$ with the tables of chances as arrows form a category. How many arrows are there from $m$ to $1$?
+++
Composing is multiplying tables, and there the laws hold. So we need only that the identities and the products are tables of chances. The identity table has one $1$ in each column and $0$ elsewhere. Let $A : m \to n$ and $B : n \to p$ be tables of chances. The entries of $BA$ are sums of products of numbers that are not negative, so they are not negative. The sum of column $j$ of $BA$ is the sum of all $b_{ik}a_{kj}$ over $i$ and $k$. For a fixed $k$ the $b_{ik}$ add up to $1$, and $a_{kj}$ is left. And the $a_{kj}$ add up to $1$.

An arrow from $m$ to $1$ has one row, and each column has the sum $1$. So all its entries are $1$, and there is exactly one.
:::

::problem x.cat.maps.is-it-a-category

:::write trips proof | Trips of ten roads
There are two towns, $X$ and $Y$. One road leads from $X$ round a lake back to $X$, one road leads from $X$ to $Y$, and one from $Y$ to $X$. All are one-way. In how many ways can one travel from $X$ to $X$ along ten roads, if a road may be used again and again? Find the number with a table, and prove for any number of towns that your method is right.
+++
A product of tables adds up all ways through the middle. So let the towns be the middle, and let the entry $a_{ij}$ of a table $A$ be the number of roads from the town $j$ to the town $i$. Write $A^2 = AA$, $A^3 = AA^2$ and so on. *The entry of $A^n$ in row $i$ and column $j$ is the number of trips of $n$ roads from $j$ to $i$.*

For $n = 1$ this is the definition. Suppose it holds for $n$. A trip of $n + 1$ roads from $j$ to $i$ is a trip of $n$ roads from $j$ to some town $k$, and then a road from $k$ to $i$. For each $k$ there are as many of these as the product of $a_{ik}$ and the number of trips from $j$ to $k$. Adding over all $k$ gives the entry of $AA^n = A^{n+1}$.

Here $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$, with $X$ first. One finds $A^2 = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$, $A^4 = \begin{pmatrix} 5 & 3 \\ 3 & 2 \end{pmatrix}$ and $A^5 = \begin{pmatrix} 8 & 5 \\ 5 & 3 \end{pmatrix}$. Because the brackets do not matter, $A^{10} = A^5A^5$, and its entry at the top left is $8 \cdot 8 + 5 \cdot 5 = 89$. So there are $89$ trips.
:::

:::write six-cards proof | Six cards
Six buttons obey a rule in which the brackets do not matter. One of them, called $1$, does nothing: $1 \circ f = f = f \circ 1$. And every button can be undone: for each $f$ there is a button $g$ with $g \circ f = 1 = f \circ g$. Show that a deck of six cards can carry out the rule. That is, one can give each button a shuffle of the six cards, so that different buttons get different shuffles, and $g \circ f$ gets the shuffle of $f$ followed by the shuffle of $g$.
+++
We know nothing about the rule, so it is no use to look for clever shuffles. The cards have to come from the rule itself. There are six cards and six buttons, so let the places of the cards be the buttons.

Let $f$ bring the card in the place $u$ to the place $f \circ u$. This is a shuffle if no two cards come to the same place. Let $g$ undo $f$. From $f \circ u = f \circ v$ it follows that $u = g \circ (f \circ u) = g \circ (f \circ v) = v$. So different places go to different places, and since there are only six, every place is filled.

First $f$ and then $g$ bring the card in the place $u$ to $g \circ (f \circ u) = (g \circ f) \circ u$, as the shuffle of $g \circ f$ does. And the card in the place $1$ comes to $f$, so different buttons get different shuffles.

Nothing depends on the number six. This is [Cayley's theorem](/read/dev.grp.actions.regular.two-translations): every group is a group of permutations. Sometimes fewer cards are enough: the six shuffles of three cards obey such a rule, and they need only three.
:::

:::write other-side proof | The arrows that come after
We let an arrow move the arrows that come before it. Now let it move those that come after it. In a category let the arrows that begin at each object form a set, and let $f : A \to B$ send each arrow $v$ that begins at $B$ to $v \circ f$. Which of the three jobs are still done, and which is done differently? Show with this that one gets a category again if one turns all arrows round, and say what its composites are.
+++
The arrow $v \circ f$ begins at $A$. So $f$ now gives a map $f^*$ in the other direction, from the arrows that begin at $B$ to those that begin at $A$.

The identity does nothing, since $v \circ 1_A = v$. Different arrows from $A$ to $B$ do different things, since $f^*$ sends $1_B$ to $f$. And for $g : B \to C$ and an arrow $w$ that begins at $C$ we have $w \circ (g \circ f) = (w \circ g) \circ f$. So the composite still does the work of two, but in the other order: first $g^*$, then $f^*$.

Now turn the arrows round. Take the same objects, and for each $f : A \to B$ one arrow $\bar f : B \to A$. After $\bar g : C \to B$ one can do $\bar f : B \to A$. Let the composite be $\bar f \circ \bar g = \overline{g \circ f}$, and let $\overline{1_A}$ be the identity of $A$. Then $\bar f$ moves the arrows that begin at $B$, by $f^*$. We have just seen that composites do the work of two, that identities do nothing, and that different arrows with the same ends do different things. So both laws hold.

This is the *opposite* category, written $\mathcal C^{\mathrm{op}}$ if the first one is $\mathcal C$. (Its laws are also those of $\mathcal C$, read from right to left. So one does not need that the arrows form sets.)
:::

:::write games proof | Which games have a lamp?
A game has some moves, at least two and perhaps infinitely many. Of any two different moves exactly one beats the other. Give each move a button. As with rock, paper, scissors, two different buttons pressed one after the other do what the winner does alone, and a button pressed twice does what it does once. For which games is there a lamp in which different buttons do different things?
+++
A first try is to play with small games. With two moves a lamp is always possible, and with three it fails for rock, paper, scissors. One could now try four moves, but there are $64$ such games. It is better to ask what went wrong with three: $s$ beat $p$, $r$ beat $s$, and $r$ did not beat $p$.

*Answer.* There is a lamp exactly if the moves are ordered by strength: if $x$ beats $y$ and $y$ beats $z$, then $x$ beats $z$. In other words, no three moves of the game play rock, paper, scissors.

*If there are such three moves*, $r$ beats $s$, $s$ beats $p$ and $p$ beats $r$, then the three presses $p$, $s$, $r$ show as before that in every lamp $r$ and $p$ do the same.

*If there are none*, let $x$ beat $y$ and $y$ beat $z$. Then $x$ and $z$ are different, because $y$ beats $z$ and does not beat $x$. And $z$ does not beat $x$, for otherwise the three would play rock, paper, scissors. So $x$ beats $z$. Now take any three buttons $f$, $g$, $h$. One of them is the strongest, that is, it beats the others that are different from it. Both $h \circ (g \circ f)$ and $(h \circ g) \circ f$ are this strongest one, since it wins every comparison in which it takes part. So the brackets do not matter, and the rule builds its own lamp.

So rock, paper, scissors is not one bad game among many. It is the only thing that can go wrong. Of the $64$ games with four named moves, $24$ have a lamp, one for each way to order the moves by strength.
:::
