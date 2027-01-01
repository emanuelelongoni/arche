---
id: dev.set.choice.prediction.lamp-without-a-law
title: Can the past tell what happens now, if there is no law at all?
status: draft
commission: the reading "what-comes-next" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.prediction.lamp-without-a-law/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

A lamp can shine in different colours. At *every* moment of time, on the whole line of the real numbers, it has one of them. There is no law behind it. The colours may jump as they like, and what the lamp does at one moment says nothing about any other. They may have been found with coins, or by somebody who wants to annoy you.

At each moment you have seen everything that was before. You have not yet seen what is now. You must name the colour of this moment. The method by which you do it has to be fixed before everything begins.

:::write guess line | How often can one be right?
Is there a method with which you are right at most moments, *whatever* the lamp does? At how many moments will you be wrong, in the worst case?
:::

One would say that the past is of no use here. It contains no hint. If there are two colours, one might hope to be right half of the time by luck, and an enemy will spoil that too.

## One step after the other

Let us first take other moments. Let there be no others than $0,1,2,\dots$, and two colours. Here common sense is right. The enemy knows your method. At the moment $0$ the method names a colour, and the lamp takes another one. At the moment $1$ you know what was at $0$, your method names a colour, and the lamp takes another one. So it goes on. You are wrong *at every moment*.

:::pause
Why can the enemy not do the same on the whole line of real numbers, one moment after the other?
+++
There is no next moment. To spoil the forecast for the moment $t$, the enemy has to know what you will say at $t$. This depends on everything before $t$, and it has to be fixed already. On the line between any two moments there are others. The enemy does not know where to begin.
:::

So the order of the moments plays a part. We keep this in mind.

## Believe the first one that fits

A *history* says for every moment which colour the lamp has. There is a huge set of possible histories, and the true one is among them. You do not know which it is. But at the moment $t$ you know how it runs before $t$. Many histories run like this before $t$, and they say quite different things about the moment $t$ itself.

Now decide, once and for all, *which histories you prefer to believe*. Put them all in a row. And then always believe the first history in the row that fits what you have seen. At the moment $t$ name the colour that this history has at $t$.

Here is a small case, in which one can do it. There are $24$ moments and two “colours”, on and off. In the row stand first the simplest histories: always off, always on, then those that change after every moment, and so on. The longer one needs to describe a history, the later it stands. Choose what the lamp does. Then go through the moments, by dragging the number of the moment.

::live choice/forecast

Try to annoy the forecaster. You will succeed, since these are moments with a next one. The enemy can do it every time. But look at the beliefs that are refuted one after the other. None of them ever comes back, and their descriptions never become shorter. *After an error every later belief stands later in the row.*

[Let us see why.][^beliefs] Let $h$ be the true history. At the moment $s$ you believe $h_s$, and at a later moment $t$ you believe $h_t$. The history $h_t$ agrees with the truth before $t$, and so also before $s$. So at the moment $s$ it would have fitted too. But you believed the *first* one that fits. So $h_s$ stands before $h_t$ in the row, or they are the same. And if you were wrong at $s$, they are not the same. For $h_t$ has at the moment $s$ the true colour, and $h_s$ has not.

[^beliefs]: ![beliefs]
  Below is the true lamp, and above it are the beliefs, one for each of the first four errors. Each belief follows the truth up to its cross. The next one follows it further, and so it would have fitted before too. It was not taken, because it stands later in the row.

> If you are wrong at $s$, every belief that you have later stands later in the row than $h_s$.

## Errors have a first one

For this to work there must be a *first* history that fits. This is certain if every non-empty set of histories has a first element in the row, and we shall need it once more for the errors. Such a row is a *well-ordering*, and [with the axiom of choice there is one for every set](/read/dev.set.choice.climb.four-numbers-at-most). The axiom does not say how it looks for the histories on the line. But there is one, and we take it.

Now look at the set of all moments at which you are wrong, and take any non-empty part $E$ of it. To each moment in $E$ belongs a belief. Among these beliefs one stands first in the row. Let it belong to the moment $r$. Could there be another moment $s$ in $E$ before $r$? You were wrong at $s$, so $h_s$ would stand before $h_r$. But $h_r$ was the first. So $r$ is the *first moment* of $E$.

So *the set of your errors is itself well-ordered*, by time. It may be infinite. But every non-empty part of it has a first moment.

What does such a set of moments look like on the line? After each error, except perhaps a last one, there is a *next* error, for the later ones have a first. Between the two lies [an interval without any][^gaps]. If there is a last error $w$, take for it the interval from $w$ to $w+1$. In each of these intervals there are fractions. Take the one that comes first in a fixed list of all fractions, and nothing has to be chosen. Different errors have different intervals, which do not overlap, and so different fractions. But the fractions fit into a list, and so the errors do too.

[^gaps]: ![gaps]
  Errors on the line of time. After each one comes a stretch without errors. They may crowd together towards a moment from the left, but never from the right.

:::atom set.choice.well-ordered-reals | Well-ordered sets of real numbers are countable
Let $W$ be a set of real numbers that is well-ordered by the usual order. Then $W$ is countable. The axiom of choice is not used.
:::

So you are wrong at countably many moments at most, that is, at no more than fit into a list. The line has [more than countably many](/read/dev.set.match.missing-set.never-on-the-list). In every hour, and in every second, you are right at nearly all moments. *And this holds for every history, without any law.*

How can this be, if the past says nothing about the present? The past does not say what is true. It says which histories are *refuted*. Each error refutes one more belief, and the beliefs move only forwards in the row. Forwards in a well-ordered row, and forwards in time: on the real line there is not enough room for more than countably many such steps.

:::atom set.choice.prediction | To know the present from the past
Let $T$ be a totally ordered set, whose elements are called moments, and let $C$ be a non-empty set of colours. A *history* is a map $h:T\to C$. A *forecaster* $G$ gives for every moment $t$ and every map $g:T_{<t}\to C$ a colour $G(t,g)\in C$, where $T_{<t}$ is the set of all moments before $t$. The forecaster is *wrong* at $t$ for the history $h$ if $G(t,h|_{T_{<t}})\ne h(t)$.

Assume the axiom of choice.

(a) There is a forecaster such that for every history the set of all moments at which the forecaster is wrong is well-ordered by the order of $T$.

(b) For $T=\mathbb R$ this forecaster is wrong at most at countably many moments, whatever the history is.
:::

Christopher Hardin and Alan Taylor proved this [in 2008](https://doi.org/10.1080/00029890.2008.11920502). The number of colours does not matter. There may be as many as you like, one for each real number, say.

:::recall guess
Countably many errors at most, and none at all if the true history is the first one in the row. Compare this with the lamp that has only the moments $0,1,2,\dots$, where you can be wrong always. There too the set of errors is well-ordered. But in $0,1,2,\dots$ this says nothing, for there every set of moments is well-ordered.
:::

::drills beliefs

## It cannot be done better

Perhaps another method can promise even fewer errors? With one colour nobody is ever wrong. But with two colours or more the answer is no. Give the enemy any well-ordered set $E$ of moments. At all other moments the lamp has, say, always the same colour. And now the enemy goes through the moments of $E$ in their order. Each time the whole past is fixed already. So what you will say is fixed too, and the lamp takes another colour. Two colours are enough for this, say red and green: the lamp is red, unless you say red, and then it is green. So the enemy has a rule and needs no axiom. *For every method there is a history with which it is wrong at all moments of $E$.*

On the line, for example, $E$ may consist of all integers from $0$ on. Or it may be [much more crowded][^crowd]. So whatever the method is, one has to put up with well-ordered sets of errors, and with infinite ones too.

[^crowd]: For example all numbers $n-\frac1k$ with $n,k=1,2,3,\dots$ Here at each of the moments $1,2,3,\dots$ infinitely many errors crowd together from the left.

:::atom set.choice.prediction-sharp | No forecaster can promise fewer errors
Let $T$ be a totally ordered set and $C$ a set with at least two colours. Let $G$ be any forecaster, and let $E\subseteq T$ be a set that is well-ordered by the order of $T$. Then there is a history $h$ for which $G$ is wrong at every moment of $E$. The axiom of choice is not used.
:::

## And the coins?

Something is wrong here, one would think. Let fair coins decide about every moment, independently of each other. Then the past really says nothing. At noon tomorrow, one would say, nobody has a better chance than one half. And yet our forecaster is right at all moments, up to countably many?

:::pause
Look at the order of the words. What is fixed in the theorem, and what is fixed in the sentence about the coins?
+++
The theorem fixes a *history* and speaks of nearly all *moments*. The sentence about the coins fixes a *moment* and speaks of the chance over all *histories*. These are two different things. The one does not contradict the other.
:::

But one would like to go from the one to the other. Let there be two colours. For sets of histories take the chance that the fair coins give them, and for sets of moments the length. Now take all pairs of a history and a moment between $0$ and $1$, and ask for the share of those pairs in which the forecaster is wrong.

If one goes through the *histories* first, one finds for each of them the share $0$, since countably many moments have the length $0$.

If one goes through the *moments* first, one finds one half each time, provided that the histories with an error at this moment have a chance at all. For turn the coin of this one moment to its other side. The past does not notice, the forecast is the same, and right becomes wrong.

Now suppose that the set of these pairs could be measured. Then, by Fubini's theorem, which we quote, the histories with an error have a chance at nearly all moments, and both ways of counting give the same. So $0$ would be $\frac12$.

So the set of these pairs cannot be measured. We have met such sets before. [The left socks](/read/dev.set.choice.socks-of-numbers.which-is-the-left-sock) have no length, and in the same sense the set of these pairs has no share. This does not mean that its share is $0$. It has none. Once more the axiom of choice says that something is there, and not which one. Nobody will grow rich with this forecaster. To carry out the method, one must first be given a well-ordered row of all histories, and our proof does not give one.

You may remember [the people with hats](/read/dev.set.maps.choice.hats-in-a-line), who see all hats ahead of them and do not know their own. They too are right with finitely many exceptions, and their plan too is complete only when certain choices have been given to them. It is the same theorem, with the line of people read backwards. The last problem shows this. And there the forecaster on the real line gets even more than the present: at nearly every moment also a little piece of the future.

::drills chance

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Put all possibilities in a well-ordered row, and always believe the first one that fits. A belief that was wrong once never comes back, and all later ones stand behind it.
- So the errors are well-ordered by time. On the real line there are at most countably many, whatever the lamp does.
- A well-ordered set of real numbers is countable, since directly to the right of each of its elements there is a gap, and in it a fraction.
- With two colours or more no method can promise less. For every well-ordered set of moments there is a history with which the method is wrong at all of them.
- "For each history at nearly all moments" and "at each moment for nearly all histories" are two different statements.
:::

## Problems

:::write memory proof | From memory
A forecaster believes at each moment $t$ the first history $h_t$, in a fixed well-ordering of all histories, that agrees with the true history $h$ at all moments before $t$. Prove that every non-empty set $E$ of moments at which $h_t(t)\ne h(t)$ has a first moment.
+++ hint
Show first: if $s<t$ and the forecaster is wrong at $s$, then $h_s$ stands before $h_t$ in the row.
+++
Let $s<t$, and let the forecaster be wrong at $s$. The history $h_t$ agrees with $h$ at all moments before $t$, and so at all moments before $s$. As $h_s$ is the first history with this property, $h_s$ is $h_t$ or stands before it. But $h_t(s)=h(s)$, since $s<t$, and $h_s(s)\ne h(s)$. So they are different, and $h_s$ stands before $h_t$.

Now let $E$ be a non-empty set of errors. Among the histories $h_t$ with $t\in E$ there is a first one in the row, say $h_r$ with $r\in E$. Suppose that some $s\in E$ is earlier than $r$. Then $h_s$ stands before $h_r$, against the choice of $r$. So $r$ is the first moment of $E$.
:::

::problem x.set.choice.forecast
