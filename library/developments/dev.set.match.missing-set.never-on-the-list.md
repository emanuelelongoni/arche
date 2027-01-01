---
id: dev.set.match.missing-set.never-on-the-list
title: What is always larger?
status: draft
commission: the reading "what-always-larger" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.match.missing-set.never-on-the-list/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

A game with a pencil. In each of six rounds I write a row of six signs, and each sign is $0$ or $1$. After each of my rows you write *one* sign of a single row of your own, the first sign after my first row, the second after my second, and so on. At the end I win if your row is one of mine.

::live set-size/row-game

Play it until you know how never to lose. Then change sides, write the six rows yourself, and try to catch me.

Now let the game have no end. In every round I write a whole endless row of zeros and ones, whichever I like, and you add one sign to yours.

:::write guess line | All the rows there are
I have as many rounds as there are natural numbers, and in each of them I may write any row. Can I write in such an order that every possible endless row is on my list one day?
:::

## One place for each row

You never need to look at my whole row. In round $1$ look only at the *first* sign of my first row, and write the other one. In round $2$ look at the second sign of my second row, and write the other one. In round $i$ it is [the sign number $i$ of my row number $i$][^diagonal]. At the end your row differs from my row number $i$ at the place $i$, and rows that differ at one place are different rows.

It would not even help me to know your trick. Whatever I write at the place at which you look, you write the other sign.

[^diagonal]: ![diagonal]
  Above, six rows. Below, the row that has the other sign at each marked place. The marked places lie on the *diagonal* of the table.

Nothing in this needs an end. If I write an endless row in each round, for ever, your row differs from each of mine. So whatever list I make, one row is missing from it, and we can say which.

> No list contains all endless rows of zeros and ones.

In other words, the set of these rows is infinite and it is not [countable](/read/dev.set.match.next-fraction.no-fraction-twice). Such sets are called *uncountable*. The trick is called *Cantor's diagonal argument*, after Georg Cantor, who published it in 1891.

:::recall guess
However I choose the order, I miss a row. And it is not one lucky row that slips through: you can force it against every list.
:::

There is a trap here. *Each* row can be on my list, for I can even begin with it. So no row is hopeless. And yet no list has *all* of them.

:::pause
"Then I put the missing row at the top of my list, and all is well." What do you answer?
+++
That is a new list, and it misses another row. One can go on in this way for ever, and add the missing rows one after the other. But all rows that are ever added form a list, and so do they together with the old ones (take turns). This list, too, misses a row.
:::

Must it be the diagonal? What matters is that [each row has a place of its own][^others], at which your row disagrees with it. If two rows had to share one place, a sign might be needed there that is $0$ for the one and $1$ for the other.

[^others]: ![others]
  Another choice of one place in each row that uses no column twice. The marked signs are exchanged. If some columns were not used, the new row could have any signs there.

::drills game

## From rows to numbers

Do the real numbers fit into a list? A number between $0$ and $1$ is a row of digits. In base two the digits are $0$ and $1$. So suppose that somebody shows us a list of the numbers from $0$ to $1$ in base two, and let us write the row that disagrees with all of them on the diagonal. Its number is missing from the list.

:::pause no
Is this proof complete?
+++
The *row* is new. The *number* need not be. Let the list begin with $\frac12=0.1000\dots$, and let the other numbers be $\frac18,\frac1{16},\frac1{32},\dots$ Each of these has a single digit $1$, which stands to the right of the diagonal. So the diagonal reads $1,0,0,0,\dots$, and the new row is $0.0111\dots$ But this is $\frac14+\frac18+\frac1{16}+\dots=\frac12$, and it stands at the top of the list. So some numbers have two rows of digits. It does not help [to forbid one of them](/read/dev.set.numbers.unique.three-books), for the new row may be a forbidden one.
:::

So the *row* is new, but the *number* may be an old one in another spelling, as $0.0111\dots$ is another spelling of $0.1000\dots$ The remedy is simple. Read the same rows of zeros and ones [in base ten][^ten]. Then different rows are different numbers. For let two rows differ for the first time at the place $m$. There the one with the $1$ is ahead by $10^{-m}$. All later places together can make up for at most
$$10^{-m-1}+10^{-m-2}+\dots=\tfrac19\cdot10^{-m},$$
and this is not enough. So a list of all real numbers would contain a list of all rows, and there is none.

[^ten]: We do not get all numbers in this way, only those with the digits $0$ and $1$. That is no loss. If a part of the numbers does not fit into a list, all of them do not fit either.

The numbers that we have used lie between $0$ and $\frac19$. If $h$ is one of them, then $\frac{1+h}2$ lies strictly between $0$ and $1$, for $h=0$ too. So $a+(b-a)\frac{1+h}2$ lies between $a$ and $b$, and different $h$ give different numbers. (By an *interval* we always mean one that contains more than one number.)

:::atom top.trace.interval-uncountable | Every interval is uncountable
Let $a<b$ be real numbers. No list contains all numbers between $a$ and $b$.
:::

So the fractions, which come into every interval, are only a list, and [the line without gaps](/read/dev.ana.line.equivalent-forms.six-promises) is more than any list.

::drills numbers

## No table, no list

A row of zeros and ones says yes or no to each of its places. So it is the same as [a subset][^subset] of the set of places: those at which there stands a $1$. Let us say the whole argument again with subsets. To every $n$ belongs a set $\varphi(n)$ of numbers, my row number $n$. Your row is the set $D$ that disagrees with $\varphi(n)$ about the number $n$. That is, $n$ belongs to $D$ exactly if $n$ does *not* belong to $\varphi(n)$:
$$D=\lbrace n: n\notin\varphi(n)\rbrace.$$

[^subset]: That a subset is a map to a set with two elements is told in [What does a map do to the subsets of a set?](/read/dev.set.maps.there-and-back.questions-at-a-distance)

Where in all this is it used that the $n$ are *numbers*? Nowhere. No table is needed, no order, no list. There are only elements, and each has a subset attached to it. So let $X$ be any set at all.

:::atom set.match.missing-set | The missing set
Let $X$ be a set, and to each $x\in X$ let a subset $\varphi(x)$ of $X$ be attached. Then the set
$$D=\lbrace x\in X: x\notin\varphi(x)\rbrace$$
is attached to no element.
:::

*Proof.* Take any $x\in X$. If $x$ belongs to $\varphi(x)$, it does not belong to $D$. If it does not belong to $\varphi(x)$, it belongs to $D$. In both cases $D\neq\varphi(x)$, because they disagree about $x$.

Here is a set with five elements. Attach to each a subset of your own, and try to make $D$ one of them.

::live set-size/own-subsets

Let $\mathcal P(X)$ be the set of all subsets of $X$. It is at least as large as $X$, since $x\mapsto\lbrace x\rbrace$ sends different elements to different subsets. And it does not have the same size. For a bijection $X\to\mathcal P(X)$ would attach every subset to some element, and $D$ is attached to none. We write
$$|X|<|\mathcal P(X)|,$$
where $|X|\le|Y|$ says that there is an injective map $X\to Y$, and $|X|<|Y|$ says that there is one but no bijection.

For a set with $n$ elements this is known: $n<2^n$. (It holds for the empty set too, which has one subset.) But it holds for *every* set. So $\mathbb N$ is smaller than $\mathcal P(\mathbb N)$, this is smaller than the set of all subsets of $\mathcal P(\mathbb N)$, and so on. *There is no largest set.*

:::pause
And what about the set $V$ of *all* sets? Nothing can be larger. (In set theory everything is a set, so the elements of a set are sets as well.)
+++
There is no such set. Suppose that there were one. Every element $x$ of $V$ is a set of sets, so it is a subset of $V$. Attach to $x$ this subset, $\varphi(x)=x$. By the theorem $D$ is attached to nobody. But $D$ is a subset of $V$, so it is a set, so it belongs to $V$, and it is attached to itself. This is a contradiction.

Here $D$ is the set of all sets that do not contain themselves. The contradiction is known as *Russell's paradox*. It is Cantor's argument, applied to a set that was too large to exist.
:::

::drills missing

## What counting can prove

A real number is called *algebraic* if it is a root of a polynomial with integer coefficients, not all of them $0$. All fractions are algebraic, and so are $\sqrt2$ and $\sqrt[3]{5}-1$. Are all real numbers algebraic? For a given number, such as $\pi$, this is a hard question. But we need not look at any given number.

A real algebraic number has a name. Write down a polynomial with integer coefficients, not the zero polynomial, of which it is a root. This polynomial has [only finitely many roots](/read/dev.ring.free.values.do-values-decide), so add which of its real roots is meant: the smallest, the second, and so on. The name consists of finitely many signs, and as only finitely many different signs are used, there are only finitely many names of each length. So one can write down first the shortest names, then the next ones, and so on. The algebraic numbers fit into one list, and the numbers of an interval do not. If only countably many of these were not algebraic, one could merge the two lists into one.

:::atom nt.approx.transcendental-count | Most real numbers are transcendental
The real algebraic numbers form a countable set. So between any two different real numbers there are uncountably many numbers that are not algebraic. They are called *transcendental*.
:::

This is a new kind of proof. To show that a thing of some kind exists, it is enough to know that there are too few of the other kind.

Joseph Liouville had built the first transcendental numbers in 1844, for this very purpose. In 1873 Charles Hermite proved, with great effort, that the one number $e$ is transcendental. A year later Cantor showed in a few lines that there are transcendental numbers in every interval, and he did not look at any of them. This was his [first paper on the sizes of infinite sets](https://doi.org/10.1515/crll.1874.77.258). He did not yet have the diagonal and used another proof that an interval does not fit into a list.

:::pause
Does this proof name a transcendental number, or does it only say that there are some?
+++
As it stands, it names none. But one can make it name one. Write down a definite list of the algebraic numbers between $0$ and $1$: take the names in the order of their length, and names of the same length in the order of a dictionary. Write each number in decimals, and if it has two such rows of digits, take the one that ends in zeros. Then change the diagonal by a definite rule: write $1$ where the diagonal has not a $1$, and $2$ where it has. The result differs from every number in the list, and as it has only the digits $1$ and $2$, it has only one row of digits. So it is a definite transcendental number: every one of its digits is fixed by the rule.
:::

:::note
*Numbers without a name?* One often hears that most real numbers cannot be described at all, since there are only countably many texts. One has to be careful. Correct is this: if it is *fixed* which text names which number, then some number has no text. But then the diagonal describes such a number in words. This description cannot be one of its fixed names, for the number differs from every number that has one. It uses the whole list, and so it names the number only for somebody who knows the list.
:::

::drills counting

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To miss everything on a list, disagree with each entry about one thing, and give each entry a thing of its own.
- The missing row must belong to the things that were to be listed. For numbers this needs a word about their two names.
- No table is needed. If each element has a subset, the elements that do not lie in their own subset form a subset that nobody has.
- Every set has more subsets than elements, so there is no largest set, and there is no set of all sets.
- If the things of one kind fit into a list and all things together do not, there are things of the other kind.
:::

## Problems

:::write memory proof | From memory
Let $X$ be any set. Prove that no map from $X$ to the set of its subsets is surjective. Then say what your proof does if $X$ is empty, and what it does if $\varphi(x)=\lbrace x\rbrace$ for all $x$.
+++ hint
Find a subset that disagrees with each $\varphi(x)$ about one element.
+++
Let $\varphi:X\to\mathcal P(X)$ be a map and $D=\lbrace x\in X:x\notin\varphi(x)\rbrace$. For each $x\in X$ we have $x\in D$ exactly if $x\notin\varphi(x)$. So $D$ and $\varphi(x)$ are different sets. Hence $D$ is not a value of $\varphi$.

If $X$ is empty, $\varphi$ has no values at all. Then $D=\varnothing$ is a subset of $X$, and it is missed. If $\varphi(x)=\lbrace x\rbrace$ for all $x$, then $x\in\varphi(x)$ always, so $D=\varnothing$. Indeed the empty set is not of the form $\lbrace x\rbrace$.
:::

:::write only-finitely-many proof | Where the diagonal proves nothing
Consider only those endless rows of zeros and ones that have finitely many ones.

1. Show that they do fit into a list.
2. Somebody takes this list, changes the diagonal, and gets a row that is not on it. What is wrong?
+++ hint
Does the new row have finitely many ones?
+++
1. Such a row is known from the finite set of places at which there stands a $1$, and a finite set of natural numbers can be written down. Or cut off the endless tail of zeros and keep a finite word.

2. Nothing is wrong. The new row is indeed not on the list. But it was never promised to be there, since it has infinitely many ones. For if it had only finitely many, it would be one of the rows of which the list has all.

The same happens with the fractions. List the fractions between $0$ and $1$ in decimals, and change the diagonal with the digits $1$ and $2$, as above. The new number is not on the list. This proves that it is no fraction, and not that the fractions are uncountable.
:::

::problem x.set.match.row-game
