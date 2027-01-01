---
id: dev.ring.noether.words.two-codes
title: Are finitely many words enough to test whether two codes agree?
status: draft
commission: the reading "two-codes" of the inquiry "noetherian" in docs/proposals/levels/designs/noetherian.yaml
mathematics: dev.ring.noether.words.two-codes/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

A code replaces each letter by a word. Here nobody asks that the message can be read back, and a letter may even be left out. One code writes $0$ for $a$ and $10$ for $b$. Another one writes $01$ for $a$ and $0$ for $b$. Both turn $ab$ into $010$. But $aabb$ becomes $001010$ with the first and $010100$ with the second.

Now somebody has two codes that agree on $ab$ *and* on $aabb$. Then they agree on $aaabbb$, and on all words $a^nb^n$, whatever the codes are. Two words test infinitely many.

Try it. Write two codes, and see on which words they agree.

::live ring-noether/codes

The words $a^nb^n$ have a simple rule. What if somebody hands us an infinite set of words that follows no rule that anyone can see? Is there again a finite test?

:::write guess line
What do you expect, and why?
:::

## By hand

First the two words. Let one code write $x$ for $a$ and $y$ for $b$, the other one $u$ and $v$. We know $xy = uv$ and $xxyy = uuvv$. We may assume that $x$ is at least as long as $u$.

From $xy = uv$ we see that $u$ is the beginning of $x$. So [$x = uz$][^cut] with a word $z$, and what is left gives $v = zy$. *What one word has too much, the other one lacks.*

[^cut]: ![cut]
  The same word, cut in two ways. The piece $z$ between the two cuts belongs to $x$ and to $v$.

:::pause
Put this into $xxyy = uuvv$, and cancel. What does $z$ satisfy?
+++
$uz\,uz\,yy = uu\,zy\,zy$. Cancel $u$ at the beginning and $y$ at the end. This leaves $zu\,zy = uz\,yz$. The words $zu$ and $uz$ are equally long, so they are equal, and so are the rests: $zu = uz$ and $zy = yz$.
:::

So $z$ may change places with $u$ and with $y$. Hence $x^ny^n = (uz)^ny^n = u^nz^ny^n = u^n(zy)^n = u^nv^n$.

:::atom ring.climb.powers-of-two-letters | Two words test infinitely many
Let two codes agree on $ab$ and on $aabb$. Then they agree on $a^nb^n$ for all $n \ge 0$.
:::

This is pretty. In the same way one can test the words $p^nq^n$ for any two fixed words $p$ and $q$, for a code of $p$ and $q$ is all that counts. But for an arbitrary set of words it gives no test. We want an argument that needs no rule for the set.

## Numbers for words

Let us turn words into numbers. The lengths are such numbers. If the codes agree on $aab$, then $2|x| + |y| = 2|u| + |v|$, where $|x|$ is the length of $x$. These are linear equations. [Finitely many of infinitely many such equations are always enough][^linear]. But they say too little: the lengths do not know the order. The codes of $ab$ and of $ba$ are equally long.

[^linear]: There are four unknowns, $|x|, |y|, |u|, |v|$, and no constant terms. So each equation is a row in $\mathbb{Q}^4$. The space that the rows span has a finite dimension, so finitely many of the rows span it. A solution for these is a solution for all.

One needs numbers for which the order counts. *Matrices* have this property. Let

$$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},$$

and send a word in $a$ and $b$ to the product of the matrices of its letters. For $aab$ this is

$$AAB = \begin{pmatrix} 3 & 2 \\ 1 & 1 \end{pmatrix} .$$

:::pause
Can one read the word off its matrix? Look at what multiplying by $A$ or by $B$ from the left does to the two rows.
+++
Let $N$ have the rows $p$ and $q$. Then $AN$ has the rows $p + q$ and $q$, and $BN$ has the rows $p$ and $p + q$. All numbers are at least $0$. So if a word begins with $a$, no entry of the upper row of its matrix is smaller than the entry below it. If it begins with $b$, no entry of the lower row is smaller than the one above.

The two rows are never equal, since the determinant is $1$. So for a word that is not empty one row is larger: no entry is smaller, and at least one is larger. [This row shows the first letter][^machine]. For the empty word, the identity matrix, neither row is larger. Subtract the smaller row from it, and the first letter is taken away. Then look again, until the identity matrix is left.
:::

[^machine]: ![machine]
  Reading the word $aab$. In each step the smaller row is subtracted from the larger one.

:::atom ring.climb.words-as-matrices | Words are matrices
Send $a$ to $A$ and $b$ to $B$, and a word to the product of the matrices of its letters. Then different words have different matrices. For every finite alphabet there is a map from its words to the $2 \times 2$ matrices with integer entries, which sends different words to different matrices and putting words together to multiplying matrices.
:::

[More letters](/atom/ring.climb.words-as-matrices.proof) can be written with two: use $b, ab, aab, \dots$ for them. Each piece ends with its only $b$, so nothing is lost. To find the first of the original letters read up to the first $b$ and count the $a$ before it.

::drills matrices

## A pair of codes is a point

Now translate. A pair of codes for the letters $a$ and $b$ consists of four words, $x$ and $y$ for the one code, $u$ and $v$ for the other. As matrices these are $4 \cdot 4 = 16$ numbers. Let us write them as unknowns:

$$\begin{aligned} X &= \begin{pmatrix} x_1 & x_2 \\ x_3 & x_4 \end{pmatrix}, \quad & Y &= \begin{pmatrix} y_1 & y_2 \\ y_3 & y_4 \end{pmatrix}, \\ U &= \begin{pmatrix} u_1 & u_2 \\ u_3 & u_4 \end{pmatrix}, \quad & V &= \begin{pmatrix} v_1 & v_2 \\ v_3 & v_4 \end{pmatrix} . \end{aligned}$$

The codes agree on $ab$ exactly if $XY = UV$. These are four equations:

$$\begin{aligned} x_1y_1 + x_2y_3 &= u_1v_1 + u_2v_3 , \\ x_1y_2 + x_2y_4 &= u_1v_2 + u_2v_4 , \\ x_3y_1 + x_4y_3 &= u_3v_1 + u_4v_3 , \\ x_3y_2 + x_4y_4 &= u_3v_2 + u_4v_4 . \end{aligned}$$

Every other word also gives four polynomial equations in the same $16$ unknowns. *Agreement on a word is a system of four equations, and a pair of codes is a point that solves it or not.*

:::pause
Now let $S$ be any infinite set of words in $a$ and $b$. How do we find a finite test?
+++
The words in $S$ give infinitely many polynomial equations in $16$ unknowns with integer coefficients. By [the theorem on infinitely many equations](/read/dev.ring.noether.hilbert.the-lowest-first) finitely many of them have the same solutions as all. Each of these comes from a word in $S$. So take these words. If two codes agree on them, their point solves the finitely many equations, hence all, and so the codes agree on all of $S$.
:::

:::atom ring.climb.test-words | Finitely many words test every pair of codes
Let $S$ be any set of words over a finite alphabet. There is a finite part $T$ of $S$ such that any two codes that agree on all words in $T$ agree on all words in $S$.
:::

No rule for the set $S$ was used, only that one finite alphabet contains all letters of all its words. The words of the codes may use any alphabet. Andrzej Ehrenfeucht had conjectured this. It was open for years, although it speaks only of letters. In 1985 Michael Albert and John Lawrence proved it, and independently [Victor Guba][^guba].

[^guba]: Guba's paper appeared in 1986. That integer polynomials have this power had been known since 1890. What was missing was the thought of using it for words.

And the finite test itself? [The proof does not find it.][^nofind] It says that the ideal of all equations has a finite list, and Hilbert's theorem does not show such a list.

[^nofind]: It does not even say how large $T$ must be. For a set like $a^nb^n$ one finds a test by thinking about the words. For a set without a rule there may be nothing to think about.

:::pause
Think of two codes that agree on $ab$ and on $ba$, and look at three longer words. On which of the words $abba$, $abab$ and $aabb$ must they agree? The first code may write $1$ for $a$ and $010$ for $b$, the second $101$ and $0$.
+++
$abba$ is $ab$ and then $ba$, and $abab$ is $ab$ twice. On these they must agree. For $aabb$ the two codes write $11010010$ and $10110100$. So $ab$ and $ba$ are no test for $aabb$.
:::

::drills tests

:::write whole-proof proof | From words to equations, with nothing in front of you
Let $S$ be a set of words in the letters $a$ and $b$. Prove that there is a finite part $T$ of $S$ such that any two codes with values in the words over $\{0, 1\}$ that agree on $T$ agree on $S$. You may use that there is a one-to-one map $\mu$ from these words to the $2 \times 2$ integer matrices with $\mu(vw) = \mu(v)\mu(w)$, which sends the empty word to the identity matrix, and that of any set of integer polynomials in finitely many unknowns finitely many have the same common integer zeros as all.
+++ hint
Take $16$ unknowns, the entries of four matrices.
+++
Let $X_a, X_b, Y_a, Y_b$ be $2 \times 2$ matrices whose $16$ entries are different unknowns. For a word $w$ let $X_w$ be the product of the matrices $X_a$ and $X_b$ in the order of the letters of $w$, and $Y_w$ the same with $Y_a$ and $Y_b$. For the empty word both are the identity matrix. Let $E_w$ be the four entries of $X_w - Y_w$. They are integer polynomials.

The set of all polynomials in all $E_w$ with $w$ in $S$ has a finite part with the same integer zeros. For each polynomial in this part choose a word in $S$ from which it comes. Let $T$ be the finite set of these words.

Let $g$ and $h$ be codes that agree on $T$. Put the entries of $\mu(g(a)), \mu(g(b)), \mu(h(a)), \mu(h(b))$ for the unknowns in $X_a, X_b, Y_a, Y_b$. Then $X_w$ becomes $\mu(g(w))$ and $Y_w$ becomes $\mu(h(w))$. For $w$ in $T$ these are equal, so all polynomials in $E_w$ with $w$ in $T$ are $0$ at this point. Then all polynomials in $E_w$ with $w$ in $S$ are $0$ there. So $\mu(g(w)) = \mu(h(w))$ for all $w$ in $S$, and $g(w) = h(w)$, because $\mu$ is one to one.
:::

:::recall guess
This was your guess about a set of words without a rule:
:::

There is always a finite test. If your reason spoke about the words in the set, compare it with the proof. There one asks for no rule in the set. One only takes the equations that its words give.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To use a theorem about equations, turn the objects into points and the question into equations.
- Words can be matrices without loss, if one chooses the two matrices well. For a word in $a$ and $b$ that is not empty the larger row then shows the first letter.
- Two codes agree on a word exactly if the four polynomials of this word are $0$ at the point that stands for the two codes. So for words over a finite alphabet finitely many say as much as infinitely many.
- The proof needs no rule for the set of words. The theorem on equations says that finitely many of them are enough, and not which, so the proof does not find the test.
:::

## Problems

::problem x.ring.climb.test-sets

:::write commuting-words proof | Two matrices that commute
Let $v$ and $w$ be words in $a$ and $b$ with $vw = wv$. Show that both are powers of one word.
+++ hint
Use induction on the length of $vw$. If $v$ is not longer than $w$, then $v$ is the beginning of $w$.
+++
If $v$ or $w$ is empty, take the other one: the empty word is its power with the exponent $0$. Otherwise let $v$ be at most as long as $w$. From $vw = wv$ we see that $w$ begins with $v$, so $w = vw'$. Then $vvw' = vw'v$, and cancelling $v$ gives $vw' = w'v$. The word $vw'$ is shorter than $vw$, because $v$ is not empty. By induction $v = t^i$ and $w' = t^j$ for some word $t$. So $w = t^{i+j}$.
:::

:::write linear-test proof | A bound where the order does not count
Let $S$ be a set of words over an alphabet with $k$ letters. Show that $S$ has a part $T$ with at most $k$ words such that any two codes that give equally long words on all of $T$ give equally long words on all of $S$.
+++ hint
For a word write down how often each letter occurs.
+++
For a word $w$ let $r_w = (r_1, \dots, r_k)$, where $r_i$ says how often the $i$-th letter occurs in $w$. Let the first code give the $i$-th letter a word of length $l_i$ and the second one a word of length $l_i'$. The two codes of $w$ are equally long exactly if $\sum r_i(l_i - l_i') = 0$.

The rows $r_w$ with $w$ in $S$ span a subspace of $\mathbb{Q}^k$. It has a basis of at most $k$ of these rows. For each row of the basis choose one word in $S$ that has this row, and let $T$ be the set of these words. If the sum is $0$ for all rows of $T$, it is $0$ for all their combinations, and hence for every $w$ in $S$.
:::
