---
id: dev.alg.corners.lists.in-the-long-run
title: Which laws describe the finite things of a kind?
status: draft
commission: the reading "what-finite-things-obey" of the inquiry "varieties" in docs/proposals/levels/designs/varieties.yaml
mathematics: dev.alg.corners.lists.in-the-long-run/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Which laws in one letter hold in all groups whose number of elements is a power of $2$? In a group such a law can be brought to the form $x^k = e$. For $k \ge 1$ choose $n$ with $2^n > k$. In the cyclic group with $2^n$ elements $x^k = e$ fails for a generator. So only $x^0 = e$ is left, and this says nothing.

So laws in one letter cannot tell these groups from the group with three elements. [More letters do not help either.][^free]

[^free]: Every law that holds in all groups whose order is a power of $2$ holds in all groups. This is a theorem about free groups, and we do not prove it here.

Now read this endless list:

$$x^2 = e, \quad x^4 = e, \quad x^8 = e, \quad x^{16} = e, \quad \dots$$

:::write guess line
What does a group with $32$ elements do with this list? What does the group with $3$ elements do? Do not ask whether *all* the laws hold. Look at what happens in the long run.
:::

::live alg-corners/lists

A group with $2^n$ elements, $n \ge 1$, breaks at most the first $n - 1$ laws. From $x^{2^n} = e$ on it obeys them all, since [the order of an element divides the order of the group](/read/dev.grp.foundations.order-divides-group-order.circles). The group with $3$ elements breaks every single one.

No other finite group slips in. If $x^{2^n} = e$ holds in a finite group, no element has an odd prime as its order. So by [Cauchy's theorem](/read/dev.grp.actions.cauchy.rotating-tuples) no odd prime divides the number of elements. *Among the finite groups the list describes those whose order is a power of $2$, if one only asks for what holds from some point on.*

## Closed under what?

The groups whose order is a power of $2$ are closed under parts and images. The product of two of them is one again. But the product of infinitely many need not even be finite. So this is not [a class of the kind that Birkhoff describes](/read/dev.alg.closure.models-laws.two-lists), and among *all* groups no laws describe it.

Perhaps laws can describe it among the *finite* groups? They cannot either. Take a law that holds in all groups whose order is a power of $2$. Put $e$ for all letters but one. As at the beginning, this letter must have the same total exponent on both sides. This is so for each letter. So the law holds in every commutative group, also in the group with $3$ elements. What takes the place of the laws is an endless list.

This is always so. We fix finitely many operations. "Algebra" means here an algebra that is not empty.

:::atom alg.corners.finite-members | Laws from some point on
Let $\mathcal{P}$ be a class of finite algebras that contains with an algebra all algebras isomorphic to it. The following are equivalent.

(a) $\mathcal{P}$ contains the algebras with one element, and with its members their parts, their images and the products of any two of them.

(b) There is a sequence of laws $e_1, e_2, e_3, \dots$ such that a finite algebra belongs to $\mathcal{P}$ exactly if all but finitely many of these laws hold in it.
:::

Samuel Eilenberg and Marcel-Paul Schützenberger proved this in $1976$. One direction is short.

:::pause
Show that (b) implies (a). Where does one need that the product has only finitely many factors?
+++
In an algebra with one element all laws hold. What holds in $A$ holds in its parts and images. Let all laws from $e_m$ on hold in $A$ and all from $e_n$ on in $B$. Then all laws from the later one of the two on hold in both, so they hold in $A \times B$.

With infinitely many factors there need not be a last one among these points.
:::

## Some lists

:::pause
Find a list for the finite groups with an *odd* number of elements.
+++
Take $x^{1 \cdot 3} = e$, $x^{1 \cdot 3 \cdot 5} = e$, $x^{1 \cdot 3 \cdot 5 \cdot 7} = e$, and so on. If the group has $k$ elements and $k$ is odd, then from some point on $k$ is one of the factors, and the law holds. Conversely, if one of these laws holds, its exponent is odd, so no element has order $2$. By [Cauchy's theorem](/read/dev.grp.actions.cauchy.rotating-tuples) the number of elements is odd.
:::

There is a small trap. The lists above speak of groups. If the finite algebras may be anything with a multiplication, an inverse and an $e$, the list must also say that they are groups.

:::pause
Somebody writes the laws of groups once at the beginning, and then $x^2 = e$, $x^4 = e$, and so on. What is wrong with it, and how can it be repaired?
+++
"All but finitely many" forgives every beginning. Then other algebras slip in. For example, take three elements $e, a, b$ with $ab = a$, let every other product be $e$, also $ea$ and $eb$, and let each element be its own inverse. Then $(ab)b = a$, but $a(bb) = e$. And every product of two or more equal factors $x$ is $e$, however one sets the brackets. So this algebra satisfies all $x^{2^n} = e$ and would belong to the class. So one repeats the laws of groups again and again between the others. Then nobody who obeys from some point on can escape them.
:::

:::pause
Let $e_1, e_2, e_3, \dots$ be ordinary laws. Find an endless list for the finite algebras in which *all* of them hold. What is it for the finite commutative groups?
+++
Write $e_1$, then $e_1, e_2$, then $e_1, e_2, e_3$, and so on. If there are only finitely many laws, but at least one, repeat them all again and again. If there is none, repeat $x = x$. Now each law occurs infinitely often. So if all but finitely many entries hold, each law holds. The converse is clear. For the commutative groups repeat the laws of groups and $xy = yx$. *So whatever laws can say about finite algebras, an endless list can say too.*
:::

And some classes have no list. The groups whose order is a power of $2$ *or* a power of $3$ contain $C_2$ and $C_3$, but not $C_2 \times C_3$ with its $6$ elements. *One product of two members outside, and there is no list.*

::drills lists

## Repair a proof

Why does (a) imply (b)? Birkhoff's proof says: *an algebra with all the laws of a class is an image of a free algebra, and the free algebra is a part of a product of members.* What happens if we repeat it here?

:::pause
The free algebra of the class lies in a product of members, one for each pair of terms that must be told apart. What goes wrong?
+++
In general there are infinitely many such pairs. Then the product has infinitely many factors, it can be infinite, and it need not belong to the class. The free algebra itself can be infinite. For the finite groups whose order is a power of $2$ it is, as soon as there is one letter $x$: the powers $x, x^2, x^3, \dots$ are all different in it, by the first lines of this page.
:::

So one does everything with *finitely* many letters and *finitely* many members, and lets both numbers grow. This is the whole idea.

**A sequence of members.** There are only finitely many algebras on the set $\{1, \dots, k\}$, since there are finitely many operations. So the members of $\mathcal{P}$ can be listed, up to isomorphism, as $A_1, A_2, A_3, \dots$ Repetitions are allowed.

**The table for $n$.** Let $P_n = A_1 \times \cdots \times A_n$. This is a member, since one may multiply two at a time. Let $F_n$ be the free algebra of $P_n$ on $n$ letters $x_1, \dots, x_n$: terms in these letters, where two terms count as equal if they have the same value in $P_n$ for every choice of values. There are only finitely many choices, and $F_n$ is [a part of a product of finitely many copies of $P_n$][^copies]. So it is finite, and it is a member.

[^copies]: One copy for each way to give values in $P_n$ to the $n$ letters. A term is sent to its values. Two terms are equal in $F_n$ exactly if all these values agree.

**Write down the table.** For each element $c$ of $F_n$ choose a term $t_c$ that stands for it. Let $E_n$ consist of the laws that say how $F_n$ calculates:

$$s(t_{c_1}, \dots, t_{c_k}) = t_c \quad \text{for } c = s(c_1, \dots, c_k),$$

for all operations $s$ and all elements, and of $x_i = t_c$, if $c$ is the class of $x_i$. These are finitely many laws. They hold in $P_n$, and so in its images $A_1, \dots, A_n$. The list is $E_1$, then $E_2$, then $E_3$, and so on. [Each member obeys from some point on.][^stairs]

[^stairs]: ![stairs]
  The lists $E_1, E_2, \dots$ as steps. A filled place means that all laws of $E_n$ hold. The member $A_m$ stands on all steps from the $m$-th on. A finite algebra outside the class can stand only on some of the first steps.

:::pause
Now let $A$ be a finite algebra in which all but finitely many laws of the list hold. Choose $n$ so large that $E_n$ holds in $A$ and that $A$ has at most $n$ elements. Show that $A$ is an image of $F_n$.
+++
Choose $a_1, \dots, a_n$ in $A$ such that every element of $A$ occurs among them. Send $c$ in $F_n$ to the value of the term $t_c$ at $a_1, \dots, a_n$. The laws in $E_n$ hold in $A$, so this respects the operations: the value of $t_c$ with $c = s(c_1, \dots, c_k)$ is $s$ of the values of the $t_{c_j}$. And the class of $x_i$ goes to $a_i$. So the map is onto.
:::

As $F_n$ is a member, its image $A$ is one too. $\blacksquare$

*For $A$ with $n$ elements it is enough to know the laws in $n$ letters.* For if a law fails in $A$ for some values, put the same letter wherever the values are the same. Then it fails with at most $n$ letters. So if a single block $E_m$ with $m \ge n$ holds in $A$, then $A$ belongs to the class. If such a block fails, nothing is decided yet: $A$ may be a member that stands later in the sequence.

## What a machine can recognise

Such classes were invented for machines. Take a finite alphabet and a set $L$ of words, a *language*. A machine with a finite memory reads a word letter by letter and says at the end whether it belongs to $L$. Languages for which this is possible are called *regular*.

When may the machine treat two words $u$ and $v$ alike? If it makes no difference which of them stands somewhere in a word. So write $u \equiv v$ if for all words $x$ and $y$ either both $xuy$ and $xvy$ belong to $L$ or neither does.

:::atom logic.finite.syntactic | The monoid of a language
If $u \equiv v$ and $u' \equiv v'$, then $uu' \equiv vv'$. So the classes of words can be multiplied and form a [monoid][^monoid]. The language $L$ is regular exactly if this monoid is finite.
:::

[^monoid]: A set with an associative multiplication and a neutral element. Here this is the class of the empty word.

:::pause
Let there be only the letter $a$, and let $L$ consist of the words with an *even* number of letters. Find the monoid. Then let the letters be $a$ and $b$, and let $L'$ consist of the words in which $a$ occurs. Find the monoid of $L'$.
+++
For $L$ only the parity of the length matters. There are two classes, even and odd, and they multiply like the remainders modulo $2$ add. The monoid is a group with two elements.

For $L'$ there are two classes too: words with $a$ and words without. Call the first one $0$ and the second one $1$. Then they multiply like the numbers $0$ and $1$.
:::

Both monoids have two elements, but they behave differently on this list:

$$x^2 = x, \quad x^3 = x^2, \quad x^4 = x^3, \quad \dots$$

In the monoid $\{0, 1\}$ all of these laws hold. In the group with two elements [all of them fail][^cycle]: for the odd class $x$ the powers $x, x^2, x^3, \dots$ jump to and fro for ever.

[^cycle]: ![cycle]
  The powers of an element of a finite monoid run into a cycle. If the law $x^{n+1} = x^n$ holds for some $n$, the cycle has only one element.

So this list describes the finite monoids [in which the powers of an element never go round a cycle with more than one member](/atom/alg.corners.eg-lists). What does this say about languages? In $1965$ Schützenberger found an answer. A language that a machine recognises can be built from single letters and the empty word with "or", "not" and "followed by", *without the word "repeat"*, exactly if its monoid is one of these. We quote this theorem and do not prove it. For the words of even length it says that one cannot do without "repeat".

In the next tool the letters move a machine between three states. Each word $u$ gives a map $T_u$ of the three states. Multiply two maps by applying the left one first. Then $T_uT_v=T_{uv}$, and these maps form a monoid too. It is the monoid of the language if every state can be reached from the first one, and any two states can be told apart by what the machine says after some further word. In general these maps can distinguish more words than the language does.

::live alg-corners/machine

::drills machines

:::write whole-proof proof | The step that repairs Birkhoff's proof
Let $F$ be a finite algebra that is generated by $x_1, \dots, x_n$, with finitely many operations. Show that there are finitely many laws in $n$ letters with this property: they hold in every algebra $B$ for which each choice of $n$ elements $b_1, \dots, b_n$ in $B$ belongs to a homomorphism $F \to B$ with $x_i \mapsto b_i$. And every algebra with at most $n$ elements, but at least one, in which they hold is an image of $F$.
+++ hint
Write down how $F$ calculates.
+++
Since $F$ is generated by the $x_i$, each $c$ in $F$ is the value of some term $t_c$ at $x_1, \dots, x_n$. Take the laws $x_i = t_{c}$, where $c$ is the element $x_i$ of $F$, and $s(t_{c_1}, \dots, t_{c_k}) = t_c$ with $c = s(c_1, \dots, c_k)$ for all operations $s$ and all $c_1, \dots, c_k$ in $F$. These are finitely many.

Let $B$ be as described, and choose values $b_1, \dots, b_n$ in $B$ for the letters. Let $h : F \to B$ be the homomorphism with $h(x_i) = b_i$. In $F$ both sides of each law have the same value at $x_1, \dots, x_n$. Applying $h$, we see that they have the same value at $b_1, \dots, b_n$.

Let $A$ have at least one and at most $n$ elements, and let the laws hold in $A$. Choose $a_1, \dots, a_n$ such that all elements of $A$ occur. Let $f(c)$ be the value of $t_c$ at $a_1, \dots, a_n$. By the laws of the second kind $f$ is a homomorphism, and by those of the first kind $f(x_i) = a_i$. So $f$ is onto.
:::

:::recall guess
This was your answer about the groups with $32$ and with $3$ elements:
:::

A group with $32$ elements breaks at most the first four laws. The group with $3$ breaks them all. With this list a group that obeys one law obeys all later ones. With other lists an algebra may obey every second law and break the others. It is then outside as well. *Only the long run counts.*

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A class of finite algebras can be closed under parts, images and products of two, and still not be described by laws.
- If it also contains the algebras with one element, an endless list describes it, if one asks only that all but finitely many of the laws hold.
- To force a law one can repeat it again and again in the list. To write it once at the beginning forces nothing.
- To show that there is no list, leave the class by a part, an image or a product of two, or find an algebra with one element outside.
- The proof is Birkhoff's proof with finitely many letters and members. It writes down the table of a finite free algebra.
- Each language of a machine with finite memory has a finite monoid. A list then describes a kind of languages.
:::

## Problems

::problem x.alg.corners.lists

:::write two-lists proof | Two lists
Let $e_1, e_2, \dots$ be a list for the class $\mathcal{P}$ and $f_1, f_2, \dots$ one for the class $\mathcal{Q}$, with the same operations.

1. Find a list for the algebras that belong to both classes.
2. Is there always a list for the algebras that belong to at least one of them?
3. Let $\mathcal{P}_1 \subseteq \mathcal{P}_2 \subseteq \mathcal{P}_3 \subseteq \cdots$ be classes that each have a list. Show that the union of all of them has one.
+++ hint
For the third part use the theorem, and do not try to write down the list.
+++
1. Take $e_1, f_1, e_2, f_2, \dots$ If all but finitely many of these hold, then all but finitely many of the $e_n$ hold and all but finitely many of the $f_n$. The converse is true as well.
2. No. The groups whose order is a power of $2$ have a list, and so do those whose order is a power of $3$. The union contains $C_2$ and $C_3$, but not $C_2 \times C_3$. So (a) fails, and there is no list.
3. The union contains with an algebra all isomorphic ones, and the algebras with one element. If $A$ belongs to it, then $A$ lies in some $\mathcal{P}_m$, and so do its parts and images. If $B$ lies in $\mathcal{P}_n$, then both $A$ and $B$ lie in $\mathcal{P}_k$, where $k$ is the larger of $m$ and $n$. So $A \times B$ does too. By the theorem there is a list.
:::

:::write allowed-primes proof | Only certain primes
Let $\pi$ be a set of primes, finite or infinite. Consider the finite groups whose number of elements has only prime factors from $\pi$. Find a list for them, in which the laws of groups are repeated, and show that it is right. What does it look like if $\pi$ is empty?
+++ hint
The exponent must be divisible by every such number in the long run.
+++
Let $\pi$ be not empty, and let $p_1, p_2, \dots$ be its primes. For finite $\pi$ repeat the last one for ever. Let $k_n = (p_1 p_2 \cdots p_n)^n$. The list consists of the laws of groups, again and again, and of $x^{k_n} = e$ for $n = 1, 2, 3, \dots$

If $G$ is such a group with $m$ elements, each prime factor of $m$ is one of the $p_i$. For all large $n$ all these primes occur among $p_1, \dots, p_n$, and $n$ is at least as large as each exponent in $m$. So $m$ divides $k_n$, and $x^{k_n} = e$ holds for all large $n$.

Conversely, let a finite group satisfy $x^{k_n} = e$ for some $n$. If a prime $q$ divides the number of its elements, there is an element of order $q$ by Cauchy's theorem. So $q$ divides $k_n$, and $q$ belongs to $\pi$.

If $\pi$ is empty, only the group with one element is left. Repeat the laws of groups and $x = e$ again and again. The last law says that every element is $e$, and in the group with one element all these laws hold.
:::
