---
id: dev.grp.actions.fixed-point-congruence.modulo-p
title: Why does a p-group fix as many points as there are, modulo p?
status: draft
commission: the entry "congruence" in docs/vision/maps/orbit-sums.md (inquiry "orbit sums", issue 581, the spine)
checks: dev.grp.actions.fixed-point-congruence.modulo-p/checks/
purpose: >-
  For a reader who can write the orbit equation of an action and read it modulo a number that
  divides every orbit with more than one point: why a group whose order is a power of a prime
  p supplies such a number by its order alone, so that the points it fixes are as many as the
  points of the set, modulo p. The congruence is read in three ways, according to which of
  its two numbers was known beforehand, with a small example of each, and its hypotheses are
  broken one at a time: p only dividing the order, the order in place of p as modulus, and
  each element fixing a point while the group fixes none.
assumes:
  - {atom: grp.actions.action, capability: read}
  - {atom: grp.actions.fixed-points, capability: read}
  - {atom: grp.actions.conjugation-action, capability: read}
  - {atom: grp.actions.orbits-partition, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-index, capability: apply}
  - {atom: grp.actions.orbit-stabiliser-finite-count, capability: apply}
  - {atom: grp.actions.orbit-size-divides-group-order, capability: apply}
  - {atom: grp.actions.orbit-equation, capability: reconstruct}
  - {atom: grp.actions.fixed-points-divisibility, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.pgroups.p-group, capability: read}
---

You have an equation and a way of reading it. When a group $G$ acts on a finite set $X$, the orbits partition $X$, the orbit of $x$ has $[G : G_x]$ points, and the orbits of one point are the fixed points of the action. Counting those apart from the rest gives the orbit equation.

::atom grp.actions.orbit-equation

Read modulo a number that divides every term of the second sum, the equation loses that sum.

::atom grp.actions.fixed-points-divisibility

This statement asks a good deal of the situation: one number $k$ that divides the size of every orbit with more than one point. It does not say where such a number is to come from, and as it stands its hypothesis is about every orbit of the action. Nor is there always a useful one. If an action has an orbit of two points and an orbit of three, a number dividing both sizes is $1$, and modulo $1$ every congruence holds and says nothing.

So the question is this. Is there a condition on the group alone, which can be checked without knowing a single orbit, and which supplies the number $k$ for every action of that group on every finite set?

## 1. Two actions

Before any theorem, look at two actions and count.

::atom grp.actions.pair-triangle-colourings-and-square-conjugation

The groups have orders $3$ and $8 = 2^3$. In each case the number of points less the number of fixed points is a multiple of a prime: of $3$ for the group of order $3$, of $2$ for the group of order $2^3$. The closing paragraph of what you have just read already contains an argument, and the next section sets it out as a proof. First test the pattern on a third action, with a group of order $4$.

::check check-01

Keep the last row in mind. The difference is $6$, which is a multiple of $2$ and is not a multiple of $4$.

## 2. The congruence

Let $p$ be a prime and let $G$ be a group of order $p^n$. We know one thing about the orbits of $G$ before we have seen any of them: the size of an orbit divides the order of the group. A divisor of $p^n$ is a power of $p$, and a power of $p$ other than $1$ is a multiple of $p$. So the number $k$ that we were looking for is $p$, and the order of the group has supplied it.

::atom grp.actions.fixed-point-congruence

The set $\operatorname{Fix}_G(X)$ is the set $X^G$ of the orbit equation under another name; both notations are in use, and the atoms shown here use both.

::atom grp.actions.fixed-point-congruence.proof-orbit-sizes-are-powers-of-p

::check check-02

Some remarks on what has been proved.

First, Step 3 is the divisibility statement with $k = p$. Its hypothesis, that $k$ divides every index greater than $1$, was a hypothesis about the orbits; Steps 1 and 2 have derived it from a hypothesis about the group. That is the answer to our question. A group of order $p^n$ brings the number $p$ with it to every finite set on which it acts.

Secondly, the exponent $n$ may be $0$. Then $G$ has only the element $e$, every point is fixed, and the congruence is the equation $|X| = |X|$. The set $X$ may be empty: then it has no points and no fixed points, and both sides are $0$.

Thirdly, the theorem gives a residue. It does not say which points are fixed, and it does not say how many there are beyond their number modulo $p$. For the triangle it says that the number of fixed colourings is congruent to $8$ modulo $3$; that number is $2$, and the theorem alone would have allowed $5$ or $8$ as well.

Fourthly, the modulus is $p$, whatever $n$ is. For the group of order $4$ in the check of section 1 the theorem gives $7 \equiv 1 \pmod 2$, and we saw that $7 - 1$ is not a multiple of $4$. We shall come back to this.

::check check-03

## 3. Three ways to read it

A congruence between two numbers is of use when one of them is known. Before going on, say the theorem once without the text.

::check check-04

The count we have made is used often enough to have been set down as a method, and the method distinguishes three cases by what is known beforehand.

::atom tech.count-fixed-points-mod-p

Readings (a) and (b) draw a conclusion about fixed points from the size of the set, and one theorem contains them both. Its first statement says more than reading (a): $G$ fixes at least as many points as the remainder of $|X|$ on division by $p$.

::atom grp.actions.fixed-point-exists

::atom grp.actions.fixed-point-exists.proof-read-the-congruence

Both statements are lower bounds. Statement 1 says that there are at least $\rho$ fixed points; it does not say that there are exactly $\rho$, and with $\rho = 0$ it says nothing at all.

::check check-05

Here is one small example of each reading.

*Reading (a): the size is known, and a fixed point is found.*

::atom tech.count-fixed-points-mod-p.eg-three-pairings

Nothing was known beforehand about what a subgroup of order $8$ of $S_4$ does to the three pairings. The fixed pairing came from the fact that $3$ is odd.

*Reading (b): one fixed point is known, and another is found.* Go back to the square of section 1. The group $D_4$, of order $2^3$, acts on its own eight elements by conjugation. The number of points, $8$, is a multiple of $2$. One fixed point is known without any computation: $g e g^{-1} = e$ for every $g$, so $e$ is fixed. By statement 2 of the theorem there are at least $2$ fixed points. So some element $x \ne e$ satisfies $g x g^{-1} = x$ for every $g \in D_4$, which is to say that it commutes with every element. In section 1 the conjugacy classes were computed and the element $r^2$ was found. Statement 2 finds that there is such an element without computing a class, and it does not say which element it is.

Look at what this argument used: that the group acts on itself by conjugation, that its order is a power of $2$ and is not $1$, so that the number of points is a multiple of $2$, and that $e$ is fixed.

*Reading (c): the fixed points are known, and the size is found modulo $p$.* Go back to the triangle, and allow $a$ colours in place of two, where $a$ is a positive integer. Number the corners $0, 1, 2$ and read these numbers modulo $3$. A colouring is a function $c$ from the corners to the colours, and there are $a^3$ of them. The group $\mathbb{Z}/3\mathbb{Z}$, of order $3$, acts on the colourings by

$$(k \cdot c)(i) = c(i - k) .$$

This is an action: $0 \cdot c = c$, and $(k \cdot (l \cdot c))(i) = (l \cdot c)(i - k) = c(i - k - l) = ((k + l) \cdot c)(i)$. A colouring fixed by the element $1$ has $c(i) = c(i - 1)$ for every corner $i$, so its three corners have one colour; and a colouring in one colour is fixed by every element. So the fixed points are known: they are the $a$ colourings in one colour. The congruence now gives the size of the set modulo $3$:

$$a^3 \equiv a \pmod 3 \qquad \text{for every positive integer } a .$$

With $a = 2$ this is $8 \equiv 2$, as in section 1. The conclusion is a statement about whole numbers in which no group appears.

The three examples used one theorem. They differ in which number was in hand before the congruence was written down, and so in what it gave: a fixed point where none was known, a second fixed point, a residue.

::check check-06

## 4. The hypotheses, broken one at a time

The theorem has a group whose order is a power of a prime $p$, and a congruence modulo $p$. Each can be loosened in a way that looks harmless, and the conclusion can be asked to say more than it does. We take three such changes in turn; each gives a false statement.

**The prime only divides the order.** Step 1 of the proof used that orbit sizes divide the order of the group, and that is true of every finite group. It is tempting to think that nothing more was needed.

::atom grp.actions.false-congruence-for-any-group

::atom grp.actions.false-congruence-for-any-group.witness

The proof breaks at Step 2. The divisors of $p^n$ are powers of $p$, and those of $6$ are $1, 2, 3, 6$: among them $3$ is not a multiple of $2$, and $2$ is not a multiple of $3$. In the witness the orbit has size $3$, and it is the prime $2$ that fails. The check that follows has a group of order $6$ with an orbit of size $2$, and there the prime $3$ fails.

::check check-07

**The modulus is the order of the group.** The orbits with more than one point have sizes among $p, p^2, \dots, p^n$, and the proof used only that $p$ divides each of these. One may hope for more.

::atom grp.actions.false-congruence-modulo-group-order

::atom grp.actions.false-congruence-modulo-group-order.witness

The check of section 1 was a second witness: a group of order $4$, seven points, one fixed point, and $7 - 1 = 6$ is not a multiple of $4$. There too an orbit had size $2$, smaller than the order of the group.

::check check-08

**Each element fixes a point.** The theorem can be applied to a subgroup. Let $G$ have order $p^n$ and let $g \in G$. The subgroup $\langle g \rangle$ has order dividing $p^n$, by Lagrange's theorem, so its order is a power of $p$; and it acts on $X$ by the same rule as $G$. A point fixed by $g$ is fixed by every power of $g$, since $g \cdot x = x$ gives $g^k \cdot x = x$ for every integer $k$. So the points fixed by $\langle g \rangle$ are the points of $\mathrm{Fix}(g)$, and the theorem for $\langle g \rangle$ says

$$|\mathrm{Fix}(g)| \equiv |X| \equiv |X^G| \pmod p \qquad \text{for every } g \in G .$$

The number of points fixed by one element and the number fixed by all of them are congruent. It is tempting to pass from the first to the second.

::atom grp.actions.false-elementwise-fixed-points-give-common-one

::atom grp.actions.false-elementwise-fixed-points-give-common-one.witness

The set $X^G$ is the intersection of the sets $\mathrm{Fix}(g)$, and sets none of which is empty can have an empty intersection. The witness shows both halves of this. Every element of $V_4$ fixes a point, and the group fixes none; so one cannot pass from fixed points of the elements to a fixed point of the group. And the group fixes no point, yet there is no element that fixes none; so one cannot pass from the absence of a common fixed point to an element without fixed points.

The numbers $|\mathrm{Fix}(g)|$ do not even determine how many common fixed points there are. Let $V_4$ act on a second set of six points: its own four elements, on which it acts by left multiplication, and two further points $s$ and $t$, which every element fixes. Each of the two rules is an action and each element carries each of the two parts to itself, so together they are an action on the six points. If $g \ne e$ then $gx = x$ holds for no element $x$ of the group, so $g$ fixes $s$ and $t$ and nothing else. The four elements therefore fix $6, 2, 2, 2$ points, exactly as on the six cosets. But now two points are fixed by the whole group, and before there were none. Both numbers, $0$ and $2$, are congruent to $6$ modulo $2$, as they must be.

::check check-09

If you have read `dev.grp.actions.burnside.counting-orbits`, you have met the numbers $|\mathrm{Fix}(g)|$ put to another use. Added over the group and divided by $|G|$ they give the number of orbits ([[grp.actions.orbit-counting]]); in both of the actions of $V_4$ above the average is $(6 + 2 + 2 + 2)/4 = 3$, and each has three orbits. That theorem and this one take different things from one action. The count of orbits adds the sizes of the sets $\mathrm{Fix}(g)$ and obtains an exact number, for any finite group. The congruence keeps the intersection $X^G$ of those sets and obtains a residue, for a group of order $p^n$. The two actions of $V_4$ have the same sizes $|\mathrm{Fix}(g)|$, hence the same number of orbits, and different numbers of common fixed points.

## 5. Where the readings are used

The congruence is a tool, and the library uses it in several arguments. The comparison below sets seven of them side by side. None of them is proved in this development, and several concern things that have not been defined here: the centre of a group, Sylow subgroups, normalisers. Read the table for its columns. Each row names a group whose order is a power of $p$, a set, what a fixed point is, and which of the two numbers was known; and each row is one of the three readings.

::atom grp.actions.fixed-point-counts-compared

The first row is the argument we made for the square under reading (b), with any group of order $p^n$, $n \ge 1$, in the place of $D_4$.

## 6. With quotient groups: another proof, and groups that need not be finite

This section stands apart from the rest. It uses the quotient of a group by a normal subgroup, which nothing above needed, and its first proof uses a theorem on the centre of a group of order $p^n$ that this development neither proves nor assumes; both of its proofs cite further results on quotients and on $p$-groups that are not among the prerequisites above. A reader without quotient groups can stop at section 5 and has lost nothing that the earlier sections rely on.

The proof of section 2 removed all the orbits with more than one point at once. The congruence can also be reached one factor of $p$ at a time. The proof below does this. It does not find the sizes of the orbits of $G$, so it does not prove the theorem of section 2 as stated, which asserts those sizes too. Its target is the congruence alone.

::atom grp.actions.p-group-fixed-point-count-congruence

::atom grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time

The remarks at the end of the proof matter as much as its steps. The proof takes a non-trivial centre as known, and there is a proof of that fact which applies the congruence to conjugation, as we did for the square. Used together, the two would each rest on the other. The proof of section 2 is not exposed to this: it uses nothing about the structure of $G$.

::atom grp.actions.fixed-point-congruence.proof-one-central-step-at-a-time.comparison

The quotient group serves a second purpose. In everything proved so far the group has had an order $p^n$, and in particular has been finite. The definition of a $p$-group is wider than that; read its second part again.

::atom grp.pgroups.p-group

That formulation does not ask the group to be finite. The congruence still makes sense for such a group, provided the set is finite.

::atom grp.actions.p-group-fixed-point-congruence

::atom grp.actions.p-group-fixed-point-congruence.proof-pass-to-the-quotient-by-the-kernel

Step 4 cites the congruence for a group of order $p^n$. So this proof extends that theorem to groups that need not be finite, and it is not another proof of it. For a finite group the two formulations of the definition agree, as its third part says, so for a finite group the wider statement says what the congruence above says.

## Work

Five problems. The first is the congruence turned into an equivalence. The second asks for the step on which the whole proof turns. The third and fourth ask what the theorem forces and what it leaves open, for particular orders and for the elements and subgroups of the group. In the last, reading (c) is used for every prime, as section 3 used it for the prime $3$.

::problem x.grp.actions.fixed-point-congruence.01

::problem x.grp.actions.fixed-point-congruence.04

::problem x.grp.actions.fixed-point-congruence.02

::problem x.grp.actions.fixed-point-congruence.10

::problem x.grp.actions.fixed-point-congruence.06
