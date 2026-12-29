---
id: grp.sylow.counting
status: draft
reading:
  - id: dev.grp.sylow.conjugacy.conjugate-and-counted
    says: Why any two Sylow $p$-subgroups for the same prime $p$ are conjugate, and how one counts them.
  - id: dev.grp.sylow.simple-orders.what-a-number-forbids
    says: How much one can learn about a group from the number of its elements alone.
  - id: dev.grp.sylow.order-pq.how-many-groups
    says: The groups whose number of elements is a product of two different primes.
says: |-
  Let $G$ be a finite group with $p^n m$ elements, where $p$ is a prime that does not divide $m$. Let $n_p$ be the number of its Sylow $p$-subgroups, and let $S$ be one of them. Then

  - $n_p$ leaves the remainder $1$ when divided by $p$;
  - $n_p$ divides $m$;
  - $n_p = |G| / |N(S)|$, where $N(S)$ consists of all $g \in G$ with $gSg^{-1} = S$.
needs: 'A *Sylow $p$-subgroup* of $G$ is a subgroup with $p^n$ elements. Sylow proved that there is always one, and that any two are conjugate: if $S$ and $R$ are two of them, then $R = gSg^{-1}$ for some $g \in G$.'
techniques:
  - atom: tech.count-fixed-points-mod-p
    name: Let a group of prime power size move a finite set
    says: 'Everything that is really moved goes round in sets of $p$, $p^2$, $p^3, \dots$. So the size of the set and the number of fixed things leave the same remainder modulo $p$.'
  - atom: tech.act-by-conjugation-on-subgroups
    name: Let the group move its subgroups
    says: 'Send $R$ to $gRg^{-1}$. What leaves $R$ where it is? Just the elements of $N(R)$.'
  - atom: tech.narrow-the-sylow-count
    name: Leave few numbers
    says: 'Write down the divisors of $m$ and strike out those that are not $1$ modulo $p$.'
  - atom: tech.count-elements-until-no-room
    name: Count until there is no more room
    says: 'If there are many subgroups with $p$ elements, there are very many elements of order $p$. For another prime little is left.'
neighbours:
  same:
    items:
      - atom: grp.fixed.sylow
        name: A Sylow $p$-subgroup $S$ leaves only one Sylow $p$-subgroup where it is, itself
        says: 'This is why the remainder is $1$. It says a little more: not only how many are fixed, but which one.'
  stronger:
    items:
      - atom: grp.sylow.counting-mod-higher-power
        name: The remainder modulo $p^j$
        says: 'If $S$ and every other Sylow $p$-subgroup $R$ have so little in common that $|S| / |S \cap R| \ge p^j$, then $n_p$ is $1$ modulo $p^j$.'
  weaker:
    items:
      - atom: grp.sylow.forced-means-normal
        name: If only the number $1$ is allowed, the Sylow subgroup is normal
        says: 'This is the most frequent use: no divisor of $m$ except $1$ is $1$ modulo $p$.'
  elsewhere:
    items:
      - atom: grp.pgroups.counting-subgroups
        name: 'In a group with $p^n$ elements the number of subgroups with $p^k$ elements is $1$ modulo $p$, for each $k \le n$'
        how: only alike
        says: 'Here all sizes are allowed, but the group itself has to have prime power size.'
      - atom: grp.actions.cauchy
        name: Cauchy’s theorem
        how: the same way of counting
        says: 'If $p$ divides $|G|$, there is an element of order $p$. There too a group with $p$ elements moves a finite set, and one asks what stays fixed.'
  confused:
    items:
      - atom: grp.sylow.false-every-allowed-count-occurs
        name: Every number that the theorem allows occurs
        says: 'False. The theorem only excludes. A number that is not excluded may still be impossible.'
      - atom: grp.sylow.false-sylow-subgroups-meet-trivially
        name: Two different Sylow $p$-subgroups have only $e$ in common
        says: 'True if they have $p$ elements. False in general: in $S_4$ three Sylow $2$-subgroups with eight elements share four.'
      - atom: grp.sylow.false-conjugate-count-of-any-p-subgroup
        name: The same for the conjugates of any subgroup with $p^k$ elements
        says: 'False in general: the remainder can be another one if the subgroup is not a Sylow subgroup. In $S_4$ the subgroup that consists of $e$ and one exchange has six conjugates, and six is even.'
      - atom: grp.sylow.false-sylow-count-divides
        name: The number for a subgroup $H$ divides the number for $G$
        says: 'False in general, though it is never larger.'
  next:
    items:
      - atom: grp.sylow.normal-iff-unique
        name: $n_p = 1$ exactly when a Sylow $p$-subgroup is normal
        says: 'For the Sylow $p$-subgroups are all the conjugates of one of them.'
      - atom: grp.sylow.no-simple-below-60
        name: Which groups are simple?
        says: 'With this theorem and a few more tricks: a simple group that is not commutative has at least $60$ elements.'
---

## Five children and a ball

:::note
![ballgames]
*Six games.* Each picture shows one of the four patterns of a game. The first looks the same from every place. The other five come from each other if everybody moves up one place.
:::

Five children stand in a circle and pass a ball. Each always throws to the same child, and after five throws everybody has had it once and it is back. How many such patterns are there? The first child can throw to any of $4$ others, that one to any of the $3$ who have not had it, and so on: $4 \cdot 3 \cdot 2 \cdot 1 = 24$.

Now if one leaves out every second catch, the ball goes from each child to the one after next, and this too is a pattern of the same kind. So a pattern $g$ brings others with it: $g^2$, $g^3$ and $g^4$. Let us call these four together a *game*. Each pattern belongs to one game, so there are $24 / 4 = 6$ games.

One can do the same with any prime number $p$ of children. There are $(p-1)!$ patterns, and $p - 1$ of them make a game. So there are $(p-2)!$ games.

| Children | Patterns | Games | Games divided by the number of children |
| --- | --- | --- | --- |
| $3$ | $2$ | $1$ | remainder $1$ |
| $5$ | $24$ | $6$ | remainder $1$ |
| $7$ | $720$ | $120$ | $120 = 17 \cdot 7 + 1$ |
| $11$ | $3\,628\,800$ | $362\,880$ | $362\,880 = 32\,989 \cdot 11 + 1$ |

Always $1$. Where does it come from?

:::write move-up short | Everybody moves up
Five children play one of the six games. Now each child moves to the next place, but the lines of the throws stay where they are on the ground. So the children now play a game again, perhaps another one. If they move up again and again, how many games do they play before the first one returns? Look at the pictures.
+++ hint
After five moves everybody is back. So the number of different games is $1$ or $5$, for $5$ is a prime. When is it $1$?
+++
For five of the six games it is $5$. They come one after the other. Only the game in which one throws to the next child, or always goes on by the same number of places, stays as it is. So the games fall into one set of five and one single game: $6 = 5 + 1$.
:::

This is the whole idea. With $p$ children, moving up sorts the games into sets of $p$ and some that stay as they are. If one can show that only *one* stays as it is, then the number of games is $1$ modulo $p$.

In the language of groups: the patterns are the permutations of $p$ things that are a single cycle, and a game together with $e$ is a subgroup of $S_p$ with $p$ elements. The number of all permutations is $p!$, and $p$ divides it only once. So these are Sylow $p$-subgroups of $S_p$. There are no others. For a Sylow $p$-subgroup of $S_p$ has $p$ elements, and each of them except $e$ has order $p$. Its cycles have length $1$ or $p$, so it is a single cycle through all $p$ things, and the rest of the subgroup are its powers. Leave out $e$, and just one game remains. So there are as many Sylow $p$-subgroups as games. And the theorem says that what we have seen has little to do with balls. It happens in every finite group.

| The group | Elements | $n_2$ | $n_3$ | $n_5$ |
| --- | --- | --- | --- | --- |
| the permutations of three things | $6 = 2 \cdot 3$ | $3$ | $1$ | |
| the even permutations of four things | $12 = 2^2 \cdot 3$ | $1$ | $4$ | |
| all permutations of four things | $24 = 2^3 \cdot 3$ | $3$ | $4$ | |
| the even permutations of five things | $60 = 2^2 \cdot 3 \cdot 5$ | $5$ | $10$ | $6$ |
| all permutations of five things | $120 = 2^3 \cdot 3 \cdot 5$ | $15$ | $10$ | $6$ |

## How one uses it

One knows the number of elements of a group, and nothing else. Which numbers $n_p$ are possible?

1. Write $|G| = p^n m$, where $p$ does not divide $m$.
2. Write down the divisors of $m$.
3. Strike out those that are not $1$ modulo $p$.

:::note
*Two sieves.* Neither alone says much. The numbers $1, 6, 11, 16, \dots$ go on for ever, and the divisors of $m$ may be many. Together they often leave only one or two numbers.
:::

Take $|G| = 40 = 5 \cdot 8$. The divisors of $8$ are $1, 2, 4, 8$, and only $1$ is $1$ modulo $5$. So every group with $40$ elements has just one subgroup with $5$ elements. It is normal, for a conjugate of it has $5$ elements too. For the prime $2$ the divisors of $5$ are $1$ and $5$, and both are odd. So here the theorem leaves two possibilities, and both occur: once in a commutative group, once among the symmetries of a polygon with $20$ corners.

::drills sieve

If $p$ divides $|G|$ only once, one can go on from subgroups to elements. Two different subgroups with $p$ elements have only $e$ in common, for a common element $x \ne e$ would generate both. So there are $n_p \cdot (p - 1)$ elements of order $p$. If $n_p$ is large, this leaves little room for others.

::drills room

## Two proofs that the remainder is $1$

Both use one fact about a finite group $S$ with $p^n$ elements that moves a finite set. The size of each orbit divides $p^n$. So it is $1$, or a multiple of $p$. Hence *the size of the set and the number of fixed points leave the same remainder modulo $p$.*

### Let $S$ move the Sylow subgroups

:::note
![onestays]
*Only one stays.* Each dot is a Sylow $3$-subgroup of the permutations of five things, ten in all. The dark one acts on all ten by conjugation. It fixes itself and moves the other nine in threes.
:::

Let $s \in S$ send the Sylow $p$-subgroup $R$ to $sRs^{-1}$. The subgroup $S$ itself is fixed. We show that it is the only one.

:::claim only-one-stays | Only one stays
Let $S$ and $R$ be Sylow $p$-subgroups of a finite group, and suppose that $sRs^{-1} = R$ for all $s \in S$. Then $R = S$.
+++
From $sR = Rs$ for all $s \in S$ follows that the products $sr$ with $s \in S$ and $r \in R$ form a subgroup. For $s_1 r_1 \cdot s_2 r_2 = s_1 s_2 \cdot r r_2$ with $r = s_2^{-1} r_1 s_2 \in R$, and $(sr)^{-1} = r^{-1}s^{-1}$ lies in $Rs^{-1} = s^{-1}R$. It has
$$|SR| = \frac{|S| \cdot |R|}{|S \cap R|}$$
elements, by the [product formula](/atom/grp.cosets.product-formula). This is a power of $p$. It divides $|G|$, so it is at most $p^n$. But $R$ is contained in $SR$ and has $p^n$ elements already. So $SR = R$, and $S \subseteq R$. Both have $p^n$ elements, so $S = R$.
:::

So exactly one point is fixed, and $n_p$ is $1$ modulo $p$.

### Let $S$ move its own cosets

Now let $S$ move the $m$ left cosets of $S$ in $G$, and send $gS$ to $sgS$. When is $gS$ fixed? If $sgS = gS$ for all $s \in S$, that is, if $g^{-1}sg \in S$ for all $s$. Since $g^{-1}Sg$ and $S$ have equally many elements, this means $g^{-1}Sg = S$, and so $g \in N(S)$. So the fixed cosets are those in $N(S)$, and there are $|N(S)| / |S|$ of them. Call this number $k$. The fact above says that $k$ and $m$ leave the same remainder modulo $p$.

Now use the third part of the theorem, which is shown below. It gives $n_p = |G| / |N(S)|$, and so $m = |G|/|S| = n_p \cdot k$. So $n_p \cdot k$ and $k$ leave the same remainder, and $p$ divides $(n_p - 1) \cdot k$. But $p$ does not divide $k$, since $k$ divides $m$. So $p$ divides $n_p - 1$.

### The other two parts

$G$ moves its Sylow $p$-subgroups by conjugation. Any two are conjugate, so they form a single orbit. What leaves $S$ where it is? The elements of $N(S)$. So the orbit has $|G|/|N(S)|$ elements. And $S$ is contained in $N(S)$. So $|N(S)|$ is a multiple of $p^n$, and $|G|/|N(S)|$ divides $|G|/p^n = m$.

|  | Moving the Sylow subgroups | Moving the cosets |
| --- | --- | --- |
| Which set is counted? | the Sylow $p$-subgroups, $n_p$ of them | the cosets of $S$, $m$ of them |
| What is fixed? | only $S$ | the cosets in $N(S)$ |
| Must one know that all Sylow $p$-subgroups are conjugate? | no | yes, for $m = n_p \cdot k$ |
| What else does one learn? | which one is fixed | $|N(H)|/|H|$ and $|G|/|H|$ leave the same remainder for *every* subgroup $H$ with $p^j$ elements |

The last entry is worth a thought. The second proof used only at the end that $S$ is a Sylow subgroup. Let $H$ be a subgroup with $p^j$ elements that is not yet a Sylow $p$-subgroup. Then $p$ divides $|G|/|H|$, and so also $|N(H)|/|H|$. By [Cauchy’s theorem](/atom/grp.actions.cauchy) the quotient $N(H)/H$ has a subgroup with $p$ elements. The elements of $N(H)$ whose cosets lie in it form a subgroup with $p \cdot |H|$ elements. Go on in this way until the full power of $p$ is reached. So one can build a Sylow subgroup from below, and each $H$ with $p^j$ elements lies in one.

::proofs remainder-one

:::write from-memory proof | From memory
Prove without looking back that $n_p$ is $1$ modulo $p$. Mark the place where you use that $S$ and $R$ have the largest possible power of $p$ as their size.
+++ hint
Let one Sylow $p$-subgroup $S$ move all of them by conjugation. What do you have to show about the fixed points?
+++ hint
If $S$ leaves $R$ where it is, look at the products $sr$.
+++
Let $S$ be a Sylow $p$-subgroup, and let $s \in S$ send each Sylow $p$-subgroup $R$ to $sRs^{-1}$. The size of each orbit divides $|S|$, so it is $1$ or a multiple of $p$. So $n_p$ leaves the same remainder modulo $p$ as the number of fixed points.

$S$ is fixed. Let $R$ be fixed, so $sR = Rs$ for all $s \in S$. Then $SR$ is a subgroup with $|S| \cdot |R| / |S \cap R|$ elements, a power of $p$. It contains $R$. **Because $|R|$ is the largest power of $p$ that divides $|G|$**, $SR = R$. So $S \subseteq R$, and $S = R$ since they are equally large. So there is exactly one fixed point.
:::

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write wilson proof | Back to the children
Let $p$ be a prime. Show that $p$ divides $(p-1)! + 1$. This is Wilson’s theorem.
+++ hint
The number of games with $p$ children is $(p-2)!$. What does the theorem say about it?
+++
The group $S_p$ has $p! = p \cdot (p-1)!$ elements, and $p$ does not divide $(p-1)!$. So its Sylow $p$-subgroups have $p$ elements. Each consists of $e$ and $p - 1$ elements of order $p$. An element of order $p$ in $S_p$ is a single cycle through all $p$ things, and there are $(p-1)!$ of these. Each lies in exactly one such subgroup. So $n_p = (p-1)!/(p-1) = (p-2)!$.

By the theorem $(p-2)!$ is $1$ modulo $p$. Multiply by $p - 1$: then $(p-1)!$ is $p - 1$ modulo $p$. So $(p-1)! + 1$ is divisible by $p$.
:::

:::write fifty-six proof | No room for both
Show that a group with $56$ elements has a normal subgroup with $7$ or with $8$ elements.
+++ hint
Which numbers $n_7$ are possible?
+++ hint
Suppose $n_7 = 8$. How many elements have order $7$, and how many are left?
+++
$56 = 7 \cdot 8$. The number $n_7$ divides $8$ and is $1$ modulo $7$. So it is $1$ or $8$. If it is $1$, the subgroup with $7$ elements is normal.

If it is $8$, there are $8 \cdot 6 = 48$ elements of order $7$. The other elements are $56 - 48 = 8$ in number. A Sylow $2$-subgroup has $8$ elements, and none of them has order $7$. So it consists of just these $8$ elements. So there is only one Sylow $2$-subgroup, and it is normal.
:::

::problem x.grp.sylow.conjugacy-and-counting.08
