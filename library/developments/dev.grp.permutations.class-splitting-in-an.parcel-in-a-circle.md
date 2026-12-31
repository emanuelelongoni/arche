---
id: dev.grp.permutations.class-splitting-in-an.parcel-in-a-circle
title: When can a cycle be turned round by an even renaming?
status: draft
commission: the reading "which-classes-split-alternating-group" of the inquiry "alternating" in docs/proposals/levels
mathematics: dev.grp.permutations.class-splitting-in-an.parcel-in-a-circle/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Five people sit in a circle and pass a parcel to the left. Now they want it to go through the same people the other way round. They could pass it to the right. But suppose that it always goes to the left, and that they change seats instead.

They do this by exchanges: two people get up and take each other's seat, then again two, and so on. Can they manage it with an *even* number of exchanges? Try it, and then try it with seven people.

And would it help if others stood beside the circle and only looked on, but were allowed to take part in the exchanges?

:::write guess line
Five people, then seven. In which case is an even number possible? What would onlookers change?
:::

## One stays, the others change

There is an obvious way. One person stays, and the others change places [across the circle][^mirror]: the left neighbour with the right one, the second on the left with the second on the right.

[^mirror]: ![mirror]
  Whoever sits on the dotted line stays. For five people there are two exchanges, for seven there are three.

For five people these are two exchanges, an even number. For seven they are three. In general, for an odd number $k$ of people, they are $\frac{k-1}2$, and this is even if $k$ leaves the remainder $1$ when it is divided by $4$, and odd if it leaves $3$.

So five people can do it. But seven have only tried one way, and there are others. Could one of these take an even number?

Let us write it down. The parcel's way is the cycle $x = (1\,2\,\cdots\,k)$. If person $\sigma(i)$ takes the seat of person $i$, the parcel goes the way $\sigma x\sigma^{-1}$: the same cycle [with other names][^names]. We want this to be $x^{-1}$.

[^names]: See [When are two permutations conjugate?](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names). In all of $S_k$ the answer to our question is yes, since $x$ and $x^{-1}$ have the same shape. What is new here is that the renaming shall be even.

Suppose that $\rho$ and $\sigma$ both do it, so $\rho x\rho^{-1} = \sigma x\sigma^{-1}$. Then $\rho^{-1}\sigma$ commutes with $x$. It is a reseating after which the parcel goes exactly as before. And for a parcel that goes round *all* the people there are only few of these. If everybody still passes to the same person as before, then the new seat of one person determines the new seats of all the others, one after the other. So everybody has moved on by the same number of seats.

:::pause
So $\sigma = \rho x^j$ for some $j$. What does this say about the number of exchanges, if $k$ is odd?
+++
The cycle $x$ has odd length $k$, so it is a product of $k - 1$ exchanges, an even number. So $x^j$ is even, and $\sigma$ is even exactly if $\rho$ is. All ways to turn the parcel round are of the same kind, all even or all odd.
:::

So for seven people it is impossible. One failed attempt is enough to know this, since all others differ from it by moving everybody on.

::drills which-circles

## Two who look on

Now let an eighth person stand beside the seven. This person is of no use. If a reseating leaves the parcel's way as it was, then the one whom the parcel never reaches is still the one whom it never reaches. So again only the turns of the circle go unnoticed.

But if *two* look on, they can exchange their places, and [the parcel does not notice][^onlookers]. So the seven make their three exchanges, the two make one more, and now there are four.

[^onlookers]: ![onlookers]
  Three exchanges turn the circle round. The fourth does nothing to it, and makes the number even.

You have [seen these two before](/read/dev.grp.renaming.three-cycle.hundred-cards), when every circle of three among five points could be carried to every other by an even renaming. There they were a lucky find. Now let us ask when there is such a find at all.

## What goes unnoticed

Let $n \ge 2$, and let $x$ and $y$ be even permutations of $n$ points with the same shape. Some renaming carries $x$ to $y$. Is there an even one?

It all depends on the renamings that $x$ does not notice, those $c$ with $cxc^{-1} = x$, that is, with $cx = xc$. If one of them is odd, any renaming can be repaired: $\sigma c$ carries $x$ to the same $y$ as $\sigma$ and has the other sign. If all of them are even, nothing can be repaired. Then $\rho^{-1}\sigma$ is even whenever $\rho$ and $\sigma$ carry $x$ to the same $y$. So [the permutations of the shape of $x$ fall into two parts][^halves]: those that one reaches by even renamings, and those that one reaches by odd ones.

[^halves]: ![halves]
  An odd renaming $t$ carries each half onto the other. So the halves are equally large.

:::atom grp.permutations.splitting-by-centraliser | One class or two
Let $n \ge 2$, and let $x$ be an even permutation of $n$ points. All permutations of the shape of $x$ form one class in $S_n$.

- If some odd permutation commutes with $x$, they form one class in $A_n$ too.
- If no odd permutation commutes with $x$, they fall into exactly two classes of $A_n$, of the same size. For every odd $t$, the permutations $x$ and $txt^{-1}$ lie in different ones.
:::

This is the theorem on [classes in a normal subgroup](/read/dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup) once more, for a subgroup of index two. For permutations we can go further, and see from the shape which of the two cases we have.

Look for an odd renaming that $x$ does not notice.

- *A cycle of even length.* Take this cycle alone, and let the others rest. It commutes with $x$, and a cycle of even length is odd.
- *Two cycles of the same odd length $k$.* Exchange a point of the first with a point of the second, then the points that follow these two, and so on in the direction of the arrows. The two cycles change places, and $x$ stays as it is. These are $k$ exchanges, an odd number. Two points that stay are two cycles of length $1$, and we are back at the two who look on.
- *Otherwise* all lengths are odd and different. An unnoticed renaming carries each cycle of $x$ to a cycle of $x$ of the same length. So it must carry each to itself, and there it can only turn it. A turn of a circle of odd length is even. So there is no odd one.

:::atom grp.permutations.class-splitting-in-an | Seen from the shape
Let $n \ge 2$, and let $x$ be an even permutation of $n$ points. The permutations of its shape form two classes in $A_n$ if and only if the lengths of the cycles of $x$ are all odd and all different, where a point that stays is a cycle of length $1$. If the lengths are $k_1, \dots, k_m$, each of the two classes then has $\dfrac{n!}{2\,k_1k_2\cdots k_m}$ elements.
:::

::live grp-renaming/own-circles

::drills unnoticed

## Do not forget those who stay

It is tempting to say this more shortly.

:::atom grp.permutations.false-splits-iff-all-cycles-odd | A shorter rule?
"The class of $x$ falls into two in $A_n$ exactly if all cycles of $x$ have odd length."

No. The cycle $(1\,2\,3)$ in $A_5$ has the lengths $3, 1, 1$, all odd. But $(4\,5)$ commutes with it, and the twenty cycles of length three form a single class.
:::

For three and four points the short rule is true for every $x \ne e$, since there are never two onlookers for a circle of three. This is how such rules arise.

A second temptation comes from the seven. For them $x$ and $x^{-1}$ lie in different halves. Is this the reason why there are two halves?

:::atom grp.permutations.false-split-means-not-conjugate-to-inverse | Forwards and backwards
"If the class of $x$ falls into two in $A_n$, then $x$ and $x^{-1}$ lie in different halves."

No. The five people have shown the contrary. The class of $x = (1\,2\,3\,4\,5)$ falls into two in $A_5$, and the even permutation $(2\,5)(3\,4)$ carries $x$ to $x^{-1}$.
:::

But what then lies in the other half, for five? Let the parcel leave out one person at each step. This is $x^2 = (1\,3\,5\,2\,4)$. To find a renaming, [write one cycle under the other][^star]. It sends $2$ to $3$, $3$ to $5$, $5$ to $4$ and $4$ to $2$. This is a cycle of length four, and so it is odd, and so is every other one. The star lies in the other half.

[^star]: ![star]
  A circle and the star in it. Both visit the same five people. No even renaming carries one to the other.

:::atom grp.permutations.classes-of-a5 | The classes of $A_5$
The group $A_5$ has five classes: $e$ alone, the $15$ double exchanges, the $20$ cycles of length three, and two classes of $12$ cycles of length five. The cycles $x$ and $x^4$ lie in one of these two, $x^2$ and $x^3$ in the other. So

$$60 = 1 + 15 + 20 + 12 + 12 .$$
:::

These are the numbers with which one can [show by counting](/read/dev.grp.actions.class-equation.conjugating-itself) that $A_5$ is simple. Why there are twelve twice, and not twenty-four, we know only now.

::drills halves

## Several circles

When is $x$ carried to $x^{-1}$ by an even renaming, for any shape? If an odd renaming goes unnoticed, always. If not, all renamings that do it have the same sign, so it is enough to look at one. Turn each circle round by itself. A circle of odd length $k$ needs $\frac{k-1}2$ exchanges, and this number is odd exactly for the lengths $3, 7, 11, \dots$ So these have to be counted.

:::atom grp.permutations.conjugate-to-inverse-in-an | Forwards and backwards, for every shape
Let $n \ge 2$, and let $x$ be an even permutation of $n$ points.

- If its cycle lengths, fixed points counted, are not all odd and different, then $x$ and $x^{-1}$ are conjugate in $A_n$.
- If they are all odd and different, then $x$ and $x^{-1}$ are conjugate in $A_n$ exactly if an even number of them leave the remainder $3$ when divided by $4$.
:::

:::pause yes
Ten people sit in two circles, seven in one and three in the other, and each circle has a parcel. Can both parcels be turned round with an even number of exchanges?
+++
The seven need three exchanges and the three need one. Together these are four. Neither circle could have done it alone. And yet the shape has odd and different lengths, so its class falls into two halves. Each half contains with every element also its inverse.
:::

:::recall guess
The number of exchanges matters only up to an even number. What decided was not how one turns the circle, but what one may do in addition without being noticed.
:::

::drills round

## What the count could not see

For $n = 5, 6, 7, 8$ one can prove that $A_n$ is simple by [adding up class sizes](/read/dev.grp.renaming.three-cycle.hundred-cards). A normal subgroup consists of whole classes, and no sum of sizes that contains the $1$ of $e$ divides the order, [except $1$ and the order itself][^all-sums]. Now you can write down all sizes for nine points yourself. The only shapes that fall into two are $9$ and $5, 3, 1$. And here the method ends.

[^all-sums]: You can check this with a short program. Start with the list that holds only $1$. For each class other than that of $e$, with $c$ elements, add to the list all numbers $t + c$ with $t$ in the list so far. A shape that falls into two counts as two classes. For $5, 6, 7, 8$ points the list ends with $12$, $36$, $168$ and $2736$ different numbers, and each time only $1$ and $\frac{n!}2$ divide $\frac{n!}2$.

:::atom grp.renaming.false-class-sums | Is counting always enough?
"Let $n \ge 5$. If a union of classes of $A_n$ contains $e$, and its number of elements divides the order of $A_n$, then it is $\lbrace e \rbrace$ or $A_n$."

No. In $A_9$, with $181\,440$ elements, take $e$ and the shapes
$$\begin{array}{l|r} 2,2,1,1,1,1,1 & 378 \\ 2,2,2,2,1 & 945 \\ 3,3,3 & 2240 \\ 4,2,1,1,1 & 7560 \\ 4,4,1 & 11\,340 \\ 7,1,1 & 25\,920 \end{array}$$
and one of the two halves of the shape $5, 3, 1$, which has $12\,096$ elements. Together these are $60\,480$, exactly a third.
:::

$A_9$ is simple all the same. The third is not a subgroup, but this one does not see from the number.

:::note
*Left and right.* Number the four corners of a regular tetrahedron. Its rotations are [the twelve even permutations](/atom/grp.actions.eg-tetrahedron) of the corners. A third of a turn to the left about the corner $4$ is a circle of three with one onlooker. So no rotation carries it to the same turn to the right. A mirror does, the plane through the corners $4$ and $1$ that exchanges $2$ and $3$.
:::

:::write whole-proof proof | Without looking
Let $n \ge 2$, and let $x$ be an even permutation of $n$ points whose cycle lengths, fixed points counted, are all odd and all different. Prove that no odd permutation commutes with $x$, and conclude that some permutation of the same shape cannot be reached from $x$ by an even renaming.
+++ hint
What does $cxc^{-1} = x$ say about the cycles of $x$, if one renames them by $c$?
+++ hint
For the second part take any odd $t$, and look at $txt^{-1}$.
+++
Let $cxc^{-1} = x$. Renaming by $c$ carries the cycles of $x$ to the cycles of $cxc^{-1} = x$, and the lengths stay the same. As the lengths are all different, $c$ carries each cycle to itself. Let $(a_1\,\dots\,a_k)$ be one of them, and let $c(a_1) = a_{1+j}$, with indices counted modulo $k$. From $cx = xc$ we get $c(a_2) = c(x(a_1)) = x(c(a_1)) = a_{2+j}$, and so on. So on these points $c$ is the $j$-th power of the cycle. The cycle has odd length, so it is even, and so are its powers. So $c$ is a product of even permutations.

As $n \ge 2$ there is an odd $t$. Let $y = txt^{-1}$, which has the shape of $x$. If $y = gxg^{-1}$ with an even $g$, then $c = g^{-1}t$ satisfies $cxc^{-1} = g^{-1}yg = x$, and $c$ is odd. But there is no such $c$.
:::

## What to take with you

- If a thing can be done in many ways, ask by what two ways differ. Here they differ by something that goes unnoticed.
- "In the smaller group" is a real condition. What is one class in $S_n$ may be two in $A_n$.
- Count those who do nothing. A point that stays is a cycle of length $1$.
- A rule that is true for three and four points has been tested on two cases.
- Adding up the sizes of classes can exclude a normal subgroup. That a sum fits does not show that there is one.

## Problems

:::write six-numbers proof | Six exceptional numbers
Show that in $A_n$ every element is conjugate to its inverse exactly for $n = 1, 2, 5, 6, 10, 14$.
+++ hint
You need different odd numbers with the sum $n$, of which an odd number leave the remainder $3$ modulo $4$. Sort $n$ by its remainder modulo $4$.
+++ hint
For $n = 4m$ take $n - 1$ and $1$. For large $n$ with the remainder $1$ or $2$ one needs three or four numbers.
+++
For $n = 1$ and $n = 2$ the group $A_n$ is trivial. For $n \ge 2$, by the theorem, some element is not conjugate to its inverse exactly if $n$ is a sum of different odd numbers of which an odd number leave the remainder $3$.

If $n$ leaves the remainder $3$, take $n$ alone. If $n \ge 4$ is a multiple of $4$, take $n - 1$ and $1$. If $n \ge 9$ leaves the remainder $1$, take $n - 4$, $3$ and $1$: here $n - 4 \ge 5$ leaves the remainder $1$. If $n \ge 18$ leaves the remainder $2$, take $n - 9$, $5$, $3$ and $1$: here $n - 9 \ge 9$ leaves the remainder $1$.

There remain $5$, $6$, $10$ and $14$. The sums are $5$; $5 + 1$; $9 + 1$ and $7 + 3$; $13 + 1$, $11 + 3$ and $9 + 5$. There are no others, because an even number needs an even number of odd summands, and four different ones have at least the sum $1 + 3 + 5 + 7 = 16$; and three have at least $9$. In each of these sums the number of summands with the remainder $3$ is even.
:::

:::write squares proof | Stars and squares
Let $p$ be an odd prime, and let $p$ people sit in a circle, numbered by the remainders modulo $p$. The parcel goes from $i$ to $i + 1$. For $1 \le k \le p - 1$ let it go instead from $i$ to $i + k$. Show that the first way is carried to the second by an even renaming exactly if $k$ is a square modulo $p$. For which numbers of people does the star with $k = 2$ lie in the same half as the circle, among $p = 3, 5, 7, 11, 13, 17$?
+++ hint
Find one renaming that is a multiplication.
+++ hint
Every remainder except $0$ is a power of one of them, by [the theorem on primitive roots](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime). What is the sign of the multiplication by this one?
+++
Let $\mu_k$ be the renaming $i \mapsto ki$. It carries the step from $i$ to $i + 1$ to the step from $ki$ to $ki + k$. So it carries the first way to the second. All renamings that do so have the same sign, because $p$ is odd and there are no onlookers. So the sign of $\mu_k$ decides.

Let $g$ be a primitive root. The multiplication $\mu_g$ leaves $0$ alone and runs through the other $p - 1$ remainders in one cycle, $1, g, g^2, \dots$ The length $p - 1$ is even, so $\mu_g$ is odd. If $k = g^j$, then $\mu_k = \mu_g^{\,j}$ is even exactly if $j$ is even. And this means that $k$ is a square: if $j = 2i$, then $k = (g^i)^2$; and if $k = (g^i)^2 = g^{2i}$, then $j - 2i$ is a multiple of $p - 1$, so $j$ is even.

The number $2$ is a square modulo $7$ ($3^2 = 9$) and modulo $17$ ($6^2 = 36$), and not modulo $3, 5, 11, 13$, as one sees from the list of squares. So the star lies in the same half as the circle for $7$ and $17$ people.
:::

That the sign of a multiplication tells the squares was found by Zolotarev in 1872, and from [his formula](/atom/nt.reciprocity.zolotarev) one can [prove the law of quadratic reciprocity by dealing cards](/atom/nt.reciprocity.reciprocity.proof-dealing-cards).

::problem x.grp.permutations.class-splitting.20
