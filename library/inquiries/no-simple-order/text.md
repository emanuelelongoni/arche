title: Only a number
question: How does a number betray that a group is not simple?
design: no-simple-order
needs: finite groups, normal subgroups, homomorphisms; Sylow's theorems; groups acting on things; even and odd rearrangements; logarithms in one chapter; small fields in one chapter
colour: #6a3d14
form: chapters

# Only a number
@ What can one learn from a number alone?

Somebody has a finite group and does not show it. They only say how many elements it has. And they claim that it is *simple*: it has more than one element, and no normal subgroups except $1$ and the whole group. So no homomorphism can forget just a part of it. It forgets nothing or everything.

Can one find out from the number alone that they are wrong?

At first this looks hopeless. A number says nothing about how things are done one after the other. There are $2328$ different groups with $128$ elements, and the number $128$ fits all of them. Yet for most numbers the answer is yes.

If the number is a prime, the group is a clock with this number of hours. It is simple, and there is nothing more to say. We leave these groups aside. So from now on *simple* means: simple, and not every two elements commute. The smallest example that one meets is the group of the $60$ even rearrangements of five things. We shall want to know whether there is a smaller one.

:::try primepower
Show that the number of elements of such a group is not a power of a prime.
+++ A hint
What do you know about the elements that commute with all others, if the number is a power of a prime?
+++ Ours
In a group with $p^a$ elements, $a \geq 1$, the centre has more than one element. The centre is normal. So in a simple group it would be everything, and then any two elements commute.
:::

Now for numbers with several primes. Let $p$ be a prime that divides the number $n$ of elements, and let $p^a$ be the full power of $p$ in $n$. Ludwig Sylow showed in 1872 that there are subgroups with $p^a$ elements, that any two of them are carried into each other by the group, and that their number $n_p$ satisfies two conditions:


1. $n_p$ divides $\frac n{p^a}$.
2. $n_p$ leaves the remainder $1$ on division by $p$.


If $n_p = 1$, the single subgroup of this kind is normal. So a simple group needs $n_p > 1$ for every prime $p$ that divides $n$.

:::read R:dev.grp.sylow.simple-orders.what-a-number-forbids | How can a number forbid a simple group?
The first tests, one after the other, on small numbers.
:::

:::law A large prime
Let $p$ be a prime that divides $n$, with $p^2 > n$ and $n \neq p$. Then no group with $n$ elements is simple.
:::

*Proof.* Let $n = pm$. Then $m < p$. The number $n_p$ divides $m$, so it is smaller than $p$. The only number below $p$ with the remainder $1$ is $1$. ∎

:::try years
Is there a simple group with as many elements as one of the years from $2026$ to $2030$?
+++ A hint
Split the numbers into primes. Two of them are primes themselves.
+++ Ours
$2027$ and $2029$ are primes, and these groups we have left aside. $2026 = 2 \cdot 1013$ has a large prime.

$2028 = 4 \cdot 3 \cdot 13^2$. For $p = 13$ the number $n_{13}$ divides $12$ and leaves the remainder $1$ on division by $13$. So it is $1$.

$2030 = 2 \cdot 5 \cdot 7 \cdot 29$. Here $n_{29}$ divides $70$. But $30$ and $59$ do not divide $70$. So it is $1$ again.

So there is none in these five years.
:::

:::piece sieve
:::

*Each button tests one prime: it crosses out all numbers for which there can be only one subgroup of this kind.* Which prime does the most? With the slider you can ask about a single number.

When all primes have been asked, only $22$ of the numbers up to $200$ are left:
$12$, $24$, $30$, $36$, $48$, $56$, $60$, $72$, $80$, $90$, $96$, $105$, $108$, $112$, $120$, $132$, $144$, $150$, $160$, $168$, $180$ and $192$.

For each of these Sylow's conditions leave some freedom for every prime. One needs other ideas.

:::answer 0
A first answer, however rough. **How does a number betray that a group is not simple?**
:::

# Half of it
@ What does it mean that a number is even, but only just?

Here is an idea that kills a quarter of all numbers at once. Let the group $G$ act on itself. An element $g$ sends each element $x$ to $gx$. So $g$ is a rearrangement of the $n$ elements. And a rearrangement is even or odd.

:::piece turns
:::

*Choose how many elements the group has, and the order $d$ of $g$.* All circles have the same length. When is $g$ odd?

:::try circles
Let $g$ have the order $d$. Describe the circles into which $x \mapsto gx$ divides the $n$ elements. Show that this rearrangement is odd exactly if $d$ is even and $\frac nd$ is odd.
+++ Ours
From $g^ix = x$ it follows that $g^i = 1$. So each $x$ comes back after exactly $d$ steps. All circles have the length $d$, and there are $\frac nd$ of them.

A circle of length $d$ can be made from $d - 1$ exchanges. So altogether one needs $\frac nd(d - 1)$ exchanges. This is odd exactly if both factors are odd.
:::

:::law Half of it
Let $n = 2^km$ with $k \geq 1$ and odd $m$. If a group with $n$ elements has an element of order $2^k$, then it has a normal subgroup with $\frac n2$ elements, and even one with $m$ elements.
:::

:::try half
Prove the law.
+++ A hint
"Even or odd" is a homomorphism. What does it forget?
+++ Another hint
For the second part go on with the smaller group. What is its element of order $2^{k-1}$? And why is the subgroup at the end normal in the whole group?
+++ Ours
Let $g$ have the order $2^k$. Then $\frac nd = m$ is odd, so $g$ acts as an odd rearrangement. So the homomorphism from $G$ to $\{\text{even}, \text{odd}\}$ takes both values. The elements that act as even rearrangements form a normal subgroup $G_1$ with $\frac n2$ elements.

If $k \geq 2$, then $g^2$ lies in $G_1$ and has the order $2^{k-1}$. So $G_1$ has in turn a normal subgroup with half as many elements, and so on, until a subgroup $M$ with $m$ elements is reached.

All elements of odd order lie in $M$: an element of odd order always acts as an even one, so it lies in $G_1$, and so on. And every element of $M$ has odd order, since the order divides $m$. So $M$ consists of exactly the elements of odd order. This set is carried to itself by $x \mapsto hxh^{-1}$ for each $h$ in $G$. So $M$ is normal in $G$.
:::

For $k = 1$ one does not even have to look for the element.

:::try twiceodd
Show that a group with an even number of elements has an element of order $2$. Conclude that a simple group never has twice an odd number of elements.
+++ A hint
Put each element together with its opposite.
+++ Ours
The elements with $x \neq x^{-1}$ come in pairs $x, x^{-1}$. So their number is even. So the number of elements with $x = x^{-1}$ is even too. The element $1$ is one of them, so there is another one, and it has the order $2$.

If $n = 2m$ with odd $m$, this element has the order $2^k$ with $k = 1$. So there is a normal subgroup with $m$ elements. For $m > 1$ the group is not simple, and for $m = 1$ any two elements commute.
:::

So $30$, $90$ and $150$ are gone, and with them every fourth number of all. Each even number that remains is divisible by $4$. Where $4$ divides the number, the law still says something, but no longer about the number alone: in a simple group the subgroups with $2^k$ elements are not clocks.

:::try klein
A simple group has $n = 4m$ elements with odd $m$. Show that it has no element of order $4$. What do its subgroups with $4$ elements look like?
+++ Ours
An element of order $4$ would give a normal subgroup with $m$ elements, and $m > 1$, since $n$ is not a power of $2$. So each element of a subgroup with $4$ elements has the order $1$ or $2$. So besides $1$ there are three elements $a, b, ab$, each of order $2$, and they commute.

In the group of the $60$ even rearrangements these are for example $(1\,2)(3\,4)$, $(1\,3)(2\,4)$ and $(1\,4)(2\,3)$.
:::

## The smallest prime

What is special about $2$ here? Burnside found that it is not the number $2$ but its place: it is the smallest prime that divides $n$. Let $p$ be the smallest prime divisor of $n$, whichever it is. If the subgroups with $p^a$ elements are clocks, then the group has [a normal subgroup with $\frac n{p^a}$ elements](A:grp.extensions.cyclic-sylow-smallest-prime). The proof is no longer a matter of even and odd. It uses a homomorphism that collects the traces of an element in all cosets at once. But one can use the result without knowing the proof.

:::try squarefree
Show that no group is simple if its number of elements is divisible by no square except $1$. And what does a simple group need at its smallest prime?
+++ A hint
How many elements has a subgroup with the full power of $p$, if $p^2$ does not divide $n$?
+++ Ours
If no square divides $n$, the full power of the smallest prime $p$ is $p$ itself. A group with $p$ elements is a clock. So there is a normal subgroup with $\frac np$ elements. It is not the whole group. If it is $1$, then $n = p$, and we have left these groups aside.

So in general: if $p$ is the smallest prime divisor of the size of a simple group, then $p^2$ divides the size. For $p = 2$ we have seen this already, with even and odd alone.
:::

About $61$ of $100$ numbers have no square divisor. So this one sentence removes more than half of all numbers, and for the rest it says where to look: at the smallest prime.

And odd numbers? William Burnside asked in 1911 whether there is a simple group with an odd number of elements. Walter Feit and John Thompson showed in 1963 that there is none. The proof fills $255$ pages, a whole issue of a journal. So in truth half of all numbers fall for this one reason. We shall not use it.

# No room
@ Can a group be too full?

Let $p$ divide $n$ just once. Then the subgroups with $p$ elements are clocks, and any two of them have only $1$ in common. So each of them brings $p - 1$ elements that lie in no other. If there are $n_p$ of them, this makes $n_p(p - 1)$ elements of order $p$. A group has only $n$ places.

:::piece room
:::

*Choose a number, and for each prime how many subgroups there are. The places fill up.* A choice $1$ would mean a normal subgroup. So try to avoid it everywhere. For which numbers is there room?

:::try thirtytwo
Show that there is no simple group with $105 = 3 \cdot 5 \cdot 7$ elements, and none with $132 = 4 \cdot 3 \cdot 11$.
+++ A hint
For $132$ begin with $11$, then take $3$. How many places are left for the subgroups with $4$ elements?
+++ Ours
In a simple group with $105$ elements $n_7$ would be $15$ and $n_5$ would be $21$. These are $15 \cdot 6 + 21 \cdot 4 = 174$ elements. There are only $105$.

With $132$ elements $n_{11} = 12$, which gives $120$ elements of order $11$. Further $n_3$ is at least $4$, and this gives at least $8$ elements of order $3$. So at most $4$ places are left. A subgroup with $4$ elements fills them all. So there is only one of this kind, and it is normal.
:::

:::try fiftysix
What is the situation with $56$ elements? And with $12$?
+++ Ours
With $56 = 8 \cdot 7$ elements $n_7$ would be $8$, with $48$ elements of order $7$. Eight places are left. A subgroup with $8$ elements contains none of order $7$, so it fills these places, and there is only one. So either the subgroup with $7$ elements is normal or the one with $8$.

With $12 = 4 \cdot 3$ it is the same: four subgroups with $3$ elements leave $12 - 8 = 4$ places.
:::

These two are not single cases. Both are of the form $p(p + 1)$, and we shall come back to them at the end.

:::try threeprimes
Let $p < q < r$ be primes. Show that [no group with $pqr$ elements is simple](A:grp.sylow.order-pqr).
+++ A hint
Which values can $n_r$ have? What is the least that $n_q$ and $n_p$ can be?
+++ Ours
Suppose that the group is simple. $n_r$ divides $pq$, is larger than $1$ and leaves the remainder $1$ on division by $r$. So it is larger than $r$, and $p$ and $q$ are too small. So $n_r = pq$. In the same way $n_q$ divides $pr$ and is larger than $q$, so it is at least $r$. And $n_p$ is at least $q$.

With the element $1$ this makes at least
$$pq(r - 1) + r(q - 1) + q(p - 1) + 1 = pqr + (r - 1)(q - 1)$$
elements. This is more than $pqr$.
:::

And now the number $60$. There must be $6$ subgroups with $5$ elements, and these have $24$ elements of order $5$. There are $4$ or $10$ subgroups with $3$ elements. Suppose $10$. These give $20$ elements of order $3$. Together with $1$ this is $45$. There is room for $15$ more.

In the group of the even rearrangements of five things there are exactly $15$ elements of order $2$. So

$$60 = 1 + 24 + 20 + 15 ,$$

and the group is full to the last place. So here the number does not betray anything, because there is nothing to betray.

:::read R:dev.grp.sylow.order-sixty.only-one-simple-group | Why is there only one simple group with sixty elements?
The number even betrays the whole group.
:::

## The other way round

Counting can do more than forbid. It can also show that a group *is* simple. Put two elements into the same class if they are carried into each other by the group, so if one is $gxg^{-1}$ for the other, $x$. A normal subgroup contains with each element its whole class. So it is put together from whole classes, and $1$ is one of them. And the number of its elements divides $n$. These two demands rarely fit together.

:::try classes
In the group of the $60$ even rearrangements of five things the classes have $1$, $15$, $20$, $12$ and $12$ elements. Show from this alone that the group is simple.
+++ A hint
A normal subgroup has $1 + \dots$ elements. Which divisors of $60$ can be reached?
+++ Ours
A normal subgroup that is neither $1$ nor everything would have at most $30$ elements. So besides $1$ it contains classes with at most $29$ elements together. From $12, 12, 15, 20$ one can choose: $12$, $15$, $20$, $12 + 12 = 24$ and $12 + 15 = 27$. With the element $1$ this is $13$, $16$, $21$, $25$ and $28$. None of these divides $60$.
:::

:::try classes168
A group with $168$ elements has the classes $1$, $21$, $56$, $42$, $24$, $24$. Is it simple?
+++ A hint
The divisors of $168$ up to half of it are $1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56$ and $84$. Take $1$ away from each. Only two classes have an odd number of elements, that of $1$ and one other.
+++ Ours
Yes. Classes other than $1$ with at most $83$ elements together are needed. An even size of the subgroup needs an odd sum, so the class with $21$ elements takes part. So the sum is $21$, $45$, $63$, $69$ or $77$, and the sizes are $22$, $46$, $64$, $70$ and $78$. None divides $168$. An odd size greater than $1$ can only be $3$, $7$ or $21$. The sum would be $2$, $6$ or $20$, and there is no class as small as this except that of $1$.
:::

So numbers can bear witness in both directions. The size alone can only accuse. The sizes of the classes can also acquit.

:::answer 1
Once more, and perhaps in other words. **How does a number betray that a group is not simple?**
:::

# Few things
@ How small can the home of a simple group be?

A group that is simple cannot act half-heartedly. Let it act on $k$ things. The elements that move nothing form a normal subgroup. So if anything is moved at all, each element except $1$ moves something. The group is then a group of rearrangements of the $k$ things. Further, all of them are even. Otherwise the even ones would be a normal subgroup with half of the elements.

:::law Few things
If a simple group with $n$ elements acts on $k$ things and moves at least one of them, then $n$ divides $\frac{k!}2$.
:::

And there are always things to act on. The group carries its $n_p$ subgroups with $p^a$ elements into each other. If it has a subgroup $H$ with $\frac nk$ elements, it acts on the $k$ cosets of $H$.

:::try smallhome
Show that a simple group can move nothing if there are fewer than five things. Show that there is no simple group with $24$, $36$, $48$, $72$, $96$, $108$ or $192$ elements.
+++ A hint
Look at $n_2$ or at $n_3$.
+++ Ours
For $k \leq 4$ the number $\frac{k!}2$ is at most $12$. A simple group with $12$ elements we have excluded. The other divisors $1, 2, 3, 4, 6$ are $1$, primes, a power of a prime, or twice an odd number.

For $24$, $48$, $96$ and $192$, which are $3$ times a power of $2$, we have $n_2 = 3$. For $36 = 4 \cdot 9$, $72 = 8 \cdot 9$ and $108 = 4 \cdot 27$ we have $n_3 = 4$. So such a group would have to move three or four things.
:::

What about five things? The even rearrangements of five things are $60$. So a simple group with a home of five things has at most $60$ elements.

:::try six
A simple group acts on six things and moves at least one. Show that it has $60$ or $360$ elements. You may use that the group $A_6$ of the even rearrangements of six things [is simple](A:grp.permutations.an-simple), and that [no simple group has fewer than $60$ elements](A:grp.sylow.no-simple-below-60).
+++ A hint
If the group is not all of $A_6$, then $A_6$ acts on its cosets.
+++ Ours
The group lies in $A_6$, which has $360$ elements. If it has fewer, say $\frac{360}k$ with $k > 1$, then $A_6$ acts on the $k$ cosets and moves them. As $A_6$ is simple, $360$ divides $\frac{k!}2$. For $k \leq 5$ this is at most $60$. So $k \geq 6$, and the group has at most $60$ elements. It has at least $60$ as well.
:::

:::law Six things
A simple group that moves something among six things has $60$ or $360$ elements.
:::

This is a strong tool. For $120$ the only possible $n_5 > 1$ is $6$. So there is no simple group with $120$ elements. The number $120$ itself divides $\frac{6!}2$, so the law on few things would not have been enough.

:::try more
Show that there is no simple group with $300$, $600$, $1050$ or $3000$ elements.
+++ A hint
How many subgroups with $25$ or $125$ elements are possible?
+++ Ours
$300 = 12 \cdot 25$: $n_5$ divides $12$ and is $1$ or $6$. $600 = 24 \cdot 25$: $n_5$ divides $24$ and is $1$ or $6$. $3000 = 24 \cdot 125$: the same. So a simple group of this kind would have a home of six things, and $60$ or $360$ elements.

$1050 = 2 \cdot 525$ is twice an odd number.
:::

## Where two meet

If $p$ divides $n$ more than once, one cannot count as before, because two subgroups with $p^a$ elements may overlap. But one can use just that. The place where two of them overlap most is a special place, and a simple group cannot afford one.

:::law Two primes, one of them once
Let $p$ and $q$ be different primes and $a \geq 1$. Then no group with $p^aq$ elements is simple.
:::

:::try overlap
Prove the law. Let $P_1, \dots, P_q$ be the subgroups with $p^a$ elements. Consider first the case that any two of them have only $1$ in common, and count.
+++ A hint
In the other case let $D$ be as large as possible among the common parts of two different $P_i$. Let $N$ be the group of all $g$ with $gDg^{-1} = D$. How many subgroups with a full power of $p$ has $N$?
+++ Another hint
In a group with $p^a$ elements each proper subgroup $D$ is a *proper* part of its own $N$. Use this to see that $N$ does not have just one such subgroup. Then show that $D$ lies in all $P_i$.
+++ Ours
Suppose that the group $G$ is simple. Then there are more than one of these subgroups, and their number divides $q$. So there are $q$.

*No overlaps.* Then they have $q(p^a - 1)$ elements other than $1$. There are $p^aq - q(p^a - 1) = q$ places left. A subgroup with $q$ elements fills them. So there is only one, and it is normal. This is a contradiction.

*Overlaps.* Let $D = P_1 \cap P_2 \neq 1$ be as large as possible. In $P_1$ more elements than those of $D$ itself keep $D$, and in $P_2$ as well. So $N \cap P_1$ and $N \cap P_2$ are larger than $D$.

Suppose that $N$ had only one subgroup $S$ with the full power of $p$ in the size of $N$. Then $N \cap P_1$ and $N \cap P_2$ would lie in $S$, and $S$ lies in some $P_i$. So $P_i \cap P_1$ would be larger than $D$, so $P_i = P_1$. In the same way $P_i = P_2$. This is a contradiction.

So $N$ has more than one such subgroup. Their number divides $q$, so there are $q$. Each of them contains $D$, because $D$ is normal in $N$ and its size is a power of $p$. Two different ones, $S$ and $S'$, lie in different $P_i$: if both were in $P_i$, they would both be contained in $N \cap P_i$, which cannot be larger than $S$, and so $S = S'$. So all $q$ groups $P_i$ contain such an $S$, and so $D$.

So $D$ lies in the common part of all $P_i$. This common part is normal, it is not $1$, and it is not $G$. So $G$ is not simple.
:::

This removes $80$, $112$ and $160$, and infinitely many others. Burnside proved in 1904 that two primes are never enough, in whatever powers. His proof looks for something quite different, for averages of roots of unity.

:::read R:dev.grp.extensions.prime-power-class.two-primes | Why are two different primes not enough?
How Burnside used numbers that have nothing to do with counting elements.
:::

:::piece witnesses
:::

*Press a number, then the reason that excludes it.* Some numbers fall for several reasons. Four fall for none.

If one collects everything, then of all numbers up to $200$ only $60$, $144$, $168$ and $180$ are left. Two of these, $144$ and $180$, [do not belong to a simple group](R:dev.grp.classification.simple-up-to-200.which-resist). $144$ has only the primes $2$ and $3$. And the number $168$ is honest: [there is exactly one such group](R:dev.grp.small-simple.one-six-eight.eight-points).

# Almost no number
@ How many numbers survive?

So up to $200$ there are two numbers of simple groups. Does this become better or worse for large numbers? One could think that large numbers, with many divisors, leave more and more freedom.

:::piece share
:::

*The curve shows which share of the numbers up to $N$ gets past Sylow's conditions alone.* The numbers on the horizontal axis grow by factors of ten.

It is $11$ of $100$ up to $200$, about $5.7$ of $100$ up to ten thousand, and $1.8$ of $100$ up to a million. Does it go to $0$?

:::law Almost no number
Let $s(N)$ be the number of $n \leq N$ for which there is a simple group with $n$ elements (in which not every two elements commute). Then $s(N)/N$ tends to $0$.
:::

## Two thirds at one stroke

Before the proof, a look at how much the very first test does. Each number $n \leq N$ with a prime factor $p > \sqrt N$ falls under the law on a large prime, unless it is itself this prime, and the primes we have left aside. For large $N$ this happens to [about $69$ of $100$ numbers](A:nt.elementary-primes.smooth). The exact limit of this share is $\ln 2$.

:::try shareln
Why is it $\ln 2$? You may use that the sum of $\frac1p$ over all primes between $\sqrt N$ and $N$ tends to $\ln 2$.
+++ A hint
Can a number up to $N$ have two different prime factors larger than $\sqrt N$?
+++ Ours
No, since the product of the two would be larger than $N$. So each of these numbers is counted exactly once if one counts for each prime $p$ with $\sqrt N < p \leq N$ the numbers up to $N$ that $p$ divides. There are $\left\lfloor\frac Np\right\rfloor$ of them.

So altogether it is $N$ times the sum of the $\frac1p$, up to an error of at most $1$ for each prime. And the primes up to $N$ are a vanishing share of $N$. So the share tends to $\ln 2 = 0.693\ldots$
:::

So at most a third is left after one line of thought. But one test of this kind never brings the share down to zero. For this one needs all primes, also the smaller ones.

## Why almost nothing is left

Larry Dornhoff published this in 1968 under the title *Simple groups are scarce*. The proof that we look for splits the numbers as Paul Erdős [did it in 1974](https://www.renyi.hu/~p_erdos/1974-27.pdf). About groups it uses nothing but Sylow's conditions. In what follows $\ln$ is the natural logarithm, and $L = 1 + \ln N$. You may use that
$$1 + \frac12 + \frac13 + \dots + \frac1N \leq L .$$

The idea is this. If $n$ has a large prime factor $p$, then $n_p > 1$ must be at least $p + 1$, and such a divisor is a rare piece of luck. And numbers without any large prime factor are rare as well.

:::try luck
Let $n \leq N$ be the size of a simple group, and let a prime $p$ divide $n$. Show that $p(1 + kp)$ divides $n$ for some $k \geq 1$. Conclude: for each real number $y \geq 1$ at most $\frac{2NL}{y}$ of the numbers $n \leq N$ are sizes of simple groups and have a prime factor larger than $y$.
+++ A hint
How many numbers up to $N$ are divisible by $p(1 + kp)$? This is at most $\frac N{kp^2}$.
+++ Another hint
$\frac1{m^2} < \frac1{m-1} - \frac1m$. So how large is the sum of all $\frac1{m^2}$ with $m > y$?
+++ Ours
$n_p = 1 + kp$ with $k \geq 1$. It divides $n/p^a$, so it has no factor in common with $p$, and $p(1 + kp)$ divides $n$. Since $n \leq N$, also $k \leq N$.

For given $p$ and $k$ at most $\frac N{p(1 + kp)} < \frac N{kp^2}$ numbers up to $N$ are divisible by $p(1 + kp)$. Added over all $k \leq N$ this is at most $\frac{NL}{p^2}$. Now add over all primes $p > y$. This is less than the sum over all whole numbers $m > y$, and
$$\sum_{m > y} \frac1{m^2} < \frac1{\lfloor y \rfloor} \leq \frac2y .$$
:::

So with $y = L^2$ there are at most $\frac{2N}L$ such numbers. Divided by $N$ this goes to $0$, though slowly.

:::try smallprimes
Now count the numbers $n \leq N$ that have only prime factors $p \leq y$. Show that there are at most $N^{3/4}e^{8y^{1/4}}$ of them.
+++ A hint
For $n \leq N$ we have $1 \leq \left(\frac Nn\right)^{3/4}$. So add up $\left(\frac Nn\right)^{3/4}$ over *all* numbers $n$ with only small prime factors, without the bound $N$.
+++ Another hint
Multiply out $\prod_{p \leq y}\left(1 + p^{-3/4} + p^{-6/4} + \dots\right)$. For $0 \leq u \leq 0.6$ one has $\frac1{1 - u} \leq e^{2u}$.
+++ Ours
The number that we look for is at most
$$\sum_n \left(\frac Nn\right)^{3/4} = N^{3/4} \prod_{p \leq y} \left(1 + p^{-3/4} + p^{-6/4} + \dots\right) = N^{3/4} \prod_{p \leq y} \frac1{1 - p^{-3/4}} ,$$
where the sum runs over all $n$ with only prime factors $p \leq y$. If one multiplies out the product, each such $n$ appears exactly once, by the unique factorisation into primes.

Here $p^{-3/4} \leq 2^{-3/4} < 0.6$. So each factor is at most $e^{2p^{-3/4}}$, and the product is at most $e^{2T}$ with
$$T = \sum_{m \leq y} m^{-3/4} \leq \int_0^y t^{-3/4}\,dt = 4y^{1/4} .$$
:::

:::try scarce
Put both together and finish the proof.
+++ Ours
With $y = L^2$ we have $y^{1/4} = \sqrt L$. Each size $n \leq N$ of a simple group has a prime factor larger than $y$, or it has none. So
$$\frac{s(N)}N \leq \frac2L + N^{-1/4}e^{8\sqrt L} .$$
The first term tends to $0$. The second one is $e^{8\sqrt L - (L - 1)/4}$, and $L$ grows much faster than $\sqrt L$. So it tends to $0$ too.
:::

Notice what has been proved. We know nothing about the large simple groups. But we know that for almost every number nobody needs to look.

Erdős asked how fast the share of the numbers that pass Sylow's conditions falls. In 2026 Eric Li gave [an answer in a manuscript](https://arxiv.org/abs/2606.24872): among the numbers up to $N$ it is about $e^{-c\sqrt{\ln N \cdot \ln\ln N}}$ with $c = \frac1{\sqrt{2\ln 2}}$, where "about" means that the exponent is right up to a factor that tends to $1$. This is the curve that you have seen.

For the simple groups themselves the truth is much more extreme. Up to a million there are only $56$ simple groups in which not all elements commute. One knows this from a list of all finite simple groups, and we shall speak of it at the end.

:::answer 2
You have looked at single numbers and at all at once. **How does a number betray that a group is not simple?**
:::

# The same number twice
@ Does the number tell which group it is?

If the number does belong to a simple group, does it say which one? For $60$ and for $168$ it does. So let us take the even rearrangements of eight things. There are
$$\frac{8!}2 = 20160$$
of them, and the group is simple.

Now something completely different. There is a field with four elements, $0, 1, w, w + 1$, in which $1 + 1 = 0$ and $w^2 = w + 1$. Take all tables of three times three elements of this field with determinant $1$. Do not distinguish two tables if one is a multiple of the other. Call this group $L$.

:::try fourfield
How many elements does $L$ have?
+++ A hint
First count all invertible tables, row by row. Then the determinants. Which multiples of a table have the same determinant?
+++ Ours
The first row is any row except $0$: $64 - 1$ possibilities. The second is not a multiple of the first: $64 - 4$. The third is not a combination of both: $64 - 16$. So there are $63 \cdot 60 \cdot 48 = 181440$ invertible tables.

The determinant can have three values, all equally often. So $60480$ have the determinant $1$. If one multiplies a table by $c \neq 0$, its determinant is multiplied by $c^3 = 1$. So each table lies together with two others, and $L$ has $\frac{60480}3 = 20160$ elements.
:::

This group [is simple as well](A:grp.linear.psl-simple). So there are two simple groups with $20160$ elements. Are they the same group in two dresses? This does happen: with $168$ elements the tables of two rows with entries modulo $7$ and the tables of three rows with entries modulo $2$ give [the same group](R:dev.grp.zoo.psl2-f7-fano-model.two-models).

:::piece bag
:::

*In the bag is one of the two groups. Each time you press, an element is drawn at random, and you are told its order.* Draw until you are sure which group it is.

:::try orders
Show that the group of the even rearrangements of eight things has elements of order $6$ and of order $15$. Why does it follow that the two groups are different, if the bag of $L$ contains none of them?
+++ Ours
$(1\,2\,3)(4\,5\,6\,7\,8)$ is a circle of three and a circle of five. Both are even, and it comes back after $15$ steps. $(1\,2\,3\,4\,5\,6)(7\,8)$ consists of two odd circles, so it is even, and it has the order $6$.

An isomorphism does not change the order of an element. So if one group has an element of order $15$ and the other has not, there is no isomorphism.
:::

:::try sure
In the group of rearrangements $5040$ elements have the order $6$, and $2688$ have the order $15$. You draw again and again from the bag and wait for one of these. How likely is it that after $10$ draws there was none, if the rearrangements are in the bag? Can you ever be sure that $L$ is in the bag?
+++ Ours
The chance that a single draw shows neither of the two orders is $\frac{20160 - 7728}{20160} = \frac{12432}{20160} = \frac{37}{60}$, about $0.617$. After ten draws it is $\left(\frac{37}{60}\right)^{10}$, about $0.008$.

If $L$ is in the bag, no draw proves it. One only becomes more and more certain. A single element of order $15$ would settle the matter at once, but its absence never does.
:::

One has to *prove* that $L$ has no such elements. Drawing often is not enough.

:::try fifteen
Show that $L$ has no element of order $15$. You may use the field with $16$ elements. It contains the field with four elements, and $x^5 = 1$ has five solutions in it.
+++ A hint
An element of order $15$ would commute with an element $x$ of order $5$. What are the eigenvalues of $x$?
+++ Another hint
Show that $x$ can be written as a table with $x^5 = 1$, with the eigenvalues $1, \zeta, \zeta^4$. Which tables commute with it?
+++ Ours
Let $g$ be an element of $L$ of order $15$, and $x = g^3$, of order $5$. Take a table $X$ for $x$. Then $X^5 = c$ is a multiple of $1$, with $c^3 = 1$. If one takes $cX$ instead, then $(cX)^5 = c^5c = c^6 = 1$. So we may suppose $X^5 = 1$.

The eigenvalues of $X$ satisfy $\zeta^5 = 1$. They lie in the field with $16$ elements. In the field with four elements only $\zeta = 1$ is possible. As $X \neq 1$ and $X^5 = 1$, where $5$ is odd, not all eigenvalues are $1$. With $\zeta$ also $\zeta^4$ is an eigenvalue, since the coefficients satisfy $a^4 = a$. And the determinant is $1$. So the eigenvalues are $1, \zeta, \zeta^4$, all different.

Let $Y$ be a table for $g$. It commutes with $X$ up to a factor: $YXY^{-1} = bX$ with $b^3 = 1$. Then the eigenvalues $b, b\zeta, b\zeta^4$ are the same as before. So $b^5 = 1$, and with $b^3 = 1$ it follows that $b = 1$. So $Y$ really commutes with $X$.

So $Y$ keeps the line of the eigenvalue $1$ and multiplies it by some $r$ from the field with four elements. And it multiplies the eigenvectors of $\zeta$ and $\zeta^4$ by some $s$ and by $s^4$, with $s$ from the field with $16$ elements. The determinant is $r \cdot s \cdot s^4 = 1$. So $s \neq 0$ determines $r$, and there are at most $15$ such tables $Y$. Three of them are multiples of each other each time. So at most $5$ elements of $L$ commute with $x$. But the $15$ powers of $g$ all do. This is a contradiction.
:::

:::law The same number twice
The group of the even rearrangements of eight things and the group $L$ are both simple, both have $20160$ elements, and they are not isomorphic.
:::

This had been known since 1900, when Ida May Schottenfels published it. Much later came a surprise in the other direction. As the list of all finite simple groups shows, the number tells the group in nearly every other case as well. Besides this pair there is only one endless series of pairs. The smallest of them has
$$4\,585\,351\,680$$
elements. And never do *three* simple groups have the same number. So a simple group is almost a number.

# From small to large
@ Can one find the number without the group?

So far we have had the number and looked for the group. In the early 1970s it was the other way round. There were signs of an unknown simple group, far larger than all the strange ones before. Nobody had constructed it. But one believed to know something about a part of it: how many elements commute with an element of order $2$. And from this Robert Griess found out how many elements the whole group must have:
$$\begin{gathered}808\,017\,424\,794\,512\,875\,886\\ 459\,904\,961\,710\,757\,005\,754\\ 368\,000\,000\,000 .\end{gathered}$$
Years later he constructed the group. It had the right number. It is called the Monster.

[How can one do this?](https://en.wikipedia.org/wiki/Monster_group) The formula is by John Thompson, and it can be understood with pencil and paper.

Let $u$ and $v$ be two elements of order $2$ of a finite group. What do they make together?

:::try two
Let $w = uv$ have the order $d$. Show that $uwu = w^{-1}$. Show: if $d$ is odd, then $v = gug^{-1}$ for some $g$. If $d$ is even, then $z = w^{d/2}$ has the order $2$ and commutes with $u$ and with $v$.
+++ A hint
What is $w^kuw^{-k}$?
+++ Ours
$uwu = u\,uv\,u = vu = (uv)^{-1}$.

So $uw^{-k} = w^ku$, and $w^kuw^{-k} = w^{2k}u$. And $v = uw = w^{-1}u$. If $d$ is odd, there is a $k$ with $2k \equiv -1$ modulo $d$, and $v = w^kuw^{-k}$.

If $d$ is even, $z = w^{d/2}$ is its own inverse and not $1$. So $uzu = z^{-1} = z$. Since $z$ commutes with $w$ and with $u$, it commutes with $v = uw$.
:::

Two elements are called *conjugate* if $v = gug^{-1}$ for some $g$. So if $u$ and $v$ are *not* conjugate, something arises out of nothing: each such pair points to a third element $z$ of order $2$, its middle.

:::piece pairs
:::

*The group consists of all rearrangements of five things. $u$ exchanges two, and $v$ exchanges two and two others. Follow the lines: by turns $u$ and $v$.* You see their middle $z$. It is again one exchange or two. The table collects all $150$ pairs.

:::law The number from its parts
Let $G$ be a finite group in which the elements of order $2$ form exactly two classes of conjugate elements, with $x$ in the one and $y$ in the other. Let $c(x)$ be the number of elements that commute with $x$. Let $a(x)$ be the number of pairs $(u, v)$, with $u$ conjugate to $x$ and $v$ conjugate to $y$, whose middle is $x$. Define $c(y)$ and $a(y)$ in the same way. Then
$$|G| = a(x)\,c(y) + a(y)\,c(x) .$$
:::

:::try formula
Prove the law.
+++ A hint
Count the pairs $(u, v)$ in two ways. How many elements are conjugate to $x$?
+++ Ours
The elements conjugate to $x$ are the $gxg^{-1}$, and $g$ and $g'$ give the same one exactly if $g^{-1}g'$ commutes with $x$. So there are $\frac{|G|}{c(x)}$ of them. So there are $\frac{|G|}{c(x)} \cdot \frac{|G|}{c(y)}$ pairs $(u, v)$.

On the other hand each pair has exactly one middle, and this is conjugate to $x$ or to $y$. If one carries everything over by $g$, one sees that each element conjugate to $x$ is the middle of equally many pairs, $a(x)$. So
$$\frac{|G|^2}{c(x)\,c(y)} = \frac{|G|}{c(x)}\,a(x) + \frac{|G|}{c(y)}\,a(y) .$$
Multiply by $c(x)\,c(y)$ and divide by $|G|$.
:::

And now the point. If $z$ is the middle of $u$ and $v$, then $u$ and $v$ commute with $z$. So to find $a(x)$ one needs to look only at the elements that commute with $x$. This is a small group, and the whole number comes out of two small groups. One only needs to know in addition which elements in them are conjugate to $x$ and which to $y$.

:::try five
Test it on the rearrangements of five things. Let $x$ be the exchange of $1$ and $2$, and let $y$ exchange $1$ with $2$ and $3$ with $4$. Which pairs have the middle $x$, and which $y$?
+++ A hint
What commutes with $x$? It either keeps $1$ and $2$ or exchanges them, and it does something with $3, 4, 5$.
+++ Ours
$c(x) = 2 \cdot 6 = 12$. There are $15$ elements conjugate to $y$, so $c(y) = \frac{120}{15} = 8$.

*Middle $x$.* Then $u$ and $v$ commute with $x$. If $u$ were $x$ itself, then $v$ would commute with $u$, $uv$ would be an exchange of two others, and this would be the middle. So $u$ exchanges two of $3, 4, 5$, and $v$ exchanges two of them too, and $1$ with $2$ in addition, since otherwise $v$ would not be of the right kind. The product $uv$ is $x$ together with a product of two exchanges among $3, 4, 5$. This product is $1$ or a circle of three, so the middle is $x$ in every case. So there are $3 \cdot 3 = 9$ pairs.

*Middle $y$.* What commutes with $y$ keeps $5$ and keeps or exchanges the pairs $\{1, 2\}$ and $\{3, 4\}$. So $u$ is the exchange of $1, 2$ or of $3, 4$. For $v = y$ the middle is $uv$, one exchange. So $v$ must be $(1\,3)(2\,4)$ or $(1\,4)(2\,3)$. Then $uv$ is a circle of four whose square is $y$. So there are $2 \cdot 2 = 4$ pairs.

And indeed $9 \cdot 8 + 4 \cdot 12 = 72 + 48 = 120$.
:::

:::try four
Now calculate the number of all rearrangements of four things in the same way, as if you did not know it. Take $x = (1\,2)$ and $y = (1\,2)(3\,4)$. What do you need, and where do you have to look for it?
+++ A hint
With $x$ commute $1$, $x$, $(3\,4)$ and $y$. With $y$ commute the eight moves of a square whose diagonals are $\{1, 2\}$ and $\{3, 4\}$.
+++ Ours
$c(x) = 4$ and $c(y) = 8$.

*Middle $x$.* $u$ and $v$ are among $1, x, (3\,4), y$. So $v = y$. With $u = x$ one gets $uv = (3\,4)$, which is not $x$. With $u = (3\,4)$ one gets $uv = x$. So $a(x) = 1$.

*Middle $y$.* As before $u$ is $(1\,2)$ or $(3\,4)$, and $v$ is $(1\,3)(2\,4)$ or $(1\,4)(2\,3)$. So $a(y) = 4$.

So the number is $1 \cdot 8 + 4 \cdot 4 = 24$. To find it, one had to look only at a group with four elements and at one with eight.
:::

If all elements of order $2$ are conjugate to each other, as in the group with $60$ elements, there are no such pairs, and the formula is silent. But even then a simple group with an element of order $2$ cannot hide behind it. Richard Brauer and Kenneth Fowler had shown already in 1955 that, up to isomorphism, there are only finitely many simple groups in which an element of order $2$ commutes with a given number of elements. This was the signpost for the search of half a century.

:::read R:dev.grp.small-simple.brauer-fowler.one-involution | What does one involution know about a simple group?
How one sees that the number must be bounded.
:::

:::answer 3
One last time. **How does a number betray that a group is not simple?**
:::

# Your turn
@ What does your number say?

Each of these needs something from what has been said, and a little more.

## Six problems

:::try neighbours
Let $p$ be a prime. Show that no group with $p(p + 1)$ elements is simple. So $12, 30, 56, 132, 182, 306, 380$ and so on are excluded in one stroke.
+++ A hint
If there are $p + 1$ subgroups with $p$ elements, $p + 1$ places are left. Let one of the subgroups act on them by $x \mapsto gxg^{-1}$. Can it leave one of them alone, except $1$?
+++ Another hint
So $p$ elements are carried into each other in a circle. What does this say about their orders?
+++ Ours
Suppose that $n_p > 1$. It divides $p + 1$ and is at least $p + 1$, so $n_p = p + 1$. These subgroups contain $(p + 1)(p - 1) = p^2 - 1$ elements of order $p$. So $p(p + 1) - (p^2 - 1) = p + 1$ elements are left, and these are $1$ and $p$ others.

Let $P$ be one of the subgroups, made by $g$. It is carried into $p + 1$ different subgroups, so exactly $\frac{p(p+1)}{p+1} = p$ elements carry it into itself. These are the elements of $P$. An element that commutes with $g$ is one of them. So $g$ commutes with none of the $p$ other elements. So $x \mapsto gxg^{-1}$ moves all of them, and as it comes back after $p$ steps, it moves them in a single circle of length $p$.

So these $p$ elements all have the same order.

Now let $s$ be a prime that divides $p + 1$. By Sylow there is an element of order $s$. As $s \neq p$, it is one of the $p$ elements. So all of them have the order $s$. This is true for each prime $s$ that divides $p + 1$, so there is only one. So $p + 1$ is a power of $s$, and by Sylow there is a subgroup with $p + 1$ elements. It contains no element of order $p$. So it consists of all that is left. So there is only one, and it is normal.
:::

:::try primeindex
A simple group with $n$ elements has a subgroup $H$ with $\frac np$ elements, where $p$ is a prime. Show that $p$ is the largest prime that divides $n$, and that $p^2$ does not divide $n$.
+++ Ours
The group acts on the $p$ cosets of $H$ and moves them. So $n$ divides $\frac{p!}2$. In $p!$ there is no prime factor larger than $p$, and $p$ itself occurs only once.

For example $60$ with $p = 5$, and $168$ with $p = 7$.
:::

:::try thousand
Show that there is no simple group with $1000$ elements and none with $2000$ elements. For $2000$ use that two subgroups with $125$ elements can be found whose common part has $25$ elements, [if their number does not leave the remainder $1$ on division by $25$](A:grp.sylow.sylow-intersection-normaliser).
+++ A hint
Let $D$ be the common part. It is normal in both subgroups. How many elements keep $D$?
+++ Ours
For $1000 = 8 \cdot 125$ the number $n_5$ divides $8$ and leaves the remainder $1$ on division by $5$. So it is $1$.

For $2000 = 16 \cdot 125$ it may be $16$. This does not leave the remainder $1$ on division by $25$. So there are $P \ne P'$ with $125$ elements whose common part $D$ has $25$ elements. A subgroup with $25$ of $125$ elements is normal. So the group $N$ of all $g$ with $gDg^{-1} = D$ contains $P$ and $P'$. The number of its subgroups with $125$ elements is then more than $1$, so at least $6$. It divides $16$, and so it is $16$. So $N$ has at least $125 \cdot 16$ elements. So $N$ is everything, and $D$ is normal.
:::

:::try endless
For infinite groups there is no number. Take the whole numbers, and all rearrangements that move only finitely many of them and are even. Show that this infinite group is simple. You may use that the group of the even rearrangements of $k$ things is simple for $k \geq 5$.
+++ A hint
Let $M \neq 1$ be normal. Take one element of $M$ that is not $1$. Which finite sets contain everything that it moves?
+++ Ours
For a finite set $E$ of whole numbers let $A_E$ be the group of the even rearrangements that move only things in $E$. Every element of the group lies in some $A_E$, and if $E$ grows, $A_E$ grows.

Let $h \neq 1$ be in $M$, and let $g$ be any element. Choose $E$ with at least five elements so that $g$ and $h$ lie in $A_E$. Then $M \cap A_E$ is normal in $A_E$ and not $1$. Since $A_E$ is simple, $M \cap A_E = A_E$. So $g$ lies in $M$. So $M$ is the whole group.
:::

:::try perfect
A number is called *perfect* if it is the sum of its divisors, without itself: $6 = 1 + 2 + 3$ and $28 = 1 + 2 + 4 + 7 + 14$. Euler showed that an even number of this kind always has the form $2^{k-1}(2^k - 1)$, where $2^k - 1$ is a prime. Show that no group with an even perfect number of elements is simple.
+++ Ours
Let $p = 2^k - 1$. The number $n_p$ divides $2^{k-1}$, so it is smaller than $p$. So it is $1$.

With $2^k(2^k - 1)$ elements one would be much nearer to the border. Then $n_p = 2^k = p + 1$ would be allowed, and one needs the problem on $p(p + 1)$.
:::

:::try square
Can the number of elements of a simple group be a square? For every prime $p \geq 3$ there is a simple group with
$$\frac{p^4(p^2 - 1)(p^4 - 1)}2$$
elements. It is made of tables with four rows over the numbers modulo $p$. For which $p$ is this a square? Find the smallest one.
+++ A hint
$p^4 - 1 = (p^2 - 1)(p^2 + 1)$.
+++ Ours
The number is
$$\left(p^2(p^2 - 1)\right)^2 \cdot \frac{p^2 + 1}2 .$$
So it is a square exactly if $\frac{p^2 + 1}2$ is one, that is, if $p^2 + 1 = 2m^2$.

For $p = 3$ and $5$ one gets $5$ and $13$. For $p = 7$ it is $25$. So there is a simple group with $(49 \cdot 48 \cdot 5)^2 = 11760^2$ elements. The next ones are $p = 41$ and $p = 239$.
:::

## Still open

**Four primes.** Two different primes are never enough for a simple group. With exactly three different primes there are exactly eight simple groups, with $60$, $168$, $360$, $504$, $2448$, $5616$, $6048$ and $25920$ elements. Are there finitely many with exactly four different primes, or infinitely many? [Nobody knows](https://link.springer.com/article/10.1007/s41980-019-00350-z). It is not a question about groups any more. Apart from [a finite list](https://arxiv.org/abs/2407.06595), the candidates are groups of tables with two rows over a field with $q$ elements. They have $q(q^2 - 1)$ elements, or half as many if $q$ is odd. So one would have to know how often $q(q - 1)(q + 1)$ has exactly four different prime factors, if $q$ is a power of a prime.

**Squares.** Are there infinitely many primes $p$ for which $p^2 + 1$ is twice a square? They begin with $7$, $41$, $239$ and $9369319$. Morris Newman, Daniel Shanks and Hugh Williams [came upon them](https://doi.org/10.4064/aa-38-2-129-140) in 1980, when they looked for simple groups with a square number of elements. Nobody knows whether they ever stop.

**The list.** All finite simple groups are known. There are the clocks with a prime number of hours, the even rearrangements, groups of tables over finite fields in sixteen kinds, and $26$ others. The proof grew over half a century in hundreds of papers, and nobody had ever read all of it. In October 2026 a company, Axiom, [published a version](https://github.com/AxiomMath/CFSG) that a computer can check step by step, in more than $43$ million lines. Axiom reports that the computer has checked every step. Whether the definitions say what they should, above all those of the $26$ others, [is a question of its own](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/). At the turn of the year we found no published report of anybody else who had repeated the whole check or gone through all the definitions. And a proof that a human being can understand as a whole is missing. What is the reason that there are exactly $26$ exceptions?

:::ours
A number betrays a group by leaving it too little freedom. A simple group must show many faces. For every prime that divides the number it has several subgroups of the largest possible size, it carries them into each other, and it must be faithful to every set of things that it moves. Each of these duties costs room, and each can be read off from the number.

Sometimes there are not enough elements for so many subgroups. Sometimes there are too few things for so many elements. Sometimes the number is even only once, and then a half can be split off. Sometimes two subgroups overlap, and the place where they do it most would be special. And for a large prime the conditions are almost never satisfied, so that almost no number survives.

But that a number is silent proves nothing. $144$ survives many tests and does not belong to any simple group. And if there is a simple group, the number says nearly always which one it is, and yet not quite always. So the number is not a picture of the group. It is a witness that knows much, and that one must know how to question.
:::

:::found
- A large prime factor, twice an odd number, three different primes, a prime times a power of another: none of these belongs to a simple group
- A group can be too full, and the one with sixty elements is full to the last place
- The sizes of its classes can prove that a group is simple
- A simple group that moves something among six things has $60$ or $360$ elements
- The share of the numbers that belong to simple groups goes to zero
- Two different simple groups with $20160$ elements
- How one can calculate the number of a group from what commutes with two of its elements
:::
