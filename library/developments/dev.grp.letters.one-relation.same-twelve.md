---
id: dev.grp.letters.one-relation.same-twelve
title: Which equations can two words satisfy?
status: draft
commission: the reading "what-commutes-with-word" of the inquiry "free" in docs/proposals/levels
mathematics: dev.grp.letters.one-relation.same-twelve/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the words $u = abababab$ and $v = ababab$. Then $u^3 = v^4$, for both are $ab$ written twelve times.

Look for two other words in [the free group](/read/dev.grp.free.reduced-words.dead-ends) $F(a,b)$ with $u^3 = v^4$. But the trick with $ab$ shall not be used: $u$ and $v$ shall not both be powers of one word. (Negative powers count too.)

You may also choose another equation. Take $uv = vu$, or $u\,u\,v\,u^{-1}v\,v\,v = e$, or any other in which only $u$, $v$ and their inverses occur, and no fixed letters such as $a$ or $b$. Bring everything to one side and cancel, with $u$ and $v$ as two letters. Then something must be left. So $uu^{-1} = e$ does not count.

:::write guess line | Does a clever equation help?
Do you find an equation with two words $u$, $v$ that satisfy it without being powers of one word? If not, what could be the reason?
:::

::live grp-free/lines

## Compare letter by letter

Begin with $uv = vu$, and suppose that nothing cancels in $uv$ and in $vu$. Let $u$ not be longer than $v$. Both products are the same word. It begins with $u$, and it begins with $v$, so $v$ begins with $u$.

:::pause
Say $v = uv'$. What do $u$ and $v'$ satisfy? And how does one go on?
+++
$u\,u\,v' = u\,v'u$, so $u\,v' = v'u$. This is the same equation, and again nothing cancels. If $u$ is empty, we are done, for then both words are powers of $v$. If not, the new pair has fewer letters together, and one goes on with it. After finitely many steps one of the two words is empty, and then both are powers of the other one. Going back, one sees that $u$ and $v$ were powers of it too.
:::

That is a nice proof. But it breaks when something cancels. The words $u = b\,a^2b^{-1}$ and $v = b\,a^3b^{-1}$ commute, and in $uv$ the middle vanishes. One can save the proof with some work. But it began with the special form $uv = vu$. What does one do with all the other equations?

*There is a proof for all equations at once, and it looks at no letter at all.*

## Look at the subgroup

Let $K$ be the subgroup that $u$ and $v$ generate. You know three things.

- [Every subgroup of a free group is free.](/read/dev.grp.free.basis-from-spanning-tree.even-words)
- [Fewer than $n$ elements never generate the free group on $n$ letters.](/read/dev.grp.free.hopfian.no-pair-lost)
- If $n$ elements generate the free group on $n$ letters, they obey no relation.

:::write one-line proof | One relation is enough
Let $u$ and $v$ be elements of a free group, and let them obey a relation: some reduced word $R$ in two letters, not empty, has the value $R(u,v) = e$. Show that $u$ and $v$ are powers of one element.
+++ hint
How many elements can a free basis of $K$ have?
+++
$K$ is free. Let $X$ be a free basis. If $X$ had three or more elements, one could send three of them to the letters of the free group on three letters and the others to $e$. The images of $u$ and $v$ would then generate the free group on three letters. But two elements never do. So $X$ has at most two elements.

If $X$ has two elements, then $u$ and $v$ generate the free group on two letters, and so they obey no relation. But they do obey one.

So $X$ has at most one element. If $X = \{t\}$, then $K$ consists of the powers of $t$, and $u$ and $v$ are among them. If $X$ is empty, $u = v = e$.
:::

:::atom grp.letters.one-relation | One relation is enough
Let $u$ and $v$ be elements of a free group, and let $R(u,v) = e$ for some reduced word $R$ in two letters that is not empty. Then $u = t^i$ and $v = t^j$ for one element $t$ and integers $i$, $j$. In particular $uv = vu$.
:::

:::recall guess
No equation of this kind helps. As soon as two words satisfy one, they are powers of one word.
:::

So what does the equation still decide? *Only the exponents.*

:::pause
Bring the equation to the form $R(u,v) = e$. In $R$ let the exponents of $u$ have the sum $p$ and those of $v$ the sum $q$, with their signs. For $u^3 = v^4$ this is $u^3v^{-4} = e$, with $p = 3$ and $q = -4$. For which $i, j$ do $t^i$ and $t^j$ satisfy it, if $t \neq e$? What does this give for $u\,u\,v\,u^{-1}v\,v\,v = e$?
+++
$R(t^i, t^j) = t^{pi+qj}$. An element $t \ne e$ of a free group generates a subgroup that is free and not trivial, so $t$ has infinite order. So the condition is $pi + qj = 0$. In the example $p = 1$ and $q = 4$, so $i = -4j$. The solutions are $u = s^{-4}$ and $v = s$ for any $s$.
:::

::drills solve

## What commutes with one word?

Now fix one element $g \neq e$ and look for all $h$ with $gh = hg$. They form a subgroup, the *centraliser* $C(g)$. By what we know, each single $h$ is together with $g$ a power of some $t$. But this $t$ could be another one for each $h$.

:::write centraliser proof | One element for all
Show that $C(g)$ consists of the powers of a single element.
+++ hint
$C(g)$ is a subgroup, so it is free. What is special about $g$ in it?
+++ hint
Suppose that a free basis of $C(g)$ has two different elements $x$ and $y$. Use the theorem for $g$ and $x$.
+++
$C(g)$ is free. Suppose that a free basis has two different elements $x$ and $y$. Now $g$ commutes with $x$. So $g = t^i$ and $x = t^j$ for some $t$ in $C(g)$, by the theorem, used in the free group $C(g)$. Count the exponents of $x$: in $x$ the sum is $1$, and in $t^j$ it is $j$ times that of $t$. So $j = \pm 1$, and $g$ is a power of $x$. In the same way $g$ is a power of $y$. If $g = x^k = y^l$, the exponents of $x$ give $k = 0$. So $g = e$, which was excluded.

So the basis has at most one element. It is not empty, because $g \ne e$ is in $C(g)$.
:::

:::atom grp.free.centralisers-cyclic | Centralisers in a free group
For each $g \neq e$ in a free group the elements that commute with $g$ are the powers of a single element.
:::

This gives [a picture of the whole group][^bunch]. Call $C(g)$ the *line* through $g$. If $h \neq e$ lies on the line through $g$, then both have the same line. For everything on $C(g)$ commutes with $h$, so $C(g) \subseteq C(h)$. And since $g$ lies in $C(h)$, also $C(h) \subseteq C(g)$. *So the lines meet only in $e$, and they fill the group.*

[^bunch]: ![bunch]
  Some of the lines in $F(a,b)$. The point in the middle, where they all meet, is $e$. Two elements lie on one line, or they obey no relation.

:::atom grp.free.abelian-subgroups-cyclic | Commutative subgroups
Every commutative subgroup of a free group consists of the powers of a single element.
:::

:::pause
Why does this follow from the picture?
+++
If the subgroup is not $\{e\}$, choose $g \ne e$ in it. All its elements commute with $g$, so they lie on the line $C(g)$. This is an infinite cyclic group, and [its subgroups are generated by one element, as those of $\mathbb Z$ are](/atom/grp.foundations.subgroups-of-z).
:::

::drills commute

## Other groups are not so strict

If $u^2 = v^2$ in a free group, then $u = v$. For $u = t^i$ and $v = t^j$ gives $2i = 2j$ or $t = e$. Perhaps this is only because no element, except $e$, has finite order?

Take the plane and two motions,
$$u\colon (x,y) \mapsto (x+1,\,-y), \qquad v\colon (x,y) \mapsto (x+1,\,1-y) .$$
Each moves one step to the right and reflects in a line. This is called a *glide reflection*. It moves the plane [as footprints in the snow do][^feet]. Do each twice. Both times one gets $(x,y) \mapsto (x+2, y)$. So $u^2 = v^2$, but $u \neq v$.

[^feet]: ![feet]
  Two walkers, each with a line of their own. After two steps both have moved the plane in the same way.

:::pause
Why has the group that $u$ and $v$ generate no element of finite order except $e$?
+++
Each element moves $x$ by an integer $m$. If $m \ne 0$, its $n$-th power moves $x$ by $nm \ne 0$ for $n = 1, 2, 3, \dots$, so it has infinite order. Now let $m = 0$. Then as many steps to the right were made as to the left, so $u$, $v$ and their inverses were used an even number of times together. Each of them carries $y$ to $-y$ or to $1-y$. After an even number of them $y$ has become $y + k$ with an integer $k$. So the element is $(x,y) \mapsto (x, y+k)$. It has infinite order, or $k = 0$ and it is $e$.
:::

:::atom grp.free.false-roots-unique-in-torsion-free-groups | The same square
"If a group has no element of finite order except $e$, then $u^2 = v^2$ implies $u = v$."

No. The two motions $u$ and $v$ generate a counterexample.
:::

The group that $u$ and $v$ generate is known as the group of the *Klein bottle*. It is not contained in any free group, because $u^2 = v^2$ and $u \ne v$. One relation between two elements shows it, if these are not powers of one element.

And three elements? The theorem stops there. The elements $a$, $b$ and $ab$ obey a relation, and they are not powers of one element.

::drills inside

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two elements of a free group are powers of one element, or they obey no relation at all. There is nothing between.
- The proof counts generators of the subgroup and looks at no letter.
- The elements that commute with $g \neq e$ are the powers of a single element.
- To show that a group does not lie in a free group, find two elements with a relation that are not powers of one element.
- For three elements it is different.
:::

## Problems

:::write product proof | Two factors, and one is trivial
Let a free group be the product of two subgroups $G$ and $H$: each element of $G$ commutes with each element of $H$, together they generate the group, and $G \cap H = \{e\}$. Show that one of the two is $\{e\}$.
+++ hint
Take $g \neq e$ in $G$ and $h \neq e$ in $H$. On which line do they lie?
+++
Suppose $g \ne e$ is in $G$ and $h \neq e$ is in $H$. They commute, so $g = t^i$ and $h = t^j$ for some $t$, and $i, j \ne 0$. Then $g^j = t^{ij} = h^i$ lies in $G$ and in $H$. But $t \neq e$ has infinite order, so $t^{ij} \neq e$. This contradicts $G \cap H = \{e\}$.
:::

:::write normal proof | Commutative and normal
Let $F$ be a free group with at least two letters, and let $A$ be a commutative subgroup with $gAg^{-1} = A$ for all $g$ in $F$. Show that $A = \{e\}$.
+++ hint
If not, $A$ consists of the powers of some $s$. What can $gsg^{-1}$ be?
+++ hint
What do the squares of two letters have to do with $s$?
+++
Suppose $A \ne \{e\}$. Then $A = \langle s \rangle$ with $s \neq e$. For $g$ in $F$ the element $gsg^{-1}$ generates $gAg^{-1} = A$ too, so it is $s$ or $s^{-1}$. In both cases $g^2sg^{-2} = s$. So all squares lie on the line $C(s)$, and so they commute with each other. But for two different letters $a$ and $b$ the words $a^2b^2$ and $b^2a^2$ are reduced and different. This is a contradiction.
:::

:::write roots proof | Taking roots
(a) Solve $x^3 = b\,a^3b^{-1}$ in $F(a,b)$.

(b) Show that $a^2b^2$ is not a square in $F(a,b)$.

(c) Show that $x^2 = y^2$, $y^3 = z^3$ implies $x = z$ in every free group.
+++ hint
For (b), write $x = p\,c\,p^{-1}$ with a word $c$ whose first letter is not the inverse of its last one, and with nothing to cancel. What does $x^2$ look like?
+++
(a) $x = b\,a\,b^{-1}$ is a solution. If $x$ is any solution, then $x^3 = (bab^{-1})^3$. So $x = t^i$ and $bab^{-1} = t^j$ with $3i = 3j$, and $x = bab^{-1}$. It is the only one.

(b) Every word $x \neq e$ has this form: if its first letter is the inverse of its last one, take both off, and go on. (More on this in [When are two words the same up to conjugation?](/read/dev.grp.free.conjugacy-in-free-groups.round-a-ring)) Then $x^2 = p\,c\,c\,p^{-1}$ is reduced as written. If $p$ is not empty, the first letter of $x^2$ is the inverse of its last one. This is not so for $aabb$. If $p$ is empty, $cc = aabb$, so $c = aa$ and $c = bb$. Both are impossible.

(c) $u^n = v^n$ with $n \ne 0$ implies $u = v$: from $u = t^i$ and $v = t^j$ follows $t^{n(i-j)} = e$, so $i = j$ or $t = e$. So $x = y$ and $y = z$.
:::
