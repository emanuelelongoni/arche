// At the end of an inquiry: work without a single right answer.
const ASSIGN = [
  { id: "inquiry.uniform-fibres/quotients", title: "Every quotient hides a map",
    q: R`A formula that divides one number by another often counts something: a map has been made, and the denominator is the size of its fibres. Sometimes it counts nothing at all.

Here are five quotients.

- $\dfrac{n!}{k!\,(n-k)!}$ and the subsets with $k$ elements of a set with $n$, for $0 \le k \le n$.
- $\dfrac{p^2 - 1}{p - 1}$ and the lines through the origin in a plane over a field with $p$ elements.
- $\dfrac{4!}{4}$ and the ways to seat four people at a round table, when only who sits next to whom, and on which side, matters.
- $\dfrac{2^4}{4}$ and the necklaces with four beads in two colours, when a necklace may be turned but not flipped.
- $\dfrac{1}{2}\sum_v d(v)$ and the edges of a finite graph, where $d(v)$ is the number of edges at $v$ and no edge is a loop.

1. For each, name the map, or show that the quotient does not count what it is said to count. Where the map exists, look for a group that moves the things you count first. Which of its elements move points only inside their fibres? Which carry one fibre onto another?
2. Find two more quotients of your own, from any part of mathematics: one that hides a map and one that does not.
3. If $m$ divides $|X|$, there is always *some* map from $X$ whose fibres all have $m$ elements: cut $X$ into pieces of that size as you like. So divisibility is not the point. What must be true for the map that you *mean* to have equal fibres? Write a page for someone who has read what you have read. Say where you are certain and where you are guessing.`,
    good: ["Every map is given with its domain, its target and a proof that the fibres are equal, or two fibres of different sizes are shown.", "It separates two failures: the fibres are unequal, or the quotient is not even a whole number.", "The answer to the third part says something that could be wrong, and tests it on the five examples.", "It says what is proved and what is conjecture."],
    note: R`One thing you can check yourself against: there are $6$ necklaces, and $2^4/4$ is $4$.`,
    why: R`![necklaces]
*No page can train this,* because each page names its own tool. A quotient in a formula suggests a map, and does not yet give one. Under each necklace stands the number of strings that make it.` },
  { id: "inquiry.uniform-fibres/tiles", title: "Which sets tile?",
    q: R`Let $S$ and $T$ be subsets of a finite commutative group $G$, written with $+$. Say that $S$ *tiles $G$ with the shifts $T$* if the translates $t + S$, one for each $t \in T$, cover $G$ without overlapping. In other words: every element of $G$ is $t + s$ in exactly one way, with $t \in T$ and $s \in S$. Subgroups tile, but $\lbrace 0, 1, 2 \rbrace$ tiles $\mathbb{Z}/12$ with the shifts $\lbrace 0, 3, 6, 9 \rbrace$ and is no subgroup.

1. Find all the sets with three elements, one of them $0$, that tile $\mathbb{Z}/12$. Do it by hand as far as you can, and then by a program if you like. Describe what you see before you try to prove anything.
2. If $S$ tiles with the shifts $T$, does $T$ tile, and with which shifts? For $S = \lbrace 0, 4, 8 \rbrace$ there are many choices of $T$. Why, and what do they have in common?
3. Call a set *periodic* if some shift by $t \ne 0$ leaves it as it is. Show that it is then a union of cosets of the subgroup that $t$ generates. In each tiling that you found, is $S$ or $T$ periodic?
4. Now let both sets have any size. For which $n > 1$ would you expect that in *every* tiling of $\mathbb{Z}/n$ one of the two sets is periodic?
5. Choose the question of this kind that interests you most, and go as far as you can. Write down what you tried and did not succeed in.`,
    good: ["The list in the first part is complete, and there is a reason why.", "A pattern is stated precisely enough that one example could refute it.", "It reports what failed as well as what worked."],
    note: R`The fourth question has a history, and the name to look for is Hajós. The answer is yes for many $n$, and the smallest $n$ for which it is no is $72$. [The complete list of the good $n$](https://mathworld.wolfram.com/HajosGroup.html) was finished by Sands in 1962; we quote it and do not prove it. That $72$ is bad you can check yourself, with $S = \lbrace 0, 8, 16, 18, 26, 34 \rbrace$ and $T = \lbrace 0, 1, 5, 24, 25, 29, 30, 36, 49, 53, 60, 66 \rbrace$.`,
    why: R`![tiles]
*One word dropped.* If *all* translates of a set with $e$ are equal or apart, it is a subgroup. If only some have to fit, there is a question that was studied for decades. You have every tool needed to begin.` },
  { id: "inquiry.uniform-fibres/teach", title: "Teach it to someone",
    q: R`Someone knows remainders and has never heard of a group. Write one page after which they could tell you why $|H|$ divides $|G|$, in one example of your choice that is not about whole numbers.

Then write three lines to yourself: what did you leave out, what did you put first, and which sentence was the hardest to write?`,
    good: ["The example comes before the general statement.", "Nothing is used that the reader does not have.", "The two halves, equal sizes and no overlap, are kept apart.", "The three lines name a real difficulty."],
    why: R`*Teaching is a test.* To choose what comes first one has to know what depends on what.` },
];
