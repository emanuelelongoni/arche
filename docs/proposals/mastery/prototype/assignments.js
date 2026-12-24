// At the end of an inquiry: work without a single right answer.
const ASSIGN = [
  { id: "inquiry.uniform-fibres/quotients", title: "Every quotient hides a map",
    q: R`A formula that divides one number by another often counts something: a map has been made, and the denominator is the size of its fibres. Sometimes it counts nothing at all.

Here are five quotients.

- $\dfrac{n!}{k!\,(n-k)!}$ and the subsets with $k$ elements of a set with $n$.
- $\dfrac{p^2 - 1}{p - 1}$ and the lines through the origin in a plane over a field with $p$ elements.
- $\dfrac{4!}{4}$ and the ways to seat four people at a round table, when only who sits next to whom, and on which side, matters.
- $\dfrac{2^4}{4}$ and the necklaces with four beads in two colours, when a necklace may be turned.
- $\dfrac{1}{2}\sum_v d(v)$ and the edges of a graph, where $d(v)$ is the number of edges at $v$ and no edge is a loop.

1. For each, name the map, or show that the quotient does not count what it is said to count. Where the map exists, say which subgroup, if any, moves its fibres about.
2. Find two more quotients of your own, from any part of mathematics: one that hides a map and one that does not.
3. What must be true of a quotient for there to be such a map? Write a page for someone who has read what you have read. Say where you are certain and where you are guessing.`,
    good: ["Every map is given with its domain, its target and a proof that the fibres are equal, or two fibres of different sizes are shown.", "It separates two failures: the fibres are unequal, or the quotient is not even a whole number.", "The answer to the third part says something that could be wrong, and tests it on the five examples.", "It says what is proved and what is conjecture."],
    note: R`One thing you can check yourself against: there are $6$ necklaces, and $2^4/4$ is $4$.`,
    why: "The inquiry ends by saying that a quotient in a formula suggests a map but does not yet give one. This assignment makes the learner live in that gap. It trains the choice of a tool, which no single page can train, because each page names its own tool." },
  { id: "inquiry.uniform-fibres/tiles", title: "Which sets tile?",
    q: R`Say that a subset $S$ of a finite group $G$ *tiles* $G$ if some of its left translates cover $G$ without overlapping. Subgroups tile, but $\lbrace 0, 1, 2 \rbrace$ tiles $\mathbb{Z}/12$ and is no subgroup.

1. Find all the sets with three elements, one of them $0$, that tile $\mathbb{Z}/12$. Do it by hand as far as you can, and then by a program if you like. Describe what you see before you try to prove anything.
2. If $T$ is the set of elements that move $S$ onto its tiles, what is the relation between $S$ and $T$? Does $T$ tile?
3. In each tiling that you found, is one of the two sets $S$ and $T$ a union of cosets of some subgroup larger than $\lbrace 0 \rbrace$? Would you expect this for every $\mathbb{Z}/n$?
4. Choose the question of this kind that interests you most, and go as far as you can. Write down what you tried and did not succeed in.`,
    good: ["The list in the first part is complete, and there is a reason why.", "A pattern is stated precisely enough that one example could refute it.", "It reports what failed as well as what worked."],
    note: R`The third question has a history. The answer is yes for $\mathbb{Z}/12$ and for many other $n$, and the smallest $n$ for which it is no is $72$. The name to look for is Hajós.`,
    why: "The reading shows that a set containing $e$ whose different translates never overlap is a subgroup. Dropping one word, *all*, opens a question that was studied for decades. The learner has every tool needed to begin." },
  { id: "inquiry.uniform-fibres/teach", title: "Teach it to someone",
    q: R`Someone knows remainders and has never heard of a group. Write one page after which they could tell you why $|H|$ divides $|G|$, in one example of your choice that is not about whole numbers.

Then write three lines to yourself: what did you leave out, what did you put first, and which sentence was the hardest to write?`,
    good: ["The example comes before the general statement.", "Nothing is used that the reader does not have.", "The two halves, equal sizes and no overlap, are kept apart.", "The three lines name a real difficulty."],
    why: "To choose what comes first, one has to know what depends on what." },
];
