// What is added to the reading, and where. The reading itself is in text.js and is not changed.
// `why` on any block is a note in the margin: why it stands here. A drill brings its own, from library/drills.


const WHOLE_PROOF = {
  write: "dev.grp.cosets.lagrange.equal-cosets/whole-proof", size: "proof", title: "Lagrange’s theorem, with nothing in front of you",
  q: R`Let $H$ be a subgroup of a finite group $G$. Prove that $|G| = [G:H]\cdot|H|$, from the definition of a coset. Then mark the two places where it matters that $H$ is a subgroup and not just any subset.`,
  hints: [R`Name a map out of $G$, and ask what its fibres are.`, R`The map is $\pi(g) = gH$. You need three things about it: which set the fibre over $aH$ is, how many elements that set has, and how many values $\pi$ takes.`, { card: () => fromCheck("check-06") }],
  model: R`Let $\pi(g) = gH$. The fibre of $\pi$ over $aH$ is the set of $b$ with $bH = aH$.

This set is $aH$. If $bH = aH$ then $b \in bH = aH$. **Here $e \in H$ is used**, for $b = be$. If $b = ah$ with $h \in H$, then $bH = a(hH) = aH$. **Here $hH = H$ is used**: products stay in $H$, and each $k \in H$ is $h(h^{-1}k)$.

The map $h \mapsto ah$ from $H$ to $aH$ is undone by multiplying by $a^{-1}$, so the fibre has $|H|$ elements.

So $G$ is cut into $[G:H]$ fibres, one for each coset, with $|H|$ elements in each. Hence $|G| = [G:H]\cdot|H|$.`,
  points: ["It says which sets are being counted, and why each element of $G$ is in exactly one of them.", "It proves that all the sets have $|H|$ elements.", "It proves $hH = H$ in both directions, or quotes the criterion for equal cosets.", "It marks both halves of the criterion: $b \\in bH$, which needs $e$, and $hH = H$, which needs products and inverses. It does not mark the equal sizes."],
  mistakes: ["Says that the cosets are disjoint because they have the same size.", "Uses $|G|/|H|$ as the number of cosets, which is what is to be proved.", "Proves $hH \\subseteq H$ and stops there."],
  why: R`![pieces]
*Nothing in front of you.* To put given lines in order one needs grammar, not the idea. To write the proof is what this reading set out to teach. The lines are still there, as the last hint.`,
};

const ADD = {
  // By hand, once, before believing the list.
  "atom:grp.cosets.coset": [
    { drills: "dev.grp.cosets.lagrange.equal-cosets#cosets" },
  ],
  "check-01": [],
  "pause:1": [
    { keep: "dev.grp.cosets.lagrange.equal-cosets/guess", q: "Before going on, guess: which of the two is the harder one? And which of them is guaranteed even when $H$ is any old subset, and not a subgroup? One line is enough. You will see it again.",
      why: R`*Write it down.* A guess that is only thought is soon forgotten, and then the answer seems to have been obvious. This one will come back, after the proofs, and show you what you have learned.` },
  ],
  "check-04": [
    { drills: "dev.grp.cosets.lagrange.equal-cosets#any-subset" },
  ],
  "live:translates": [
    { live: "translates" },
    { drills: "dev.grp.cosets.lagrange.equal-cosets#tiles" },
  ],
  "p:Until now all we had asked": [
    { drills: "dev.grp.cosets.lagrange.equal-cosets#criterion" },
    { say: R`The criterion does more than compare. It says what a coset *is*. Take the non-zero complex numbers under multiplication, and for $H$ the circle of numbers with $|z| = 1$. When do $z$ and $w$ give the same coset? When $z^{-1}w$ is on the circle. Absolute values multiply, so $|z^{-1}w| = |w|/|z|$, and the condition is $|z| = |w|$. So a coset is all the numbers at one distance from $0$: a circle. We found every coset without multiplying out a single one.

And look at the form of the answer. Two elements are in the same coset when they give the same answer to a question: how far from $0$ are you? Try to find the question in each of these.`,
      why: R`![circles]
*See, do not only compare.* A test for two given cosets is useful. Whoever knows the subject sees more in it: at once, what all the cosets are.` },
    { drills: "dev.grp.cosets.lagrange.equal-cosets#share" },
    { kept: "dev.grp.cosets.lagrange.equal-cosets/guess", say: "This is what you guessed before the proofs. Would you still say so?" },
  ],
  "check-02": [],
  "p:The trouble with cosets": [{ side: R`![names]
Which name one uses does not matter. What matters is to notice when two of them mean the same.` }],
  "p:So $H$ contains every $3$-cycle": [{ side: "![room]" }],
  "p:They cannot. The subgroups": [{ side: R`![half]
Each integer above its double: $\mathbb{Z}$ and $2\mathbb{Z}$ matched one to one, although one is part of the other.` }],
  "p:The short proof is a good one": [
    { drills: "dev.grp.cosets.lagrange.equal-cosets#fault" },
    { write: "dev.grp.cosets.lagrange.equal-cosets/no-escape", size: "short", title: "Why neither telling avoids the criterion",
      q: "The map gives a cut for nothing, and so does the relation. In two or three sentences: why is the criterion for equal cosets still needed in both?",
      hints: ["What does the free part give you: some cut, or the cut into cosets?"],
      model: R`Every map cuts $G$ into its non-empty fibres, and every equivalence relation cuts it into classes, but neither says what the pieces are. The piece containing $a$ is described as the set of $g$ with $gH = aH$. That this is the set $aH$, the thing we wanted to have cut $G$ into, is exactly the criterion.`,
      points: ["It says that the free part gives a cut into pieces not yet identified.", "It says that the criterion identifies the piece containing $a$ as $aH$."],
      mistakes: ["Says that the criterion is needed to show that the relation is symmetric or transitive. For the relation $aH = bH$ it is not."],
      why: R`*The one question in words* before the end. This is the finest point of the reading, and the easiest to read past. Saying it yourself is the only way to know that it has arrived.` },
  ],
  "proofs:two-proofs": [
    { map: true },
    { table: { head: ["", "By the map $\\pi$", "By the relation $aH = bH$"], rows: [
      ["What is free", "the non-empty fibres of any map cut its domain", "the classes of any equivalence relation cut the set"],
      ["What must be shown", "the fibre over $aH$ is $aH$", "the class of $a$ is $aH$"],
      ["By what", "the criterion", "the criterion"],
      ["What it gives besides", "a count: the pieces are the values of $\\pi$", "a picture: being in one piece is being alike"]] } },
  ],
  "check-03": [
    { drills: "dev.grp.cosets.lagrange.equal-cosets#conditions" },
  ],
  "atom:grp.order.uniform-fibres": [
    { side: R`![missed]
It counts the points that are reached. About the others it says nothing.` },
    { drills: "dev.grp.cosets.lagrange.equal-cosets#fibres" },
  ],
  "check-06": [
    { say: R`Here is what it gives at once. Let $G$ have a prime number $p$ of elements, and take any $g \ne e$ in it. The powers of $g$ form a subgroup with more than one element, and its order divides $p$. So its order is $p$, and it is all of $G$. A group of prime order consists of the powers of any one of its elements except $e$, and we know this without having seen the group.`,
      why: R`![prime]
*First see it do something.* What a theorem forbids comes later. In a group with $7$ elements the powers of any $g \ne e$ visit every element before they return.` },
    { drills: "dev.grp.cosets.lagrange.equal-cosets#squeeze" },
  ],
  "atom:grp.permutations.a4-no-subgroup-of-order-6": [
    { say: R`What was behind this? Let a group $G$, of any size, have a subgroup $H$ of index $2$, and let $g \notin H$. Then $g^2H \ne gH$, because $g^{-1}g^2 = g$ is not in $H$. There are only two cosets, so $g^2H = H$, and $g^2 \in H$. If $g \in H$ this is clear. [A subgroup of index $2$ contains the square of every element](/atom/grp.cosets.index-two-contains-squares), and each $3$-cycle is the square of another: $c = (c^2)^2$.` },
    { drills: "dev.grp.cosets.lagrange.equal-cosets#index-two" },
  ],
  "check-05": [],
  "check-07": [
    { drills: "dev.grp.cosets.lagrange.equal-cosets#place" },
  ],
  "check-08": [{ drills: "dev.grp.cosets.lagrange.equal-cosets#infinite" }],
  "check-09": [{ drills: "dev.grp.cosets.lagrange.equal-cosets#tower" }],
  "h:What to take with you": [
    WHOLE_PROOF,
    { cover: "What would you take with you? Say it to yourself in a few words, and then compare.", button: "Show the list", covers: "What to take with you",
      why: R`*Yours first.* One agrees with a list of lessons, and forgets it.` },
  ],
  "h:Problems": [],
};

// Problems at the end of the reading: the reading's own, and three that are proposed.
const PROPOSED = [
  { id: "x.odd-integers", title: "The odd integers", kind: "explain",
    q: R`Let $O$ be the set of odd integers. It is not a subgroup of $\mathbb{Z}$.

(a) What are its translates? Do two different ones ever overlap?

(b) Go through your proof of Lagrange’s theorem, line by line, with $O$ in the place of $H$ and without the counting at the end. Which lines survive, and which do not?

(c) Find all non-empty subsets $S$ of a group $G$ whose different left translates never overlap.`,
    hints: [R`In (b), ask whether $a$ lies in $a + O$.`, R`In (c), choose $s \in S$ and look at $s^{-1}S$.`],
    sol: R`(a) $n + O$ is $O$ when $n$ is even, and the set of even integers when $n$ is odd. There are two translates and they do not overlap.

(b) Sizes: $x \mapsto n + x$ still pairs $O$ with $n + O$. The map $\pi(n) = n + O$ still cuts $\mathbb{Z}$ into its fibres, of which there are two. But the fibre over $a + O$ is no longer $a + O$. It is the set of $b$ of the same parity as $a$, while $a + O$ consists of the numbers of the other parity. So the criterion $b \in a + O$ fails, and $a$ does not even lie in $a + O$. The conclusion is true here, and the proof is not a proof of it.

![odds]

(c) They are the cosets of subgroups. Let $s \in S$. The translates of $S' = s^{-1}S$ are the translates of $S$, since $gS' = (gs^{-1})S$. And $S'$ contains $e$. We saw that a set containing $e$ whose different translates never overlap is a subgroup. So $S'$ is a subgroup $H$, and $S = sH$. Conversely, the translates of $sH$ are the left cosets of $H$. (A right coset $Hg$ is included, for it is $g(g^{-1}Hg)$, a left coset of another subgroup.)` },
  { id: "x.index-n", title: "From two to $n$", kind: "repair",
    q: R`We saw that a subgroup of index $2$ contains the square of every element, and that the same is false with $3$ and cubes. Let $H$ be a subgroup of finite index $n \ge 1$ in a group $G$, which may be infinite.

(a) Show that for each $g \in G$ one of the powers $g, g^2, \dots, g^n$ is in $H$.

(b) Find a positive integer $N$, depending only on $n$, such that $g^N \in H$ for every $g \in G$, whatever the group and the subgroup of index $n$ are.

(c) For $n = 3$ your $N$ is probably $6$. Is $6$ the least positive integer that serves for every group and every subgroup of index $3$?`,
    hints: [R`How many cosets are there among $H, gH, g^2H, \dots, g^nH$?`, R`If two of them are equal, the criterion gives a power of $g$ in $H$.`],
    sol: R`(a) The $n + 1$ cosets $H, gH, \dots, g^nH$ cannot all be different, since there are only $n$. If $g^iH = g^jH$ with $0 \le i < j \le n$, then $g^{j-i} = g^{-i}g^j \in H$, and $1 \le j - i \le n$.

![comesback]

(b) If $g^k \in H$, then every power of $g^k$ is in $H$. The number $N = n!$ is a multiple of each $k$ from $1$ to $n$, so $g^{n!} \in H$. The least common multiple of $1, \dots, n$ also serves.

(c) Yes. In $S_3$ take $H = \lbrace e, (1\,2) \rbrace$, of index $3$. If $g = (1\,3)$, then $g^N \in H$ requires $N$ to be even. If $g = (1\,2\,3)$, it requires $N$ to be a multiple of $3$. So $N$ is a multiple of $6$. (For some subgroups less is enough: $3\mathbb{Z}$ in $\mathbb{Z}$ has index $3$, and there $N = 3$ serves.)` },
];

// Pictures for notes of the reading that have none, and the pauses that are answered with yes or no.
const NOTE_FIGURES = { compose: "strands", right: "sides", choice: "transversal", moved: "properties" };
const ASK = { 2: true };
