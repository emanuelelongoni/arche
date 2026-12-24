// What is added to the reading, and where. The reading itself is in text.js and is not changed.
// `why` on any block is the teacher's note: what the learner may believe at this point.

// The same criterion in six worlds. Used by the reading and by the page on equal cosets.
const SHARE = [
  { form: "choice", q: R`$G$ is the non-zero complex numbers under multiplication and $H$ is the circle $|z| = 1$. When is $zH = wH$?`,
    options: ["$|z| = |w|$", "$z$ and $w$ point in the same direction", "$z = \\pm w$", "$z + w$ is on the circle"], key: 0,
    notes: ["", R`That is the criterion for another subgroup, the positive real numbers.`, R`Then they are in one coset, but $z$ and $\mathrm{i}z$ are too.`, R`The operation here is multiplication, so the test is made with $z^{-1}w$.`],
    why: R`$z^{-1}w$ is on the circle exactly when $|w|/|z| = 1$. The cosets are the circles around $0$, and what the elements of one coset share is their distance from $0$.` },
  { form: "choice", q: R`$G$ is the invertible $2 \times 2$ real matrices and $H$ is the matrices of determinant $1$. When is $AH = BH$?`,
    options: ["$AB = BA$", R`$\det A = \det B$`, "$A$ and $B$ have the same columns, perhaps in another order", R`$\det A = \pm\det B$`], key: 1,
    notes: ["Commuting has no part in the test.", "", "Exchanging two columns changes the sign of the determinant.", R`Try $B = -A$ and then $B$ with one column of $A$ negated. Only one of them passes.`],
    why: R`$\det(A^{-1}B) = \det B / \det A$, and this is $1$ exactly when the determinants agree. Nobody could list these cosets, and there is no need to.` },
  { form: "choice", q: R`$G = \mathbb{R}$ under addition and $H = \mathbb{Z}$. When is $x + H = y + H$?`,
    options: ["$x$ and $y$ lie between the same two whole numbers", "$x$ and $y$ are equal when rounded", "$x$ and $y$ have the same digits after the point, if both are positive", "$x - y$ is rational"], key: 2,
    notes: [R`$0.2$ and $0.7$ lie between the same two, and their difference is not whole.`, R`$0.9$ and $1.1$ round to the same number, and their difference is not whole.`, "", R`That is the criterion for $H = \mathbb{Q}$.`],
    why: R`In additive writing $a^{-1}b$ is $-x + y$, and it has to be a whole number. (An expansion ending in nines should be written in its other form first.) What is shared is the position within a unit step: this is how a clock reads time.` },
  { form: "choice", q: R`$G = S_4$ and $H$ is the set of permutations $h$ with $h(4) = 4$. When is $aH = bH$?`,
    options: ["$a$ and $b$ send the same number to $4$", "$a$ and $b$ send $4$ to the same number", "$a$ and $b$ move the same numbers", "$a$ and $b$ are both even or both odd"], key: 1,
    notes: [R`That says $a^{-1}(4) = b^{-1}(4)$, which is the test $ab^{-1} \in H$. It describes the right cosets.`, "", R`Look at what $a^{-1}b$ does to $4$.`, R`That is the criterion for $H = A_4$.`],
    why: R`$a^{-1}b$ fixes $4$ exactly when $b(4) = a(4)$. So the four cosets are four answers to one question: where does $4$ go?` },
  { form: "choice", q: R`$G$ is the plane $\mathbb{R}^2$ under addition and $H$ is the line $y = 2x$. When is $v + H = w + H$?`,
    options: [R`$v$ and $w$ have the same length`, R`$v$ and $w$ have the same value of $y - 2x$`, "$v$ and $w$ are both on $H$", R`$w$ is a multiple of $v$`], key: 1,
    notes: ["The difference has to lie on the line. Lengths do not say that.", "", "Then both cosets are $H$. The other cosets are missed.", R`Try $v = (1, 0)$ and $w = (2, 0)$: their difference is $(1, 0)$.`],
    why: R`$w - v$ is on the line exactly when $y - 2x$ takes the same value at both. The cosets are the lines parallel to $H$.` },
  { form: "choice", q: R`$G$ is the differentiable functions on $\mathbb{R}$ under addition and $H$ is the constant functions. When is $F + H = K + H$?`,
    options: ["$F(0) = K(0)$", "$F$ and $K$ have the same derivative", "$F$ and $K$ are equal somewhere", "$F$ and $K$ are both constant"], key: 1,
    notes: [R`Then $F - K$ is $0$ at one point, and may be anything elsewhere.`, "", R`$x$ and $x^2$ are equal at $0$, and their difference is not constant.`, "Then both cosets are $H$. The other cosets are missed."],
    why: R`$F - K$ is constant exactly when its derivative is $0$. The coset $F + H$ is what is written $F(x) + C$ in a table of integrals.` },
];

const WHOLE_PROOF = {
  write: "dev.grp.cosets.lagrange.equal-cosets/whole-proof", size: "proof", title: "Lagrange’s theorem, with nothing in front of you",
  q: R`Let $H$ be a subgroup of a finite group $G$. Prove that $|G| = [G:H]\cdot|H|$, from the definition of a coset. Mark the one line that would fail for a subset that is not a subgroup.`,
  hints: [R`Name a map out of $G$, and ask what its fibres are.`, R`The map is $\pi(g) = gH$. You need three things about it: which set the fibre over $aH$ is, how many elements that set has, and how many values $\pi$ takes.`, { card: () => fromCheck("check-06") }],
  model: R`Let $\pi(g) = gH$. The fibre of $\pi$ over $aH$ is the set of $b$ with $bH = aH$.

This set is $aH$. If $bH = aH$ then $b \in bH = aH$. If $b = ah$ with $h \in H$, then $bH = a(hH) = aH$, because $hH = H$: products stay in $H$, and each $k \in H$ is $h(h^{-1}k)$. **This is the line that needs a subgroup.**

The map $h \mapsto ah$ from $H$ to $aH$ is undone by multiplying by $a^{-1}$, so the fibre has $|H|$ elements.

So $G$ is cut into $[G:H]$ fibres, one for each coset, with $|H|$ elements in each. Hence $|G| = [G:H]\cdot|H|$.`,
  points: ["It says which sets are being counted, and why each element of $G$ is in exactly one of them.", "It proves that all the sets have $|H|$ elements.", "It proves $hH = H$ in both directions, or quotes the criterion for equal cosets.", "It marks the criterion, and not the equal sizes, as the place where a subgroup is needed."],
  mistakes: ["Says that the cosets are disjoint because they have the same size.", "Uses $|G|/|H|$ as the number of cosets, which is what is to be proved.", "Proves $hH \\subseteq H$ and stops there."],
  why: "The existing exercise gives five finished lines to put in order. That can be done from the grammar of the lines, without the idea. Writing it with nothing in front is what the reading promises the learner will be able to do. The five lines are kept as the last hint.",
};

const ADD = {
  // By hand, once, before believing the list.
  "atom:grp.cosets.coset": [
    { stack: "reading/cosets", about: "Cosets by hand", need: 4, first: [
      { form: "choice", many: true, q: R`Take the other subgroup $K = \lbrace e, (1\,3) \rbrace$ of $S_3$. Which elements are in $(1\,2)K$? The right-hand factor acts first.`,
        options: ["$e$", R`$(1\,2)$`, R`$(1\,3)$`, R`$(2\,3)$`, R`$(1\,2\,3)$`, R`$(1\,3\,2)$`], wide: true, key: [1, 5],
        why: R`$(1\,2)e = (1\,2)$. For $(1\,2)(1\,3)$ follow each number: $1 \to 3 \to 3$, $3 \to 1 \to 2$, $2 \to 2 \to 1$. This is $(1\,3\,2)$.` },
      { form: "choice", q: R`With $H = \lbrace e, (1\,2) \rbrace$ in $S_3$ there are three cosets. How many of them are subgroups?`, options: ["None", "One", "Two", "Three"], key: 1,
        notes: ["$H$ is one of its own cosets: it is $eH$.", "", "Which of them contain $e$?", "Which of them contain $e$?"],
        why: R`Each element is in one coset only, so only one coset contains $e$, and that is $H$. A coset is a copy of $H$ that has been moved away from $e$.` },
      () => fromCheck("check-01")], more: ["members", "count"],
      why: "The opening gives the three sets without the work. A learner nods, and discovers the order of composition only when an exercise goes wrong three pages later. Two minutes of multiplying here prevents that. The second card is about the commonest wrong picture: that cosets are smaller subgroups." },
  ],
  "check-01": [],
  "pause:1": [
    { keep: "dev.grp.cosets.lagrange.equal-cosets/guess", q: "Before going on, guess: which of the two is the harder one? And which of them needs $H$ to be a subgroup, rather than any old subset? One line is enough. You will see it again.",
      why: "Most people guess that equal sizes are the deep part, since the title asks about them. A guess that is only thought is forgotten, and then the answer seems to have been obvious. A guess that comes back later shows the learner what they have learned." },
  ],
  "check-04": [
    { stack: "reading/any-subset", about: "What needs a subgroup", need: 2, first: [
      () => fromCheck("check-04"),
      { form: "choice", q: R`Let $a, b \in G$. Which map carries $aH$ onto $bH$, whatever $G$, $H$, $a$ and $b$ are?`, options: [R`$x \mapsto xa^{-1}b$`, R`$x \mapsto ba^{-1}x$`, R`$x \mapsto a^{-1}bx$`, R`$x \mapsto bxa^{-1}$`], key: 1,
        notes: [R`It sends $ah$ to $aha^{-1}b$, and $a^{-1}b$ is on the wrong side of $h$.`, "", R`It sends $ah$ to $a^{-1}bah$. Nothing cancels.`, R`It sends $ah$ to $baha^{-1}$. The last factor spoils it.`],
        why: R`$ba^{-1}(ah) = bh$. Undo the move from $H$ to $aH$, then make the move from $H$ to $bH$. Both are multiplications on the left, so the one map $x \mapsto ba^{-1}x$ does it.` }],
      why: "The pairing $h \\mapsto gh$ is easy to follow and easy to misplace. The second card asks for the same idea with neither coset at $e$, where the side on which one multiplies begins to matter." },
  ],
  "live:translates": [
    { live: "translates" },
    { stack: "reading/tiles", about: "Make one yourself", need: 2, first: [
      { form: "make", q: R`Find a set $S$ of three elements of $\mathbb{Z}/12$, containing $0$, that is *not* a subgroup, and four of whose translates still cover $\mathbb{Z}/12$ without overlap.`, make: "tile",
        why: R`$\lbrace 0, 1, 2 \rbrace$, moved by $0, 3, 6, 9$, does it. So *some* translates of $S$ may cut the group neatly although $S$ is no subgroup. What only a subgroup can do is this: *any* two of its translates are equal or apart, with nothing to choose.` },
      { form: "make", q: R`Now find a set $S$ of three elements of $\mathbb{Z}/12$, containing $0$, for which *no* choice of four translates works.`, make: "notile",
        why: R`$\lbrace 0, 1, 3 \rbrace$ is one. To be sure, one has to see that every choice fails: here the program has tried them all. Which sets tile is a good question, and it returns at the end.` }],
      why: "The live figure asks the learner to choose a set, but gives them no reason to choose one rather than another. A task supplies the reason. It also heads off a wrong conclusion the text invites: that sets which are no subgroups can never tile." },
  ],
  "p:Until now all we had asked": [
    { stack: "reading/criterion", about: "One product decides", need: 5, first: [() => fromCheck("check-02")], more: ["same"],
      why: "The criterion is the tool that every later page uses. It has to become quick, and the inverse has to land on the correct side without thought. This is the one place in the reading where repetition is the point, so it gets the longest pile. When the test on the wrong side would have given the other answer, the explanation says so." },
    { say: R`The criterion does more than compare. It says what a coset *is*. Take the non-zero complex numbers under multiplication, and for $H$ the circle of numbers with $|z| = 1$. When do $z$ and $w$ give the same coset? When $z^{-1}w$ is on the circle, that is, when $|w|/|z| = 1$. So a coset is all the numbers at one distance from $0$: a circle. We found every coset without multiplying out a single one.

And look at the form of the answer. Two elements are in the same coset when they give the same answer to a question: how far from $0$ are you? Try to find the question in each of these.`,
      why: "In the text as it stands the learner uses the criterion only to compare two given cosets. The master sees at once what the cosets are. This passage is a worked example of that, and the pile after it removes the help one step at a time. It also prepares the next section: a question with answers is a map, and its fibres are the cosets." },
    { stack: "reading/share", about: "What do the elements of a coset share?", need: 4, first: SHARE.slice(1, 5) },
    { kept: "dev.grp.cosets.lagrange.equal-cosets/guess", say: "This is what you guessed before the proofs. Would you still say so?" },
  ],
  "check-02": [],
  "p:The short proof is a good one": [
    { stack: "reading/fault", about: "Find the line that fails", need: 2, first: [
      { form: "fault", q: R`Someone claims: *if $M$ contains $e$ and is closed under products, then $hM = M$ for each $h \in M$.* Which is the first line that does not follow?`,
        lines: [R`Let $h \in M$. Products of elements of $M$ stay in $M$, so $hM \subseteq M$.`, R`Conversely let $k \in M$, and write $k = h(h^{-1}k)$.`, R`Here $h^{-1}k$ is in $M$.`, R`So $k \in hM$, and therefore $M \subseteq hM$.`], key: 2,
        why: R`$h^{-1}$ was never said to be in $M$. In $\mathbb{Z}$ take $M = \lbrace 0, 1, 2, \dots \rbrace$ and $h = 1$: then $1 + M$ misses $0$. Half of $hH = H$ needs closure, and the other half needs inverses.` },
      { form: "fault", q: R`Someone claims: *if $aH = bH$, then $Ha = Hb$.* Which is the first line that does not follow?`,
        lines: [R`Since $aH = bH$, we have $b \in aH$, so $b = ah$ for some $h \in H$.`, R`So $Hb = Hah$.`, R`Since $h$ is in $H$, it is absorbed: $Hah = Ha$.`, R`So $Hb = Ha$.`], key: 2,
        why: R`$H$ absorbs only what stands next to it, and here $a$ is in the way. With $H = \lbrace e, (1\,2) \rbrace$, $a = (1\,3)$ and $b = (1\,2\,3)$ in $S_3$, the left cosets are equal and the right ones are not.` }],
      why: "The passage above has just shown how to test a proof on a case where its conclusion is false. Here the learner does the same to two proofs that look sound. Both faults are ones that learners really make." },
    { write: "dev.grp.cosets.lagrange.equal-cosets/no-escape", size: "short", title: "Why neither telling avoids the criterion",
      q: "The map gives a cut for nothing, and so does the relation. In two or three sentences: why is the criterion for equal cosets still needed in both?",
      hints: ["What does the free part give you: some cut, or the cut into cosets?"],
      model: R`Every map cuts $G$ into fibres, and every equivalence relation cuts it into classes, but neither says what the pieces are. The piece containing $a$ is described as the set of $g$ with $gH = aH$. That this is the set $aH$, the thing we wanted to have cut $G$ into, is exactly the criterion.`,
      points: ["It says that the free part gives a cut into pieces not yet identified.", "It says that the criterion identifies the piece containing $a$ as $aH$."],
      mistakes: ["Says that the criterion is needed to show that the relation is symmetric or transitive. For the relation $aH = bH$ it is not."],
      why: "This is the most subtle point of the reading and the easiest to read past. Putting it into one's own words is the only test of whether it arrived. It is the single written question before the end." },
  ],
  "proofs:two-proofs": [
    { table: { head: ["", "By the map $\\pi$", "By the relation $aH = bH$"], rows: [
      ["What is free", "the fibres of any map cut its domain", "the classes of any equivalence relation cut the set"],
      ["What must be shown", "the fibre over $aH$ is $aH$", "the class of $a$ is $aH$"],
      ["By what", "the criterion", "the criterion"],
      ["What it gives besides", "a count: the pieces are the values of $\\pi$", "a picture: being in one piece is being alike"]] } },
  ],
  "check-03": [
    { stack: "reading/conditions", about: "Three properties, three conditions", need: 3, first: [() => fromCheck("check-03")], more: ["relation"],
      why: "One example of a broken property does not teach which condition pays for which property. Several sets do, when each breaks a different one." },
  ],
  "atom:grp.order.uniform-fibres": [
    { stack: "reading/fibres", about: "Counting by fibres", need: 3, more: ["missed", "uniform"],
      why: "The rule is short, so it seems to be known. Two things go wrong when it is used: counting $Y$ in place of the image, and assuming equal fibres because the map has a tidy formula." },
  ],
  "check-06": [
    { say: R`Here is what it gives at once. Let $G$ have a prime number $p$ of elements, and take any $g \ne e$ in it. The powers of $g$ form a subgroup with more than one element, and its order divides $p$. So its order is $p$, and it is all of $G$. A group of prime order consists of the powers of any one of its elements except $e$, and we know this without having seen the group.`,
      why: "In the text as it stands the first thing said after the theorem is what it forbids, and then that its converse is false. A learner should first see it do something. This is the shortest thing it does that is surprising." },
    { stack: "reading/squeeze", about: "What orders are left?", need: 3, more: ["squeeze"] },
  ],
  "atom:grp.permutations.a4-no-subgroup-of-order-6": [
    { stack: "reading/index-two", about: "What was special about two?", need: 2, first: [
      { form: "make", q: R`A subgroup of index $2$ contains the square of every element. Does a subgroup of index $3$ contain the cube of every element? Find a subgroup $H$ of index $3$ in $S_3$ and an element $g$ with $g^3 \notin H$.`, make: "cube",
        why: R`Every subgroup $\lbrace e, t \rbrace$ with $t$ a transposition has index $3$. If $g$ is another transposition, then $g^3 = g$, which is not in it.` },
      { form: "choice", q: R`Where does the argument for index $2$ break down when the index is $3$?`,
        options: [R`$g^2H = gH$ no longer forces $g \in H$.`, R`From $g^2H \ne gH$ one can no longer conclude $g^2H = H$.`, "The cosets no longer have the same size."], key: 1,
        notes: [R`It still does: $g^{-1}g^2 = g$, for any index.`, "", "They have, for any index."],
        why: R`With two cosets, not being one of them means being the other. With three there is a choice. The proof used the number two in the word “so”.` }],
      why: "The learner can check every line of this argument and still not see what carries it. Changing the two to a three is the quickest way to find out. The true statement for index $n$ is among the problems." },
  ],
  "check-05": [],
  "check-07": [
    { stack: "reading/place", about: "Which coset, and where in it", need: 3, first: [() => fromCheck("check-07")], more: ["place"],
      why: "Most learners expect the transversal to be the remainders. The generated sets are deliberately odd ones, so that the definition has to be used." },
  ],
  "check-08": [{ stack: "reading/infinite", about: "Without finiteness", need: 1, first: [() => fromCheck("check-08")] }],
  "check-09": [{ stack: "reading/tower", about: "A cut inside a cut", need: 2, first: [() => fromCheck("check-09")], more: ["tower"] }],
  "h:What to take with you": [
    WHOLE_PROOF,
    { cover: "What would you take with you? Say it to yourself in a few words, and then compare.", button: "Show the list", covers: "What to take with you",
      why: "A list of lessons that is only read is agreed with and forgotten. The learner first makes their own." },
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

(c) They are the cosets of subgroups. Let $s \in S$. The translates of $S' = s^{-1}S$ are the translates of $S$, since $gS' = (gs^{-1})S$. And $S'$ contains $e$. We saw that a set containing $e$ whose different translates never overlap is a subgroup. So $S'$ is a subgroup $H$, and $S = sH$. Conversely, the translates of $sH$ are the left cosets of $H$. (A right coset $Hg$ is included, for it is $g(g^{-1}Hg)$, a left coset of another subgroup.)` },
  { id: "x.index-n", title: "From two to $n$", kind: "repair",
    q: R`We saw that a subgroup of index $2$ contains the square of every element, and that the same is false with $3$ and cubes. Let $H$ be a subgroup of index $n$ in a group $G$, which may be infinite.

(a) Show that for each $g \in G$ one of the powers $g, g^2, \dots, g^n$ is in $H$.

(b) Find a number $N$, depending only on $n$, such that $g^N \in H$ for every $g \in G$.

(c) For $n = 3$ your $N$ is probably $6$. Can it be made smaller?`,
    hints: [R`How many cosets are there among $H, gH, g^2H, \dots, g^nH$?`, R`If two of them are equal, the criterion gives a power of $g$ in $H$.`],
    sol: R`(a) The $n + 1$ cosets $H, gH, \dots, g^nH$ cannot all be different, since there are only $n$. If $g^iH = g^jH$ with $0 \le i < j \le n$, then $g^{j-i} = g^{-i}g^j \in H$, and $1 \le j - i \le n$.

(b) If $g^k \in H$, then every power of $g^k$ is in $H$. The number $N = n!$ is a multiple of each $k$ from $1$ to $n$, so $g^{n!} \in H$. The least common multiple of $1, \dots, n$ also serves.

(c) No. In $S_3$ take $H = \lbrace e, (1\,2) \rbrace$, of index $3$. If $g = (1\,3)$, then $g^N \in H$ requires $N$ to be even. If $g = (1\,2\,3)$, it requires $N$ to be a multiple of $3$. So $N$ is a multiple of $6$.` },
];
