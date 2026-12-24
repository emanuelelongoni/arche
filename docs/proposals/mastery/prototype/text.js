// Written by build.py from the library. Do not edit.
const TEXT = {
 "title": "Why do all the cosets of a subgroup have the same size?",
 "body": "\nTake the multiples of three and slide them along the number line. [Slide them by one, by two, by three][^shifts]: after three steps they are back where they began. However many steps you take, only three sets ever appear. Between them they use up every integer, no two of them overlap, and each is a perfect copy of the first.\n\nThe integers are a very orderly group, so perhaps this is no surprise. Let us try somewhere less tidy. In $S_3$, take $H = \\lbrace e, (1\\,2) \\rbrace$ and multiply it on the left by each of the six permutations in turn, [composing from right to left][^compose]:\n\n- $e$ and $(1\\,2)$ give $\\lbrace e, (1\\,2) \\rbrace$;\n- $(1\\,3)$ and $(1\\,2\\,3)$ give $\\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$;\n- $(2\\,3)$ and $(1\\,3\\,2)$ give $\\lbrace (2\\,3), (1\\,3\\,2) \\rbrace$.\n\nSix multiplications, and again only three sets. Again they use up the whole group, never overlap, and are all of one size. Something general is going on.\n\n[^shifts]: ![shifts]\n  The multiples of three, moved by $0$, by $1$ and by $2$. Moved by $3$ they would be the first row again.\n\n[^compose]: So $(1\\,3)(1\\,2)$ means: first swap $1$ and $2$, then swap $1$ and $3$. The result is $(1\\,2\\,3)$.\n\n:::atom grp.cosets.coset | The sets we are looking at\nLet $H$ be a subgroup of a group $G$, and let $g \\in G$. The [left coset][^right] of $H$ by $g$ is\n\n$$gH = \\lbrace gh : h \\in H \\rbrace .$$\n\nIt contains $g$ itself, because $H$ contains $e$.\n:::\n\n[^right]: Multiplying on the other side gives the *right cosets* $Hg$. All we do here can be done on the right as well, but the two families need not be the same sets: in $S_3$, with this $H$, they are not.\n\n::check check-01\n\nWhat we have noticed is really two things, and it pays to hold them apart:\n\n- the cosets cut the group into pieces: nothing is left over, and no two pieces overlap;\n- the pieces all have the same size.\n\n:::pause\nBefore going on, guess: which of the two is the harder one? And which of them needs $H$ to be a subgroup, rather than any old subset?\n:::\n\n## The sizes are the easy half\n\nTo show that two sets have the same size without counting them, pair their elements off. Between $H$ and $gH$ there is an obvious way to try: send $h$ to $gh$. And whatever multiplying by $g$ does, [multiplying by $g^{-1}$ undoes][^undo]:\n\n$$g^{-1}(gh) = h, \\qquad g\\,(g^{-1}x) = x .$$\n\n:::atom grp.cosets.cosets-same-size | Every coset is a copy of $H$\nThe map $h \\mapsto gh$ is a bijection from $H$ to $gH$.\n:::\n\n[^undo]: ![undo]\n  Each element of $H$ is carried to one element of $gH$, and carried back.\n\nThat answers the question in the title, and in one line, so it is worth asking whether we have been given something for nothing. [What did we use?][^habit] That $g$ has an inverse. And what about $H$?\n\n[^habit]: When a proof ends, look for the hypothesis it never touched. Either the theorem is more general than it looked, or the real work is somewhere else.\n\n::check check-04\n\nAbout $H$ we used nothing at all: the same line works for the translates $gS$ of any subset $S$. So equal sizes, alone, do not make a tidy cut. In $\\mathbb{Z}/4$ the set $S = \\lbrace 0, 1, 2 \\rbrace$ has four translates, all with three elements, and [they overlap][^overlap].\n\n[^overlap]: ![overlap]\n  $S$ is the inner band and $1 + S$ the outer one. They share $1$ and $2$, and yet they are different.\n\nChoose a set of your own, and see where it goes when it is moved.\n\n::live translates n=12 set=0,4,8\n\nWhatever is special about subgroups must be in the other half: that the pieces do not overlap.\n\n## When are two cosets the same?\n\nThe trouble with cosets is that each has many names. In $S_3$ we found that $(2\\,3)H$ and $(1\\,3\\,2)H$ are the same set. If two cosets can be equal without looking equal, we had better learn to tell.\n\nSuppose $aH = bH$. Then $b$, which lies in $bH$, lies in $aH$. So $b = ah$ for some $h$ in $H$. Is that enough? If $b = ah$, then\n\n$$bH = a\\,(hH),$$\n\nand everything depends on what $hH$ is. It is $H$ again:\n\n- products of elements of $H$ stay in $H$, so $hH$ is contained in $H$;\n- each $k \\in H$ is $h\\,(h^{-1}k)$, and $h^{-1}k$ is in $H$ because $H$ contains inverses, so nothing of $H$ is missed.\n\nSo $bH = aH$, and the condition is enough.\n\n:::atom grp.cosets.coset-equality | The criterion for equal cosets\nFor $a, b \\in G$,\n\n$$aH = bH \\quad\\text{exactly when}\\quad b \\in aH .$$\n\nIn other words, a coset can be named by any one of its elements, and by nothing else. To test it, compute one product: $b \\in aH$ says that $a^{-1}b \\in H$.\n:::\n\nUntil now all we had asked of $H$ was that it contain $e$. Here, for the first time, it had to be closed under products and inverses.\n\n:::pause\nCould some other set do as well? Let $S$ be a subset of a group that contains $e$, and suppose that no two different translates $gS$ overlap. Must $S$ be a subgroup?\n+++\nIt must. Let $s \\in S$. The translate $s^{-1}S$ contains $s^{-1}s = e$, and so does $S$. They overlap, so they are the same set: $s^{-1}S = S$. This says that $s^{-1}t \\in S$ for all $s$ and $t$ in $S$, which is enough for a subgroup.\n\nAnd a subgroup does have this property: if $x$ lies in $aH$ and in $bH$, the criterion gives $aH = xH = bH$. So the subgroups are exactly the sets containing $e$ whose different translates never overlap.\n:::\n\n::check check-02\n\n## Two ways to see the cut\n\nThe cut now follows at once. An element $x$ lies in the coset $xH$, and if it also lies in $aH$, then $aH = xH$ by the criterion. So $x$ lies in exactly one coset.\n\nThat is a proof, and a short one. But it does not say where one would get the idea, or what else the idea is good for. There are two natural places to get it from.\n\n### From a map\n\nSend each element to its coset:\n\n$$\\pi : G \\to G/H, \\qquad \\pi(g) = gH,$$\n\nwhere $G/H$ is the set of all left cosets. Now forget groups for a moment. *Any* map cuts the set it starts from into pieces, by [collecting the points that go to the same place][^fibres]. Every point goes somewhere, so none is left out; no point goes to two places, so none is in two pieces. The pieces are called the *fibres* of the map: one for each value that it takes.\n\n[^fibres]: ![fibres]\n  Three fibres of $\\pi$, each above the point it is sent to.\n\nSo the cutting comes for free, and what remains is to recognise the pieces. The fibre over $aH$ consists of the $g$ with $gH = aH$. By the criterion, those are the elements of $aH$.\n\n### From a relation\n\nOr say that $a \\sim b$ when $aH = bH$. This is reflexive, symmetric and transitive for a reason that takes no work at all: equality is. And the classes of an equivalence relation always cut a set into pieces. So the cosets cut $G$ into pieces.\n\n:::pause\nIs that too quick? Look for the place where it uses that $H$ is a subgroup. Then try the same argument on $S = \\lbrace 0, 1, 2 \\rbrace$ in $\\mathbb{Z}/4$, whose translates overlap.\n+++\nThere is no such place. Say that $a \\sim b$ when $a + S = b + S$, and every sentence still holds, except the last, which is false. So the argument has a hole.\n\nThe relation is fine, and so are its classes. What nobody has said is that *the classes are the cosets*. The class of $a$ consists of the $b$ with $bH = aH$; that this set is $aH$ is the criterion again. For $S$ it fails: the four translates are all different, so each class is a single point.\n:::\n\nThe short proof is a good one once it says what its classes are. And then the two proofs meet: the fibre over $aH$ and the class of $a$ are both the set of $g$ with $gH = aH$, and both need the criterion to become $aH$. Even the free part is the same.\n\n:::atom grp.order.equivalence-and-partition | Relations and partitions are the same thing\nTo give an equivalence relation on a set $X$ is to give a partition of $X$. From a relation, take the classes. From a partition, call two points related when they lie in the same piece.\n:::\n\nA map out of $X$ gives both at once: the pieces are its fibres, and two points are related when they [have the same value][^kernel].\n\n[^kernel]: Every partition comes from a map in this way: send each point to the piece it lies in. (Other maps may give the same partition: only which values agree matters, not what they are.) See [[grp.order.kernel-of-a-map]].\n\n::proofs two-proofs\n\nSo we have one reason, [told twice][^told]. We are about to count, and for counting the map is the better telling.\n\n[^told]: When two proofs look alike, try to translate one into the other, line by line. Where it can be done, you learn what the proof is really about.\n\n### The relation you will usually meet\n\nMost often the relation is given as: $a \\sim b$ when $a^{-1}b \\in H$. Now the class of $a$ is visibly $aH$, so there is no hole to fall into. But the three properties are no longer free:\n\n- $a \\sim a$ says that $e \\in H$;\n- from $a \\sim b$ to $b \\sim a$ we pass to the inverse, $(a^{-1}b)^{-1} = b^{-1}a$;\n- from $a \\sim b$ and $b \\sim c$ to $a \\sim c$ we take a product, $(a^{-1}b)(b^{-1}c) = a^{-1}c$.\n\n[The work has not gone away; it has moved][^moved]. Each property of the relation now uses one condition for a subgroup, so we can say what breaks when a condition is dropped.\n\n[^moved]: With $aH = bH$, the properties are free and the classes cost something. With $a^{-1}b \\in H$, the classes are free and the properties cost something.\n\n::check check-03\n\nThe translates of $\\lbrace 0, 1, 2, \\dots \\rbrace$ are [nested, each strictly inside the one before][^nested]. Cosets of a subgroup can never do that.\n\n[^nested]: ![nested]\n  The translates by $0$, $1$ and $2$ of the non-negative integers.\n\n## Counting\n\nPut the two halves together. The map $\\pi$ cuts $G$ into fibres, and each fibre has as many elements as $H$. To count $G$, count the fibres and multiply. Nothing in that depends on groups.\n\n:::atom grp.order.uniform-fibres | Counting by uniform fibres\nLet $f : X \\to Y$ be a map from a finite set, and suppose that every fibre that is not empty has $m$ elements. Then\n\n$$|X| = m \\cdot |f(X)| .$$\n:::\n\nFor $\\pi$ the fibres have $|H|$ elements, and every coset is a value of $\\pi$. The number of cosets is called the *index* of $H$ in $G$ and written $[G:H]$. So $G$ has $[G:H] \\cdot |H|$ elements, and we have proved a theorem that has a name.\n\n:::atom grp.cosets.lagrange | Lagrange’s theorem\nLet $H$ be a subgroup of a finite group $G$. Then\n\n$$|G| = [G:H] \\cdot |H| .$$\n\nIn particular, the order of $H$ divides the order of $G$.\n:::\n\n::check check-06\n\nThis is a strong restriction from very little. A group of order $12$ has no subgroup of order $5$, whatever the group is.\n\n[It is tempting to read it backwards](/atom/grp.cosets.false-converse-of-lagrange): $6$ divides $12$, so surely a group of order $12$ has a subgroup of order $6$. Not so.\n\nThe group $A_4$, of the even permutations of four things, has order $12$. Suppose it had a subgroup $H$ of order $6$. Then $H$ would have only two cosets: $H$ itself and one other.\n\nTake an element $g$ outside $H$. The other coset is $gH$. Where is $g^2H$? It is not $gH$, for that would put $g^{-1}g^2 = g$ into $H$. So it is $H$, and $g^2$ lies in $H$. If $g$ lies in $H$ to begin with, so does $g^2$. We see that $H$ contains the square of every element.\n\nNow let $c$ be a $3$-cycle. Since $c^3 = e$, we have $c = c^4 = (c^2)^2$. So every $3$-cycle is a square and lies in $H$. But there are eight of them, and $H$ has room for six elements.\n\n:::atom grp.permutations.a4-no-subgroup-of-order-6 | A divisor without a subgroup\nThe group $A_4$ has order $12$ and no subgroup of order $6$.\n:::\n\nLagrange’s theorem starts from a subgroup and counts. Nothing in it builds a subgroup from a number.\n\n::check check-05\n\n## When the group is infinite\n\nThe cosets of $3\\mathbb{Z}$ in $\\mathbb{Z}$ are three infinite sets, and there is nothing to multiply. But we never needed to count in order to cut, or to pair $H$ with $gH$. What do those two facts say before anyone counts?\n\nThey say that an element can be found by two pieces of information: which coset it is in, and where in that coset. To say *where*, choose one element $t$ in each coset, to measure from. A set $T$ of such choices, one from each left coset, is called a [left transversal][^choice].\n\n[^choice]: Nothing singles out one $T$. For $3\\mathbb{Z}$ one can take $\\lbrace 0, 1, 2 \\rbrace$, or just as well $\\lbrace 0, 1, -1 \\rbrace$. With infinitely many cosets and no rule for choosing, that some $T$ exists is an instance of the axiom of choice.\n\nNow take any $g$. It lies in the coset $gH$, and $T$ has exactly one element $t$ there, so $g = th$ for some $h$ in $H$. Was there another way? No, for $g$ leaves no choice: $t$ has to be the element of $T$ in the coset $gH$, and then $h$ has to be $t^{-1}g$.\n\n:::atom grp.cosets.transversal-unique-factorisation | Coordinates on a group\nLet $T$ contain exactly one element of each left coset of $H$. Then every $g \\in G$ can be written as\n\n$$g = th, \\qquad t \\in T,\\ h \\in H,$$\n\nin one way only. So $G$ is in bijection with $T \\times H$.\n:::\n\nWith $T = \\lbrace 0, 1, 2 \\rbrace$ and $H = 3\\mathbb{Z}$ this is [division with remainder][^division]. For a finite group, counting both sides gives Lagrange’s theorem.\n\n[^division]: ![division]\n  Each integer has a column, its remainder, and a row, a multiple of three: $7 = 1 + 6$.\n\n::check check-07\n\nFor a finite group we may also divide, and find $[G:H] = |G| / |H|$. Can the sizes of $G$ and $H$ still tell us the index when both are infinite?\n\n::check check-08\n\nThey cannot. The subgroups $2\\mathbb{Z}$ and $3\\mathbb{Z}$ have the same size, and so has $\\mathbb{Z}$ itself, but one has index $2$ and the other index $3$.\n\n## Cutting the pieces again\n\nSuppose there is a smaller subgroup inside $H$, say $K \\le H \\le G$. The cosets of $H$ cut $G$ into pieces, and the cosets of $K$ cut it more finely. How are the two cuts related?\n\nInside $H$, the cosets of $K$ make $[H:K]$ pieces. Any other coset $gH$ is a copy of $H$, and multiplying by $g$ carries the cut along with it: the piece $hK$ of $H$ goes to the piece $ghK$ of $gH$. So [each large piece is cut into the same number of small ones][^tower].\n\n[^tower]: ![tower]\n  Three cosets of $H$, each cut into two cosets of $K$: six in all.\n\n:::atom grp.cosets.index-multiplicative | The tower law\nIf $K \\le H \\le G$, then\n\n$$[G:K] = [G:H]\\,[H:K] .$$\n\nThe group need not be finite. If an index is infinite, the product is the size of a set of pairs.\n:::\n\nWith $K = \\lbrace e \\rbrace$ this gives back $|G| = [G:H] \\cdot |H|$.\n\n::check check-09\n\n## What to take with you\n\n- A coset can be named by any of its elements, and by nothing else. This is what a subgroup has and other subsets lack, and it is why cosets do not overlap.\n- That the pieces have the same size is a separate fact, and an easier one: multiplication can be undone.\n- To show that some sets cut a larger one into pieces, look for a map of which they are the fibres. The cutting is then free, and what is left is to recognise the fibres.\n- When a proof seems too short, try it on a case where the conclusion is false. The step that breaks is the step that matters.\n\n## Problems\n\nSome of these are about right cosets, $Hg = \\lbrace hg : h \\in H \\rbrace$. For them the criterion reads: $Ha = Hb$ exactly when $ab^{-1} \\in H$. A *right transversal* has one element in each right coset. The last problem is harder than the others.\n\n::problem x.grp.cosets.cosets.03\n\n::problem x.grp.cosets.cosets.07\n\n::problem x.grp.cosets.index.02\n\n::problem x.grp.cosets.index.14\n\n::problem x.grp.cosets.cosets.19\n",
 "checks": {
  "check-01": {
   "form": "table",
   "question": "For each group $G$ and subgroup $H$, count the distinct left cosets of $H$ in $G$, and the elements in each coset.",
   "explanation": "In $\\mathbb{Z}/12$ the cosets of $\\lbrace 0, 4, 8 \\rbrace$ are $\\lbrace 0, 4, 8 \\rbrace$, $\\lbrace 1, 5, 9 \\rbrace$, $\\lbrace 2, 6, 10 \\rbrace$ and $\\lbrace 3, 7, 11 \\rbrace$; adding $4$ to a representative gives the same coset again. In $S_3$ the cosets of $A_3$ are $A_3$ and the set of the three transpositions. The cosets of $\\lbrace e \\rbrace$ are the six one-element sets $\\lbrace g \\rbrace$. In each row the product of the two entries is the order of the group: $4 \\cdot 3 = 12$, $2 \\cdot 3 = 6$, $6 \\cdot 1 = 6$.",
   "table": {
    "columns": [
     "Distinct left cosets",
     "Elements in each"
    ],
    "rows": [
     {
      "label": "$G = \\mathbb{Z}/12$ under addition, $H = \\lbrace 0, 4, 8 \\rbrace$",
      "answers": [
       4,
       3
      ]
     },
     {
      "label": "$G = S_3$, $H = A_3 = \\lbrace e, (1\\,2\\,3), (1\\,3\\,2) \\rbrace$",
      "answers": [
       2,
       3
      ]
     },
     {
      "label": "$G = S_3$, $H = \\lbrace e \\rbrace$",
      "answers": [
       6,
       1
      ]
     }
    ]
   }
  },
  "check-02": {
   "form": "choice",
   "question": "In $S_3$ let $H = \\lbrace e, (1\\,2) \\rbrace$ and $a = (1\\,3)$. Products are composed from right to left, so $(1\\,3)(1\\,2) = (1\\,2\\,3)$. Without listing the coset $aH$, use the test $a^{-1}b \\in H$ to decide which of the following elements $b$ satisfy $bH = aH$. Select all that do.",
   "explanation": "Here $a^{-1} = (1\\,3)$, and the question is whether $a^{-1} b \\in H$. The four products are\n$$(1\\,3)(1\\,2\\,3) = (1\\,2), \\qquad (1\\,3)(1\\,3\\,2) = (2\\,3), \\qquad (1\\,3)(2\\,3) = (1\\,3\\,2), \\qquad (1\\,3)(1\\,3) = e .$$\nOnly the first and the last lie in $H = \\lbrace e, (1\\,2) \\rbrace$. So $bH = aH$ for $b = (1\\,2\\,3)$ and for $b = (1\\,3)$, and for neither of the other two. Indeed $(1\\,3)H = \\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$. One membership test replaced the comparison of two sets.",
   "choice": {
    "multiple": true,
    "options": [
     "$b = (1\\,2\\,3)$",
     "$b = (1\\,3\\,2)$",
     "$b = (2\\,3)$",
     "$b = (1\\,3)$"
    ],
    "answer": [
     0,
     3
    ]
   }
  },
  "check-03": {
   "form": "choice",
   "question": "In the group $\\mathbb{Z}$ under addition let $M = \\lbrace 0, 1, 2, \\dots \\rbrace$. The set $M$ contains $0$ and is closed under addition, but it is not closed under negation. Say that $a \\sim b$ when $-a + b \\in M$, which is $a^{-1}b \\in H$ with $M$ in the place of $H$. Which property of an equivalence relation does $\\sim$ lack?",
   "explanation": "Here $a \\sim b$ says that $b - a \\ge 0$, that is, $a \\le b$. This relation is reflexive, because $0 \\in M$, and transitive, because $M$ is closed under addition. It is not symmetric: $0 \\sim 1$ but not $1 \\sim 0$, since $-1 \\notin M$. Symmetry is the property that needs inverses.\n\nThe sets $\\lbrace b : a \\sim b \\rbrace = a + M$ that would be the classes are $\\lbrace a, a + 1, a + 2, \\dots \\rbrace$. They cover $\\mathbb{Z}$, and any two of them meet; they are equal only when they have the same $a$.",
   "choice": {
    "multiple": false,
    "options": [
     "It is not reflexive.",
     "It is not symmetric.",
     "It is not transitive.",
     "None: it is an equivalence relation."
    ],
    "answer": [
     1
    ]
   }
  },
  "check-04": {
   "form": "choice",
   "question": "Let $S$ be a non-empty finite subset of a group $G$. It is not assumed to be a subgroup. Consider its left translates $gS = \\lbrace gs : s \\in S \\rbrace$. Which of the following hold for every such $G$ and $S$? Select all that do.",
   "explanation": "The first holds because $s \\mapsto gs$ is a bijection from $S$ onto $gS$, with inverse $x \\mapsto g^{-1} x$; that this pairs the elements off never needed a subgroup. The second holds because, for $x \\in G$ and any $s \\in S$, the element $x = (x s^{-1}) s$ lies in the translate $(x s^{-1}) S$.\n\nThe third and the fourth fail together in $\\mathbb{Z}/4$ under addition with $S = \\lbrace 0, 1, 2 \\rbrace$: the translates $S$ and $1 + S = \\lbrace 1, 2, 3 \\rbrace$ share $1$ and $2$ and are different, and $3$ does not divide $4$. So what the subgroup conditions add is the third statement. The first two statements hold for every non-empty finite subset. Once the third holds too, the translates partition a finite $G$ into sets of size $|S|$, and the divisibility follows.",
   "choice": {
    "multiple": true,
    "options": [
     "Every translate $gS$ has exactly $|S|$ elements.",
     "Every element of $G$ lies in at least one translate of $S$.",
     "Two translates of $S$ that have an element in common are equal.",
     "If $G$ is finite, then $|S|$ divides $|G|$."
    ],
    "answer": [
     0,
     1
    ]
   }
  },
  "check-05": {
   "form": "blanks",
   "question": "Complete the counting rule from memory.",
   "explanation": "$|X| = m \\cdot |f(X)|$, and so $m$ divides $|X|$. The count runs over the image and not over $Y$, because the points of $Y$ outside the image have empty fibres and contribute nothing.\n\nThe other options fail for small maps. Let $X$ have two elements. If $f$ is an injection into a set $Y$ of three elements, then $m = 1$ and $|X| = 2$, while $m \\cdot |Y| = 3$. If $f$ is a constant map to a set $Y$ of three elements, then $m = 2$ and $|f(X)| = 1$: here $m \\cdot |X| = 4$ is not $|X|$, and $m = 2$ divides neither $|Y| = 3$ nor $|f(X)| = 1$.\n\nFor the map $\\pi : G \\to G/H$ the distinction between $Y$ and the image disappears, because $\\pi$ is onto.",
   "blanks": {
    "text": "Let $f : X \\to Y$ be a map of finite sets, and suppose that every non-empty fibre of $f$ has exactly $m$ elements. Then $|X| = m \\cdot$ {{1}}. In particular $m$ divides {{2}}.",
    "items": [
     {
      "options": [
       "$|Y|$",
       "$|f(X)|$",
       "$|X|$"
      ],
      "answer": 1
     },
     {
      "options": [
       "$|X|$",
       "$|Y|$",
       "$|f(X)|$"
      ],
      "answer": 0
     }
    ]
   }
  },
  "check-06": {
   "form": "order",
   "question": "Let $G$ be a finite group and $H \\le G$. The five lines below, put in the right order, are a proof of $|G| = [G:H] \\cdot |H|$. Give each line its position.",
   "explanation": "The order is: name the map $\\pi$; its fibres are the cosets; each fibre has $|H|$ elements; count by uniform fibres; the image is $G/H$.\n\nEach line needs the one before it. The fibres cannot be described before the map is named. \"Each of these fibres\" refers to the fibres just identified as the cosets $aH$. The counting principle can be applied only once every fibre is known to have $|H|$ elements, and \"that image\" is the image the count has just mentioned. That $H$ is a subgroup is needed to recognise the fibres as the cosets; that each coset has $|H|$ elements needs only that $G$ is a group; and finiteness enters with the counting.",
   "order": {
    "items": [
     "Translation $h \\mapsto ah$ is a bijection from $H$ onto $aH$. So each of these fibres has exactly $|H|$ elements.",
     "Since $\\pi$ is onto, that image is all of $G/H$, which has $[G:H]$ elements. So $|G| = [G:H] \\cdot |H|$.",
     "Let $\\pi : G \\to G/H$ be the map $\\pi(g) = gH$. It is onto, because every left coset is $gH$ for some $g$.",
     "Counting by uniform fibres, $|G|$ is $|H|$ times the number of elements of the image of $\\pi$.",
     "By the criterion for equal cosets, $bH = aH$ exactly when $b \\in aH$. So the fibre of $\\pi$ over the point $aH$ is the subset $aH$ of $G$."
    ],
    "answer": [
     2,
     4,
     0,
     3,
     1
    ]
   }
  },
  "check-07": {
   "form": "blanks",
   "question": "In $S_3$ let $H = \\lbrace e, (1\\,2) \\rbrace$, with left cosets $H$, $\\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$ and $\\lbrace (2\\,3), (1\\,3\\,2) \\rbrace$. The sets $T = \\lbrace e, (1\\,3), (2\\,3) \\rbrace$ and $T' = \\lbrace e, (1\\,2\\,3), (1\\,3\\,2) \\rbrace$ are both left transversals of $H$. Write the element $(1\\,3\\,2)$ as a product of an element of the transversal and an element of $H$, for each of the two. Products are composed from right to left.",
   "explanation": "The coset containing $(1\\,3\\,2)$ is $\\lbrace (2\\,3), (1\\,3\\,2) \\rbrace$. The element of $T$ in that coset is $(2\\,3)$, and then $h = t^{-1} (1\\,3\\,2) = (2\\,3)(1\\,3\\,2) = (1\\,2)$; indeed $(2\\,3)(1\\,2) = (1\\,3\\,2)$. The element of $T'$ in that coset is $(1\\,3\\,2)$ itself, so $t' = (1\\,3\\,2)$ and $h' = e$.\n\nThe same element of the group has the coordinates $\\bigl((2\\,3), (1\\,2)\\bigr)$ in $T \\times H$ and $\\bigl((1\\,3\\,2), e\\bigr)$ in $T' \\times H$. In both cases the first coordinate names the coset. The second depends on which representative of the coset was chosen.",
   "blanks": {
    "text": "With $T$: $(1\\,3\\,2) = th$ for $t =$ {{1}} and $h =$ {{2}}. With $T'$: $(1\\,3\\,2) = t'h'$ for $t' =$ {{3}} and $h' =$ {{4}}.",
    "items": [
     {
      "options": [
       "$e$",
       "$(1\\,3)$",
       "$(2\\,3)$"
      ],
      "answer": 2
     },
     {
      "options": [
       "$e$",
       "$(1\\,2)$"
      ],
      "answer": 1
     },
     {
      "options": [
       "$e$",
       "$(1\\,2\\,3)$",
       "$(1\\,3\\,2)$"
      ],
      "answer": 2
     },
     {
      "options": [
       "$e$",
       "$(1\\,2)$"
      ],
      "answer": 0
     }
    ]
   }
  },
  "check-08": {
   "form": "choice",
   "question": "Let $G = \\mathbb{Z}$ under addition and $H = 2\\mathbb{Z}$, the even integers. Which of the following are true? Select all that are.",
   "explanation": "The second and third statements are true, and neither needs a finite group. The coset $a + 2\\mathbb{Z}$ is in bijection with $2\\mathbb{Z}$ by $h \\mapsto a + h$. With the transversal $\\lbrace 0, 1 \\rbrace$, every integer is $t + h$ in exactly one way, with $t \\in \\lbrace 0, 1 \\rbrace$ its remainder on division by $2$ and $h$ even.\n\nThe first is false: $n \\mapsto 2n$ is a bijection from $\\mathbb{Z}$ onto $2\\mathbb{Z}$. The fourth is false: $2n \\mapsto 3n$ is a bijection from $2\\mathbb{Z}$ onto $3\\mathbb{Z}$, yet $[\\mathbb{Z} : 2\\mathbb{Z}] = 2$ and $[\\mathbb{Z} : 3\\mathbb{Z}] = 3$. So for an infinite group the sizes of $G$ and of $H$ need not determine the index. The product $|G| = [G:H] \\cdot |H|$ survives as a bijection. The quotient $|G| / |H|$ does not survive as a way to compute $[G:H]$.",
   "choice": {
    "multiple": true,
    "options": [
     "There is no bijection between $2\\mathbb{Z}$ and $\\mathbb{Z}$, because $2\\mathbb{Z}$ is a proper subgroup.",
     "Each coset of $2\\mathbb{Z}$ in $\\mathbb{Z}$ is in bijection with $2\\mathbb{Z}$.",
     "There is a bijection from $\\mathbb{Z}$ to $(\\mathbb{Z}/2\\mathbb{Z}) \\times 2\\mathbb{Z}$.",
     "Any two subgroups of $\\mathbb{Z}$ that are in bijection with each other have the same index in $\\mathbb{Z}$."
    ],
    "answer": [
     1,
     2
    ]
   }
  },
  "check-09": {
   "form": "table",
   "question": "In the group $\\mathbb{Z}$ under addition take the tower $K = 12\\mathbb{Z} \\le H = 4\\mathbb{Z} \\le G = \\mathbb{Z}$. Every group in it is infinite, so there are no orders to divide. Find the three indices.",
   "explanation": "The cosets of $n\\mathbb{Z}$ in $\\mathbb{Z}$ are the $n$ residue classes modulo $n$, so $[\\mathbb{Z} : 12\\mathbb{Z}] = 12$ and $[\\mathbb{Z} : 4\\mathbb{Z}] = 4$. The tower law then gives $12 = 4 \\cdot [4\\mathbb{Z} : 12\\mathbb{Z}]$, so $[4\\mathbb{Z} : 12\\mathbb{Z}] = 3$.\n\nThe third index can also be seen as a fibre of the map $\\rho(g + 12\\mathbb{Z}) = g + 4\\mathbb{Z}$. The fibre over the point $4\\mathbb{Z}$ is the set of residue classes modulo $12$ that consist of multiples of $4$: the classes of $0$, $4$ and $8$. Each of the four residue classes modulo $4$ is cut into three residue classes modulo $12$ in the same way.",
   "table": {
    "columns": [
     "$[G : K]$",
     "$[G : H]$",
     "$[H : K]$"
    ],
    "rows": [
     {
      "label": "$12\\mathbb{Z} \\le 4\\mathbb{Z} \\le \\mathbb{Z}$",
      "answers": [
       12,
       4,
       3
      ]
     }
    ]
   }
  }
 },
 "problems": {
  "x.grp.cosets.cosets.03": {
   "title": "Four conclusions from two equal cosets",
   "q": "Let $H \\le G$ and $a, b, c \\in G$, and suppose $aH = bH$. True or false? Give a proof or a witness for each.\n\n(a) $H a^{-1} = H b^{-1}$.\n(b) $a^{-1} H = b^{-1} H$.\n(c) $caH = cbH$.\n(d) $acH = bcH$.",
   "sol": "**Answer.** (a) True. (b) False. (c) True. (d) False.\n\n(a) $aH = bH$ gives $a^{-1} b \\in H$ ([[grp.cosets.coset-equality]]). The criterion for right cosets, applied to the elements $a^{-1}$ and $b^{-1}$, says $H a^{-1} = H b^{-1}$ exactly when $a^{-1} (b^{-1})^{-1} = a^{-1} b$ lies in $H$. So it holds.\n\n(c) $caH = c(aH) = c(bH) = cbH$ by rule 1 of [[grp.cosets.set-product-laws]]. Alternatively, $(ca)^{-1}(cb) = a^{-1} c^{-1} c b = a^{-1} b \\in H$.\n\nFor (b) and (d), look for a witness in the smallest non-abelian group, $S_3$, with $H = \\lbrace e, (1\\,2) \\rbrace$, whose left cosets are $H$, $\\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$ and $\\lbrace (2\\,3), (1\\,3\\,2) \\rbrace$.\n\n(b) Take $a = (1\\,3)$ and $b = (1\\,2\\,3)$, so $aH = bH$. Then $a^{-1} = (1\\,3)$ and $b^{-1} = (1\\,3\\,2)$ lie in different left cosets: $a^{-1} H = \\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$ and $b^{-1} H = \\lbrace (1\\,3\\,2), (2\\,3) \\rbrace$. In terms of the criterion: the condition for (b) is $(a^{-1})^{-1} b^{-1} = a b^{-1} \\in H$, which is the right-coset condition, not the left one.\n\n(d) Take $a = e$, $b = (1\\,2)$ and $c = (1\\,3)$. Then $aH = bH = H$, but $acH = (1\\,3)H = \\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$ and $bcH = (1\\,2)(1\\,3)H = (1\\,3\\,2)H = \\lbrace (1\\,3\\,2), (2\\,3) \\rbrace$. In terms of the criterion: $(ac)^{-1}(bc) = c^{-1} (a^{-1} b) c$, a conjugate of an element of $H$, which need not lie in $H$."
  },
  "x.grp.cosets.cosets.07": {
   "title": "Left and right transversals in $S_3$",
   "q": "*The setting*\n\nIn $S_3$ let $H = \\lbrace e, (1\\,2) \\rbrace$. Find:\n\n*(a)*\n\na left transversal of $H$ that contains $e$ and is not a right transversal;\n\n*(b)*\n\na left transversal of $H$ that is also a right transversal and is a subgroup of $S_3$;\n\n*(c)*\n\na set that is both a left and a right transversal and does not contain $e$;\n\n*(d)*\n\nthe number of left transversals of $H$, and the number of them that are also right transversals.",
   "sol": "**Answer.** (a) $\\lbrace e, (1\\,3), (1\\,3\\,2) \\rbrace$. (b) $A_3 = \\lbrace e, (1\\,2\\,3), (1\\,3\\,2) \\rbrace$. (c) $\\lbrace (1\\,2), (1\\,2\\,3), (1\\,3\\,2) \\rbrace$. (d) $8$ and $4$.\n\nThe left cosets are $L_1 = H$, $L_2 = \\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$, $L_3 = \\lbrace (2\\,3), (1\\,3\\,2) \\rbrace$, and the right cosets are $R_1 = H$, $R_2 = \\lbrace (1\\,3), (1\\,3\\,2) \\rbrace$, $R_3 = \\lbrace (2\\,3), (1\\,2\\,3) \\rbrace$ ([[grp.cosets.eg-cosets-in-s3]]). A left transversal takes one element from each $L_i$.\n\n(a) $e \\in L_1$, $(1\\,3) \\in L_2$, $(1\\,3\\,2) \\in L_3$; but $(1\\,3)$ and $(1\\,3\\,2)$ both lie in $R_2$. This is [[grp.cosets.false-left-transversal-is-right-transversal]].\n\n(b) $e \\in L_1 \\cap R_1$, $(1\\,2\\,3) \\in L_2 \\cap R_3$, $(1\\,3\\,2) \\in L_3 \\cap R_2$, so $A_3$ meets each left and each right coset once, and it is a subgroup.\n\n(c) $(1\\,2) \\in L_1 \\cap R_1$, and the other two elements are as in (b).\n\n(d) There are $2$ choices in each of the three left cosets, so $2^3 = 8$ left transversals. Every element of $L_1 = R_1$ serves for $R_1$. For the other two, the element chosen from $L_2$ and the element chosen from $L_3$ must lie in different right cosets among $R_2$, $R_3$. Choosing $(1\\,3) \\in R_2$ from $L_2$ forces $(2\\,3) \\in R_3$ from $L_3$; choosing $(1\\,2\\,3) \\in R_3$ forces $(1\\,3\\,2) \\in R_2$. That gives $2 \\times 2 = 4$ sets that are transversals on both sides."
  },
  "x.grp.cosets.index.02": {
   "title": "Four questions on the index in a tower",
   "q": "Let $K \\le H \\le G$.\n\n(a) If $[G:K] = 60$ and $[H:K] = 12$, find $[G:H]$.\n(b) Find $[S_5 : A_4]$, where $A_4$ is the group of even permutations of $1, 2, 3, 4$ fixing $5$.\n(c) If $[G:H] = 3$ and $[H:K]$ is infinite, what is $[G:K]$?\n(d) If $[G:K] = 35$, which values can $[G:H]$ take? Show that each occurs.",
   "sol": "**Answer.** (a) $5$. (b) $10$. (c) Infinite. (d) $1, 5, 7, 35$.\n\n(a) By statement 1 of [[grp.cosets.index-multiplicative]], $[G:H]$ is finite, since $[G:K] = 60$ is; and $60 = [G:H] \\times 12$, so $[G:H] = 5$.\n\n(b) The permutations of $1, \\dots, 5$ fixing $5$ form a copy of $S_4$, of order $24$, so its index in $S_5$ is $120/24 = 5$; and $[S_4 : A_4] = 2$. By the tower law $[S_5 : A_4] = 5 \\times 2 = 10$, which agrees with $120/12$.\n\n(c) Infinite, by statement 1 of the tower law.\n\n(d) By statement 1 both factors are finite, and $35 = [G:H]\\,[H:K]$, so $[G:H]$ divides $35$: it is $1, 5, 7$ or $35$. Each occurs with $G = \\mathbb{Z}$, $K = 35\\mathbb{Z}$ and $H = d\\mathbb{Z}$ for $d = 1, 5, 7, 35$: here $35\\mathbb{Z} \\le d\\mathbb{Z}$ because $d$ divides $35$, and $[\\mathbb{Z} : d\\mathbb{Z}] = d$."
  },
  "x.grp.cosets.index.14": {
   "title": "A missing step in a proof that two indices are finite",
   "q": "Supply the missing step in this proof, which chooses no representatives.\n\n> Let $K \\le H \\le G$ with $[G:K]$ finite. Define $f$ from the set of left cosets of $K$ in $G$ to the set of left cosets of $H$ in $G$ by $f(gK) = gH$.\n>\n> (1) $\\underline{\\qquad\\qquad}$ So $f$ is well defined.\n>\n> (2) Every left coset $gH$ is $f(gK)$, so $f$ is surjective, and $[G:H] \\le [G:K]$ is finite.\n>\n> (3) Every left coset of $K$ in $H$ is also a left coset of $K$ in $G$, so $[H:K] \\le [G:K]$ is finite.",
   "sol": "**Answer.** (1) If $gK = g'K$ then $g^{-1} g' \\in K$; since $K \\subseteq H$, also $g^{-1} g' \\in H$, so $gH = g'H$.\n\nThe step is needed because one coset $gK$ has many names $g$, and $f$ must give the same value for all of them. Both equivalences are [[grp.cosets.coset-equality]]. This proves statement 1 of [[grp.cosets.index-multiplicative]] in the direction from $[G:K]$ to the two factors without choosing representatives, so without the axiom of choice."
  },
  "x.grp.cosets.cosets.19": {
   "title": "One set of representatives for both sides",
   "q": "Let $G$ be a finite group and $H \\le G$. Show that some subset of $G$ is at once a left transversal and a right transversal of $H$.",
   "sol": "*Answer*\n\nSuch a subset exists. Inside each double coset $HgH$ there are as many left cosets of $H$ as right cosets, and each left coset meets each right coset. So the left and right cosets in it can be paired off, and one element chosen in the intersection of each pair. The chosen elements form a left transversal that is also a right transversal.\n\n*The idea*\n\nWithin each double coset every left coset meets every right coset. Pair them there before choosing representatives.\n\n*The argument*\n\n*Step 1.* The sets $HgH$ partition $G$, and each is a union of left cosets and also a union of right cosets. For $g, g' \\in G$ write $g \\approx g'$ when $g' = h g k$ for some $h, k \\in H$. This is an equivalence relation: $g = e g e$; if $g' = h g k$ then $g = h^{-1} g' k^{-1}$; and if $g' = h g k$ and $g'' = h' g' k'$ then $g'' = (h' h) g (k k')$. The class of $g$ is the set product $D = H g H$. It is a union of left cosets of $H$, because $DH = H g H H = H g H = D$ (rule 5 of [[grp.cosets.set-product-laws]]), so $xH \\subseteq D$ for every $x \\in D$; likewise $HD = D$ makes it a union of right cosets.\n\n*Step 2.* Inside one such set $D$ every left coset meets every right coset. Let $xH$ and $Hy$ be a left and a right coset contained in $D$, with $x = h_1 g k_1$ and $y = h_2 g k_2$. Then $xH = h_1 g H$, since $k_1 H = H$, and $Hy = H g k_2$, since $H h_2 = H$. The element $h_1 g k_2$ lies in both.\n\n*Step 3.* $D$ contains as many left cosets as right cosets. Indeed $D$ is the disjoint union of the left cosets of $H$ it contains, each with $|H|$ elements ([[grp.cosets.coset-partitions]], [[grp.cosets.cosets-same-size]]), so it contains $|D|/|H|$ left cosets. By the same argument it contains $|D|/|H|$ right cosets.\n\n*Step 4.* Choosing one element in each paired intersection gives a common transversal. For each class $D$, list its left cosets $L_1, \\dots, L_m$ and its right cosets $R_1, \\dots, R_m$, and choose $t_i \\in L_i \\cap R_i$, which is possible because the two meet. Let $T$ be the set of all the elements chosen, over all classes. Every left coset of $H$ lies in exactly one class, the class of any of its elements, and is one of the $L_i$ there; it contains the chosen $t_i$, and no other chosen element, because the other $L_j$ of that class are disjoint from it and the other classes are disjoint from that class. So $T$ is a left transversal, and in the same way a right transversal. $\\blacksquare$\n\n*What was used*\n\nFiniteness entered only in the count $|D|/|H|$. That count needs only $H$ finite, since then $D = HgH$ has at most $|H|^2$ elements; so the proof works for a finite subgroup of any group (choosing elements in infinitely many classes uses the axiom of choice). Whether a common transversal exists for every subgroup of finite index in an infinite group is not settled here. Another proof applies Hall's marriage theorem to the left and the right cosets, joined when they meet: any $k$ left cosets cover $k|H|$ elements, which no fewer than $k$ right cosets can cover.\n\nFor $H = \\lbrace e, (1\\,2) \\rbrace$ in $S_3$ the classes are $H$ and the rest of $S_3$, and the construction gives exactly the four sets counted in [[x.grp.cosets.cosets.07.solution]] part (d): $2$ choices of an element of $H$, times $2$ pairings of the left cosets $\\lbrace (1\\,3), (1\\,2\\,3) \\rbrace$ and $\\lbrace (2\\,3), (1\\,3\\,2) \\rbrace$ with the right cosets $\\lbrace (1\\,3), (1\\,3\\,2) \\rbrace$ and $\\lbrace (2\\,3), (1\\,2\\,3) \\rbrace$, each pair meeting in one element. Compare [[x.grp.cosets.cosets.06.solution]] part (b) and [[x.grp.cosets.cosets.07.solution]] part (b) for choices that are subgroups. One of the four sets is $\\lbrace e, (1\\,3), (2\\,3) \\rbrace$."
  }
 },
 "titles": {
  "grp.cosets.product-formula": "The size of a subgroup product",
  "x.grp.cosets.cosets.03": "Four conclusions from two equal cosets",
  "grp.cosets.normal-subgroup": "Normal subgroup",
  "grp.actions.orbit-stabiliser-finite-count": "Finite orbit–stabiliser formula",
  "grp.cosets.set-product-laws": "Five laws for products of subsets",
  "x.grp.cosets.index.14": "A missing step in a proof that two indices are finite",
  "grp.foundations.order-divides-group-order": "order divides group order",
  "grp.cosets.cosets-characterised": "cosets characterised",
  "grp.cosets.coset-partitions": "The two coset partitions",
  "grp.cosets.fermat-euler": "fermat euler",
  "grp.cosets.conjugate-subgroup": "Conjugate subgroups",
  "x.grp.cosets.cosets.07.solution": "solution",
  "grp.cosets.false-translates-of-any-subset-partition": "Translates need not partition",
  "grp.cosets.double-coset": "Double coset",
  "grp.order.counting-by-classes": "counting by classes",
  "tech.turn-coset-equality-into-membership": "Turn an equality of cosets into a membership",
  "tech.check-well-definedness": "Check that the definition does not depend on the choice",
  "grp.cosets.coset": "Cosets",
  "grp.cosets.lagrange": "Lagrange’s theorem",
  "grp.actions.transporter-is-coset": "A transporter is a stabiliser coset",
  "x.grp.cosets.index.02": "Four questions on the index in a tower",
  "fld.tower.degree": "degree",
  "grp.cosets.false-converse-of-lagrange": "A subgroup for every divisor",
  "grp.foundations.subgroup": "Subgroups",
  "grp.cosets.index-multiplicative": "The tower law for the index",
  "grp.actions.cauchy": "Cauchy's theorem",
  "grp.cosets.eg-cosets-in-s3": "eg cosets in s3",
  "grp.abelian.converse-of-lagrange": "converse of lagrange",
  "grp.cosets.false-left-coset-is-right-coset": "false left coset is right coset",
  "grp.order.congruence-on-group": "Congruences on a group",
  "x.grp.cosets.cosets.07": "Left and right transversals in $S_3$",
  "grp.order.kernel-of-a-map": "The relation of having the same value",
  "tech.translate-by-an-element": "Translate by an element",
  "grp.actions.orbits-partition": "Orbits cut a set into pieces",
  "x.grp.cosets.cosets.06.solution": "solution",
  "grp.cosets.false-double-coset-size-divides-order": "false double coset size divides order",
  "grp.order.uniform-fibres": "Uniform fibres",
  "grp.actions.eg-linear-equation-as-a-torsor": "The solutions of a linear equation as a torsor",
  "grp.actions.conjugacy-class": "Conjugacy classes",
  "grp.homs.fibres-of-homomorphism": "The fibres are the cosets of the kernel",
  "grp.linear.rank-nullity": "Rank and nullity",
  "grp.cosets.cosets-same-size": "All cosets have the same size",
  "tech.absorb-a-subgroup-element": "Absorbing a subgroup element",
  "grp.order.equivalence-and-partition": "Equivalence relations and partitions",
  "grp.cosets.false-left-transversal-is-right-transversal": "false left transversal is right transversal",
  "grp.cosets.prime-order-cyclic": "prime order cyclic",
  "tech.count-by-fibres": "Count by fibres",
  "tech.partition-and-compare-sizes": "Partition and compare sizes",
  "tech.act-on-cosets": "Act on the cosets of a subgroup",
  "grp.cosets.left-cosets-partition": "Left cosets partition the group",
  "grp.actions.torsor": "Torsors",
  "grp.cosets.coset-equality": "When two cosets are equal"
 }
};
