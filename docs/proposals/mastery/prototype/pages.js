// Six connected level-0 pages. Each must serve a reader who comes from anywhere, so none of them
// refers to the reading except in one line at the end.
//
// Neighbours are sorted by what the link claims:
//   same     equivalent: each follows from the other, here
//   strong / weak   more general, or a special case; what is lost is said
//   next     what rests on it
//   else     the same thing in another setting. `how` says in what sense it is the same:
//            "a case of this", "this is a case of it", "both cases of …", "carried over by …", "only alike"
//   mixup    easily confused, always with something that tells the two apart
const S3H = R`$H = \lbrace e, (1\,2) \rbrace$`;

const PAGES = [
  {
    id: "grp.cosets.coset", nav: "Coset", title: "Coset", kind: "Definition",
    says: R`Let $H$ be a subgroup of a group $G$, and let $g \in G$. The *left coset* of $H$ by $g$ is
$$gH = \lbrace gh : h \in H \rbrace,$$
and the *right coset* is $Hg = \lbrace hg : h \in H \rbrace$. In additive writing both are $g + H$ when $G$ is commutative.`,
    needs: R`You need to know what a *subgroup* is: a subset that contains $e$, contains the product of any two of its elements, and contains the inverse of each.`,
    blocks: [
      { h: "You may have met one already" },
      { say: R`Many familiar sets are cosets under another name.`, why: "A reader who lands here from a search or from another subject knows one of these. Starting from what they know is quicker than starting from the letters." },
      { table: { head: ["What you may call it", "The group $G$", "The subgroup $H$", "The coset"], rows: [
        [R`the numbers that leave remainder $2$ when divided by $5$`, R`$\mathbb{Z}$, $+$`, R`$5\mathbb{Z}$`, R`$2 + 5\mathbb{Z}$`],
        ["a line in the plane that misses the origin", R`$\mathbb{R}^2$, $+$`, "the parallel line through the origin", "$v + H$, for any point $v$ on it"],
        [R`all solutions of $Ax = b$`, R`$\mathbb{R}^n$, $+$`, R`the solutions of $Ax = 0$`, "$x_0 + H$, for any one solution $x_0$"],
        [R`$F(x) + C$`, R`differentiable functions on $\mathbb{R}$, $+$`, "the constants", "$F + H$"],
        ["the permutations that send $4$ to $2$", "$S_4$", "those that leave $4$ alone", "$gH$, for any one of them, $g$"]] } },
      { say: R`In each case one solution and the subgroup give all solutions. In the last one the group is not commutative, and the side matters: $Hg$ is something else, namely the permutations that send to $4$ what $g$ sends to $4$.` },
      { stack: "coset/practice", about: "Find the elements", need: 4, more: ["members", "apart", "members", "apart"],
        why: "Two skills alternate: computing a coset, and not taking it for the three sets that look like it. Mixed, because a learner who sees ten of the first kind stops reading the question." },
      { h: "Why this is the right definition" },
      { keep: "grp.cosets.coset/find-it", q: R`Remainders cut $\mathbb{Z}$ into $n$ pieces: $a$ and $b$ are in one piece when $a - b$ is a multiple of $n$. Suppose you wanted to cut *any* group $G$ like this, with a subgroup $H$ in the place of the multiples of $n$. What would you say in the place of “$a - b$ is a multiple of $n$”?`,
        why: "A definition that arrives finished looks arbitrary. One minute spent on trying to make it lets the learner see the one real choice in it, which is the side." },
      { say: R`There is no subtraction in $G$, but there is an inverse. So say that $a$ and $b$ are alike when $a^{-1}b \in H$, or when $ba^{-1} \in H$. For whole numbers these are the same condition. In general they are not, and here is where the two kinds of coset come from: the $b$ with $a^{-1}b \in H$ are the elements of $aH$, and the $b$ with $ba^{-1} \in H$ are those of $Ha$.

That is how one may find the definition. What makes it the *right* one is that nothing else would do. What do we want from the cut? That it respects the group: if $a$ and $b$ are alike, then so are $ga$ and $gb$, for every $g$.` },
      { claim: "There is no other way", say: R`Let $\sim$ be an equivalence relation on a group $G$ such that $a \sim b$ implies $ga \sim gb$ for all $g$. Then the class of $e$ is a subgroup $H$, and the classes are exactly the left cosets of $H$.`,
        proof: R`Let $H$ be the class of $e$. If $h$ and $k$ are in $H$, multiply $h \sim e$ on the left by $k$: $kh \sim k \sim e$, so $kh \in H$. Multiply $h \sim e$ by $h^{-1}$: $e \sim h^{-1}$, so $h^{-1} \in H$. Hence $H$ is a subgroup. And $b \sim a$ exactly when $a^{-1}b \sim e$, that is, when $b \in aH$.` },
      { say: R`So whoever asks for a cut that multiplication on the left does not disturb is asking for left cosets, whether they know it or not. If multiplication on the right is not to disturb it either, then $H$ has to be [[grp.cosets.normal-subgroup]], and then the pieces themselves can be multiplied ([[grp.order.congruence-on-group]]).` },
      { table: { head: ["What if one had said …", "What one gets"], rows: [
        [R`$a^{-1}b \in S$ for some subset $S$ that is not a subgroup`, "no equivalence relation: at least one of its three properties fails"],
        [R`$b = hak$ with $h, k \in H$`, R`a cut again, into the *double cosets* $HaH$, but the pieces need not have one size`],
        [R`the sets $gHg^{-1}$ in place of $gH$`, R`sets of the right size that all contain $e$, so they overlap`],
        [R`$ba^{-1} \in H$`, "the right cosets: just as good, and one has to choose"]] },
        why: "To see why a definition is right, look at its rivals. Each rival fails, or succeeds, for a reason that can be said in one line." },
      { stack: "coset/rivals", about: "Test the rivals", need: 2, more: ["relation"] },
      { h: "Techniques that use it" },
      { tech: [
        ["tech.absorb-a-subgroup-element", "Absorb an element", R`An element of $H$ that stands next to $H$ disappears: $(ah)H = aH$. Reach for it when a representative has picked up an extra factor. It works only next to $H$: in $haH$ the $h$ stays.`],
        ["tech.check-well-definedness", "Check that the name does not matter", R`A coset has as many names as elements. Whenever something is defined by a formula in $g$ for the coset $gH$, ask whether another name gives the same result.`]] },
      { h: "Its neighbours" },
      { near: {
        same: [[null, R`A non-empty set $S$ such that $ab^{-1}c \in S$ for all $a, b, c \in S$`, R`This describes cosets without naming any subgroup. The subgroup can be found again as $s^{-1}S$, for any $s$ in $S$.`, "grp.cosets.cosets-characterised"]],
        weak: [["grp.foundations.subgroup", "A subgroup", R`is a coset that contains $e$.`]],
        strong: [["grp.actions.orbits-partition", "An orbit", R`A coset $gH$ is the orbit of $g$ when $H$ moves $G$ by multiplying on the right. In a general orbit the points need not correspond one to one to the elements of the group that moves them.`]],
        else: [
          ["grp.actions.eg-linear-equation-as-a-torsor", "The solutions of a linear equation", "a case of this", R`Take vectors under addition. What is lost in this translation is scaling: a coset is moved by adding, and nothing is said about multiples.`],
          ["grp.homs.fibres-of-homomorphism", "A fibre of a homomorphism", "a case of this", R`It is a coset of the kernel. The converse fails: a coset of a subgroup that is not normal is not a fibre of any homomorphism, for in a homomorphism left and right cosets of the kernel agree.`],
          ["grp.actions.torsor", "A torsor", "carried over by a choice of one point", R`A set that a group moves about, with exactly one element of the group carrying any point to any other. Every coset is one, and every torsor becomes a copy of its group as soon as one point is chosen to be $e$.`]],
        mixup: [
          ["grp.cosets.false-left-coset-is-right-coset", R`$Hg$`, R`In $S_3$ with ${S3H} and $g = (1\,3)$: $gH = \lbrace (1\,3), (1\,2\,3) \rbrace$ and $Hg = \lbrace (1\,3), (1\,3\,2) \rbrace$.`],
          ["grp.cosets.conjugate-subgroup", R`$gHg^{-1}$`, R`is always a subgroup. With the same $g$ and $H$ it is $\lbrace e, (2\,3) \rbrace$.`],
          ["grp.actions.conjugacy-class", "A conjugacy class", R`collects $ghg^{-1}$ for one $h$ and all $g$; a coset collects $gh$ for one $g$ and all $h$. The class of $(1\,2)$ in $S_3$ has three elements, and $3$ is not the size of any coset of this $H$.`]] } },
      { h: "Problems" },
      { problem: { id: "grp.cosets.coset/left-is-right", title: "Every left coset is a right coset", q: R`Of another subgroup, perhaps. Let $H \le G$ and $g \in G$. Find a subgroup $K$ with $gH = Kg$, and show that there is only one.`,
        hints: [R`Write $gh$ as something times $g$.`, R`If $gH = Kg$, what is $gHg^{-1}$?`],
        sol: R`$gh = (ghg^{-1})g$, so $gH = (gHg^{-1})g$, and $K = gHg^{-1}$ is a subgroup. If also $gH = K'g$, multiply on the right by $g^{-1}$: $K' = gHg^{-1}$.` } },
      { problem: "x.grp.cosets.cosets.07" },
    ],
  },
  {
    id: "grp.cosets.cosets-same-size", nav: "Same size", title: "All cosets have the same size", kind: "Proposition",
    says: R`Let $H$ be a subgroup of a group $G$, and let $g \in G$. The map $h \mapsto gh$ is a bijection from $H$ to $gH$, and $h \mapsto hg$ is a bijection from $H$ to $Hg$. So when $H$ is finite,
$$|gH| = |Hg| = |H| .$$`,
    needs: R`The *coset* $gH$ is the set of all $gh$ with $h \in H$.`,
    blocks: [
      { h: "The proof, and what it does not use" },
      { say: R`Multiplying by $g$ is undone by multiplying by $g^{-1}$ on the same side: $g^{-1}(gh) = h$. So no two elements of $H$ go to the same place, and by definition every element of $gH$ is reached.

Look for the place where $H$ had to be a subgroup. There is none. For *any* subset $S$ the translates $gS$ have the size of $S$. What this proves is therefore less than it seems: it says nothing about whether the translates overlap.`,
        why: "The page is short because the fact is short. What deserves the learner's time is the hypothesis that is never used, and it is the only thing asked about at length." },
      { stack: "size/moves", about: "Move one coset onto another", need: 3, first: [
        { form: "choice", q: R`Which map carries $Ha$ onto $Hb$, whatever $G$, $H$, $a$ and $b$ are?`, options: [R`$x \mapsto ba^{-1}x$`, R`$x \mapsto xa^{-1}b$`, R`$x \mapsto xba^{-1}$`], key: 1,
          notes: [R`This carries $aH$ onto $bH$: it is for left cosets.`, "", R`It sends $ha$ to $haba^{-1}$. The $a$ does not cancel.`], why: R`$(ha)a^{-1}b = hb$.` },
        { form: "choice", many: true, q: R`Let $S$ be a subset with $5$ elements of a group with $20$. Which are certain?`, options: ["Each translate $gS$ has $5$ elements.", "There are $4$ different translates.", "Every element of the group is in some translate.", "Two different translates have no element in common."], key: [0, 2],
          why: R`Sizes and covering hold for any non-empty subset. In $\mathbb{Z}/20$ the set $\lbrace 0, 1, 2, 3, 4 \rbrace$ has $20$ different translates, and $S$ and $1 + S$ share four elements.` },
        { form: "choice", q: R`$2\mathbb{Z}$ is a proper subgroup of $\mathbb{Z}$. What does the proposition say about the sizes of $2\mathbb{Z}$ and $1 + 2\mathbb{Z}$?`, options: ["Nothing, because they are infinite.", "There is a bijection between them.", "Each has half as many elements as $\\mathbb{Z}$."], key: 1,
          notes: ["The bijection does not ask for finiteness. Only the equation of numbers does.", "", R`There is even a bijection between $2\mathbb{Z}$ and all of $\mathbb{Z}$, so “half” has no meaning for sizes here.`], why: R`$h \mapsto 1 + h$ is one.` }] },
      { h: "The technique" },
      { tech: [["tech.translate-by-an-element", "Compare by a move that can be undone", R`To show that two sets have the same size, look for a move from one to the other that can be taken back. Nothing has to be counted, so it works for infinite sets too. The same thought shows that all fibres of a homomorphism are alike, and that every orbit of $G$ by left multiplication is a copy of $G$.`]] },
      { h: "Its neighbours" },
      { near: {
        strong: [[null, R`$|gS| = |S|$ for every subset $S$`, "The same proof gives this. The proposition is the case that is used most."]],
        next: [["grp.cosets.lagrange", "Lagrange’s theorem", R`needs this and also that cosets do not overlap. Neither half is enough alone.`]],
        else: [
          ["grp.homs.fibres-of-homomorphism", "The fibres of a homomorphism have one size", "a case of this", "They are the cosets of the kernel."],
          [null, "Parallel lines look alike", "a case of this", R`In $\mathbb{R}^n$ the move is a translation, which also keeps lengths and angles. In a general group nothing is kept but the number of elements.`]],
        mixup: [
          ["grp.cosets.conjugate-subgroup", R`$gHg^{-1}$ also has the size of $H$`, R`for the same reason, used twice. But the $gHg^{-1}$ all contain $e$ and do not cut $G$.`],
          ["grp.cosets.double-coset", "Double cosets", R`$HgH$ need not all have one size. In $S_3$ with ${S3H} they have $2$ and $4$ elements.`]] } },
      { h: "A problem" },
      { problem: { id: "grp.cosets.cosets-same-size/fixed-set", title: "A set that is carried onto itself", q: R`Let $S$ be a finite non-empty subset of a group, not necessarily a subgroup, and suppose that $gS = S$ for some $g$. Show that $g$ has finite order, and that this order divides $|S|$.`,
        hints: [R`If $gS = S$, what is $g^2S$?`, R`Take $s \in S$ and look at the set of all $g^is$.`],
        sol: R`For $s \in S$ all the $g^is$ with $i \ge 0$ are in $S$. Since $S$ is finite, $g^is = g^js$ for some $i < j$, so $g^{j-i} = e$ and $g$ has a finite order $d$. Let $C = \lbrace e, g, \dots, g^{d-1} \rbrace$. With $s$, the whole right coset $Cs$ is in $S$. So $S$ is a union of right cosets of $C$. They do not overlap, and each has $d$ elements. Hence $d$ divides $|S|$.` } },
    ],
  },
  {
    id: "grp.cosets.coset-equality", nav: "When equal", title: "When two cosets are equal", kind: "Proposition",
    says: R`Let $H$ be a subgroup of a group $G$, and let $a, b \in G$. The following say the same:
$$aH = bH, \qquad b \in aH, \qquad a^{-1}b \in H .$$
For right cosets the test is $ab^{-1} \in H$.`,
    needs: R`The *coset* $aH$ is the set of all $ah$ with $h \in H$, where $H$ is a subgroup: it contains $e$, products and inverses.`,
    blocks: [
      { h: "In use" },
      { say: R`Two sets, perhaps infinite, are compared by computing one element. In $S_3$ let ${S3H}. Are $(1\,3)H$ and $(1\,2\,3)H$ the same? Compute $(1\,3)^{-1}(1\,2\,3) = (1\,2)$. It is in $H$, so they are. In $\mathbb{Z}$ with $H = 7\mathbb{Z}$, the test $-a + b \in 7\mathbb{Z}$ says that $a$ and $b$ leave the same remainder.

On which side does the inverse go? There is nothing to remember. To undo $aH$, multiply it on the left by $a^{-1}$: from $aH = bH$ comes $H = a^{-1}bH$. For $Ha = Hb$ one has to work from the right.` },
      { stack: "equality/test", about: "One product decides", need: 5, more: ["same"], why: "This is a tool, so it has to be quick. The groups change, and the elements are not listed as cosets." },
      { say: R`The test also tells you what a coset is made of. Turn “$a^{-1}b \in H$” into words about $a$ and $b$ separately, and you have found what the elements of one coset share.` },
      { stack: "equality/share", about: "What do they share?", need: 4, first: SHARE },
      { h: "Why it is true" },
      { say: R`If $aH = bH$, then $b = be$ is in $bH$, so it is in $aH$. This uses only that $e \in H$.

If $b \in aH$, say $b = ah$, then $a^{-1}b = h \in H$.

If $h = a^{-1}b$ is in $H$, then $b = ah$ and $bH = a(hH)$. Now $hH = H$: products stay in $H$, and each $k \in H$ is $h(h^{-1}k)$. So $bH = aH$. Here all of “subgroup” is used, products for one half and inverses for the other.` },
      { stack: "equality/fault", about: "Find the line that fails", need: 2, first: [
        { form: "fault", q: R`Someone claims: *if $aH = bH$, then $a = b$.* Which is the first line that does not follow?`, lines: [R`Let $h \in H$. Then $ah \in aH = bH$.`, R`So $ah = bh'$ for some $h' \in H$.`, R`Since $h$ was any element of $H$, we may take $h' = h$.`, R`Then $ah = bh$, and cancelling $h$ gives $a = b$.`], key: 2,
          why: R`$h'$ depends on $h$, and we do not get to choose it. Equal sets need not match element by element under the same name.` },
        { form: "fault", q: R`Someone claims: *if $aH = bH$, then $a^{-1}H = b^{-1}H$.* Which is the first line that does not follow?`, lines: [R`Since $aH = bH$, we have $a^{-1}b \in H$.`, R`The inverse is in $H$ too: $b^{-1}a \in H$.`, R`This is the test for $a^{-1}H$ and $b^{-1}H$.`, R`So $a^{-1}H = b^{-1}H$.`], key: 2,
          why: R`The test for $a^{-1}H = b^{-1}H$ is $(a^{-1})^{-1}b^{-1} = ab^{-1} \in H$. What was shown gives $Ha^{-1} = Hb^{-1}$ instead: taking inverses turns left cosets into right ones.` }] },
      { h: "Techniques" },
      { tech: [
        ["tech.turn-coset-equality-into-membership", "Turn an equation between sets into a membership", R`Reach for it whenever $aH = bH$ occurs in a hypothesis or in a goal. As a hypothesis it gives you an element of $H$ to work with. As a goal it leaves you one product to compute.`],
        ["tech.check-well-definedness", "Check that a rule on cosets is a rule", R`If a map is given by $gH \mapsto f(g)$, suppose $a^{-1}b \in H$ and show $f(a) = f(b)$. The test is how the supposition enters.`]] },
      { stack: "equality/welldefined", about: "Is it a rule?", need: 2, first: [
        { form: "choice", many: true, q: R`Let $H \le G$. Which of these depend only on the coset $gH$, for every $G$ and $H$?`, options: [R`$gH \mapsto Hg^{-1}$`, R`$gH \mapsto Hg$`, R`$gH \mapsto gHg^{-1}$`, R`$gH \mapsto g^2H$`], key: [0, 2],
          why: R`Put $b = ah$. Then $Hb^{-1} = Hh^{-1}a^{-1} = Ha^{-1}$, and $bHb^{-1} = a(hHh^{-1})a^{-1} = aHa^{-1}$. But $Hb = Hah$ and $b^2H = ahaH$ have an $h$ in the middle, where nothing absorbs it. In $S_3$ with ${S3H} both of these fail.` },
        { form: "choice", q: R`On $\mathbb{Z}/6$, whose elements are the cosets $a + 6\mathbb{Z}$, which rule makes sense?`, options: [R`$a + 6\mathbb{Z} \mapsto a + 4\mathbb{Z}$`, R`$a + 6\mathbb{Z} \mapsto a + 3\mathbb{Z}$`, R`$a + 6\mathbb{Z} \mapsto a + 12\mathbb{Z}$`], key: 1,
          notes: [R`$0$ and $6$ name the same coset, and $6 \notin 4\mathbb{Z}$.`, "", R`$0$ and $6$ name the same coset, and $6 \notin 12\mathbb{Z}$.`], why: R`A difference in $6\mathbb{Z}$ has to be in the new subgroup, and $6\mathbb{Z} \subseteq 3\mathbb{Z}$.` }] },
      { h: "Its neighbours" },
      { near: {
        same: [["grp.cosets.left-cosets-partition", "Different left cosets do not meet", R`Each follows quickly from the other: if $b \in aH$, then $b$ is in $aH$ and in $bH$, and cosets that meet are equal.`]],
        strong: [["grp.order.kernel-of-a-map", R`For any map $f$: $a$ and $b$ are in one fibre exactly when $f(a) = f(b)$`, R`This is true by definition. The proposition is the work of recognising the fibres of $g \mapsto gH$.`]],
        else: [
          ["grp.homs.fibres-of-homomorphism", R`$f(a) = f(b)$ exactly when $a^{-1}b \in \ker f$`, "a case of this", R`for a homomorphism $f$, with $H = \ker f$.`],
          ["grp.actions.transporter-is-coset", R`$a \cdot x = b \cdot x$ exactly when $a^{-1}b$ leaves $x$ alone`, "a case of this", R`for a group moving a set, with $H$ the stabiliser of $x$. And the proposition is a case of it in turn: let $G$ move its cosets and take $x = H$. So the two say the same in two languages.`],
          [null, R`Two solutions of $Ax = b$ differ by a solution of $Ax = 0$`, "a case of this", "for vectors under addition."]],
        mixup: [
          [null, R`$ab^{-1} \in H$`, R`tests $Ha = Hb$. In $S_3$ with ${S3H}, $a = (1\,3)$, $b = (1\,2\,3)$: $a^{-1}b = (1\,2)$ is in $H$, and $ab^{-1} = (2\,3)$ is not.`],
          [null, R`$ab \in H$`, R`has no meaning for cosets of $a$ and $b$. It says $a^{-1}H = bH$.`]] } },
      { h: "Problems" },
      { problem: "x.grp.cosets.cosets.03" },
      { problem: "x.grp.cosets.index.14" },
    ],
  },
  {
    id: "grp.cosets.left-cosets-partition", nav: "Partition", title: "The left cosets partition the group", kind: "Proposition",
    says: R`Let $H$ be a subgroup of a group $G$. Every element of $G$ lies in exactly one left coset of $H$. So two left cosets are equal or have no element in common.`,
    needs: R`The *left coset* $gH$ is the set of all $gh$ with $h \in H$. A *partition* of a set is a cut into non-empty pieces such that each element is in exactly one.`,
    blocks: [
      { h: "What it says and what it does not" },
      { say: R`In $S_3$ let ${S3H}. The six products $gH$ are only three sets, $\lbrace e, (1\,2) \rbrace$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$, and they use up the group.

It speaks of the *different* cosets. The $gH$, one for each $g$, overlap all the time, because many of them are the same set. And it does not say that the pieces are equal in size. That is true as well, and it is [[grp.cosets.cosets-same-size]].` },
      { stack: "partition/which", about: "Is it a partition?", need: 4, first: [
        { form: "choice", short: true, q: R`$G$ is a group and $H$ a subgroup, neither equal to $G$ nor to $\lbrace e \rbrace$. Do the different subgroups $gHg^{-1}$ partition $G$?`, options: YES, key: 1, why: R`They all contain $e$. If $H$ is normal there is only one of them, and it is not all of $G$.` },
        { form: "choice", short: true, q: R`Do the sets $\lbrace gxg^{-1} : g \in G \rbrace$, one for each $x$, partition $G$, when repeated sets are counted once?`, options: YES, key: 0, why: R`They are the classes of the relation “$y = gxg^{-1}$ for some $g$”, which is an equivalence relation. The pieces, the conjugacy classes, usually have different sizes.` },
        { form: "choice", short: true, q: R`In $\mathbb{Z}$, do the translates of $\lbrace 0, 1 \rbrace$ partition $\mathbb{Z}$?`, options: YES, key: 1, why: R`$\lbrace 0, 1 \rbrace$ and $\lbrace 1, 2 \rbrace$ overlap and are different. Every second one of them would do, but then one has chosen.` },
        { form: "choice", short: true, q: R`In $\mathbb{Z}$, do the translates of the set of odd integers partition $\mathbb{Z}$?`, options: YES, key: 0, why: R`There are two: the odd and the even integers. The odd integers are not a subgroup, but they are a coset of one, and their translates are the cosets of the even integers.` },
        { form: "choice", short: true, q: R`${S3H} in $S_3$. Take all left cosets and all right cosets together, repeated sets counted once. Is this a partition of $S_3$?`, options: YES, key: 1, why: R`$(1\,3)H = \lbrace (1\,3), (1\,2\,3) \rbrace$ and $H(1\,3) = \lbrace (1\,3), (1\,3\,2) \rbrace$ overlap and are different. Each family is a partition by itself.` }],
        why: "Examples of partitions alone would not show the learner what the word excludes. Three of the five are near misses." },
      { h: "Three proofs" },
      { proofs: [
        ["By a relation", R`Say $a \sim b$ when $a^{-1}b \in H$. Then $a \sim a$ because $e \in H$; $a \sim b$ gives $b \sim a$ because $(a^{-1}b)^{-1} = b^{-1}a$; and $a \sim b$, $b \sim c$ give $a \sim c$ because $(a^{-1}b)(b^{-1}c) = a^{-1}c$. The class of $a$ is $aH$, and the classes of an equivalence relation partition the set.`],
        ["By an overlap", R`Each $g$ is in $gH$. If $aH$ and $bH$ share an element, then $ah = bk$ with $h, k \in H$, so $a = bkh^{-1}$ and $aH = b(kh^{-1})H = bH$.`],
        ["By an action", R`Let $H$ move the set $G$: the element $h$ sends $g$ to $gh^{-1}$. The orbit of $g$ is $gH$, and the orbits of any action partition the set that is moved.`]] },
      { table: { head: ["", "Relation", "Overlap", "Action"], rows: [
        ["Shows which part of “subgroup” does what", "yes: $e$, inverses and products give one property each", R`no: all is in $kh^{-1} \in H$`, "no: it is hidden in “action”"],
        ["What has to be known before", "equivalence relations", "nothing", "actions and orbits"],
        ["What else the same proof gives", R`what breaks when one condition is dropped`, "the criterion for equal cosets", "every partition into orbits: conjugacy classes, double cosets"],
        ["When to prefer it", "to understand", "to be quick", "to go further"]] } },
      { say: R`Are they three ideas? Take $kh^{-1}$ from the second proof and look for it in the others. In the first it is symmetry and transitivity done in one step. In the third it is the fact that one can go back from any point of an orbit. All three rest on this: going from one element of a coset to another is a step in $H$, and steps in $H$ can be reversed and combined.`,
        why: "The comparison is only useful if it ends in a judgement. The learner is told where to look, and what is found: one idea in three forms." },
      { write: "grp.cosets.left-cosets-partition/which-proof", size: "short", title: "Which proof carries over?",
        q: R`Let $H$ and $K$ be subgroups of $G$. The double cosets are the sets $HgK = \lbrace hgk \rbrace$. Which of the three proofs shows with the fewest changes that they partition $G$? Say what has to be changed.`,
        hints: [R`In the third proof, which group moves $G$, and how?`],
        model: R`The proof by an action: let the pairs $(h, k)$ in $H \times K$ move $G$ by $g \mapsto hgk^{-1}$. The orbit of $g$ is $HgK$, and nothing else changes. The relation “$b = hak$ for some $h$ and $k$” works as well, but its three properties have to be checked again.`,
        points: ["It names a group and says how it moves $G$, or gives a relation and checks it.", "It checks that the orbit, or the class, of $g$ is $HgK$."],
        mistakes: [R`Uses $a^{-1}b \in HK$. This is not the condition for double cosets, and $HK$ need not be a subgroup.`] },
      { h: "Techniques" },
      { tech: [
        ["tech.partition-and-compare-sizes", "Cut, then compare", "To count a set, cut it into pieces that you can compare with each other. The proposition supplies the cut."],
        [null, "Find the relation behind a cut, or the map", R`To prove that some sets are a partition, it is seldom best to check “no overlap” directly. Look for an equivalence relation whose classes they are, or a map whose fibres they are. Then what is left is to recognise the pieces.`]] },
      { h: "Its neighbours" },
      { near: {
        same: [["grp.cosets.coset-equality", R`$aH = bH$ exactly when $b \in aH$`, "Each follows from the other in a line."]],
        strong: [
          [null, R`If $S$ contains $e$, its different left translates never overlap *exactly* when $S$ is a subgroup`, R`The proposition is one direction. For the other: if $s \in S$, then $s^{-1}S$ and $S$ both contain $e$, so $s^{-1}S = S$.`],
          ["grp.actions.orbits-partition", "The orbits of an action partition the set", "The proposition is the case of $H$ moving $G$ by multiplication."],
          ["grp.order.equivalence-and-partition", "The classes of an equivalence relation partition the set", "This is more general and knows nothing of groups."]],
        next: [["grp.cosets.lagrange", "Lagrange’s theorem", "adds that the pieces have one size, and counts."]],
        else: [
          [null, "Parallel lines fill the plane", "a case of this", "Take a line through the origin in the plane under addition."],
          ["grp.order.kernel-of-a-map", "The fibres of any map partition its domain", "this is a case of it", R`with the map $g \mapsto gH$. And every partition comes from a map in this way: send each element to its piece.`]],
        mixup: [
          ["grp.cosets.false-translates-of-any-subset-partition", "The translates of any subset", R`all have one size and cover the group, and yet may overlap: $\lbrace 0, 1, 2 \rbrace$ in $\mathbb{Z}/4$.`],
          ["grp.cosets.double-coset", "Double cosets", "partition the group too, into pieces that may have different sizes."]] } },
      { h: "A problem" },
      { problem: { id: "grp.cosets.left-cosets-partition/two-cuts", title: "Two cuts at once", q: R`Let $H$ and $K$ be subgroups of $G$. Cut $G$ into the left cosets of $H$, and also into the left cosets of $K$. Show that where a piece of the first cut meets a piece of the second, they meet in a left coset of $H \cap K$. What does this say in $\mathbb{Z}$, with $H = 4\mathbb{Z}$ and $K = 6\mathbb{Z}$?`,
        hints: [R`If $x$ is in both, rename both cosets.`],
        sol: R`Let $x \in aH \cap bK$. Then $aH = xH$ and $bK = xK$, and $xH \cap xK = x(H \cap K)$, because $xh = xk$ gives $h = k$.

In $\mathbb{Z}$: numbers with a given remainder modulo $4$ and a given remainder modulo $6$ either do not exist, or form one class modulo $12$, since $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$. They exist exactly when the two remainders are both even or both odd.` } },
    ],
  },
  {
    id: "grp.order.uniform-fibres", nav: "Uniform fibres", title: "Counting by uniform fibres", kind: "Proposition",
    says: R`Let $f : X \to Y$ be a map from a finite set. The *fibre* over $y$ is the set of $x$ with $f(x) = y$. If every fibre that is not empty has $m$ elements, then
$$|X| = m \cdot |f(X)| .$$`,
    needs: "Only the idea of a map between sets. No group is needed.",
    blocks: [
      { h: "In one case" },
      { say: R`How many ways are there to seat four people at a round table, if only the order around the table matters? There are $4! = 24$ ways to put them on four numbered chairs. Send each to what one sees without the numbers. Turning everyone by one chair changes nothing in what is seen, so each arrangement comes from exactly $4$ of the $24$. Hence there are $24/4 = 6$.

Here the rule was used from right to left. $X$ was easy to count, $f(X)$ was wanted, and $m$ was the number of times that each thing had been counted.`,
        why: "A reader may come here from combinatorics and know no group. The example has to work without one." },
      { stack: "fibres/practice", about: "Count and check", need: 4, more: ["missed", "uniform"], why: "Half of the exercises have fibres of different sizes. If all of them were uniform, the learner would stop checking the only hypothesis there is." },
      { h: "Why each word is there" },
      { table: { head: ["Leave out …", "and this happens"], rows: [
        [R`“that is not empty”`, R`The rule would hardly ever apply: a map that is not onto has empty fibres.`],
        [R`$f(X)$, and write $Y$`, R`False: the map from $\lbrace 1, 2 \rbrace$ to $\lbrace 1, 2, 3 \rbrace$ with $f(x) = x$ has $m = 1$, and $2 \ne 1 \cdot 3$.`],
        [R`“has $m$ elements”, the same $m$ for all`, R`Only a sum is left: $|X|$ is the sum of the sizes of the fibres. This always holds.`],
        [R`“finite”`, R`The equation loses its meaning, but this survives: if every non-empty fibre is in bijection with one set $F$, choose a bijection for each, and $X$ is in bijection with $f(X) \times F$.`]] } },
      { h: "The proof, and how one would find it" },
      { say: R`Each $x$ is in one fibre, the one over $f(x)$. So $|X|$ is the sum of the sizes of the non-empty fibres. There are $|f(X)|$ of them, and each contributes $m$.

It is hardly a theorem. The skill lies elsewhere: in finding the map, and in proving that its fibres are alike. In practice the second part nearly always goes in the same way. One finds something that moves each fibre onto any other, or something that moves about inside a single fibre and reaches each of its points exactly once.` },
      { tech: [["tech.count-by-fibres", "Count by fibres", R`Reach for it when a set is hard to count and an easier one maps onto it; when a formula is a quotient; or when you hear yourself say “but then each is counted several times”. Then ask three questions. What is the map? What is one fibre? Why are the others like it?`]] },
      { h: "Where it is at work" },
      { say: R`These are not similar theorems. They are this one proposition, with different maps.` },
      { table: { head: ["Statement", "Map", "Fibre", "$m$"], rows: [
        ["[[grp.cosets.lagrange]]", R`$G \to G/H$, $g \mapsto gH$`, "a coset of $H$", "$|H|$"],
        ["[[grp.actions.orbit-stabiliser-finite-count]]", R`$G \to X$, $g \mapsto g \cdot x$`, "a coset of the stabiliser of $x$", "$|G_x|$"],
        ["the image of a homomorphism", R`$f : G \to K$`, "a coset of the kernel", R`$|\ker f|$`],
        ["[[grp.cosets.product-formula]]", R`$H \times K \to G$, $(h, k) \mapsto hk$`, R`a copy of $H \cap K$`, R`$|H \cap K|$`],
        ["subsets with $k$ elements", R`orderings of $n$ things $\to$ the set of the first $k$`, "the orderings that begin with these $k$", "$k!\\,(n-k)!$"]] } },
      { write: "grp.order.uniform-fibres/choose", size: "short", title: "Find the map",
        q: R`How many ways are there to split six people into three pairs, when the pairs have no names? Give the map, one fibre, and the answer.`,
        hints: ["Start from the orderings of the six people.", "Pair the first with the second, the third with the fourth, the fifth with the sixth. Which orderings give the same split?"],
        model: R`Send each of the $6! = 720$ orderings to the split $\lbrace$first two, next two, last two$\rbrace$. Two orderings give the same split when they differ by exchanging people within pairs, in $2^3 = 8$ ways, and by reordering the three pairs, in $3! = 6$ ways. So every fibre has $48$ elements, and there are $720/48 = 15$ splits.`,
        points: ["It names the set that is counted first, and the map.", R`It explains why a fibre has $48$ elements, with both reasons.`, "It says that every split is reached."], mistakes: [R`Divides only by $2^3$, or only by $3!$.`],
        why: "The choice of map is the whole difficulty, so this is the question to answer in words." },
      { h: "Its neighbours" },
      { near: {
        same: [["grp.order.counting-by-classes", "Counting by classes of one size", R`An equivalence relation in the place of the map. Pass from one to the other by “$x \sim x'$ when $f(x) = f(x')$”.`]],
        strong: [[null, R`$|X| = \sum_y |f^{-1}(y)|$ for every map`, "It asks for nothing and says less that is useful: the sizes still have to be found one by one."],
          ["grp.order.uniform-fibres", R`The bijection $X \to f(X) \times F$`, "holds for infinite sets too, once a bijection to $F$ is given for each fibre."]],
        weak: [[null, "A bijection preserves the number of elements", R`This is the case $m = 1$, with $f$ onto.`]],
        else: [
          ["grp.linear.rank-nullity", R`$\dim V = \dim \ker f + \dim f(V)$ for a linear map`, "carried over by counting vectors, over a finite field", R`If the field has $q$ elements, a space of dimension $d$ has $q^d$ vectors. The product of numbers becomes a sum of exponents. Over an infinite field there is nothing to count, and the theorem needs a proof of its own.`],
          [null, "A covering space with $n$ sheets", "only alike", R`Every fibre has $n$ points, and for finitely many points it is this proposition. In general nothing is counted: what is multiplied by $n$ is another number, the Euler characteristic, where it is defined.`]],
        mixup: [
          [null, "“$f$ is a homomorphism”", R`is a sufficient reason for equal fibres, not a necessary one. The map $(h, k) \mapsto hk$ is usually no homomorphism, and its fibres are equal.`],
          ["comb.ramsey.pigeonhole", "The pigeonhole principle", R`From $|X| > m\,|Y|$ it concludes that *some* fibre has more than $m$ elements. Here *all* fibres are known, and the sizes of the sets are concluded.`]] } },
      { h: "A problem" },
      { problem: { id: "grp.order.uniform-fibres/necklaces", title: "A quotient that counts nothing", q: R`A necklace has four beads, each black or white, and may be turned but not flipped. There are $2^4 = 16$ strings of four beads, and four turns. Why is the number of necklaces not $16/4$? How many are there, and what should be done in place of dividing by $4$?`,
        hints: ["List the strings that come from the necklace with all beads black, and from the one in which the colours alternate."],
        sol: R`The fibres of the map from strings to necklaces are not alike. The two necklaces of one colour come from $1$ string each, the alternating one comes from $2$, and the other three come from $4$ each: $1 + 1 + 2 + 4 + 4 + 4 = 16$. So there are $6$ necklaces, and $16/4 = 4$ counts nothing.

A string with a symmetry of its own is met more than once when one runs through the four turns. Give each string the weight $1$ over the size of its fibre. Then every necklace has total weight $1$. Since the number of turns that leave a string alone is $4$ divided by the size of its fibre, the sum of weights becomes an average: a quarter of the total number of strings left alone by each of the four turns, $\tfrac14(16 + 2 + 4 + 2) = 6$.` } },
    ],
  },
  {
    id: "grp.cosets.lagrange", nav: "Lagrange", title: "Lagrange’s theorem", kind: "Theorem",
    says: R`Let $H$ be a subgroup of a finite group $G$, and let $[G:H]$ be the number of left cosets of $H$. Then
$$|G| = [G:H] \cdot |H| .$$
In particular $|H|$ divides $|G|$.`,
    needs: R`A *left coset* of $H$ is a set $gH = \lbrace gh : h \in H \rbrace$. $|G|$ is the number of elements of $G$.`,
    blocks: [
      { h: "What it does" },
      { say: R`It turns a question about multiplication into a question about divisors. A group with $15$ elements can only have subgroups with $1$, $3$, $5$ or $15$. Three consequences are used all the time:

- the order of an element divides the order of the group, since its powers form a subgroup;
- hence $g^{|G|} = e$ for every $g$, and for the numbers prime to $n$, multiplied modulo $n$, this is the theorem of Fermat and Euler ([[grp.cosets.fermat-euler]]);
- if $|G|$ is a prime, then $G$ consists of the powers of any $g \ne e$ ([[grp.cosets.prime-order-cyclic]]).`,
        why: "Most readers come to this page to use the theorem, so its use comes first and its proof second." },
      { stack: "lagrange/use", about: "What orders are left?", need: 4, more: ["squeeze"] },
      { stack: "lagrange/limits", about: "What it does not say", need: 4, first: [
        { form: "choice", q: R`$G$ has $12$ elements. What does the theorem say about subgroups with $6$ elements?`, options: ["There is one.", "There is at most one.", "If there is one, it has two cosets.", "There is none."], key: 2,
          notes: [R`Not in $A_4$, which has $12$ elements.`, R`The theorem does not count subgroups. The group of symmetries of a regular hexagon has $12$ elements and three subgroups with $6$.`, "", R`$\mathbb{Z}/12$ has one.`], why: "The theorem starts from a subgroup. It never produces one." },
        { form: "choice", q: R`$H$ and $K$ are subgroups of a finite group $G$. Must $|HK|$ divide $|G|$, where $HK = \lbrace hk \rbrace$?`, options: ["Yes, by Lagrange’s theorem", "No"], key: 1,
          why: R`$HK$ need not be a subgroup. In $S_3$ take $H = \lbrace e, (1\,2) \rbrace$ and $K = \lbrace e, (1\,3) \rbrace$. Then $HK$ has $4$ elements, and $4$ does not divide $6$. What $|HK|$ is a multiple of is $|H|$ and $|K|$.` },
        { form: "choice", q: R`$S$ is a subset of $G$ containing $e$, and $|S|$ divides $|G|$. Is $S$ a subgroup?`, options: ["Yes", "Not necessarily"], key: 1, why: R`$\lbrace 0, 1 \rbrace$ in $\mathbb{Z}/4$. Divisibility is a necessary condition only.` },
        { form: "make", q: R`Find an element $g$ of $S_4$ with $g^6 \ne e$, and so see that $g^m = e$ for all $g$ is not promised by every divisor $m$ of $|G|$.`, make: "power6", why: R`Any cycle of length $4$ will do: its order $4$ does not divide $6$. Lagrange promises $g^{24} = e$, and here even $g^{12} = e$ holds for all $g$.` }],
        why: "The theorem is so convenient that it is quoted for things it does not say. These four are the ones that turn up in written work." },
      { h: "Three proofs" },
      { proofs: [
        ["By equal pieces", R`The left cosets of $H$ partition $G$, and $h \mapsto gh$ is a bijection from $H$ to $gH$. So $G$ is cut into $[G:H]$ pieces with $|H|$ elements each.`],
        ["By moving the cosets", R`$G$ moves its cosets: $g$ sends $xH$ to $gxH$. The orbit of $H$ is the set of all cosets, and the elements that leave $H$ where it is are those of $H$. The orbit–stabiliser formula says $|G| = |\text{orbit}| \cdot |\text{stabiliser}| = [G:H] \cdot |H|$.`],
        ["By moving the elements", R`$H$ moves the set $G$: $h$ sends $g$ to $hg$. If $hg = g$ then $h = e$, so each orbit has $|H|$ elements. The orbits are the right cosets $Hg$. Inversion pairs $gH$ with $Hg^{-1}$, so there are $[G:H]$ of these.`]] },
      { table: { head: ["", "Equal pieces", "Moving the cosets", "Moving the elements"], rows: [
        ["Which map has these pieces as fibres?", R`$g \mapsto gH$`, R`$g \mapsto g \cdot H = gH$, the same one`, R`$g \mapsto Hg$`],
        ["Why are the pieces alike?", R`$x \mapsto ba^{-1}x$ carries $aH$ to $bH$`, "each is a coset of the stabiliser, so for the same reason", R`$H$ reaches each point of a piece exactly once`],
        ["What must be known", "cosets", "the orbit–stabiliser formula", "orbits, and that inversion exchanges the two sides"],
        ["What it becomes when one lets go of $H \\le G$", R`$G$ is in bijection with $T \times H$, for infinite $G$ too`, "a formula for the size of every orbit", R`if a finite group moves a finite set and only $e$ leaves any point where it is, then the order of the group divides the size of the set`]] } },
      { say: R`The first two are one proof. The second gives the map $g \mapsto gH$ a new name, and then uses a formula whose proof counts its fibres. Before one quotes that formula here, one has to ask how it was proved: many books prove it *from* Lagrange’s theorem, and then the argument runs in a circle.

The third is different. The subgroup is on the moving side, and $G$ is only a set that is moved. This is why it is the one that goes further.`, why: "“Compare the proofs” is empty unless something is at stake. Here two things are: a possible circle, and which proof to take along to the next problem." },
      { stack: "lagrange/carry", about: "Which proof would you take along?", need: 3, first: [
        { form: "choice", q: R`A group with $7$ elements moves a finite set, and no element except $e$ leaves any point where it is. Show that the number of points is a multiple of $7$.`, options: ["Equal pieces", "Moving the cosets", "Moving the elements"], key: 2, why: R`There is no larger group here of which the seven elements are a subgroup. The set is cut into orbits, and each has $7$ points: the third proof, word for word.` },
        { form: "choice", q: R`Show that the number of different subgroups $gHg^{-1}$ divides $|G|$.`, options: ["Equal pieces", "Moving the cosets", "Moving the elements"], key: 1, why: R`They are one orbit: $G$ moves its subgroups by $K \mapsto gKg^{-1}$. In the second proof the size of an orbit times the size of a stabiliser is $|G|$, whatever is moved.` },
        { form: "choice", q: R`$G$ is infinite and $H \le G$. Show that $G$ is in bijection with a set of the form $T \times H$.`, options: ["Equal pieces", "Moving the cosets", "Moving the elements"], key: 0, why: R`Choose one element $t$ in each left coset. Every $g$ is $th$ in exactly one way. The first proof uses finiteness only to turn this into numbers. (The third would give $H \times T$ with right cosets.)` }] },
      { write: "grp.cosets.lagrange/from-memory", size: "proof", title: "From memory", q: R`Prove the theorem without looking back. Then mark the line that would fail if $H$ were only a subset.`, hints: WHOLE_PROOF.hints, model: WHOLE_PROOF.model, points: WHOLE_PROOF.points, mistakes: WHOLE_PROOF.mistakes },
      { h: "Techniques" },
      { tech: [
        ["tech.count-by-fibres", "Count by fibres", R`Used in the first two proofs, with the map $g \mapsto gH$. A divisibility to be proved is a good sign: look for a map with equal fibres.`],
        ["tech.act-on-cosets", "Let the group move the cosets", R`Reach for it when you have a subgroup and wish you had a group of permutations.`],
        [null, "Squeeze an order between divisors", R`To show that a subgroup is trivial, or is everything, collect divisibility conditions on its order until one number is left.`]] },
      { h: "Its neighbours" },
      { near: {
        same: [[null, "In a finite group, any two left cosets of a subgroup have the same number of elements, and different ones do not meet", "This is what the theorem says before counting. Counting forgets which element is where."]],
        strong: [["grp.cosets.index-multiplicative", R`The tower law: $[G:K] = [G:H][H:K]$ for $K \le H \le G$`, R`Take $K = \lbrace e \rbrace$ to get the theorem back. The law also holds for infinite groups.`]],
        weak: [["grp.foundations.order-divides-group-order", "The order of an element divides the order of the group", R`This is the case of the subgroup of all powers of $g$. It says nothing about subgroups that need more than one generator.`]],
        else: [
          ["fld.tower.degree", R`$[M:K] = [M:L]\,[L:K]$ for fields $K \subseteq L \subseteq M$`, "carried over by Galois theory, when M over K is finite and Galois", R`Then a field between $K$ and $M$ corresponds to a subgroup, and degrees become indices. Without Galois the formula is still true and is proved with bases, not with cosets.`],
          ["grp.linear.rank-nullity", R`$\dim V = \dim W + \dim V/W$`, "carried over by counting vectors, over a finite field", R`$V$ is a group under addition and $W$ a subgroup, and $|V| = q^{\dim V}$. Over other fields it is only alike.`]],
        mixup: [
          ["grp.cosets.false-converse-of-lagrange", "Its converse", R`False: $A_4$ has $12$ elements and no subgroup with $6$. It is true for commutative groups ([[grp.abelian.converse-of-lagrange]]), and for divisors that are powers of a prime it is Sylow’s theorem.`],
          ["grp.actions.cauchy", "Cauchy’s theorem", R`goes the other way: from a prime divisor of $|G|$ it *produces* an element. Lagrange goes from an element to a divisor.`],
          ["grp.cosets.false-double-coset-size-divides-order", "The same for double cosets", R`False: in $S_3$ there is a double coset with $4$ elements.`]] } },
      { h: "Problems" },
      { problem: { id: "grp.cosets.lagrange/below-six", title: "The smallest group that is not commutative", q: R`Show that every group with fewer than six elements is commutative. Where does your argument stop working at six?`,
        hints: [R`Which numbers from $2$ to $5$ are primes?`, R`In a group with $4$ elements, which orders can an element have? What if no element has order $4$?`],
        sol: R`One element: nothing to prove. For $2$, $3$ and $5$ elements the order is a prime, so the group consists of the powers of one element, and powers of one element commute.

Four elements: the order of each element divides $4$. If some element has order $4$, its powers are the whole group. If not, then $x^2 = e$ for every $x$, so every element is its own inverse. Then $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$.

At six the possible orders are $1, 2, 3, 6$. If no element has order $6$, one cannot conclude that all have order $2$: elements of order $2$ and $3$ can occur together, and in $S_3$ they do.` } },
      { problem: "x.grp.cosets.index.02" },
    ],
  },
];

// For coming back: which tool opens the problem? Asked away from every page, because a page names its own tool.
const TOOLS = ["The criterion for equal cosets", "Translation is a bijection", "The cosets partition the group", "Counting by uniform fibres", "Lagrange’s theorem"];
const tool = (q, key, why) => ({ form: "choice", tool: true, q: q + " Which fact opens this?", options: TOOLS, key, why });
const CHOOSE = [
  tool(R`Two subgroups have $8$ and $15$ elements. Show that they have only $e$ in common.`, 4, R`$H \cap K$ is a subgroup of both, so its order divides $8$ and $15$. The step that one has to see is to apply the theorem to $H \cap K$.`),
  tool(R`Show that $gH \mapsto gHg^{-1}$ gives the same result for every name of the coset $gH$.`, 0, R`Suppose $aH = bH$. The criterion turns this into $b = ah$, and then $bHb^{-1} = ahHh^{-1}a^{-1} = aHa^{-1}$.`),
  tool(R`How many different words can be made from the letters of LEVEL?`, 3, R`Send each of the $5! = 120$ orderings of L, E, V, E′, L′ to the word one reads. Each word comes from $2 \cdot 2 = 4$ orderings, so there are $30$.`),
  tool(R`$H$ is an infinite subgroup and $aH \ne bH$. Show that there is a bijection between $aH$ and $bH$.`, 1, R`$x \mapsto ba^{-1}x$, with inverse $y \mapsto ab^{-1}y$. That the cosets are different plays no part.`),
  tool(R`$H$ has index $2$ in $G$. Show that $gH = Hg$ for every $g$.`, 2, R`If $g \in H$ both are $H$. If not, $gH$ is the other left coset, so it is everything outside $H$, and so is $Hg$. All that is used is that the two cosets on each side fill the group without overlapping.`),
  tool(R`A group has $35$ elements, and $g \ne e$ satisfies $g^{12} = e$. What is the order of $g$ if there is such a $g$?`, 4, R`The order divides $35$ and $12$, so it is $1$. There is no such $g$.`),
  tool(R`$f$ is defined on $G$ and $f(a) = f(b)$ exactly when $a^{-1}b \in H$. Show that $f$ takes as many values as $H$ has cosets.`, 0, R`The hypothesis is the criterion: $f(a) = f(b)$ exactly when $aH = bH$. So $gH \mapsto f(g)$ is well defined and injective, and it reaches each value of $f$.`),
];
