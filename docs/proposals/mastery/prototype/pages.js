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
      { say: R`Many familiar sets are cosets under another name.`, why: R`![line]
*Begin with what you know.* Whatever brought you here, you have probably met one of these. In the plane: a line $H$ through the origin, and the parallel through $v$.` },
      { table: { head: ["What you may call it", "The group $G$", "The subgroup $H$", "The coset"], rows: [
        [R`the numbers that leave remainder $2$ when divided by $5$`, R`$\mathbb{Z}$, $+$`, R`$5\mathbb{Z}$`, R`$2 + 5\mathbb{Z}$`],
        ["a line in the plane that misses the origin", R`$\mathbb{R}^2$, $+$`, "the parallel line through the origin", "$v + H$, for any point $v$ on it"],
        [R`all solutions of $Ax = b$, if there is one`, R`$\mathbb{R}^n$, $+$`, R`the solutions of $Ax = 0$`, "$x_0 + H$, for any one solution $x_0$"],
        [R`$F(x) + C$`, R`differentiable functions on $\mathbb{R}$, $+$`, "the constants", "$F + H$"],
        ["the permutations that send $4$ to $2$", "$S_4$", "those that leave $4$ alone", "$gH$, for any one of them, $g$"]] } },
      { say: R`In each case one solution and the subgroup give all solutions. In the last one the group is not commutative, and the side matters. (Here and below, products of permutations are composed from right to left.) The other set, $Hg$, is something else: the permutations that send to $4$ what $g$ sends to $4$.` },
      { drills: "grp.cosets.coset#practice" },
      { h: "Why this is the right definition" },
      { keep: "grp.cosets.coset/find-it", q: R`Remainders cut $\mathbb{Z}$ into $n$ pieces: $a$ and $b$ are in one piece when $a - b$ is a multiple of $n$. Suppose you wanted to cut *any* group $G$ like this, with a subgroup $H$ in the place of the multiples of $n$. What would you say in the place of “$a - b$ is a multiple of $n$”?`,
        why: R`*Try to make it yourself.* A definition that arrives finished looks arbitrary. After a minute of trying one sees that there is a single real choice in it, and which.` },
      { say: R`There is no subtraction in $G$, but there is an inverse. So say that $a$ and $b$ are alike when $a^{-1}b \in H$, or when $ba^{-1} \in H$. For whole numbers these are the same condition. In general they are not, and here is where the two kinds of coset come from: the $b$ with $a^{-1}b \in H$ are the elements of $aH$, and the $b$ with $ba^{-1} \in H$ are those of $Ha$.

That is how one may find the definition. What makes it the *right* one is that nothing else would do. What do we want from the cut? That it respects the group: if $a$ and $b$ are alike, then so are $ga$ and $gb$, for every $g$.` },
      { claim: "There is no other way", say: R`Let $\sim$ be an equivalence relation on a group $G$ such that $a \sim b$ implies $ga \sim gb$ for all $g$. Then the class of $e$ is a subgroup $H$, and the classes are exactly the left cosets of $H$. Conversely, for every subgroup $H$ the relation “$aH = bH$” is such a relation.`,
        proof: R`Let $H$ be the class of $e$. If $h$ and $k$ are in $H$, multiply $h \sim e$ on the left by $k$: $kh \sim k \sim e$, so $kh \in H$. Multiply $h \sim e$ by $h^{-1}$: $e \sim h^{-1}$, so $h^{-1} \in H$. Hence $H$ is a subgroup. And $b \sim a$ exactly when $a^{-1}b \sim e$, that is, when $b \in aH$.

Conversely, “$aH = bH$” is an equivalence relation because equality is, and multiplying $aH = bH$ on the left by $g$ gives $gaH = gbH$.` },
      { side: R`![conjugates]
The third rival in the table below: the sets $gHg^{-1}$ in $S_3$. They have the right size, and all of them contain $e$.` },
      { say: R`So whoever asks for a cut that multiplication on the left does not disturb is asking for left cosets, whether they know it or not. If multiplication on the right is not to disturb it either, then $h \sim e$ gives $ghg^{-1} \sim e$ too. So $H$ has to be [[grp.cosets.normal-subgroup]], and then the pieces themselves can be multiplied ([[grp.order.congruence-on-group]]).` },
      { table: { head: ["What if one had said …", "What one gets"], rows: [
        [R`$a^{-1}b \in S$ for some subset $S$ that is not a subgroup`, "no equivalence relation: at least one of its three properties fails"],
        [R`$b = hak$ with $h, k \in H$`, R`a cut again, into the *double cosets* $HaH$, but the pieces need not have one size`],
        [R`the sets $gHg^{-1}$ in place of $gH$`, R`sets of the right size that all contain $e$, so any two of them overlap`],
        [R`$ba^{-1} \in H$`, "the right cosets. They answer the mirror question: which cuts does multiplication on the right not disturb?"]] },
        why: R`![double]
*Look at its rivals.* Each fails, or succeeds, for a reason that can be said in a line. Here is the second one, for $H = \lbrace e, (1\,2) \rbrace$ in $S_3$.` },
      { drills: "grp.cosets.coset#rivals" },
      { h: "Techniques that use it" },
      { tech: [
        ["tech.absorb-a-subgroup-element", "Absorb an element", R`An element of $H$ that stands next to $H$ disappears: $(ah)H = aH$. Reach for it when a representative has picked up an extra factor. It works only next to $H$: in $haH$ the $h$ cannot in general be dropped. One may drop it exactly when $a^{-1}ha \in H$.`],
        ["tech.check-well-definedness", "Check that the name does not matter", R`A coset has as many names as elements. Whenever something is defined by a formula in $g$ for the coset $gH$, ask whether another name gives the same result.`]] },
      { h: "Its neighbours" },
      { near: {
        beside: {else: R`![fibres]
The fibres of a homomorphism over its image are the cosets of its kernel. Here $H$ is the kernel, and each coset stands above its value.`, mixup: R`![sides]
The same six elements, cut twice: the rows are the $gH$, the lines the $Hg$.`},
        same: [[null, R`A non-empty set $S$ such that $ab^{-1}c \in S$ for all $a, b, c \in S$`, R`This describes cosets without naming any subgroup. The subgroup can be found again as $s^{-1}S$, for any $s$ in $S$.`, "grp.cosets.cosets-characterised"]],
        weak: [["grp.foundations.subgroup", "A subgroup", R`is a coset that contains $e$.`]],
        strong: [["grp.actions.orbits-partition", "An orbit", R`A coset $gH$ is the orbit of $g$ when $H$ moves $G$ by multiplying on the right. In a general orbit the points need not correspond one to one to the elements of the group that moves them.`]],
        else: [
          ["grp.actions.eg-linear-equation-as-a-torsor", "The solutions of a linear equation", "a case of this", R`Take vectors under addition, and an equation that has a solution: without one the set is empty, and no coset. What is lost in this translation is scaling: a coset is moved by adding, and nothing is said about multiples.`],
          ["grp.homs.fibres-of-homomorphism", "A fibre of a homomorphism, if it is not empty", "a case of this", R`It is a coset of the kernel. The converse fails: a coset $aH$ of a subgroup that is not normal is not a fibre of any homomorphism $f$. For the fibre that contains $a$ is $a\ker f$, and from $aH = a\ker f$ one gets $H = \ker f$, which is normal.`],
          ["grp.actions.torsor", "A torsor", "carried over by a choice of one point", R`A non-empty set that a group moves about, with exactly one element of the group carrying any point to any other. A coset $gH$ is one, when $h \in H$ moves $x$ to $xh^{-1}$, and every torsor becomes a copy of its group as soon as one point is chosen to be $e$.`]],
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
        why: R`![undo]
*A short page, for a short fact.* What deserves time is the hypothesis that is never used.` },
      { drills: "grp.cosets.cosets-same-size#moves" },
      { h: "The technique" },
      { tech: [["tech.translate-by-an-element", "Compare by a move that can be undone", R`To show that two sets have the same size, look for a move from one to the other that can be taken back. Nothing has to be counted, so it works for infinite sets too. The same thought shows that all non-empty fibres of a homomorphism are alike, and that every orbit of $G$ by left multiplication is a copy of $G$.`]] },
      { h: "Its neighbours" },
      { near: {
        beside: {strong: R`![overlap]
In $\mathbb{Z}/4$: a set $S$ that is no subgroup, and its translate. Of one size, and they overlap.`, mixup: R`![double]
The double cosets of $H = \lbrace e, (1\,2) \rbrace$ in $S_3$.`},
        strong: [[null, R`$|gS| = |S|$ for every subset $S$`, "The same proof gives this. The proposition is the case that is used most."]],
        next: [["grp.cosets.lagrange", "Lagrange’s theorem", R`needs this and also that cosets do not overlap. Neither half is enough alone.`]],
        else: [
          ["grp.homs.fibres-of-homomorphism", "The non-empty fibres of a homomorphism have one size", "a case of this", "They are the cosets of the kernel."],
          [null, "Parallel lines look alike", "a case of this", R`In $\mathbb{R}^n$ the move is a translation, which also keeps lengths and angles. A general group has neither. What $x \mapsto gx$ does keep in every group is the step $x^{-1}y$ from one element to another.`]],
        mixup: [
          ["grp.cosets.conjugate-subgroup", R`$gHg^{-1}$ also has the size of $H$`, R`for the same reason, used twice. But the $gHg^{-1}$ all contain $e$, so different ones overlap, and they do not cut $G$ unless $H = G$.`],
          ["grp.cosets.double-coset", "Double cosets", R`$HgH$ need not all have one size. In $S_3$ with ${S3H} they have $2$ and $4$ elements.`]] } },
      { h: "A problem" },
      { problem: { id: "grp.cosets.cosets-same-size/fixed-set", title: "A set that is carried onto itself", q: R`Let $S$ be a finite non-empty subset of a group, not necessarily a subgroup, and suppose that $gS = S$ for some $g$. Show that $g$ has finite order, and that this order divides $|S|$.`,
        hints: [R`If $gS = S$, what is $g^2S$?`, R`Take $s \in S$ and look at the set of all $g^is$.`],
        sol: R`For $s \in S$ all the $g^is$ with $i \ge 0$ are in $S$. Since $S$ is finite, $g^is = g^js$ for some $i < j$, so $g^{j-i} = e$ and $g$ has a finite order $d$. Let $C = \lbrace e, g, \dots, g^{d-1} \rbrace$. With $s$, the whole right coset $Cs$ is in $S$. So $S$ is a union of right cosets of $C$. They do not overlap, and each has $d$ elements. Hence $d$ divides $|S|$.

![fixedset]` } },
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
      { side: R`![names]
A coset has as many names as elements. The test tells you when two names mean the same.` },
      { say: R`Two sets, perhaps infinite, are compared by computing one element. In $S_3$ let ${S3H}. Are $(1\,3)H$ and $(1\,2\,3)H$ the same? Compute, from right to left, $(1\,3)^{-1}(1\,2\,3) = (1\,2)$. It is in $H$, so they are. In $\mathbb{Z}$ with $H = 7\mathbb{Z}$, the test $-a + b \in 7\mathbb{Z}$ says that $a$ and $b$ leave the same remainder.

On which side does the inverse go? There is nothing to remember. To undo $aH$, multiply it on the left by $a^{-1}$: from $aH = bH$ comes $H = a^{-1}bH$. For $Ha = Hb$ one has to work from the right.` },
      { drills: "grp.cosets.coset-equality#test" },
      { say: R`The test also tells you what a coset is made of. Turn “$a^{-1}b \in H$” into words about $a$ and $b$ separately, and you have found what the elements of one coset share.` },
      { drills: "grp.cosets.coset-equality#share" },
      { h: "Why it is true" },
      { side: R`![steps]
From one element of a coset to another is a step in $H$, and steps can be taken back.` },
      { say: R`If $aH = bH$, then $b = be$ is in $bH$, so it is in $aH$. This uses only that $e \in H$.

If $b \in aH$, say $b = ah$, then $a^{-1}b = h \in H$.

If $h = a^{-1}b$ is in $H$, then $b = ah$ and $bH = a(hH)$. Now $hH = H$: products stay in $H$, and each $k \in H$ is $h(h^{-1}k)$. So $bH = aH$. Here all of “subgroup” is used, products for one half and inverses for the other.` },
      { drills: "grp.cosets.coset-equality#fault" },
      { h: "Techniques" },
      { tech: [
        ["tech.turn-coset-equality-into-membership", "Turn an equation between sets into a membership", R`Reach for it whenever $aH = bH$ occurs in a hypothesis or in a goal. As a hypothesis it gives you an element of $H$ to work with. As a goal it leaves you one product to compute.`],
        ["tech.check-well-definedness", "Check that a rule on cosets is a rule", R`If a map is given by $gH \mapsto f(g)$, suppose $a^{-1}b \in H$ and show $f(a) = f(b)$. The test is how the supposition enters.`],
        ["grp.order.kernel-of-a-map", "Read a coset as a fibre", R`For any map, $a$ and $b$ are in one fibre exactly when $f(a) = f(b)$. That is true by definition and says nothing about cosets. The criterion is what identifies the fibres of $f(g) = gH$: the one over $aH$ is $\lbrace g : gH = aH \rbrace = aH$.`]] },
      { drills: "grp.cosets.coset-equality#welldefined" },
      { h: "Its neighbours" },
      { near: {
        beside: {else: R`![where4]
$S_4$ moves the numbers $1$ to $4$. Two permutations are in one coset of the stabiliser of $4$ when they send $4$ to the same place.`, mixup: R`![sides]
$(1\,3)$ and $(1\,2\,3)$ are in one row, and on different lines.`},
        same: [["grp.cosets.left-cosets-partition", "Different left cosets do not meet", R`Each follows quickly from the other. If different cosets do not meet and $b \in aH$, then $b$ is in $aH$ and in $bH$, so these are equal. If the criterion holds and $x \in aH \cap bH$, then $aH = xH = bH$.`]],
        else: [
          ["grp.homs.fibres-of-homomorphism", R`$f(a) = f(b)$ exactly when $a^{-1}b \in \ker f$`, "a case of this", R`for a homomorphism $f$, with $H = \ker f$.`],
          ["grp.actions.transporter-is-coset", R`$a \cdot x = b \cdot x$ exactly when $a^{-1}b$ leaves $x$ alone`, "a case of this", R`for a group moving a set, with $H$ the stabiliser of $x$. And the proposition is a case of it in turn: let $G$ move its cosets and take $x = H$. So the two say the same in two languages.`],
          [null, R`Two solutions of $Ax = b$ differ by a solution of $Ax = 0$`, "a case of this", "for vectors under addition."]],
        mixup: [
          [null, R`$ab^{-1} \in H$`, R`tests $Ha = Hb$. In $S_3$, composed from right to left, with ${S3H}, $a = (1\,3)$, $b = (1\,2\,3)$: $a^{-1}b = (1\,2)$ is in $H$, and $ab^{-1} = (2\,3)$ is not.`],
          [null, R`$ab \in H$`, R`does not in general test whether $aH = bH$. It says $a^{-1}H = bH$. (Where every element is its own inverse, the two are the same.)`]] } },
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
      { side: R`![sides]
The three left cosets are the rows. The lines join the right cosets: another cut of the same group.` },
      { say: R`In $S_3$, composed from right to left, let ${S3H}. The six products $gH$ are only three sets, $\lbrace e, (1\,2) \rbrace$, $\lbrace (1\,3), (1\,2\,3) \rbrace$ and $\lbrace (2\,3), (1\,3\,2) \rbrace$, and they use up the group.

It speaks of the *different* cosets. The $gH$, one for each $g$, overlap all the time, because many of them are the same set. And it does not say that the pieces are equal in size. That is true as well, and it is [[grp.cosets.cosets-same-size]].` },
      { drills: "grp.cosets.left-cosets-partition#which" },
      { h: "Three proofs" },
      { proofs: [
        ["By a relation", R`![properties]

Say $a \sim b$ when $a^{-1}b \in H$. Then $a \sim a$ because $e \in H$; $a \sim b$ gives $b \sim a$ because $(a^{-1}b)^{-1} = b^{-1}a$; and $a \sim b$, $b \sim c$ give $a \sim c$ because $(a^{-1}b)(b^{-1}c) = a^{-1}c$. The class of $a$ is $aH$, and the classes of an equivalence relation partition the set.`],
        ["By an overlap", R`![steps]

Each $g$ is in $gH$. If $aH$ and $bH$ share an element, then $ah = bk$ with $h, k \in H$, so $a = bkh^{-1}$ and $aH = b(kh^{-1})H = bH$.`],
        ["By an action", R`![moveright]

Let $H$ move the set $G$: the element $h$ sends $g$ to $gh^{-1}$. The orbit of $g$ is $gH$, and the orbits of any action partition the set that is moved.`]] },
      { table: { head: ["", "Relation", "Overlap", "Action"], rows: [
        ["Shows which part of “subgroup” does what", "yes: $e$, inverses and products give one property each", R`no: all is in $kh^{-1} \in H$`, "no: it is hidden in “action”"],
        ["What has to be known before", "equivalence relations", "nothing", "actions and orbits"],
        ["What else the same proof gives", R`what breaks when one condition is dropped`, "the criterion for equal cosets", "every partition into orbits: conjugacy classes, double cosets"],
        ["When to prefer it", "to understand", "to be quick", "to go further"]] } },
      { say: R`Are they three ideas? Take $kh^{-1}$ from the second proof and look for it in the others. In the first it is symmetry and transitivity done in one step. In the third it is the fact that one can go back from any point of an orbit. All three rest on this: going from one element of a coset to another is a step in $H$, and steps in $H$ can be reversed and combined.`,
        why: R`*A comparison should end in a judgement.* Three ways of writing, one idea.` },
      { write: "grp.cosets.left-cosets-partition/which-proof", size: "short", title: "Which proof carries over?",
        q: R`Let $H$ and $K$ be subgroups of $G$. The double cosets are the sets $HgK = \lbrace hgk \rbrace$. Which of the three proofs shows with the fewest changes that they partition $G$? Say what has to be changed.`,
        hints: [R`In the third proof, which group moves $G$, and how?`],
        model: R`The proof by an action: let the pairs $(h, k)$ in $H \times K$ move $G$ by $g \mapsto hgk^{-1}$. The orbit of $g$ is $HgK$, and nothing else changes. The relation “$b = hak$ for some $h$ and $k$” works as well, but its three properties have to be checked again.`,
        points: ["It names a group and says how it moves $G$, or gives a relation and checks it.", "It checks that the orbit, or the class, of $g$ is $HgK$."],
        mistakes: [R`Uses $a^{-1}b \in HK$. This is not the condition for double cosets, and $HK$ need not be a subgroup.`],
        why: R`![double]
*Take a proof along.* Here $H = K = \lbrace e, (1\,2) \rbrace$ in $S_3$. The pieces have different sizes, and still they are a cut.` },
      { h: "Techniques" },
      { tech: [
        ["tech.partition-and-compare-sizes", "Cut, then compare", "To count a set, cut it into pieces that you can compare with each other. The proposition supplies the cut."],
        [null, "Find the relation behind a cut, or the map", R`To prove that some sets are a partition, it is seldom best to check “no overlap” directly. Look for an equivalence relation whose classes they are, or a map whose fibres they are. Then what is left is to recognise the pieces.`]] },
      { h: "Its neighbours" },
      { near: {
        beside: {else: R`![line]
Two of the parallels to $H$. Every point of the plane is on exactly one line of the whole family.`, mixup: R`![overlap]
$S = \lbrace 0, 1, 2 \rbrace$ and $1 + S$ in $\mathbb{Z}/4$.`},
        same: [["grp.cosets.coset-equality", R`$aH = bH$ exactly when $b \in aH$`, "Each follows from the other in a line."]],
        strong: [
          [null, R`If $S$ contains $e$, its different left translates never overlap *exactly* when $S$ is a subgroup`, R`The proposition is one direction. For the other: if $s \in S$, then $s^{-1}S$ and $S$ both contain $e$, so $s^{-1}S = S$. This says that $s^{-1}t \in S$ for all $s, t \in S$, which is enough for a subgroup.`],
          ["grp.actions.orbits-partition", "The orbits of an action partition the set", "The proposition is the case of $H$ moving $G$ by multiplication."],
          ["grp.order.equivalence-and-partition", "The classes of an equivalence relation partition the set", "This is more general and knows nothing of groups."]],
        next: [["grp.cosets.lagrange", "Lagrange’s theorem", "adds that the pieces have one size, and counts."]],
        else: [
          [null, "Parallel lines fill the plane", "a case of this", "Take a line through the origin in the plane under addition."],
          ["grp.order.kernel-of-a-map", "The non-empty fibres of any map partition its domain", "this is a case of it", R`with the map $g \mapsto gH$. And every partition comes from a map in this way: send each element to its piece.`]],
        mixup: [
          ["grp.cosets.false-translates-of-any-subset-partition", "The translates of a non-empty subset", R`all have one size and cover the group, since $x = (xs^{-1})s$ for any $s \in S$, and yet they may overlap: $\lbrace 0, 1, 2 \rbrace$ in $\mathbb{Z}/4$.`],
          ["grp.cosets.double-coset", "Double cosets", "partition the group too, into pieces that may have different sizes."]] } },
      { h: "A problem" },
      { problem: { id: "grp.cosets.left-cosets-partition/two-cuts", title: "Two cuts at once", q: R`Let $H$ and $K$ be subgroups of $G$. Cut $G$ into the left cosets of $H$, and also into the left cosets of $K$. Show that where a piece of the first cut meets a piece of the second, they meet in a left coset of $H \cap K$. What does this say in $\mathbb{Z}$, with $H = 4\mathbb{Z}$ and $K = 6\mathbb{Z}$?`,
        hints: [R`If $x$ is in both, rename both cosets.`],
        sol: R`Let $x \in aH \cap bK$. Then $aH = xH$ and $bK = xK$, and $xH \cap xK = x(H \cap K)$, because $xh = xk$ gives $h = k$.

In $\mathbb{Z}$: numbers with a given remainder modulo $4$ and a given remainder modulo $6$ either do not exist, or form one class modulo $12$, since $4\mathbb{Z} \cap 6\mathbb{Z} = 12\mathbb{Z}$. They exist exactly when the two remainders are both even or both odd.

![twocuts]` } },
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
        why: R`![turns]
*No group needed.* Four people, four numbered chairs. The four ways to turn everyone give the same arrangement.` },
      { drills: "grp.order.uniform-fibres#practice" },
      { h: "Why each word is there" },
      { side: R`![missed]
$Y$ may have points that are not reached. The rule counts the others.` },
      { table: { head: ["Leave out …", "and this happens"], rows: [
        [R`“that is not empty”`, R`The rule would hardly ever apply: a map that is not onto has empty fibres.`],
        [R`$f(X)$, and write $Y$`, R`False: the map from $\lbrace 1, 2 \rbrace$ to $\lbrace 1, 2, 3 \rbrace$ with $f(x) = x$ has $m = 1$, and $2 \ne 1 \cdot 3$.`],
        [R`“has $m$ elements”, the same $m$ for all`, R`Only a sum is left: $|X|$ is the sum of the sizes of the fibres. This always holds.`],
        [R`“finite”`, R`One can no longer divide to find the size of the image, but this survives: if every non-empty fibre is in bijection with one set $F$, choose a bijection for each, and $X$ is in bijection with $f(X) \times F$.`]] } },
      { h: "The proof, and how one would find it" },
      { say: R`Each $x$ is in one fibre, the one over $f(x)$. So $|X|$ is the sum of the sizes of the non-empty fibres. There are $|f(X)|$ of them, and each contributes $m$.

It is hardly a theorem. The skill lies elsewhere: in finding the map, and in proving that its fibres are alike. In practice the second part nearly always goes in the same way. One finds a move that carries each non-empty fibre onto any other and can be undone, or something that moves about inside a single fibre and reaches each of its points exactly once.` },
      { tech: [["tech.count-by-fibres", "Count by fibres", R`Reach for it when a set is hard to count and an easier one maps onto it; when a formula is a quotient; or when you hear yourself say “but then each is counted several times”. Then ask three questions. What is the map? What is one fibre? Why are the others like it?`]] },
      { h: "Where it is at work" },
      { say: R`These are not similar theorems. They are this one proposition, with different maps.` },
      { table: { head: ["Statement", "Map", "Fibre over a point of the image", "$m$"], rows: [
        ["[[grp.cosets.lagrange]]", R`$G \to G/H$, $g \mapsto gH$`, "a coset of $H$", "$|H|$"],
        ["[[grp.actions.orbit-stabiliser-finite-count]]", R`$G \to X$, $g \mapsto g \cdot x$`, "a coset of the stabiliser of $x$", "$|G_x|$"],
        ["the image of a homomorphism", R`$f : G \to K$`, "a coset of the kernel", R`$|\ker f|$`],
        ["[[grp.cosets.product-formula]]", R`$H \times K \to G$, $(h, k) \mapsto hk$`, R`over $ab$: the pairs $(ax, x^{-1}b)$ with $x \in H \cap K$`, R`$|H \cap K|$`],
        [R`subsets with $k$ elements, $0 \le k \le n$`, R`orderings of $n$ things $\to$ the set of the first $k$`, "the orderings that begin with these $k$", "$k!\\,(n-k)!$"]] } },
      { write: "grp.order.uniform-fibres/choose", size: "short", title: "Find the map",
        q: R`How many ways are there to split six people into three pairs, when the pairs have no names? Give the map, one fibre, and the answer.`,
        hints: ["Start from the orderings of the six people.", "Pair the first with the second, the third with the fourth, the fifth with the sixth. Which orderings give the same split?"],
        model: R`Send each of the $6! = 720$ orderings to the split $\lbrace$first two, next two, last two$\rbrace$. Two orderings give the same split when they differ by exchanging people within pairs, in $2^3 = 8$ ways, and by reordering the three pairs, in $3! = 6$ ways. Every split is reached: write its three pairs one after the other, in any order. So every fibre has $48$ elements, and there are $720/48 = 15$ splits.

![pairs]`,
        points: ["It names the set that is counted first, and the map.", R`It explains why a fibre has $48$ elements, with both reasons.`, "It says that every split is reached."], mistakes: [R`Divides only by $2^3$, or only by $3!$.`],
        why: R`*The map is the whole difficulty.* Once it is there, the rest is arithmetic. So this is the question to answer in words.` },
      { h: "Its neighbours" },
      { near: {
        beside: {same: R`![fibres]
The map sends each leaf to one point. Forget the points, and the classes of a relation are left.`, weak: R`![half]
Every fibre is a single point.`},
        same: [["grp.order.counting-by-classes", "Counting by classes of one size", R`An equivalence relation in the place of the map. From a map, say that $x \sim x'$ when $f(x) = f(x')$. From a relation, send $x$ to its class.`]],
        strong: [[null, R`$|X| = \sum_y |f^{-1}(y)|$ for every map`, "It asks for nothing and says less that is useful: the sizes still have to be found one by one."],
          ["grp.order.uniform-fibres", R`The bijection $X \to f(X) \times F$`, "holds for infinite sets too, once a bijection to $F$ is given for each fibre."]],
        weak: [[null, "A bijection preserves the number of elements", R`This is the case $m = 1$, with $f$ onto.`]],
        else: [
          ["grp.linear.rank-nullity", R`$\dim V = \dim \ker f + \dim f(V)$ for a linear map`, "carried over by counting vectors, over a finite field", R`Let $V$ have finite dimension. If the field has $q$ elements, a space of dimension $d$ has $q^d$ vectors, because a vector is given by its $d$ coordinates in a basis. The product of numbers becomes a sum of exponents. Over an infinite field there is nothing to count, and the theorem needs a proof of its own.`],
          ["top.surfaces.coverings", "A covering of a closed surface with $n$ sheets", "only alike", R`Every fibre has $n$ points, but there are infinitely many points, and no number of points to multiply. What is multiplied by $n$ is another number, the Euler characteristic: cut the surface below into small enough pieces, and above each corner, edge and face lie $n$ copies of it.`]],
        mixup: [
          [null, "“$f$ is a homomorphism”", R`is a sufficient reason for non-empty fibres of one size, not a necessary one. The non-empty fibres of $(h, k) \mapsto hk$, from $H \times K$ to $G$, all have the size of $H \cap K$. Yet this map is a homomorphism only if every element of $H$ commutes with every element of $K$. For $H = K = S_3$ it is not.`],
          ["comb.ramsey.pigeonhole", "The pigeonhole principle", R`From $|X| > m\,|Y|$ it concludes that *some* fibre has more than $m$ elements. Here *all* fibres are known, and the sizes of the sets are concluded.`]] } },
      { h: "A problem" },
      { problem: { id: "grp.order.uniform-fibres/necklaces", title: "A quotient that counts nothing", q: R`A necklace has four beads, each black or white, and may be turned but not flipped. There are $2^4 = 16$ strings of four beads, and four turns. Why is the number of necklaces not $16/4$? How many are there, and what should be done in place of dividing by $4$?`,
        hints: ["List the strings that come from the necklace with all beads black, and from the one in which the colours alternate."],
        sol: R`The fibres of the map from strings to necklaces are not alike. The two necklaces of one colour come from $1$ string each, the alternating one comes from $2$, and the other three come from $4$ each: $1 + 1 + 2 + 4 + 4 + 4 = 16$. So there are $6$ necklaces, and $16/4 = 4$ counts nothing.

![necklaces]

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
- hence $g^{|G|} = e$ for every $g$, and for the numbers prime to $n$, multiplied modulo $n$, this is [the theorem of Fermat and Euler](/atom/grp.cosets.fermat-euler);
- if $|G|$ is a prime, then [$G$ consists of the powers of any $g \ne e$](/atom/grp.cosets.prime-order-cyclic).`,
        why: R`![prime]
*Use first, proof second.* Most people come here to use the theorem. The third consequence, in a group with $7$ elements: the powers of any $g \ne e$ visit them all.` },
      { drills: "grp.cosets.lagrange#use" },
      { drills: "grp.cosets.lagrange#limits" },
      { h: "Three proofs" },
      { proofs: [
        ["By equal pieces", R`![pieces]

The left cosets of $H$ partition $G$, and $h \mapsto gh$ is a bijection from $H$ to $gH$. So $G$ is cut into $[G:H]$ pieces with $|H|$ elements each.`],
        ["By moving the cosets", R`![movecosets]

$G$ moves its cosets: $g$ sends $xH$ to $gxH$. The orbit of $H$ is the set of all cosets, and the elements that leave $H$ where it is are those of $H$. The orbit–stabiliser formula says $|G| = |\text{orbit}| \cdot |\text{stabiliser}| = [G:H] \cdot |H|$.`],
        ["By moving the elements", R`![moveelements]

$H$ moves the set $G$: $h$ sends $g$ to $hg$. The orbit of $g$ is the set of all $hg$, the right coset $Hg$. If $hg = h'g$ then $h = h'$, so $h \mapsto hg$ is a bijection from $H$ to the orbit, and each orbit has $|H|$ elements. Inversion pairs $gH$ with $Hg^{-1}$, so there are $[G:H]$ of these.`]] },
      { table: { head: ["", "Equal pieces", "Moving the cosets", "Moving the elements"], rows: [
        ["Which map has these pieces as fibres?", R`$g \mapsto gH$`, R`$g \mapsto g \cdot H = gH$, the same one`, R`$g \mapsto Hg$`],
        ["Why are the pieces alike?", R`$x \mapsto ba^{-1}x$ carries $aH$ to $bH$`, "each is a coset of the stabiliser, so for the same reason", R`$H$ reaches each point of a piece exactly once`],
        ["What must be known", "cosets", "the orbit–stabiliser formula", "orbits, and that inversion exchanges the two sides"],
        ["Which hypothesis can be changed, and what one gets", R`Let $G$ be infinite and keep the subgroup. Choose one element in each left coset, and call the set of them $T$: then $G$ is in bijection with $T \times H$`, R`Let the finite group $G$ move any set, in place of its cosets: a formula for the size of every orbit`, R`Let the finite group $H$ move any finite set, in place of $G$, so that only $e$ leaves any point where it is: then $|H|$ divides the size of the set`]] } },
      { say: R`The first two are one proof, if the orbit–stabiliser formula is proved by [counting fibres](/atom/grp.actions.lagrange-and-orbit-stabiliser-which-proves-which). Then the second only gives the map $g \mapsto gH$ a new name. Before one quotes that formula here, one has to ask how it was proved: many books prove it *from* Lagrange’s theorem, and then the argument runs in a circle.

The third is different. The subgroup is on the moving side, and $G$ is only a set that is moved. So it goes on to sets that are not groups. The first goes on to infinite groups, and the second to every action. Each goes further, in its own direction.`, why: R`*Compare them for a reason.* Two things are at stake: a circle that is easy to walk into, and which proof to take along to the next problem.` },
      { drills: "grp.cosets.lagrange#carry" },
      { write: "grp.cosets.lagrange/from-memory", size: "proof", title: "From memory", q: R`Prove the theorem without looking back. Then mark the two places where it matters that $H$ is a subgroup and not just any subset.`, hints: WHOLE_PROOF.hints, model: WHOLE_PROOF.model, points: WHOLE_PROOF.points, mistakes: WHOLE_PROOF.mistakes },
      { h: "Techniques" },
      { tech: [
        ["tech.count-by-fibres", "Count by fibres", R`Used in the first two proofs, with the map $g \mapsto gH$. A divisibility to be proved is a good sign: look for a map with equal fibres.`],
        ["tech.act-on-cosets", "Let the group move the cosets", R`Reach for it when you have a subgroup and wish you had a group of permutations.`],
        [null, "Squeeze an order between divisors", R`To show that a subgroup is trivial, or is everything, collect divisibility conditions on its order until one number is left.`]] },
      { h: "Its neighbours" },
      { near: {
        beside: {strong: R`![tower]
Three cosets of $H$, each cut into two cosets of $K$: $6 = 3 \cdot 2$.`, mixup: R`![room]
Why $A_4$ has no subgroup with $6$ elements: it would have to contain all eight $3$-cycles.`},
        same: [[null, "In a finite group, any two left cosets of a subgroup have the same number of elements, and different ones do not meet", R`This gives the theorem, since the cosets cover $G$ and $|H|$ is one of the sizes. Back again: each coset has $|H|$ elements, because translation can be undone. The cosets cover $G$, and by the theorem their sizes add up to $|G|$. If two of them overlapped, the sum would be larger.`]],
        strong: [["grp.cosets.index-multiplicative", R`The tower law: $[G:K] = [G:H][H:K]$ for $K \le H \le G$`, R`Take $K = \lbrace e \rbrace$ to get the theorem back. The law also holds for infinite groups.`]],
        weak: [["grp.foundations.order-divides-group-order", "The order of an element divides the order of the group", R`This is the case of the subgroup of all powers of $g$. It says nothing about subgroups that need more than one generator.`]],
        else: [
          ["fld.tower.degree", R`$[M:K] = [M:L]\,[L:K]$ for fields $K \subseteq L \subseteq M$`, "carried over by Galois theory, when M over K is finite and Galois", R`Let $G$ be the Galois group of $M$ over $K$, and $H$ the one of $M$ over $L$. Then $[M:K] = |G|$, $[M:L] = |H|$ and $[L:K] = [G:H]$, and $H$ need not be normal. Without Galois the formula is still true and is proved with bases, not with cosets.`],
          ["grp.linear.rank-nullity", R`$\dim V = \dim W + \dim V/W$`, "carried over by counting vectors, over a finite field", R`Let $V$ have finite dimension, over a field with $q$ elements. $V$ is a group under addition and $W$ a subgroup, and $|V| = q^{\dim V}$. (It is rank–nullity for the map $V \to V/W$.) Over other fields it is only alike.`]],
        mixup: [
          ["grp.cosets.false-converse-of-lagrange", "Its converse", R`False: $A_4$ has $12$ elements and no subgroup with $6$. It is [true for commutative groups](/atom/grp.abelian.converse-of-lagrange), and for divisors that are powers of a prime: Sylow’s theorem gives a subgroup for the largest power, and [inside it there is one for each smaller power](/atom/grp.pgroups.subgroups-of-every-order).`],
          ["grp.actions.cauchy", "Cauchy’s theorem", R`goes the other way: from a prime divisor of $|G|$ it *produces* an element. Lagrange goes from an element to a divisor.`],
          ["grp.cosets.false-double-coset-size-divides-order", "The same for double cosets", R`False: in $S_3$ there is a double coset with $4$ elements.`]] } },
      { h: "Problems" },
      { problem: { id: "grp.cosets.lagrange/below-six", title: "The smallest group that is not commutative", q: R`Show that every group with fewer than six elements is commutative. Where does your argument stop working at six?`,
        hints: [R`Which numbers from $2$ to $5$ are primes?`, R`In a group with $4$ elements, which orders can an element have? What if no element has order $4$?`],
        sol: R`One element: nothing to prove. For $2$, $3$ and $5$ elements the order is a prime, so the group consists of the powers of one element, and powers of one element commute.

Four elements: the order of each element divides $4$. If some element has order $4$, its powers are the whole group. If not, then $x^2 = e$ for every $x$, so every element is its own inverse. Then $xy = (xy)^{-1} = y^{-1}x^{-1} = yx$.

![klein]

At six the possible orders are $1, 2, 3, 6$. If no element has order $6$, one cannot conclude that all have order $2$: elements of order $2$ and $3$ can occur together, and in $S_3$ they do.` } },
      { problem: "x.grp.cosets.index.02" },
    ],
  },
];
