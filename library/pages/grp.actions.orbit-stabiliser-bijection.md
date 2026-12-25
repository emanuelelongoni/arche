---
id: grp.actions.orbit-stabiliser-bijection
status: draft
reading: dev.grp.actions.orbit-map.fibres-are-cosets
says: |-
  Let a group $G$ act on a set $X$ from the left, and let $x \in X$. Then
  $$gG_x \mapsto g \cdot x$$
  is a bijection from the left cosets of the stabiliser $G_x$ to the orbit of $x$.
needs: '$G$ *acts* on $X$: each $g \in G$ sends each $x \in X$ to a point $g \cdot x$, with $e \cdot x = x$ and $g \cdot (h
  \cdot x) = (gh) \cdot x$. The *orbit* of $x$ is the set of all $g \cdot x$, and its *stabiliser* $G_x$ is the subgroup of
  the $g$ with $g \cdot x = x$.'
techniques:
  - atom: tech.fibres-are-cosets
    name: The fibres are cosets
    says: Two elements do the same to $x$ exactly when they lie in one left coset of $G_x$. Whenever a group is mapped
      somewhere by “what does $g$ do to this one thing?”, the fibres are known at once.
  - atom: tech.compute-order-by-orbit-and-stabiliser
    name: Find the order of a group
    says: Look for something that the group moves, such as a corner or a face. Count where it can go, and count what
      leaves it where it is. Multiply.
  - atom: tech.check-well-definedness
    name: Read one chain of equivalences twice
    says: In one direction it says that the rule is well defined, and in the other that it is injective.
neighbours:
  stronger:
    items:
      - atom: grp.actions.transitive-is-coset-action
        name: The bijection respects the action
        says: 'It carries $h \cdot gG_x = hgG_x$ to $h \cdot (g \cdot x)$. So whenever there is one orbit only, $X$ *is*
          the set of left cosets of a subgroup, as far as the action can see.'
  weaker:
    items:
      - atom: grp.actions.orbit-stabiliser-finite-count
        name: $|G| = |G \cdot x| \cdot |G_x|$ for finite $G$
        says: Count both sides, with Lagrange’s theorem for $G_x$. The bijection is gone, and with it the infinite groups.
  elsewhere:
    items:
      - atom: grp.homs.first-isomorphism
        name: $G/\ker f \to f(G)$ for a homomorphism $f$
        how: a case of this
        says: Let $f$ go from $G$ to $K$, and let $g$ move $y \in K$ to $f(g)y$. The orbit of $e$ is $f(G)$, and its
          stabiliser is $\ker f$. What is not covered is that the bijection is a homomorphism.
      - atom: grp.actions.conjugacy-class
        name: The conjugacy class of $a$
        how: a case of this
        says: $G$ moves its own elements by $g \cdot a = gag^{-1}$. The class is an orbit, and the stabiliser consists of
          the elements that commute with $a$.
      - atom: grp.cosets.product-formula
        name: The size of $HK$
        how: a case of this
        says: Let $H \times K$ move $G$ by $(h, k) \cdot g = hgk^{-1}$. The orbit of $e$ is $HK$, and its stabiliser consists
          of the pairs $(x, x)$ with $x \in H \cap K$.
  confused:
    items:
      - atom: grp.actions.false-same-orbit-same-stabiliser
        name: “Points of one orbit have one stabiliser”
        says: 'Not in general: $G_{h \cdot x} = hG_xh^{-1}$. The sizes agree, the subgroups need not.'
      - atom: grp.actions.false-orbits-number-size-over-order
        name: The number of orbits
        says: is not $|X|/|G|$. This theorem is about the size of *one* orbit. For finite $G$ and $X$ the number of orbits is an average, the average number of points that an element leaves alone.
  next:
    items:
      - atom: grp.actions.class-equation
        name: The class equation
        says: A finite group is cut into its conjugacy classes, and the size of each one is an index.
---

## Asking where one thing goes

:::note
![where4]
*Forget most of what $g$ does.* A permutation says where everything goes. Ask only where $4$ goes, and $S_4$ falls into four equal parts.
:::

How many permutations of $1, 2, 3, 4$ are there? Here is a roundabout way to see it. Ask only where $4$ goes: there are four answers. For each answer there are as many permutations as there are ones that leave $4$ where it is, and these permute $1, 2, 3$ in $6$ ways. So there are $4 \cdot 6 = 24$.

The same works for a group whose elements we could not list so easily. Take as known that every face of a cube can be turned to every other, and that four rotations of the cube leave the top face on top. Then there are $6 \cdot 4 = 24$ rotations.

In both cases the group was sorted by what its elements do to one thing. The theorem says what the parts are: the left cosets of the stabiliser.

## Which elements carry $x$ to $y$?

:::write which short | Find them all
Suppose you know one element $h$ with $h \cdot x = y$. Describe all the others with the help of $h$ and of a stabiliser. Then do it again, with another stabiliser.
+++ hint
First do something that does not move $x$, and then $h$. Or first $h$, and then something that does not move …
+++
They are the $hs$ with $s \in G_x$, that is, the left coset $hG_x$. For $g \cdot x = h \cdot x$ says the same as $(h^{-1}g) \cdot x = x$, that is $h^{-1}g \in G_x$.

They are also the $th$ with $t \in G_y$: the right coset $G_yh$. For $g \cdot x = y$ says the same as $(gh^{-1}) \cdot y = y$.
:::

:::note
*Where does the stabiliser stand?* In $hG_x$ the element of $G_x$ acts first, while $x$ is still at $x$. So the stabiliser of the starting point stands on the right.
:::

So the same set has two names, $hG_x = G_yh$. A left coset of the stabiliser of the starting point is a right coset of the stabiliser of the goal. In particular $G_y = hG_xh^{-1}$.

::drills carry

## The proof

:::note
![orbitmap]
Each left coset of $G_x$ stands above the point to which all its elements carry $x$.
:::

For $g, h \in G$:

$$\begin{aligned} gG_x = hG_x &\iff h^{-1}g \in G_x \\ &\iff (h^{-1}g) \cdot x = x \\ &\iff g \cdot x = h \cdot x . \end{aligned}$$

Read from top to bottom, this says that the point $g \cdot x$ depends only on the coset $gG_x$: the rule is well defined. Read from bottom to top, it says that different cosets go to different points. And every point of the orbit is some $g \cdot x$.

| Leave out … | and this happens |
| --- | --- |
| “from the left” | For a right action, $x \cdot (gh) = (x \cdot g) \cdot h$, the elements carrying $x$ to $x \cdot h$ form the *right* coset $G_xh$. |
| inverses in $G$, and take a monoid | $h^{-1}$ is used in the chain, and [the theorem fails](/atom/grp.actions.false-monoid-orbit-stabiliser). |
| “the orbit of $x$”, and write $X$ | The map is still injective, but it reaches only the orbit. |
| finiteness | It was never there. For infinite $G$ the theorem still says that the orbit has $[G:G_x]$ points. |

::drills count

## Two ways to the number

:::note
*Watch for circles.* When two theorems prove each other in one line, one of them must have another proof.
:::

For finite $G$ one wants $|G| = |G \cdot x| \cdot |G_x|$. One can take the bijection and then Lagrange’s theorem for $G_x$. Or one can count $G$ by the fibres of $g \mapsto g \cdot x$: each is a left coset of $G_x$ and has $|G_x|$ elements. The second way does not use Lagrange’s theorem. It gives it, when $G$ moves the left cosets of a subgroup $H$: there is one orbit, and the stabiliser of the coset $H$ is $H$. [Both orders are sound](/atom/grp.actions.lagrange-and-orbit-stabiliser-which-proves-which); only mixing them is not.

::proofs two-ways

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write commuting proof | Fifteen elements, seven points
A group with $15$ elements moves a set with $7$ points. Show that some point is not moved by any element of the group.
+++ hint
Which sizes can an orbit have?
+++
The size of an orbit is an index, so it divides $15$. In a set with $7$ points that leaves $1$, $3$ and $5$. If no orbit had one point, $7$ would be a sum of threes and fives. It is not: with no five the sums are multiples of $3$, and with one five $2$ would be left. So some orbit consists of a single point.
:::

::problem x.grp.actions.orbit-stabiliser.13
