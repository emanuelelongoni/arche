# Uniform fibres: new atoms in `actions`

Original writing by Fable, commissioned as level-0 work for the first level-2 unit (uniform fibres: Lagrange, orbit and stabiliser, the product formula, double cosets, torsors). The planning document that specified them numbers them N02, N03, N09, N30 to N33 and N35. Before each atom was written, the catalogue was searched by ID and by body, in several phrasings, for the same mathematics; none was found.

| Item | Atoms |
|---|---|
| N02, Lagrange and orbit–stabiliser: which proves which | `grp.actions.lagrange-and-orbit-stabiliser-which-proves-which` |
| N03, the orbit map | `grp.actions.orbit-map` |
| N09, the number of double cosets as an average | `grp.actions.double-cosets-by-orbit-counting` and its proof |
| N30, torsor | `grp.actions.torsor` |
| N31, a torsor is the group after a choice of point | `grp.actions.torsor-choice-of-origin` and its proof |
| N32, cosets and transporters are torsors | `grp.actions.eg-cosets-and-transporters-are-torsors` |
| N33, the expressions of one element of $HK$ form a torsor | `grp.actions.eg-expressions-of-a-product-form-a-torsor` |
| N35, sections of a family of torsors | `grp.actions.sections-of-a-family-of-torsors` and its proof |

The arguments are standard. Two points differ from the planning specification and are recorded here so that a reviewer can check them:

- In N33 the rule $x \cdot (h, k) = (hx^{-1}, xk)$ is a left action, but its orbit map at $(h, k)$ is $x \mapsto \varphi(x^{-1})$, where $\varphi(x) = (hx, x^{-1}k)$ is the bijection of `grp.cosets.product-fibre-inverse`. The bijection $\varphi$ is itself the orbit map of the corresponding right action. The atom says so.
- N35 states the classification of lifts of an arbitrary map $u \colon Y \to B$, with sections as the lifts of $\mathrm{id}_B$, so that "lifting" has a stated meaning. It also says that sections exist by the axiom of choice when $B$ is infinite.

Computational and formal evidence, where it exists, is listed in `library/evidence/replays/` and in the `lean` field of each atom.
