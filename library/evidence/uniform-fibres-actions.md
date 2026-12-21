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

## Evidence

Sol produced the evidence through the Codex plugin, briefed by Fable; it is not the independent review.

- SageMath replays: `library/evidence/replays/grp.actions.torsor.sage.py` (torsor conditions, the expressions of elements of $HK$ in four small groups and the printed $S_4$ instance, change of origin in two regular $S_3$-sets, the two transporter actions, each separately, for the natural action of $S_4$) and `library/evidence/replays/grp.actions.double-cosets-by-orbit-counting.sage.py` (both formulas for every ordered pair of subgroups of $S_3$, $D_4$, $Q_8$, $A_4$, $S_4$). Each JSON record states its exact scope.
- Lean certificates: `lean/Arche/Lessons/Actions/Torsors.lean` and `lean/Arche/Lessons/Actions/DoubleCosetCount.lean`, linked from the `lean` field of the atoms they cover.
- Not formalised: the comparison `grp.actions.lagrange-and-orbit-stabiliser-which-proves-which` (it asserts dependencies between proofs, which were read, not computed); the relation of the $HK$ torsor to the bijection of `grp.cosets.product-fibre-inverse`, which has Sage checks only; and the left-coset part of the coset and transporter example and the commuting of its two transporter actions, which have no formal or computational check.
