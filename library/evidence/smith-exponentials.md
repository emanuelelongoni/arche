# Exponentials and Cartesian closed categories in Smith, Introducing Category Theory

The atoms below close places in Chapters 18 and 19 of Peter Smith,
*Introducing Category Theory*, third edition 3.4a (edition code `S`). Pages
are PDF pages. The printed numbers are 18 lower. The atoms were written for
the tickets named here, in our own words. Each one gives this page as its
source.

We write f♯ for the transpose of f, where the book puts a tilde over f, and
g♭ for ev ∘ (g × 1).

## Transposing, uniqueness, and a terminal base or exponent

Ticket #505. Cluster [cat-transpose](../clusters/cat-transpose.json).

| Unit | PDF | Atoms |
|---|---|---|
| `S.d73` | 166 | [Transposes, having all exponentials](../atoms/cat-transpose/cat.transpose.all.yaml) |
| `S.n18.2.i-recover`, `S.n18.2.ii-evaluation`, `S.t77` | 166, 172 | [Transposing is a bijection](../atoms/cat-transpose/cat.transpose.correspondence.yaml), clauses 1, 2 and 1, with the [proof](../atoms/cat-transpose/cat.transpose.correspondence.proof.yaml) |
| `S.t74` | 169–170 | [Uniqueness](../atoms/cat-transpose/cat.transpose.unique.yaml) and the [direct proof](../atoms/cat-transpose/cat.transpose.unique.proof-direct.yaml) |
| `S.d74` | 170 | [Parameterised arrows](../atoms/cat-transpose/cat.transpose.parameterised.yaml), and clause 1 of the next theorem for the laws |
| `S.t75` | 170 | [An exponential is a terminal object](../atoms/cat-transpose/cat.transpose.terminal.yaml), clause 2, with the [proof](../atoms/cat-transpose/cat.transpose.terminal.proof.yaml) |
| `S.n18.4.second-proof` | 170 | The [proof of uniqueness from terminal objects](../atoms/cat-transpose/cat.transpose.unique.proof-terminal.yaml) |
| `S.t76.1`, `S.t76.2` | 171–172 | [Two exponentials that always exist](../atoms/cat-transpose/cat.transpose.trivial.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.trivial.proof.yaml) |
| `S.t78` | 172 | [Exchanging the two inputs](../atoms/cat-transpose/cat.transpose.exchange.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.exchange.proof.yaml) |
| `S.n18.5.global-elements` | 172 | [The points of an exponential](../atoms/cat-transpose/cat.transpose.points.yaml) and the [proof](../atoms/cat-transpose/cat.transpose.points.proof.yaml) |

Where our argument differs from the book:

* The book shows that transposing is injective and surjective. We name the
  inverse and check both composites. We add the rule for a new parameter
  (clause 3), which the laws of exponents need.
* The book says that an exponential is a terminal object of the category of
  parameterised arrows. We also state the converse, and that the isomorphisms
  of that category are the isomorphisms of C between its objects. The book
  leaves this last step, and the check of the laws, to the reader.
* For the exponent 1 the book first builds the arrow into C × 1 and then
  reads off the transpose. We write the condition on the transpose as an
  equation with the projection of A × 1 to A, and cancel this projection.
* The book gives the rule for exchanging the inputs in one sentence. We write
  out both maps.
