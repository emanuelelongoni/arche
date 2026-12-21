# Formal series and polynomial examples

The R index for ticket #413 locates the source units. PDF 17 supplies the polynomial and series examples. PDF 19 gives the coefficient and geometric routes. The latter uses order infinity for zero so that the degree bound also handles constant inputs. PDF 20 and 37 give the matrix example and exercise. All explanations are original. The finite-support and convolution proofs supply details for laws invoked without proofs in the examples.

Run `lake env lean Arche/Lessons/Rings/FormalSeries.lean` inside lean. Each proof and solution names its declaration. The series associativity proof reindexes triples explicitly. The leading-term proof reduces a coefficient sum to its only possible pair. The recursive proof uses the defining equation of the library construction and checks its product coefficientwise. The geometric proof constructs its own sequence from finite partial sums. The matrix calculation uses a central polynomial variable and verifies both multiplication orders.

## Source locations

- `ring.seq.leading-product` — PDF 24 · R.e1.35
- `x.ring.seq.matrix-inverse` — PDF 37 · R.x1.9
- `ring.seq.series.ring.proof` — PDF 17 · R.e1.9
- `ring.seq.series.unit` — PDF 19 · R.e1.19.recursion and R.e1.19.geometric
- `ring.seq.variables.proof` — PDF 17 · R.e1.7–8
- `ring.seq.series.unit.geometric` — PDF 19 · R.e1.19.recursion and R.e1.19.geometric
- `ring.seq.series.order` — PDF 19 · R.n1.power-series-order
- `x.ring.seq.matrix-inverse.solution` — PDF 37 · R.x1.9
- `ring.seq.series.unit.recursion` — PDF 19 · R.e1.19.recursion and R.e1.19.geometric
- `ring.seq.series` — PDF 17 · R.e1.9
- `ring.seq.series.ring` — PDF 17 · R.e1.9
- `ring.seq.variables` — PDF 17 · R.e1.7–8
- `ring.seq.false-constant` — PDF 20 · R.e1.23.matrices
- `ring.seq.false-constant.witness` — PDF 20 · R.e1.23.matrices
