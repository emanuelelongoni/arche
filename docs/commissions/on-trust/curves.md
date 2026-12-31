# Curves of roofs, jumps and areas

Written by Opus 5.6 on 28 December 2026. Some pages above the readings told a few theorems without a proof. This note says which of them were missing in the library, where the others already stood, and how the new entries prove them. The arguments were worked out here from the definitions. No text was followed.

## Already in the library

| Claim | Entry |
|---|---|
| The sum of roofs with the ratio 1/2 has no slope at any point | `ana.deriv.nowhere` |
| The sums of the wave $x/2$ overshoot | `ana.fourier-pointwise.gibbs` |
| A smooth closed curve is the sum of its circles | `ana.fourier.smooth` |
| The identity of Plancherel on the line | `ana.transform.plancherel` |
| The inside of a closed orbit of a flow | `ana.plane-flows.inside` |
| A simple closed curve has one inside and one outside | `top.second-proofs.jordan` |

## New

**Roofs with the ratio $r$** (`ana.fractals.roofs`, `roof-dimension`, `roof-length`). Everything follows from one fact: on a cell of level $n$ the curve is its chord plus a small copy of the whole curve, with the height multiplied by $r^n$. So the middle lies $r^n/2$ above the chord.

- *No slope for $r \ge 1/2$.* The slopes of the chords over the nested cells round a point change by $(2r)^n \ge 1$ at each step.
- *Dimension $2 + \log_2 r$.* Over a cell of level $n$ the curve passes through heights of a total of $r^n/2$, which needs $(2r)^n/2$ sets of the diameter $2^{-n}$. From above the dimension is bounded by the exponent of Hölder.
- *Infinite length for $r \ge 1/2$*, by two arguments. The slopes of the small chords are sums $\pm c_0 \pm c_1 \pm \cdots$ with all choices of signs, and the average of the absolute value is at least $\sqrt{m/3}$ by the second and the fourth moment. Or: a continuous function whose graph has a finite length is a difference of two continuous increasing functions, so it has a derivative almost everywhere.
- For $r = 1/2$ the dimension is $1$ and the length is infinite. So a graph of dimension $1$ need not have a length (`ana.fractals.false-dimension-length`).

**The overshoot at any jump** (`ana.fourier-pointwise.any-jump`). Take away the saw with the same jump. Near the jump the rest is a Lipschitz function plus a function that is $0$ there. The sums of the first converge uniformly, those of the second tend to $0$ uniformly on a smaller interval.

**Waves in several variables** (`ana.fourier.several`) **and on a string** (`ana.waves.string`). The kernel of Fejér in $d$ variables is a product of kernels in one variable.

**Area from the boundary** (`geo.curves.inside-once`). First $\int_\gamma x\,dy$ is the integral of the winding number over the plane, for every closed path that is smooth in pieces. This is a change of the order of integration. A curve without crossings has winding numbers $0$ outside and $1$ or $-1$ inside: the winding number jumps by $1$ across the curve at a point where the speed is not $0$, and it is constant on each of the two components. `ana.flux.green` in another branch gives a formula for general fields. It is not used.

**The Brownian bridge** (`prob.brownian.bridge`). The same roofs with independent normal heights. Lévy's construction gives a Brownian motion $B$ on $[0,1]$, and $B_t - tB_1$ is what remains if the first, linear term is left out.
