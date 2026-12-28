# Physics from the ground up

**The course is now mapped against whole degrees, inquiry by inquiry, in [map/README.md](map/README.md) (26 December 2026). For the order of the work and the state of each part that map counts. This page keeps the principles, the kinds of support and the sources.**

A plan for a complete course in physics, with the mathematics it needs, and the state of both. It is a proposal: the owner has not ruled on it. Written on issue 1636 by Opus 5.6, 25 December 2026. The first part is written and can be read.

## What the course should feel like

Three things make a first-rate physics course, and a library of theorems has none of them by itself.

1. **The argument comes before the formula.** One asks what the answer can depend on, what happens at the extremes, what another observer would say. Only then does one calculate.
2. **The world has a vote.** Every inquiry has something to measure with things that are at home, with an estimate of the error, and a result that could prove us wrong.
3. **Problems are the course.** One learns by solving problems that are a little too hard, with more than one way in.

And one thing Archē can add: **the accounts are kept.** Each reading ends with a table that says what was assumed about nature, what follows from it, what was measured, what is taken on trust, and where it ends. The mathematics can be certified by a machine. The assumptions cannot, and the reader always sees which is which.

## Kinds of support

| Word on the page | What stands behind it |
|---|---|
| *Follows* | A proof. If it can be stated as mathematics, a Lean certificate, or an entry in the list of what still needs one |
| *Measured* | A measurement by the reader, or a published one with its source |
| *Calculated* | A number from a law that the page names, worked out by a program |
| *Estimated* | A number good to a factor that is given |
| *Reported* | A sentence from a source that is named and linked. *Read in the original* says that we opened it |
| *On trust* | True as far as is known, not shown here, and used later in the reading only if this is said |
| *Assumed* | A hypothesis about nature. It has its own line, and the page says where it is false |

A certificate never speaks of nature. It says that a conclusion follows. No page may write that something about the world "is proved".

## The way through the subject

The order follows the ideas, not the history and not the usual order of courses. The third column names a course whose materials are free to read, for the reader who wants lectures and more problems. We link to them and copy nothing.

| Part | The question | Beside it | Mathematics it needs | State of the physics |
|---|---|---|---|---|
| 1. Measuring motion | What is settled before any force is named? | [8.012](https://ocw.mit.edu/courses/8-012-physics-i-classical-mechanics-fall-2008/), [8.01SC](https://ocw.mit.edu/courses/8-01sc-classical-mechanics-fall-2016/) | logarithms, linear equations, polynomials | **written**: `before-forces`, four readings |
| 2. Laws of force | What does a law of force decide, and what does it leave to the beginning? | 8.012, 8.01SC | first differential equations; derivative | designed: `law-of-force`, four readings |
| 3. Oscillation | Why does nearly everything swing? | [8.03SC](https://ocw.mit.edu/courses/8-03sc-physics-iii-vibrations-and-waves-fall-2016/) | linear equations of second order, eigenvectors, then Fourier series | designed: two readings of `first-equations`; outline: `conserved/how-coupled-things-oscillate` |
| 4. Planets | Why ellipses? | 8.012 | conics, conserved quantities | atoms held; outline: `conserved` |
| 5. The best path | Why does a motion make its action stationary? | [8.09](https://ocw.mit.edu/courses/8-09-classical-mechanics-iii-fall-2014/) | calculus of variations, dual spaces | atoms held; outline: `action` |
| 6. Fields and waves | What fills the space between two charges? | [8.07](https://ocw.mit.edu/courses/8-07-electromagnetism-ii-fall-2012/) | vector calculus, differential forms, the wave equation | Maxwell's equations are held as an equation for forms (`ana.forms.maxwell`), and the field of one charge as a problem. Four readings designed in `flux`. The wave in empty space is missing |
| 7. Light for everyone | What follows if light has the same speed for everyone? | [8.033](https://ocw.mit.edu/courses/8-033-relativity-fall-2006/) | forms that are not positive, groups that keep them | atoms held for one line and time; outline: `relativity` |
| 8. Small things | What can a measurement find? | [8.04](https://ocw.mit.edu/courses/8-04-quantum-physics-i-spring-2016/) | Hilbert spaces, spectral theorem, Fourier transform | atoms held; outline: `measurement`, `entangled`, `spin` |
| 9. Many things | How does heat arise from motion that can be reversed? | [8.044](https://ocw.mit.edu/courses/8-044-statistical-physics-i-spring-2013/) | probability, entropy, large deviations | atoms held; outline: `heat` |
| 10. Curved spacetime | What is a force, if it is a way of comparing directions? | [8.962](https://ocw.mit.edu/courses/8-962-general-relativity-spring-2020/) | manifolds, connections, curvature | outline: `gauge`; Einstein's equation missing |
| 11. Quantum fields | What is a particle? | [8.323](https://ocw.mit.edu/courses/8-323-relativistic-quantum-field-theory-i-spring-2023/) | representations of the Lorentz group, distributions | **missing**. Much of the mathematics is not settled anywhere, and the pages will say so |
| Laboratory | How does one know how wrong one is? | [8.13 and 8.14](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/) | errors, regression, statistics | begins in part 1; an inquiry on errors is missing |

A reader who has done parts 1 to 9 with their problems has met the main ideas of an undergraduate degree in physics, apart from most of its laboratory work, which a page cannot give.

## The mathematics, and who writes it

| Needed for | Inquiry | State | Who |
|---|---|---|---|
| all parts | `derivative-first`, `best-linear`, `riemann-integral`, `rank`, `nearest`, `spectral`, `dual`, `affine`, `plane-motions` | written | |
| 2 | first differential equations: one-dimensional motion, separation, linear equations, phase line | designed: `first-equations`, four readings; atoms in `ana.rates` and `ana.ode` | this course |
| 2 | `contraction/when-law-change-fix-future`: a law and a beginning fix one future | written | |
| 3 | linear equations of second order, resonance | atoms in `ana.rates`, readings designed in `first-equations` | this course |
| 3, 6, 8 | Fourier series and transform | outline `fourier-series`, `fourier-transform` | thread on complex analysis and Fourier series |
| 5 | calculus of variations | statements held in `ana.variations`; no inquiry in the first years | this course |
| 6 | vector calculus: work, flux, divergence, curl, and the theorems of Gauss and Stokes in space | designed: `flux`, four readings; atoms in `ana.flux` and `ana.forms` | this course |
| 7, 8 | groups of matrices, spinors | outline | lanes on smooth groups |
| 9 | probability, `heat-wave` | outline | coverage of a BSc and MSc |
| 10 | `manifolds`, `riemannian` | outline | coverage of a BSc and MSc |

## Laboratory

Each inquiry has at least one experiment that costs nothing, whose result the reader does not know in advance, and which has an error that one can estimate. Those of part 1: keys on a thread (a power as a slope), nuts on a thread (an exponent by ear), a ball dropped while walking, two balls that fall together. Next ones: a magnet falling in a copper pipe, the beat of two tuning apps on two phones, the colour of the sky in a glass of water with milk, a spectrum on a compact disc, the shadow of a stick at noon in two towns.

The benches on the pages (`::live swings`, `clicks`, `decks`, `boat`) help to plan an experiment and to read its result. They do not replace it: a simulation can only show what one has put into it. Virtual labs, where the instrument has hidden faults and the reader plans the measurement, are a third thing: [the laboratory](map/README.md#the-laboratory).

## Sources and rights

- **OpenCourseWare** is published under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This library is under Apache 2.0, so no text, problem or picture from there may come into it. We link, and write our own. The [terms](https://ocw.mit.edu/pages/privacy-and-terms-of-use/) also forbid using the institute's name to suggest an endorsement. So the course is not named after it, on the site or elsewhere.
- **Originals.** Where a page tells who had an idea, the passage has been opened, and the note says so. For part 1 these are Huygens' letter of 1646 and his *De motu corporum ex percussione*, Galileo's *Dialogo* and the English edition of the *Two New Sciences*. Buckingham (1914), Einstein (1907) and Galperin (2003) are linked as *reported*: we have checked that they exist and what they are about, and have not read them through.
- **Measured values** will come with their source and the year. The Particle Data Group and the tables of the National Institute of Standards and Technology are free to read.
- **Physlib**, a library of physics in Lean under Apache 2.0, runs on a slightly newer Lean than ours. Once both agree it can carry certificates for parts 5 to 8. Not tried yet.

## Part 1, as it is

`before-forces`, in the treatise *Measuring motion*: `docs/proposals/levels/designs/before-forces.yaml`, atoms in `library/atoms/phys-observers`.

| Reading | Its question | What one does |
|---|---|---|
| `dev.phys.observers.one-constant.keys-on-a-string` | What can be known of a swing without calculating it? | measures the slope of a power with keys on a thread |
| `dev.phys.observers.scale-free.film-without-a-clock` | What does a film without a clock know about a fall? | hears an exponent |
| `dev.phys.observers.free-fall.below-decks` | Can one tell below decks whether the ship is moving? | walks and drops a ball |
| `dev.phys.observers.elastic.from-a-boat` | What does a collision keep? | drops two balls on each other |

What part 1 leaves out, on purpose or for now: what a mass is and how one compares masses without a balance; how one recognises a steady observer (the water in a turning bucket); collisions in the plane; the refutation of the old idea that the speed grows with the distance fallen; an atom for collisions with loss.

## Choices that can be undone

- Physics gets its own subject in the library (`phys`), and its atoms the prefix `phys.` only where the statement is about observers or measuring. Mathematics that physics uses stays where it is.
- Part 1 has a treatise of its own before *Motion*.
- Kinds of support are shown by a word at the beginning of a margin note and by the table at the end. The website did not have to change for this.
- The first inquiry begins with units and not with Newton's laws.
- A first inquiry about time (*What is time measured from?*) was proposed earlier as a joint one with philosophy and history. It is not replaced by this one and would stand beside it.
