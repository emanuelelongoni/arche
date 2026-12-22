# An almost Euclidean norm

The integer basis is $1,\theta$ with $\theta^2=\theta-5$. QuadraticAlgebra uses precisely these two coordinates and the indicated multiplication. The embedding into the complex numbers sends the second basis vector to $(1+i\sqrt{19})/2$. Its imaginary part determines the second coordinate, and the real part then determines the first.

## Scope of the declarations

- AlmostEuclidean proves the principal ideal criterion in both directions. Its positive function on nonzero elements is two raised to the cardinality of the multiset of irreducible factors.
- NineteenNorm proves the norm law, tests the small values and rules out every universal side divisor. MinusNineteen collects all the arithmetic assertions in normFacts. The non-Euclidean conclusion in obstruction explicitly takes the side divisor criterion from ticket 460. No identification of minima for two different norms occurs.
- NineteenFractions uses the conjugate to clear the original denominator and the integer gcd identity twice. In the basis $1,\beta$ write $Z(u,v)=u+v\beta$, where $\beta=2\theta-1$. The equality $wb=aZ(u,v)$ replaces a fraction. The large case centres the real coordinate after making the other coordinate $1$.
- NineteenSmall selects a conjugate or half conjugate. Its integer multiplier is the reciprocal of the multiplier in the atom. When it equals $2$, the equality $2y=Z(u,-v)$ is proved with an integral coordinate pair. In MinusNineteen, short squares the exact remainder relation and descend cancels the positive square of the denominator. The conclusion almostPrincipal includes the almost Euclidean pair and the principal ideal property.
- DomainChain.strictChain fixes the first witness to this ring. It uses the criterion from ticket 460, the principal ideal and factorisation criteria from ticket 456, the two domain examples from ticket 438 and norm descent from ticket 455 as explicit inputs. These are dependencies of the statement on this branch. The separate compilation with those inputs supplied is recorded in the pull request.

All six modules are under lean/Arche/Lessons/Rings. The Euclid module supplies the existing notion of division and the minimal ideal argument. The inherited polynomial factorisation theorem is used only for the integer polynomial ring.
