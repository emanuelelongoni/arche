import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Involution
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

-- The first square is unconditional. The problem never excluded the identity.
example (Q : Module.End K V) (h : Q ^ 2 = Q) : ((2 : K) • Q - 1)^2 = 1 :=
  forwardSquare Q h

example (J : Module.End K V) : orderOf J = 2 ↔ J^2 = 1 ∧ J ≠ 1 :=
  exactOrder J

-- The repaired statement requires both maps, not just equal cardinalities.
example (h : (2 : K) ≠ 0) :
    ∃ e : {Q : Module.End K V // Q^2 = Q} ≃ {J : Module.End K V // J^2 = 1},
      (∀ Q, (e Q).val = (2 : K) • Q.val - 1) ∧
      (∀ J, (e.symm J).val = (2 : K)⁻¹ • (J.val + 1)) ∧
      Function.Bijective e :=
  bijection h

example (h : (2 : K) ≠ 0) (Q J : Module.End K V) :
    (2 : K)⁻¹ • ((2 : K) • Q - 1 + 1) = Q ∧
    (2 : K) • ((2 : K)⁻¹ • (J + 1)) - 1 = J :=
  ⟨leftReturn h Q, rightReturn h J⟩

example (h : (2 : K) ≠ 0) (J : Module.End K V) (hj : J^2 = 1) :
    ((2 : K)⁻¹ • (J + 1))^2 = (2 : K)⁻¹ • (J + 1) :=
  inverseSquare h J hj

-- Different obstructions. A constant map and a pair of sets of different sizes.
example [Nontrivial V] (h : (2 : K) = 0) :
    (∀ Q : Module.End K V, (2 : K) • Q - 1 = 1) ∧
    ∃ Q R : Module.End K V, Q^2 = Q ∧ R^2 = R ∧ Q ≠ R ∧
      (2 : K) • Q - 1 = (2 : K) • R - 1 :=
  collision h

example (T : Module.End K K) : T^2 = T ↔ T = 0 ∨ T = 1 :=
  lineIdempotents T

example (h : (2 : K) = 0) (T : Module.End K K) : T^2 = 1 ↔ T = 1 :=
  lineInvolutions h T

example (h : (2 : K) = 0) :
    ¬ Nonempty ({Q : Module.End K K // Q^2 = Q} ≃ {J : Module.End K K // J^2 = 1}) :=
  lineObstruction h


-- The half-sum gives the actual fixed part, and there is no other choice.
example (h : (2 : K) ≠ 0) (J : Module.End K V) (hj : J^2 = 1) (v : V) :
    let u := (2 : K)⁻¹ • (J v + v)
    let w := v - u
    u + w = v ∧ J u = u ∧ J w = -w ∧
    ∀ a b, a + b = v → J a = a → J b = -b → a = u ∧ b = w :=
  pieces h J hj v

example (h : (2 : K) = 0) :
    let J : Module.End K K := 1
    J^2 = 1 ∧ ((1,0) : K × K) ≠ (0,1) ∧
    (1 : K) + 0 = 1 ∧ J 1 = 1 ∧ J 0 = -0 ∧
    (0 : K) + 1 = 1 ∧ J 0 = 0 ∧ J 1 = -1 :=
  twoPiecesFail h

example (h : (2 : K) = 0) :
    ∃ e : {J : Module.End K V // J^2 = 1} ≃ {N : Module.End K V // N^2 = 0},
      (∀ J, (e J).val = J.val + 1) ∧
      (∀ N, (e.symm N).val = 1 + N.val) ∧
      (∀ J, ((e J).val = 0 ↔ J.val = 1) ∧ (orderOf J.val = 2 ↔ (e J).val ≠ 0)) :=
  translation h


-- A parameter of the learner's choice, tested on both sides of the boundary.
example (t : K) (ht : t ≠ 0) :
    (∀ a b, key t (a,b) = (a + t*b,-b)) ∧ (key t)^2 = 1 ∧
    key t (0,1) = (t,-1) ∧ orderOf (key t) = 2 ∧
    ((2 : K) ≠ 0 → ∃ Q : Module.End K (K × K),
      (∀ a b, Q (a,b) = (a + t*b/2,0)) ∧ Q^2 = Q ∧ (2 : K) • Q - 1 = key t ∧
      Q = (2 : K)⁻¹ • (key t + 1)) ∧
    ((2 : K) = 0 →
      (¬ ∃ Q : Module.End K (K × K), (2 : K) • Q - 1 = key t) ∧
      (∀ a b, (key t + 1) (a,b) = (t*b,0)) ∧ (key t + 1) (0,1) = (t,0) ∧
      key t + 1 ≠ 0 ∧ (key t + 1)^2 = 0) :=
  plane t ht

example (t : ℚ) (ht : t ≠ 0) :
    ∃ Q : Module.End ℚ (ℚ × ℚ),
      (∀ a b, Q (a,b) = (a + t*b/2,0)) ∧ Q^2 = Q ∧ (2 : ℚ) • Q - 1 = key t ∧
      Q = (2 : ℚ)⁻¹ • (key t + 1) :=
  (plane t ht).2.2.2.2.1 (by decide)

example :
    ¬ ∃ Q : Module.End (ZMod 2) (ZMod 2 × ZMod 2), (2 : ZMod 2) • Q - 1 = key 1 :=
  ((plane (1 : ZMod 2) one_ne_zero).2.2.2.2.2 (by decide)).1

example :
    ¬ Nonempty ({Q : Module.End (ZMod 2) (ZMod 2) // Q^2 = Q} ≃
      {J : Module.End (ZMod 2) (ZMod 2) // J^2 = 1}) :=
  lineObstruction (by decide)


-- Read the named steps in the actual imported proofs, including dependencies of the witnesses.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``exactOrder, [``orderOf_eq_iff, ``pow_one]),
      (``forwardSquare, [``forwardExpansion]),
      (``inverseSquare, [``inverseExpansion]),
      (``cancelForward, [``leftReturn]),
      (``bijection, [``forwardSquare, ``inverseSquare, ``leftReturn, ``rightReturn, ``cancelForward]),
      (``collision, [``Arche.Involution.collapse]),
      (``scalarSquareAt, [``Arche.Involution.scalar]),
      (``scalarSquare, [``scalarSquareAt]),
      (``lineIdempotents, [``scalarSquare, ``Arche.Involution.scalar]),
      (``lineInvolutions, [``scalarSquare, ``Arche.Involution.scalar]),
      (``lineObstruction, [``lineIdempotents, ``lineInvolutions]),
      (``exercise, [``forwardSquare, ``bijection, ``Arche.Involution.collapse, ``lineObstruction]),
      (``pieces, [``forceParts]),
      (``twoPiecesFail, [``doubleZero]),
      (``shiftOrder, [``addTwice, ``exactOrder]),
      (``translation, [``shiftSquare, ``unshiftSquare, ``addTwice, ``shiftOrder]),
      (``planeOrder, [``keyValue, ``exactOrder]),
      (``planeHalf, [``planeSum, ``keyValue]),
      (``planeTwo, [``planeSum, ``planeOrder, ``Arche.Involution.collapse]),
      (``plane, [``planeOrder, ``planeHalf, ``planeTwo])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected theorem {decl}"
    if decl == ``exactOrder && info.value.getUsedConstants.contains ``orderOf_eq_prime_iff then
      throwError "exactOrder must test the earlier positive exponent directly"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"


example (T : Module.End K K) (x : K) : (T^2) x = x * (T 1)^2 :=
  scalarSquareAt T x

example : Module.finrank K K = 1 := Module.finrank_self K
example : Module.finrank K (K × K) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
