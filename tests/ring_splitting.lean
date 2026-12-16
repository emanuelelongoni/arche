import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.RingSplitting
variable {R : Type*} [Ring R]

-- Demand both absorptions, the actual parts and their own identity laws.
example (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (sum : ∀ r, ∃ x ∈ I, ∃ y ∈ J, x + y = r)
    (disj : ∀ x, x ∈ I → x ∈ J → x = 0) :
    ∃ e f : R, e + f = 1 ∧ e * e = e ∧ f * f = f ∧ e * f = 0 ∧ f * e = 0 ∧
      I = part e ∧ J = part f ∧
      (∀ x ∈ I, x * e = x ∧ e * x = x) ∧ (∀ y ∈ J, y * f = y ∧ f * y = y) ∧
      (∀ r, e * r = r * e) ∧ (∀ r, f * r = r * f) ∧
      (e = 0 ↔ I = ⊥) ∧ (f = 0 ↔ J = ⊥) :=
  splitOne I J ⟨sum, disj⟩

example (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
    (s : Split I J) (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    ∃ e f : R, e ≠ 0 ∧ f ≠ 0 ∧ e + f = 1 ∧ e * e = e ∧ f * f = f ∧
      e * f = 0 ∧ f * e = 0 ∧ I = part e ∧ J = part f :=
  nonzeroParts I J s hi hj

example :
    Split (⊥ : Ideal ℤ) ⊤ ∧
    ¬ ∃ e f : ℤ, e ≠ 0 ∧ f ≠ 0 ∧ e * e = e ∧ f * f = f ∧
      e * f = 0 ∧ f * e = 0 ∧ (⊥ : Ideal ℤ) = part e ∧ ⊤ = part f :=
  zeroWitness

example :
    (part (0 : R), part (1 - 0 : R)) = (⊥, ⊤) ∧
    (part (1 : R), part (1 - 1 : R)) = (⊤, ⊥) ∧
    ((1 : R) = 0 → ∀ r : R, r = 0 ∧ part r = ⊥) :=
  endpoints

-- No nonzero, centrality or commutativity hypotheses for the direct sum.
example (e f : R) (ee : e * e = e) (ff : f * f = f)
    (ef : e * f = 0) (fe : f * e = 0) (u : e + f = 1) :
    Split (part e) (part f) ∧
    (∃ p : R ≃+ part e × part f, (∀ r, p r = coords e f r) ∧
      ∀ v, p.symm v = v.1.val + v.2.val) ∧
    ((part e).IsTwoSided ∧ (part f).IsTwoSided ↔ ∀ r, e * r = r * e) := by
  have h : Pair e f := ⟨ee, ff, ef, fe, u⟩
  exact ⟨additive h, ⟨coordinates h, fun _ => rfl, fun _ => rfl⟩, criterion h⟩

example (e : R) (ee : e * e = e) (ce : ∀ r, e * r = r * e) :
    let f := 1 - e
    Pair e f ∧ (∀ r, f * r = r * f) ∧ (part e).IsTwoSided ∧ (part f).IsTwoSided ∧
    (∀ x ∈ part e, x * e = x ∧ e * x = x) ∧
    (∀ y ∈ part f, y * f = y ∧ f * y = y) ∧
    ∃ p : R ≃+* part e × part f, (∀ r, p r = coords e f r) ∧
      (∀ v, p.symm v = v.1.val + v.2.val) ∧ (p 1).1.val = e ∧ (p 1).2.val = f :=
  ringProduct ee ce

open Arche.ZeroDivisors in
example :
    P ≠ 0 ∧ Q ≠ 0 ∧ N ≠ 0 ∧ Pair P Q ∧
    P * N = 0 ∧ N * P = N ∧ Q * N = N ∧ N * Q = 0 ∧ P * N ≠ N * P ∧
    Split (part P) (part Q) ∧ Q ∈ part Q ∧ Q * N ∉ part Q ∧
    ¬ (part Q).IsTwoSided ∧
    coords P Q Q * coords P Q N = 0 ∧ coords P Q (Q*N) ≠ 0 ∧
    coords P Q (Q*N) ≠ coords P Q Q * coords P Q N :=
  matrixFailure

example :
    let e : R × R × R := (1, 0, 1)
    let f : R × R × R := (0, 1, 0)
    (∀ g : R × R × R, (∀ a b c, (a,b,c) * g = (a,0,c)) → g = e) ∧
    (∀ a b c, (a,b,c) * e = (a,0,c) ∧ e * (a,b,c) = (a,0,c) ∧
      (a,b,c) * f = (0,b,0)) ∧
    Pair e f ∧ (part e).IsTwoSided ∧ (part f).IsTwoSided ∧
    Identity (part e) e ∧ Identity (part f) f ∧
    (∃ p : (R × R × R) ≃+* part e × part f, ∀ r, p r = coords e f r) ∧
    ((1 : R) = 0 → e = 0 ∧ f = 0) :=
  triples


-- The product's two identities are internal to the respective factors.
example (e : R) (unit : Identity (part e) e) :
    letI := factorRing e unit
    (1 : part e).val = e := rfl

open Lean in
run_cmd do
  for (decl, steps) in [
      (``part, [``zero_mul, ``add_mul, ``mul_assoc]),
      (``negative, [``neg_mul]),
      (``partZero, [``generator]),
      (``mixed, [``Ideal.mul_mem_left, ``Ideal.mul_mem_right]),
      (``recover, [``mixed, ``mul_add, ``add_mul]),
      (``splitOne, [``mixed, ``recover, ``exchange, ``partZero]),
      (``nonzeroParts, [``splitOne]),
      (``zeroWitness, [``partZero]),
      (``endpoints, [``partZero, ``Arche.ZeroDivisors.collapse]),
      (``complement, [``mul_sub, ``sub_mul]),
      (``additive, [``rejoin, ``readFirst]),
      (``coordinates, [``rejoin, ``readFirst, ``add_mul]),
      (``criterion, [``recover, ``additive, ``absorb, ``otherCentral]),
      (``multiply, [``coordinates, ``movement, ``otherCentral]),
      (``factorRing, [``generator]),
      (``ringProduct, [``complement, ``criterion, ``recover, ``multiply]),
      (``diagonals, [``Arche.ZeroDivisors.newWitness, ``Matrix.mul_fin_two]),
      (``products, [``Arche.ZeroDivisors.forward, ``Arche.ZeroDivisors.backward]),
      (``Arche.RingSplitting.escape, [``additive, ``products, ``diagonals]),
      (``lostEntry, [``products, ``diagonals]),
      (``matrixFailure, [``diagonals, ``products, ``Arche.RingSplitting.escape, ``lostEntry]),
      (``rightFromOther, [``readFirst, ``rejoin]),
      (``separateIff, [``rightFromOther, ``criterion, ``multiply]),
      (``triples, [``ringProduct, ``one_mul])] do
    let info ← getConstInfo decl
    let some body := info.value? (allowOpaque := true) | throwError "No body for {decl}"
    -- Lean can lift the structure fields into separate proofs under the same name.
    let mut used := body.getUsedConstants
    for aux in used do
      if decl.isPrefixOf aux then
        if let some field := (← getConstInfo aux).value? (allowOpaque := true) then
          used := used ++ field.getUsedConstants
    for step in steps do
      unless used.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"


-- Separate multiplication itself forces the missing right absorption.
example (e f : R) (ee : e * e = e) (ff : f * f = f)
    (ef : e * f = 0) (fe : f * e = 0) (u : e + f = 1) :
    (∀ r s, coords e f (r*s) = coords e f r * coords e f s) ↔ ∀ r, e * r = r * e :=
  separateIff ⟨ee, ff, ef, fe, u⟩
