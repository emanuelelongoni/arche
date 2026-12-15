import Arche.Lessons.Rings.Residues

open Arche.Residues

example {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    {rel : ι → ι → Prop} (d : ∀ i j, rel i j → R j →+* R i)
    {B : Type*} [CommRing B] (f : ∀ i, B →+* R i)
    (h : ∀ i j (e : rel i j) b, d i j e (f j b) = f i b) :
    ∃! F : B →+* families d, ∀ i b, (F b).val i = f i b :=
  uniqueLift d f h

example {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    complete I x = 0 ↔ ∀ r : ℕ, x ∈ I ^ r :=
  kernel I x

example {p : ℕ} (hp : p.Prime) (x : families (reducePower p)) (r : ℕ) :
    ((representatives hp.pos) x).val r = (x.val r).val := rfl

example {p : ℕ} (hp : p.Prime) (a : ℕ → Fin p) (r : ℕ) :
    ((digitsEquiv hp.pos) a).val r = ∑ i ∈ Finset.range r, p^i * (a i).val := rfl

example {p : ℕ} (hp : p.Prime) (A : Readings p) (r : ℕ) :
    (((digitsEquiv hp.pos).symm A) r).val = A.val (r + 1) / p ^ r := rfl

example {p : ℕ} (hp : p.Prime) (A : Readings p) :
    ∃! a : ℕ → Fin p, ∀ r, A.val r = ∑ i ∈ Finset.range r, p^i * (a i).val :=
  uniqueDigits hp.pos A

example {p : ℕ} (hp : p.Prime) (x : families reduceAll) (r : ℕ) :
    (restrict hp.pos x).val r = x.val ⟨p ^ r, pow_pos hp.pos r⟩ :=
  restrictAt hp.pos x r

example {p : ℕ} (hp : p.Prime) : 1 < p + 1 ∧ ∀ r : ℕ, ¬p + 1 ∣ p ^ r :=
  miss hp.pos

example : ¬∃ A : Readings 3, A.val 3 = 14 ∧ A.val 4 = 50 :=
  noExtension

example : ∀ A : Readings 2, A.val 3 = 5 → A.val 2 = 1 :=
  restoreColumn

example {p : ℕ} (hp : p.Prime) (x : families (reducePower p)) :
    ∃! a : ℕ → Fin p, ∀ r, (x.val r).val = ∑ i ∈ Finset.range r, p^i * (a i).val :=
  padicExpansion hp x

example (p s r : ℕ) (h : s ≤ r) (z : ℤ) :
    reducePower p s r h
      (stage p r (Ideal.Quotient.mk _ z)) =
      stage p s (reduceIdeal (Ideal.span {(p : ℤ)}) s r h (Ideal.Quotient.mk _ z)) :=
  stageReduction p s r h z

example (p : ℕ) (x : families (reducePositive p)) (r : ℕ) :
    ((classBlank p) x).val (r+1) = x.val r := rfl

example (p : ℕ) (x : families (reducePower p)) :
    (classBlank p) ((classBlank p).symm x) = x := (classBlank p).apply_symm_apply x

-- Retain the actual construction and the two different return arguments.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``uniqueLift, [``pack]), (``idealArrows, [``Ideal.Quotient.factor_comp]),
      (``kernel, [``Ideal.Quotient.eq_zero_iff_mem]),
      (``splitReport, [``Nat.mod_add_div]),
      (``bounded, [``Arche.Residues.append]),
      (``forget, [``pow_dvd_pow, ``Nat.add_mul_mod_self_left]),
      (``recoverReadings, [``splitReport]), (``recoverDigits, [``Nat.add_mul_div_left, ``bounded]),
      (``uniqueDigits, [``recoverReadings, ``recoverDigits]),
      (``padicExpansion, [``uniqueDigits, ``representatives]),
      (``integerUnique, [``uniqueLift]), (``allLimit, [``uniqueLift]),
      (``miss, [``Nat.Coprime.pow_right, ``Nat.Coprime.eq_one_of_dvd])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
  for decl in [``uniqueLift, ``idealArrows, ``kernel, ``powerIdeal, ``stageReduction,
      ``classBlank, ``withBlank, ``representatives, ``digitsEquiv, ``padicExpansion,
      ``fullArrows, ``common, ``allLimit, ``restrictAt, ``miss, ``integerUnique,
      ``regroup, ``badSlip, ``noExtension, ``fixedSlip, ``binarySlip, ``restoreColumn] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
