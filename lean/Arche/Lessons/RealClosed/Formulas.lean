import Arche.Lessons.RealClosed.Closed
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Satisfiability

/-! # The language of ordered rings and the theory of real closed fields

`L` is the language with `+, ·, -, 0, 1` and `≤`; as usual in Mathlib `x < y` stands for `¬ y ≤ x`. Each
ordered field is a structure for `L` (the scoped instance `ordStructure`). `RCF` is the set of the
sentences that describe real closed fields. -/

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial
namespace Arche.Lessons.RealClosed.Formulas
open Shared Closed

/-- The language of ordered rings. -/
abbrev L : Language.{0, 0} := Language.ring.sum Language.order

/-- The structure of an ordered ring. -/
@[instance_reducible]
def ordStructure (R : Type*) [CommRing R] [LE R] : L.Structure R :=
  @Language.sumStructure _ _ R (compatibleRingOfRing R).toStructure (orderStructure R)

attribute [scoped instance] ordStructure

/-- A term of the language of rings as a term of `L`. -/
abbrev up {α : Type*} (t : Language.ring.Term α) : L.Term α := LHom.sumInl.onTerm t

/-- The formula `s ≤ t`. -/
abbrev le {α : Type*} {n : ℕ} (s t : Language.ring.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  (up s).le (up t)

/-- The formula `s = t`. -/
abbrev eq {α : Type*} {n : ℕ} (s t : Language.ring.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  (up s).bdEqual (up t)

/-- `a₀ + a₁ x + a₂ x² + …`, by Horner's rule. -/
def horner {A : Type*} [Zero A] [Add A] [Mul A] (x : A) : List A → A
  | [] => 0
  | a :: l => a + x * horner x l

/-- The axioms for the order of a field. -/
def orderAxioms : L.Theory :=
  {∀' ∀' ∀' (le (&0) (&1) ⟹ le (&0 + &2) (&1 + &2)),
    ∀' ∀' (le 0 (&0) ⟹ le 0 (&1) ⟹ le 0 (&0 * &1))}

/-- Each positive element is a square. -/
def squareAxiom : L.Sentence := ∀' (∼(le (&0) 0) ⟹ ∃' eq (&1 * &1) (&0))

/-- Each polynomial `a₀ + ⋯ + aₙ xⁿ` with `aₙ ≠ 0` has a root. -/
def rootAxiom (n : ℕ) : L.Sentence :=
  BoundedFormula.alls (n := n + 1) (∼(eq (&(Fin.last n)) 0) ⟹
    ∃' eq (horner (&(Fin.last (n + 1))) (List.ofFn fun i : Fin (n + 1) => &(i.castSucc))) 0)

/-- The sentences that describe real closed fields. -/
def RCF : L.Theory :=
  LHom.sumInl.onTheory Theory.field ∪ L.linearOrderTheory ∪ orderAxioms ∪ {squareAxiom} ∪
    rootAxiom '' {n | Odd n}

section Realize
variable {R : Type*} [CommRing R] [LE R]

instance : @OrderedStructure L R _ _ (ordStructure R) :=
  @OrderedStructure.mk _ _ _ _ (ordStructure R) fun _ => Iff.rfl

@[simp] lemma realize_up {α : Type*} (t : Language.ring.Term α) (v : α → R) :
    (up t).realize v = @Term.realize _ _ (compatibleRingOfRing R).toStructure _ v t := by
  let _ := compatibleRingOfRing R
  let _ : Language.order.Structure R := orderStructure R
  exact LHom.realize_onTerm _ _ _

@[simp] lemma realize_le {α : Type*} {n : ℕ} (s t : Language.ring.Term (α ⊕ Fin n)) (v : α → R)
    (x : Fin n → R) : (le s t).Realize v x ↔ (up s).realize (Sum.elim v x) ≤
      (up t).realize (Sum.elim v x) := Term.realize_le

@[simp] lemma realize_eq {α : Type*} {n : ℕ} (s t : Language.ring.Term (α ⊕ Fin n)) (v : α → R)
    (x : Fin n → R) : (eq s t).Realize v x ↔ (up s).realize (Sum.elim v x) =
      (up t).realize (Sum.elim v x) := BoundedFormula.realize_bdEqual _ _

end Realize

section Horner
variable {R : Type*} [CommRing R]

lemma horner_ofFn (x : R) : ∀ (n : ℕ) (a : Fin n → R),
    horner x (List.ofFn a) = ∑ i, a i * x ^ (i : ℕ)
  | 0, a => by simp [horner]
  | n + 1, a => by
    rw [List.ofFn_succ, horner, horner_ofFn x n, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma realize_horner {α : Type*} [CompatibleRing R] (v : α → R) (x : Language.ring.Term α)
    (l : List (Language.ring.Term α)) :
    (horner x l).realize v = horner (x.realize v) (l.map (Term.realize v)) := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => simp [horner, ih]

end Horner

section Axioms
variable {R : Type*} [CommRing R] [LE R]

lemma realize_orderAxioms : R ⊨ orderAxioms ↔ (∀ x y z : R, x ≤ y → x + z ≤ y + z) ∧
    ∀ x y : R, 0 ≤ x → 0 ≤ y → 0 ≤ x * y := by
  simp [orderAxioms, Theory.model_iff, Sentence.Realize, Formula.Realize, Fin.snoc]

lemma realize_squareAxiom : R ⊨ squareAxiom ↔ ∀ x : R, ¬ x ≤ 0 → ∃ y, y * y = x := by
  simp [squareAxiom, Sentence.Realize, Formula.Realize, Fin.snoc]

lemma realize_rootAxiom (n : ℕ) : R ⊨ rootAxiom n ↔ ∀ a : Fin (n + 1) → R, a (Fin.last n) ≠ 0 →
    ∃ x, ∑ i, a i * x ^ (i : ℕ) = 0 := by
  let _ := compatibleRingOfRing R
  refine BoundedFormula.realize_alls.trans (forall_congr' fun a => ?_)
  rw [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_eq, BoundedFormula.realize_ex]
  simp only [realize_eq, realize_up, realize_horner, List.map_ofFn, horner_ofFn]
  simp

end Axioms

/-- A real closed field is a model of `RCF`. -/
theorem models_RCF (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    R ⊨ RCF := by
  have h := (squaresAndOddRoots_iff_isRealClosed (R := R)).2 inferInstance
  let _ := compatibleRingOfRing R
  let _ : Language.order.Structure R := orderStructure R
  have h1 : R ⊨ (LHom.sumInl : Language.ring →ᴸ L).onTheory Theory.field :=
    (LHom.onTheory_model _ _).2 inferInstance
  have h2 : R ⊨ L.linearOrderTheory := inferInstance
  have h3 : R ⊨ orderAxioms := realize_orderAxioms.2
    ⟨fun x y z hxy => by linarith, fun x y => mul_nonneg⟩
  refine (((h1.union h2).union h3).union ?_).union ?_
  · refine Theory.model_singleton_iff.2 (realize_squareAxiom.2 fun x hx => ?_)
    obtain ⟨y, hy⟩ := h.square x (not_le.1 hx)
    exact ⟨y, by rw [← hy, sq]⟩
  · refine ⟨?_⟩
    rintro _ ⟨n, hn, rfl⟩
    refine (realize_rootAxiom n).2 fun a ha => ?_
    set f : R[X] := ∑ i : Fin (n + 1), C (a i) * X ^ (i : ℕ) with hf
    have hc : ∀ i : Fin (n + 1), f.coeff i = a i := fun i => by
      simp [hf, coeff_X_pow, Fin.val_inj]
    have hdeg : f.natDegree = n := by
      refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)) (le_natDegree_of_ne_zero ?_)
      simpa using (hc (Fin.last n)).trans_ne ha
    obtain ⟨x, hx⟩ := h.root f (hdeg ▸ hn)
    exact ⟨x, by simpa [hf, eval_finsetSum] using hx⟩

/-- A model of `RCF` is a real closed field, with the given structure. -/
theorem exists_field (M : Type*) [i : L.Structure M] (h : M ⊨ RCF) :
    ∃ (_ : Field M) (_ : LinearOrder M), IsStrictOrderedRing M ∧ IsRealClosed M ∧
      ordStructure M = i := by
  classical
  have h0 : M ⊨ (LHom.sumInl : Language.ring →ᴸ L).onTheory Theory.field :=
    h.mono fun φ hφ => .inl (.inl (.inl (.inl hφ)))
  have h1 : M ⊨ L.linearOrderTheory := h.mono fun φ hφ => .inl (.inl (.inl (.inr hφ)))
  have h2 : M ⊨ orderAxioms := h.mono fun φ hφ => .inl (.inl (.inr hφ))
  have h3 : M ⊨ squareAxiom := h.realize_of_mem _ (.inl (.inr rfl))
  have h4 : ∀ n, Odd n → M ⊨ rootAxiom n := fun n hn => h.realize_of_mem _ (.inr ⟨n, hn, rfl⟩)
  let _ : Language.ring.Structure M := (LHom.sumInl : Language.ring →ᴸ L).reduct M
  have : (LHom.sumInl : Language.ring →ᴸ L).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  have : M ⊨ Theory.field := (LHom.onTheory_model _ _).1 h0
  let F : Field M := FirstOrder.Field.fieldOfModelField M
  let O : LinearOrder M := L.linearOrderOfModels M
  have key : ordStructure M = i := by
    refine Structure.ext ?_ ?_
    · funext n f x
      rcases f with f | f
      · cases f
        · exact congrArg (Structure.funMap (L := Language.ring) addFunc) (funext fun j => by fin_cases j <;> rfl)
        · exact congrArg (Structure.funMap (L := Language.ring) mulFunc) (funext fun j => by fin_cases j <;> rfl)
        · exact congrArg (Structure.funMap (L := Language.ring) negFunc) (funext fun j => by fin_cases j; rfl)
        · exact congrArg (Structure.funMap (L := Language.ring) zeroFunc) (funext fun j => j.elim0)
        · exact congrArg (Structure.funMap (L := Language.ring) oneFunc) (funext fun j => j.elim0)
      · exact f.elim
    · funext n r x
      rcases r with r | r
      · exact r.elim
      · cases r
        exact congrArg (@Structure.RelMap L M i 2 leSymb) (funext fun j => by fin_cases j <;> rfl)
  have : IsStrictOrderedRing M := by
    rw [← key] at h2
    obtain ⟨hadd, hmul⟩ := realize_orderAxioms.1 h2
    have : IsOrderedAddMonoid M := ⟨fun x y hxy z => hadd x y z hxy, fun x y hxy z => by
      rw [add_comm z, add_comm z]; exact hadd x y z hxy⟩
    have : ZeroLEOneClass M := ⟨by
      rcases le_total (0 : M) 1 with h | h
      · exact h
      · simpa using hmul (-1) (-1) (neg_nonneg.2 h) (neg_nonneg.2 h)⟩
    exact IsStrictOrderedRing.of_mul_pos fun x y hx hy =>
      lt_of_le_of_ne (hmul x y hx.le hy.le) (mul_ne_zero hx.ne' hy.ne').symm
  refine ⟨F, O, this, squaresAndOddRoots_iff_isRealClosed.1 ⟨fun a ha => ?_, fun f hf => ?_⟩, key⟩
  · rw [← key] at h3
    obtain ⟨y, hy⟩ := realize_squareAxiom.1 h3 a (not_le.2 ha)
    exact ⟨y, by rw [← hy, sq]⟩
  · have h5 := h4 _ hf
    rw [← key] at h5
    obtain ⟨x, hx⟩ := (realize_rootAxiom _).1 h5 (fun i => f.coeff i) (by
      rw [Fin.val_last, coeff_natDegree, Ne, leadingCoeff_eq_zero]
      rintro rfl
      simp at hf)
    exact ⟨x, by rw [eval_eq_sum_range, ← hx, Finset.sum_range]⟩

end Arche.Lessons.RealClosed.Formulas
