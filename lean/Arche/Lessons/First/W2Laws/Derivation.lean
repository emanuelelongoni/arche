import Arche.Lessons.First.W2Structures.Basic

/-! # What holds in all models can be derived

The four rules of `alg.laws.deduction`, chains of replacements, and the theorem of Birkhoff
`alg.laws.derivation`. A set of identities is a set of pairs of terms over one set `X`. -/

namespace Arche.Lessons.First.W2Laws.Derivation
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
universe s v x

variable {σ : Signature.{s}} {X : Type x}

/-! ## The definitions -/

/-- A substitution is a homomorphism `T(X) → T(X)`. -/
abbrev Subst (σ : Signature.{s}) (X : Type x) := Hom (T σ X) (T σ X)

/-- `alg.laws.deduction`. `E ⊢ t ≈ t'`: what is reached in finitely many steps by the four rules. -/
inductive Derives (E : Set (Term σ X × Term σ X)) : Term σ X → Term σ X → Prop
  /-- Rule 1, given. -/
  | given {p q} : (p, q) ∈ E → Derives E p q
  /-- Rule 2, equality. -/
  | refl (t) : Derives E t t
  | symm {t t'} : Derives E t t' → Derives E t' t
  | trans {t t' t''} : Derives E t t' → Derives E t' t'' → Derives E t t''
  /-- Rule 3, operations. -/
  | op (c : σ.Sym) {t t' : Fin (σ.places c) → Term σ X} :
      (∀ i, Derives E (t i) (t' i)) → Derives E (.app c t) (.app c t')
  /-- Rule 4, inserting. -/
  | insert (τ : Subst σ X) {t t'} : Derives E t t' → Derives E (τ t) (τ t')

/-- `u'` arises from `u` by replacing one part of the form `τ(p)` by `τ(q)`, where `p ≈ q` or
`q ≈ p` is in `E`. The part is the whole term, or it lies in one place of the outermost symbol. -/
inductive Step (E : Set (Term σ X × Term σ X)) : Term σ X → Term σ X → Prop
  | whole (τ : Subst σ X) {p q} : (p, q) ∈ E ∨ (q, p) ∈ E → Step E (τ p) (τ q)
  | inside (c : σ.Sym) (i : Fin (σ.places c)) (d : Fin (σ.places c) → Term σ X) {u u'} :
      Step E u u' → Step E (.app c (Function.update d i u)) (.app c (Function.update d i u'))

/-- A chain `t = u₀, u₁, …, u_k = t'` with `k ≥ 0`. -/
def Chain (E : Set (Term σ X × Term σ X)) (t t' : Term σ X) : Prop :=
  ∃ (k : ℕ) (u : ℕ → Term σ X), u 0 = t ∧ u k = t' ∧ ∀ j < k, Step E (u j) (u (j + 1))

/-- All identities of `E` hold in `A`. -/
def Model (E : Set (Term σ X × Term σ X)) (A : Alg.{s,v} σ) : Prop :=
  ∀ p q, (p, q) ∈ E → Holds A p q

/-- The congruence contains `E` and is respected by all substitutions. -/
def Closed (E : Set (Term σ X × Term σ X)) (κ : Cong (T σ X)) : Prop :=
  (∀ p q, (p, q) ∈ E → κ.rel p q) ∧ ∀ (τ : Subst σ X) (t t'), κ.rel t t' → κ.rel (τ t) (τ t')

variable {E : Set (Term σ X × Term σ X)}

/-! ## Step 1. The rules describe a least relation -/

/-- The relation `θ` is a congruence, by rules 2 and 3. -/
def theta (E : Set (Term σ X × Term σ X)) : Cong (T σ X) where
  rel := Derives E
  equiv := ⟨.refl, .symm, .trans⟩
  respects c _ _ h := .op c h

/-- By rules 1 and 4 it contains `E` and substitutions respect it. -/
lemma theta_closed : Closed E (theta E) := ⟨fun _ _ => .given, fun τ _ _ => .insert τ⟩

/-- A relation with these properties contains everything that is reached by the rules. -/
lemma theta_least {κ : Cong (T σ X)} (h : Closed E κ) : theta E ≤ κ := by
  intro t t' d
  induction d with
  | given m => exact h.1 _ _ m
  | refl t => exact κ.equiv.refl t
  | symm _ ih => exact κ.equiv.symm ih
  | trans _ _ ih ih' => exact κ.equiv.trans ih ih'
  | op c _ ih => exact κ.respects c _ _ ih
  | insert τ _ ih => exact h.2 τ _ _ ih

/-! ## Step 2. Chains -/

/-- Every step of a chain is derivable. -/
lemma Step.derives {u u' : Term σ X} (h : Step E u u') : Derives E u u' := by
  induction h with
  | whole τ m => exact .insert τ (m.elim .given fun m => .symm (.given m))
  | inside c i d _ ih =>
    refine .op c fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using ih
    · simpa [hj] using Derives.refl (d j)

/-- `χ ⊆ θ`. -/
lemma Chain.derives {t t' : Term σ X} (h : Chain E t t') : Derives E t t' := by
  obtain ⟨k, u, rfl, rfl, hu⟩ := h
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .trans (ih fun j hj => hu j (by omega)) (hu k (by omega)).derives

/-- A step can be reversed. -/
lemma Step.symm {u u' : Term σ X} (h : Step E u u') : Step E u' u := by
  induction h with
  | whole τ m => exact .whole τ m.symm
  | inside c i d _ ih => exact .inside c i d ih

/-- A substitution turns a step into a step. -/
lemma Step.subst (τ : Subst σ X) {u u' : Term σ X} (h : Step E u u') : Step E (τ u) (τ u') := by
  induction h with
  | whole ρ m => exact .whole (τ.comp ρ) m
  | @inside c i d u u' _ ih =>
    have e (w : Term σ X) : τ (.app c (Function.update d i w)) =
        .app c (Function.update (fun j => τ (d j)) i (τ w)) := by
      refine (τ.map_op c _).trans (congrArg (Term.app c) (funext fun j => ?_))
      exact Function.apply_update (β := fun _ => Term σ X) (fun _ => τ.toFun) d i w j
    rw [e, e]
    exact .inside c i _ ih

/-- Chains can be empty. -/
lemma Chain.refl (t : Term σ X) : Chain E t t := ⟨0, fun _ => t, rfl, rfl, by simp⟩

lemma Step.chain {t t' : Term σ X} (h : Step E t t') : Chain E t t' := by
  refine ⟨1, fun j => if j = 0 then t else t', rfl, rfl, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  simpa using h

/-- Chains can be reversed. -/
lemma Chain.symm {t t' : Term σ X} (h : Chain E t t') : Chain E t' t := by
  obtain ⟨k, u, rfl, rfl, hu⟩ := h
  refine ⟨k, fun j => u (k - j), by simp, by simp, fun j hj => ?_⟩
  have := (hu (k - (j + 1)) (by omega)).symm
  rwa [show k - (j + 1) + 1 = k - j by omega] at this

/-- Chains can be joined. -/
lemma Chain.trans {t t' t'' : Term σ X} (h : Chain E t t') (h' : Chain E t' t'') :
    Chain E t t'' := by
  obtain ⟨k, u, rfl, rfl, hu⟩ := h
  obtain ⟨l, w, hw0, rfl, hw⟩ := h'
  refine ⟨k + l, fun j => if j ≤ k then u j else w (j - k), by simp, ?_, fun j hj => ?_⟩
  · by_cases hl : l = 0
    · subst hl; simp [hw0]
    · simp [hl]
  · rcases lt_trichotomy j k with hjk | rfl | hjk
    · simpa [hjk.le, Nat.succ_le_of_lt hjk] using hu j hjk
    · simpa [hw0] using hw 0 (by omega)
    · have := hw (j - k) (by omega)
      rw [show j - k + 1 = j + 1 - k by omega] at this
      simpa [show ¬ j ≤ k by omega, show ¬ j + 1 ≤ k by omega] using this

/-- A map on terms that turns steps into steps turns chains into chains. -/
lemma Chain.map (f : Term σ X → Term σ X) (hf : ∀ u u', Step E u u' → Step E (f u) (f u'))
    {t t' : Term σ X} (h : Chain E t t') : Chain E (f t) (f t') := by
  obtain ⟨k, u, rfl, rfl, hu⟩ := h
  exact ⟨k, fun j => f (u j), rfl, rfl, fun j hj => hf _ _ (hu j hj)⟩

/-- The relation `χ` is a congruence, by the test in one place at a time. -/
def chi (E : Set (Term σ X × Term σ X)) : Cong (T σ X) where
  rel := Chain E
  equiv := ⟨.refl, .symm, .trans⟩
  respects := (respects_iff_onePlace (A := T σ X) (r := ⟨Chain E, .refl, .symm, .trans⟩)).mpr
    fun c i d _ _ h => h.map (fun w => .app c (Function.update d i w)) fun _ _ => .inside c i d

/-- `χ` contains `E`, with the identity as substitution, and substitutions respect it. -/
lemma chi_closed : Closed E (chi E) :=
  ⟨fun _ _ m => (Step.whole (idHom (T σ X)) (.inl m)).chain,
    fun τ _ _ h => h.map τ fun _ _ => .subst τ⟩

lemma derives_iff_chain (t t' : Term σ X) : Derives E t t' ↔ Chain E t t' :=
  ⟨theta_least chi_closed t t', Chain.derives⟩

/-! ## Step 3. Derivable identities hold -/

/-- `η`: the intersection of the kernels of all homomorphisms `T(X) → A`. -/
def eta (X : Type x) (A : Alg.{s,v} σ) : Cong (T σ X) := inter {α | ∃ h : Hom (T σ X) A, α = ker h}

/-- The homomorphisms on `T(X)` are the evaluations, so `η` consists of the identities of `A`. -/
lemma eta_iff {A : Alg.{s,v} σ} (u u' : Term σ X) : (eta X A).rel u u' ↔ Holds A u u' := by
  constructor
  · exact fun h a => h _ ⟨evaluation a, rfl⟩
  · rintro h _ ⟨g, rfl⟩
    change g u = g u'
    rw [evaluation_unique g u, evaluation_unique g u']
    exact h _

lemma eta_closed {A : Alg.{s,v} σ} (hA : Model E A) : Closed E (eta X A) := by
  refine ⟨fun p q m => (eta_iff p q).mpr (hA p q m), ?_⟩
  rintro τ t t' h _ ⟨g, rfl⟩
  exact h _ ⟨g.comp τ, rfl⟩

/-- Soundness, for algebras in any universe. -/
lemma sound {t t' : Term σ X} (h : Derives E t t') {A : Alg.{s,v} σ} (hA : Model E A) :
    Holds A t t' := (eta_iff t t').mp (theta_least (eta_closed hA) t t' h)

/-! ## Step 4. The algebra of classes satisfies `E` -/

lemma quotient_model : Model E (theta E).quotient := by
  intro p q m a
  choose ρ hρ using fun y => (theta E).proj_surjective (a y)
  let τ : Subst σ X := evaluation ρ
  have agree (u : Term σ X) : value a u = (theta E).proj (τ u) := by
    refine Eq.symm ((evaluation_unique ((theta E).proj.comp τ) u).trans ?_)
    exact congrArg (fun b => value b u) (funext hρ)
  rw [agree, agree]
  exact ((theta E).proj_eq _ _).mpr (.insert τ (.given m))

/-! ## Step 5. What holds is derivable -/

lemma complete {t t' : Term σ X} (h : ∀ A : Alg.{s, max s x} σ, Model E A → Holds A t t') :
    Derives E t t' := by
  have e := h _ quotient_model fun y => (theta E).proj (.var y)
  have val (u : Term σ X) : value (fun y => (theta E).proj (.var y)) u = (theta E).proj u :=
    (evaluation_unique (theta E).proj u).symm
  rw [val, val] at e
  exact ((theta E).proj_eq t t').mp e

/-- `alg.laws.derivation.proof`. (a) Derivability is the least congruence on `T(X)` that contains
`E` and is respected by all substitutions; (b) `E ⊢ t ≈ t'` exactly if there is a chain of
replacements; (c) `E ⊢ t ≈ t'` exactly if `t ≈ t'` holds in every algebra in which `E` holds, where
the algebras range over the universe of `T(X)/θ`; the last part is the direction from left to
right for algebras in any universe. -/
theorem derivation (E : Set (Term σ X × Term σ X)) :
    (∃ θ : Cong (T σ X), (∀ t t', θ.rel t t' ↔ Derives E t t') ∧ Closed E θ ∧
      ∀ κ : Cong (T σ X), Closed E κ → θ ≤ κ) ∧
    (∀ t t', Derives E t t' ↔ Chain E t t') ∧
    (∀ t t', Derives E t t' ↔ ∀ A : Alg.{s, max s x} σ, Model E A → Holds A t t') ∧
    ∀ t t', Derives E t t' → ∀ A : Alg.{s,v} σ, Model E A → Holds A t t' :=
  ⟨⟨theta E, fun _ _ => Iff.rfl, theta_closed, fun _ => theta_least⟩, derives_iff_chain,
    fun _ _ => ⟨fun h _ => sound h, complete⟩, fun _ _ h _ => sound h⟩

end Arche.Lessons.First.W2Laws.Derivation
