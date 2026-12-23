import Arche.Lessons.TypesOfModels.Type
import Arche.Lessons.TypesOfModels.Omitting
import Arche.Lessons.TypesOfModels.Saturated

/-! `logic.types.ryll-nardzewski.proof`: theories with one countable model. -/

namespace Arche.Lessons.TypesOfModels.RyllNardzewski
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal
open Arche.Lessons.TypesOfModels.Type (box)
universe u v w w'
variable {L : FirstOrder.Language.{u,v}} {T : L.Theory}

/-- Two tuples lie in the same orbit of the automorphisms. -/
def orbit (L : FirstOrder.Language.{u,v}) (M : Type w) [L.Structure M] (n : ℕ) :
    Setoid (Fin n → M) where
  r a b := ∃ e : M ≃[L] M, ∀ i, e (a i) = b i
  iseqv := ⟨fun _ => ⟨FirstOrder.Language.Equiv.refl L M,fun _ => rfl⟩,
    fun ⟨e,h⟩ => ⟨e.symm,fun i => by rw [← h i]; exact e.symm_apply_apply _⟩,
    fun ⟨e,h⟩ ⟨f,k⟩ => ⟨f.comp e,fun i => by rw [← k i, ← h i]; rfl⟩⟩

/-- An isomorphism preserves types. -/
lemma tp_equiv {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N] {α : Type*}
    (e : M ≃[L] N) (a : α → M) : tp L (e ∘ a) = tp L a := by
  ext φ; exact StrongHomClass.realize_formula e φ

/-- A sentence `∀ x χ` passes between the models of a complete theory. -/
lemma transfer (complete : T.IsComplete) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type w'} [L.Structure N] [Nonempty N] [N ⊨ T] {n : ℕ} (χ : L.Formula (Fin n))
    (h : ∀ a : Fin n → M, χ.Realize a) (b : Fin n → N) : χ.Realize b := by
  let σ : L.Sentence := (χ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n)).iAlls (Fin n)
  have hM : M ⊨ σ := by
    simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
      Sum.elim_comp_inr]
    exact h
  have hN : N ⊨ σ :=
    (elementarilyEquivalent_iff.mp (Saturated.equivalent complete M N) σ).mp hM
  simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.elim_comp_inr] at hN
  exact hN b

/-- Complete types are equal as soon as one contains the other. -/
lemma eq_of_forms_subset {n : ℕ} {P Q : Sn T n} (h : forms P ⊆ forms Q) : P = Q := by
  apply forms_injective
  obtain ⟨M,b,hb⟩ := exists_tuple Q
  rw [hb] at h ⊢
  exact eq_tp (isComplete_iff.mpr ⟨P,rfl⟩).2 h

/-- The idea of the proof: `p` is isolated exactly if `{p} = [φ]` for a formula. -/
lemma isolated_iff {n : ℕ} (P : Sn T n) : Isolated T (forms P) ↔ ∃ φ, box T n φ = {P} := by
  constructor
  · rintro ⟨φ,⟨M,a,ha⟩,h⟩
    refine ⟨φ,Set.eq_singleton_iff_unique_mem.mpr ⟨?_,fun Q hQ => ?_⟩⟩
    · have e : P = T.typeOf a := eq_of_forms_subset (by
        rw [tp_forms]; exact fun ψ hψ => h ψ hψ M a (ha φ rfl))
      change φ ∈ forms P
      rw [e, tp_forms]; exact ha φ rfl
    · obtain ⟨N,b,hb⟩ := exists_tuple Q
      change φ ∈ forms Q at hQ
      rw [hb] at hQ
      exact (eq_of_forms_subset (by rw [hb]; exact fun ψ hψ => h ψ hψ N b hQ)).symm
  · rintro ⟨φ,h⟩
    obtain ⟨M,a,ha⟩ := exists_tuple P
    have m : φ ∈ forms P := (Set.ext_iff.mp h P).mpr rfl
    refine ⟨φ,⟨M,a,?_⟩,fun ψ hψ N b hb => ?_⟩
    · rintro _ rfl; rw [ha] at m; exact m
    · have : T.typeOf b ∈ box T n φ := by
        change φ ∈ forms (T.typeOf b); rw [tp_forms]; exact hb
      rw [h] at this
      rw [← Set.mem_singleton_iff.mp this, tp_forms] at hψ
      exact hψ

section
variable (hL : L.card ≤ ℵ₀) (complete : T.IsComplete)
  (inf : ∃ M : Theory.ModelType.{u,v,max u v} T, Infinite M)
include hL complete inf

omit hL in
/-- All models are infinite. -/
lemma large (M : Theory.ModelType.{u,v,max u v} T) : Infinite M := by
  obtain ⟨A,_⟩ := inf
  exact (Saturated.equivalent complete A M).infinite_iff.mp inferInstance

/-- logic.types.ryll-nardzewski.proof, step 1. -/
theorem isolated_of_unique
    (a : ∀ M N : Theory.ModelType.{u,v,max u v} T, Countable M → Infinite M → Countable N →
      Infinite N → Nonempty (M ≃[L] N)) {n : ℕ} (P : Sn T n) : Isolated T (forms P) := by
  by_contra no
  -- one countable model realises the type
  obtain ⟨M,b,hb⟩ := exists_tuple P
  have := large complete inf M
  obtain ⟨E,hE,cE⟩ := down hL (Set.range b) (Set.countable_range b)
  have : E ⊨ T := (E.theory_model_iff T).mpr inferInstance
  let c : Fin n → E := fun i => ⟨b i,hE ⟨i,rfl⟩⟩
  have hc : tp L c = forms P := by
    rw [hb]; ext φ; exact (E.subtype.map_formula φ c).symm
  -- another one omits it
  obtain ⟨N,_,hN⟩ := Omitting.omitting complete.1 hL (ι := Unit) (fun _ => forms P) fun _ => no
  obtain ⟨e⟩ := a (ModelType.of T E) N cE (large complete inf _) inferInstance
    (large complete inf _)
  refine hN () ⟨e ∘ c,fun φ hφ => ?_⟩
  rw [← hc] at hφ
  exact (Set.ext_iff.mp (tp_equiv e c) φ).mpr hφ

omit hL inf in
/-- logic.types.ryll-nardzewski.proof, step 2. -/
theorem finite_of_isolated {n : ℕ} (b : ∀ P : Sn T n, Isolated T (forms P)) :
    Finite (Sn T n) := by
  obtain ⟨_,_,clopen⟩ := Type.space T n complete.1
  have op (P : Sn T n) : IsOpen ({P} : Set (Sn T n)) := by
    obtain ⟨φ,h⟩ := (isolated_iff P).mp (b P)
    exact ((clopen _).mpr ⟨φ,h⟩).isOpen
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun P : Sn T n => ({P} : Set _)) op
    (fun P _ => Set.mem_iUnion.mpr ⟨P,rfl⟩)
  refine Set.finite_univ_iff.mp (t.finite_toSet.subset fun P _ => ?_)
  obtain ⟨Q,hQ,e⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ P))
  exact Set.mem_singleton_iff.mp e ▸ hQ

omit hL inf in
/-- logic.types.ryll-nardzewski.proof, step 3: all models are `ω`-saturated. -/
theorem saturated_of_finite (c : ∀ n, 1 ≤ n → Finite (Sn T n))
    (M : Theory.ModelType.{u,v,max u v} T) : OmegaSaturated L M := by
  refine Saturated.saturated_of_solve fun m a q hq => ?_
  -- a tuple that realises the type in an elementary extension
  obtain ⟨p,hp,sub⟩ := Saturated.toOver a hq
  obtain ⟨N,_,f,hf⟩ := Realising.extension L M
  have : N ⊨ T := (f.theory_model_iff T).mp inferInstance
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  obtain ⟨y,hy⟩ := hf _ _ p hp
  let r : Fin m ⊕ Fin 1 → Fin (m+1) := Sum.elim Fin.castSucc fun _ => Fin.last m
  let P : Sn T (m+1) := T.typeOf (Fin.snoc (f ∘ a) (y 0) : Fin (m+1) → N)
  -- it is isolated, as the space is finite and Hausdorff
  obtain ⟨_,_,clopen⟩ := Type.space T (m+1) complete.1
  have := c (m+1) (Nat.le_add_left _ _)
  obtain ⟨θ,hθ⟩ := (clopen {P}).mp (isClopen_discrete _)
  let s : Fin (m+1) → Fin m ⊕ Fin 1 := Fin.snoc Sum.inl (Sum.inr 0)
  have es {X : Type _} (g : Fin m → X) (z : X) : (Sum.elim g fun _ : Fin 1 => z) ∘ s =
      (Fin.snoc g z : Fin (m+1) → X) := by
    refine funext (Fin.lastCases ?_ fun i => ?_) <;> simp [s]
  have es' (z : M) : (Sum.elim a fun _ : Fin 1 => z) ∘ s = (Fin.snoc a z : Fin (m+1) → M) := by
    refine funext (Fin.lastCases ?_ fun i => ?_) <;> simp [s]
  have θP : θ ∈ forms P := (Set.ext_iff.mp hθ P).mpr rfl
  have exN : (exOne (θ.relabel s)).Realize (f ∘ a) := by
    refine (exOne_iff _ _).mpr ⟨y 0,?_⟩
    rw [Formula.realize_relabel, es]
    rw [tp_forms] at θP; exact θP
  obtain ⟨z,hz⟩ := (exOne_iff _ _).mp ((f.map_formula' _ a).mp exN)
  rw [Formula.realize_relabel, es'] at hz
  have same : T.typeOf (Fin.snoc a z : Fin (m+1) → M) = P := by
    have : T.typeOf (Fin.snoc a z : Fin (m+1) → M) ∈ box T (m+1) θ := by
      change θ ∈ forms (T.typeOf (Fin.snoc a z : Fin (m+1) → M)); rw [tp_forms]; exact hz
    rw [hθ] at this; exact this
  refine ⟨z,fun ψ hψ => ?_⟩
  obtain ⟨φ,hφ,e⟩ := sub ψ hψ
  have one := hy φ hφ
  rw [e, Formula.realize_relabel] at one
  have := Set.ext_iff.mp (congrArg forms same) (ψ.relabel r)
  rw [tp_forms, tp_forms] at this
  simp only [tp, Set.mem_ofPred_eq, Formula.realize_relabel] at this
  have two := this.mpr (by
    convert one using 1
    ext (i|i)
    · simp [r]
    · simpa [r] using congrArg y (Subsingleton.elim _ _))
  convert two using 1
  ext (i|i) <;> simp [r]

omit hL inf in
/-- logic.types.ryll-nardzewski.proof, step 3: at most `|S_n(T)|` orbits. -/
theorem orbits_of_finite (c : ∀ n, 1 ≤ n → Finite (Sn T n))
    (M : Theory.ModelType.{u,v,max u v} T) [Countable M] {n : ℕ} (hn : 1 ≤ n) :
    Finite (Quotient (orbit L M n)) := by
  have := c n hn
  have sat := saturated_of_finite complete c M
  have resp (a b : Fin n → M) (h : (orbit L M n) a b) : T.typeOf a = T.typeOf b := by
    obtain ⟨e,he⟩ := h
    apply forms_injective
    rw [tp_forms, tp_forms, ← show e ∘ a = b from funext he, tp_equiv]
  refine Finite.of_injective (Quotient.lift (fun a : Fin n → M => T.typeOf a) resp) ?_
  rintro ⟨a⟩ ⟨b⟩ h
  apply Quotient.sound
  have : tp L a = tp L b := by rw [← tp_forms (T := T), ← tp_forms (T := T)]; exact congrArg forms h
  exact Saturated.unique sat sat a b this

omit hL inf in
/-- logic.types.ryll-nardzewski.proof, step 4. -/
theorem finite_of_orbits (M : Theory.ModelType.{u,v,max u v} T) {n : ℕ}
    (d : Finite (Quotient (orbit L M n))) : Finite (Sn T n) := by
  classical
  -- finitely many types are realised in `M`
  let R : Set (Sn T n) := Set.range fun a : Fin n → M => T.typeOf a
  have finR : R.Finite := by
    refine (Set.finite_range fun o : Quotient (orbit L M n) => T.typeOf o.out).subset ?_
    rintro _ ⟨a,rfl⟩
    refine ⟨Quotient.mk _ a,?_⟩
    obtain ⟨e,he⟩ : (orbit L M n) (Quotient.mk (orbit L M n) a).out a := Quotient.mk_out a
    apply forms_injective
    dsimp only
    rw [tp_forms, tp_forms, ← tp_equiv e, show e ∘ _ = a from funext he]
  have := finR.to_subtype
  -- formulas that separate them
  have sep (P Q : R) : ∃ χ, χ ∈ forms P.val ∧ (Q ≠ P → χ ∉ forms Q.val) := by
    by_cases h : Q = P
    · obtain ⟨N,b,hb⟩ := exists_tuple P.val
      exact ⟨⊤,by rw [hb]; exact Formula.realize_top.mpr trivial,fun n => (n h).elim⟩
    · by_contra! all
      exact h (Subtype.ext (eq_of_forms_subset fun ψ hψ => (all ψ hψ).2)).symm
  choose χ mem out using sep
  let φ (P : R) : L.Formula (Fin n) := Formula.iInf (χ P)
  have inP (P : R) (a : Fin n → M) (h : T.typeOf a = P.val) : (φ P).Realize a := by
    refine Formula.realize_iInf.mpr fun Q => ?_
    have := mem P Q
    rw [← h, tp_forms] at this; exact this
  have only (P : R) (a : Fin n → M) (h : (φ P).Realize a) : T.typeOf a = P.val := by
    by_contra ne
    let Q : R := ⟨T.typeOf a,a,rfl⟩
    refine out P Q (fun e => ne (congrArg Subtype.val e)) ?_
    change χ P Q ∈ forms (T.typeOf a)
    rw [tp_forms]; exact Formula.realize_iInf.mp h Q
  -- every type contains some `φ P`, and then it is `P`
  refine Set.finite_univ_iff.mp (finR.subset fun Q _ => ?_)
  obtain ⟨N,b,hb⟩ := exists_tuple Q
  have cover : ∃ P : R, (φ P).Realize b := by
    refine Formula.realize_iSup.mp (transfer complete (M := M) (Formula.iSup φ) (fun a => ?_) b)
    exact Formula.realize_iSup.mpr ⟨⟨T.typeOf a,a,rfl⟩,inP _ a rfl⟩
  obtain ⟨P,hP⟩ := cover
  have : P.val = Q := eq_of_forms_subset fun ψ hψ => by
    rw [hb]
    refine Formula.realize_imp.mp (transfer complete (M := M) ((φ P).imp ψ) (fun a => ?_) b) hP
    refine Formula.realize_imp.mpr fun h => ?_
    rw [← only P a h, tp_forms] at hψ; exact hψ
  exact this ▸ P.property

/-- logic.types.ryll-nardzewski.proof: the four conditions are equivalent. -/
theorem certificate : List.TFAE [
    ∀ M N : Theory.ModelType.{u,v,max u v} T, Countable M → Infinite M → Countable N →
      Infinite N → Nonempty (M ≃[L] N),
    ∀ n, 1 ≤ n → ∀ p : Set (L.Formula (Fin n)), IsComplete T p → Isolated T p,
    ∀ n, 1 ≤ n → Finite (Sn T n),
    ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ Infinite M ∧
      ∀ n, 1 ≤ n → Finite (Quotient (orbit L M n))] := by
  tfae_have 1 → 2 := fun a n _ p hp => by
    obtain ⟨P,rfl⟩ := isComplete_iff.mp hp
    exact isolated_of_unique hL complete inf a P
  tfae_have 2 → 3 := fun b n hn => finite_of_isolated complete fun P =>
    b n hn _ (isComplete_iff.mpr ⟨P,rfl⟩)
  tfae_have 3 → 1 := fun c M N _ _ _ _ => by
    obtain ⟨e,_⟩ := Saturated.unique (saturated_of_finite complete c M)
      (saturated_of_finite complete c N) Fin.elim0 Fin.elim0
      ((Saturated.tp_empty _ _).mpr (Saturated.equivalent complete M N))
    exact ⟨e⟩
  tfae_have 3 → 4 := fun c => by
    obtain ⟨A,_⟩ := inf
    obtain ⟨S,_,cS⟩ := down hL (∅ : Set A) Set.countable_empty
    have : S ⊨ T := (S.theory_model_iff T).mpr inferInstance
    refine ⟨ModelType.of T S,cS,large complete ⟨A,inferInstance⟩ _,fun n hn => ?_⟩
    exact @orbits_of_finite _ _ complete c (ModelType.of T S) cS n hn
  tfae_have 4 → 3 := fun ⟨M,_,_,d⟩ n hn => finite_of_orbits complete M (d n hn)
  tfae_finish
end

end Arche.Lessons.TypesOfModels.RyllNardzewski
