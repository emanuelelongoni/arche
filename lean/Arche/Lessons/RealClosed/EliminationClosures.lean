import Arche.Lessons.RealClosed.SmallFields
import Arche.Lessons.TruthInStructures.Compactness

/-! # Quantifier elimination with real closures and compactness
(logic.real.elimination.proof-by-closures)

Sturm's chains with parameters are not used here. -/

open FirstOrder FirstOrder.Language
namespace Arche.Lessons.RealClosed.EliminationClosures
open Formulas Conditions OneQuantifier SmallFields TruthInStructures

universe u
variable {α β : Type u}

/-! ### Step 3: one formula -/

variable (β) in
/-- The sentences of `T` in the language with the new constants `c`, one for each element of `β`. -/
abbrev RCFc : L[[β]].Theory := (L.lhomWithConstants β).onTheory RCF

/-- The sentence `θ(c)`. -/
abbrev sent (θ : L.Formula β) : L[[β]].Sentence := Formula.equivSentence θ

/-- A model of `T` in the language with constants is a real closed field with a point `c`. -/
lemma exists_field_point (M : Type*) [L[[β]].Structure M] (h : M ⊨ RCFc β) :
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsStrictOrderedRing M) (_ : IsRealClosed M) (y : β → M),
      ∀ θ : L.Formula β, M ⊨ sent θ ↔ θ.Realize y := by
  let i : L.Structure M := (L.lhomWithConstants β).reduct M
  have : (L.lhomWithConstants β).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  have hM : M ⊨ RCF := (LHom.onTheory_model _ _).1 h
  have key := fun θ : L.Formula β => Formula.realize_equivSentence M θ
  obtain ⟨F, O, h1, h2, h3⟩ := exists_field M hM
  refine ⟨F, O, h1, h2, fun a => (L.con a : M), fun θ => ?_⟩
  rw [h3]
  exact key θ

/-- The conjunction of finitely many sentences `θ(c)` without quantifiers. -/
lemma exists_conj (s : Finset L[[β]].Sentence) (hs : ∀ σ ∈ s, ∃ θ : L.Formula β, θ.IsQF ∧ sent θ = σ) :
    ∃ δ : L.Formula β, δ.IsQF ∧ ∀ (N : Type u) [L[[β]].Structure N], N ⊨ sent δ ↔ ∀ σ ∈ s, N ⊨ σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊤, BoundedFormula.IsQF.top, fun N _ => ?_⟩
    let i : L.Structure N := (L.lhomWithConstants β).reduct N
    have : (L.lhomWithConstants β).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
    simp [sent, Formula.realize_equivSentence]
  | insert σ s _ ih =>
    obtain ⟨θ, hθ, rfl⟩ := hs σ (Finset.mem_insert_self _ _)
    obtain ⟨δ, hδ, h⟩ := ih fun σ hσ => hs σ (Finset.mem_insert_of_mem hσ)
    refine ⟨θ ⊓ δ, hθ.inf hδ, fun N _ => ?_⟩
    rw [Finset.forall_mem_insert, ← h N, sent, Formula.equivSentence_inf]
    exact Sentence.realize_inf N

/-- Step 3. If the truth of `φ(c)` depends only on the signs of the polynomials over `ℤ` at `c`, then
there is a formula `φ*` without quantifiers that is equivalent to `φ` in all real closed fields. -/
theorem exists_isQF (φ : L.Formula β) (hφ : ∀ (R R' : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    [IsRealClosed R'] (c : β → R) (c' : β → R'),
    (∀ p : Conditions.Poly β, SignType.sign (p.eval c) = SignType.sign (p.eval c')) →
      φ.Realize c → φ.Realize c') : ∃ θ : L.Formula β, θ.IsQF ∧ RCF ⊨ᵇ φ.iff θ := by
  classical
  -- `Γ`: the sentences without quantifiers that follow from `T ∪ {φ(c)}`.
  let Γ : L[[β]].Theory := {σ | ∃ θ : L.Formula β, θ.IsQF ∧ sent θ = σ ∧ RCFc β ∪ {sent φ} ⊨ᵇ sent θ}
  have h1 : RCFc β ∪ Γ ⊨ᵇ sent φ := by
    refine Theory.models_sentence_iff.2 fun M => ?_
    have hM : M ⊨ RCFc β := M.is_model.mono Set.subset_union_left
    have hMΓ : M ⊨ Γ := M.is_model.mono Set.subset_union_right
    -- `Δ`: the sentences without quantifiers that are true in the model `(R', c')`.
    let Δ : L[[β]].Theory := {σ | ∃ θ : L.Formula β, θ.IsQF ∧ sent θ = σ ∧ M ⊨ σ}
    have hsat : (RCFc β ∪ {sent φ} ∪ Δ).IsSatisfiable := by
      by_contra hn
      have hn := mt Compactness.compact hn
      unfold Theory.IsFinitelySatisfiable at hn
      push Not at hn
      obtain ⟨s, hs, hns⟩ := hn
      obtain ⟨δ, hδ, h⟩ := exists_conj (s.filter (· ∈ Δ)) fun σ hσ => by
        obtain ⟨θ, h1, h2, -⟩ := (Finset.mem_filter.1 hσ).2
        exact ⟨θ, h1, h2⟩
      have hδM : M ⊨ sent δ := (h M).2 fun σ hσ => (Finset.mem_filter.1 hσ).2.choose_spec.2.2
      -- `T ∪ {φ(c)}` implies `¬ δ`.
      have hneg : RCFc β ∪ {sent φ} ⊨ᵇ sent δ.not := by
        refine Theory.models_sentence_iff.2 fun N => ?_
        rw [show sent δ.not = (sent δ).not from Formula.equivSentence_not δ, Sentence.realize_not]
        intro hN
        have : N ⊨ (s : L[[β]].Theory) := ⟨fun {σ} hσ => by
          rcases hs hσ with hσ' | hσ'
          · exact N.is_model.realize_of_mem σ hσ'
          · exact (h N).1 hN σ (Finset.mem_filter.2 ⟨hσ, hσ'⟩)⟩
        exact hns ⟨Theory.ModelType.of _ N⟩
      have := hMΓ.realize_of_mem _ ⟨δ.not, hδ.not, rfl, hneg⟩
      rw [show sent δ.not = (sent δ).not from Formula.equivSentence_not δ, Sentence.realize_not] at this
      exact this hδM
    obtain ⟨N⟩ := hsat
    have hN : N ⊨ RCFc β := N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left)
    have hNφ : N ⊨ sent φ := N.is_model.realize_of_mem _ (.inl (.inr rfl))
    have hNΔ : ∀ θ : L.Formula β, θ.IsQF → M ⊨ sent θ → N ⊨ sent θ := fun θ hθ h =>
      N.is_model.realize_of_mem _ (.inr ⟨θ, hθ, rfl, h⟩)
    obtain ⟨_, _, _, _, c', hc'⟩ := exists_field_point M hM
    obtain ⟨_, _, _, _, c, hc⟩ := exists_field_point N hN
    have key : ∀ d : Comb β, d.Holds c' → d.Holds c := fun d h => by
      rw [← Comb.realize_toFormula, ← hc]
      exact hNΔ _ d.isQF_toFormula ((hc' _).2 ((Comb.realize_toFormula _ _).2 h))
    refine (hc' φ).2 (hφ N M c c' (fun p => ?_) ((hc φ).1 hNφ))
    rcases lt_trichotomy (p.eval c') 0 with h | h | h
    · have := key (.pos (-p)) (by rw [Comb.Holds, Poly.eval_neg, neg_pos]; exact h)
      rw [Comb.Holds, Poly.eval_neg, neg_pos] at this
      rw [sign_neg h, sign_neg this]
    · have : p.eval c = 0 := key (.zero p) h
      rw [h, this]
      simp
    · have : 0 < p.eval c := key (.pos p) h
      rw [sign_pos h, sign_pos this]
  -- Finitely many members of `Γ` are enough.
  obtain ⟨s, hs, hsφ⟩ := Compactness.consequence h1
  obtain ⟨θ, hθ, h⟩ := exists_conj (s.filter (· ∈ Γ)) fun σ hσ => by
    obtain ⟨θ, h1, h2, -⟩ := (Finset.mem_filter.1 hσ).2
    exact ⟨θ, h1, h2⟩
  refine ⟨θ, hθ, Theory.models_formula_iff.2 fun M v => ?_⟩
  let _ : (constantsOn β).Structure M := constantsOn.structure v
  have hM : M ⊨ RCFc β := (LHom.onTheory_model _ _).2 M.is_model
  have hv : ∀ ξ : L.Formula β, M ⊨ sent ξ ↔ ξ.Realize v := fun ξ => Formula.realize_equivSentence M ξ
  rw [Formula.realize_iff, ← hv, ← hv]
  constructor
  · intro hφM
    have : M ⊨ RCFc β ∪ {sent φ} := hM.union (Theory.model_singleton_iff.2 hφM)
    refine (h M).2 fun σ hσ => ?_
    obtain ⟨ξ, -, rfl, h'⟩ := (Finset.mem_filter.1 hσ).2
    exact h'.realize_sentence M
  · intro hθM
    have : M ⊨ (s : L[[β]].Theory) := ⟨fun {σ} hσ => by
      rcases hs hσ with hσ' | hσ'
      · exact hM.realize_of_mem σ hσ'
      · exact (h M).1 hθM σ (Finset.mem_filter.2 ⟨hσ, hσ'⟩)⟩
    exact hsφ.realize_sentence M

/-! ### All quantifiers -/

/-- The formula `∃ x ψ(x, y)`. -/
noncomputable def exFormula (ψ : Comb (Option β)) : L.Formula β :=
  Formula.iExs Unit (ψ.map fun o => o.elim (.inr ()) .inl : Comb (β ⊕ Unit)).toFormula

lemma realize_exFormula {R : Type*} [CommRing R] [LinearOrder R] (ψ : Comb (Option β)) (c : β → R) :
    (exFormula ψ).Realize c ↔ ∃ b : R, ψ.Holds fun o => o.elim b c := by
  rw [exFormula, Formula.realize_iExs]
  simp only [Comb.realize_toFormula, Comb.holds_map]
  have e : ∀ i : Unit → R, (Sum.elim c i ∘ fun o : Option β => o.elim (.inr ()) .inl) =
      fun o => o.elim (i ()) c := fun i => by funext o; cases o <;> rfl
  simp only [e]
  exact ⟨fun ⟨i, h⟩ => ⟨i (), h⟩, fun ⟨b, h⟩ => ⟨fun _ => b, h⟩⟩

/-- A formula without quantifiers for `∃ x ψ(x, y)`, by the second and the third step. -/
lemma exists_star (ψ : Comb (Option β)) :
    ∃ θ : L.Formula β, θ.IsQF ∧ RCF ⊨ᵇ (exFormula ψ).iff θ :=
  exists_isQF _ fun R R' _ _ _ _ _ _ _ _ c c' h => by
    rw [realize_exFormula, realize_exFormula]
    exact exists_of_same_signs h ψ

/-- A choice of this formula, as a condition. -/
noncomputable def ex (ψ : Comb (Option β)) : Comb β := ofFree (fun _ => .ff) (exists_star ψ).choose

theorem removes_ex (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    Removes.{u} R ex := by
  intro β ψ c
  obtain ⟨h1, h2⟩ := (exists_star ψ).choose_spec
  have := models_RCF R
  have h3 := h2.realize_formula R (v := c)
  rw [Formula.realize_iff, realize_exFormula] at h3
  exact (holds_ofFree_of_isQF _ h1 c).trans h3.symm

/-- The formula without quantifiers that this proof gives for `φ`. -/
noncomputable def star (φ : L.Formula α) : L.Formula α := (ofFree ex φ).toFormula

/-- logic.real.elimination.proof-by-closures. For each formula `φ` in the language of ordered rings with
the free variables `y₁, …, y_m` there is one formula without quantifiers, `star φ`, that is true for
the same `y ∈ R^m` as `φ` in every real closed field `R`, in every universe. A formula `φ` without
quantifiers is, in every ordered field, equivalent to a combination with "and" and "or" of conditions
`p(y) = 0` and `p(y) > 0` with polynomials `p` over `ℤ`. -/
theorem elimination {m : ℕ} (φ : L.Formula (Fin m)) :
    (star φ).IsQF ∧
    (∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] (y : Fin m → R),
      φ.Realize y ↔ (star φ).Realize y) ∧
    (φ.IsQF → ∀ (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (y : Fin m → R),
      φ.Realize y ↔ (ofFree (fun _ => .ff) φ).Holds y) :=
  ⟨Comb.isQF_toFormula _, fun R _ _ _ _ y =>
    ((Comb.realize_toFormula y _).trans (holds_ofFree (removes_ex R) φ y)).symm,
    fun h _ _ _ _ y => (holds_ofFree_of_isQF φ h y).symm⟩

end Arche.Lessons.RealClosed.EliminationClosures
