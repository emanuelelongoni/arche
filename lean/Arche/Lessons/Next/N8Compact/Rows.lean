import Arche.Lessons.First.W1Sentences.Semantics
import Arche.Lessons.First.W1Sentences.Quantifiers
import Arche.Lessons.First.W1Sentences.Values
import Arche.Lessons.Next.N8Compact.SpaceOfTheories
import Arche.Lessons.Next.N8Truth.Lists

/-!
# Does the compactness of products prove it all?

Certificate for `logic.compact.false-rows.witness`. The counterexample and the propositional case use the
formulas of `logic.sentences.language` and `logic.sentences.values`, in which `∧`, `∨`, `→`, `∀` and `∃`
are signs of their own. The comparison with the space of theories uses the formulas of `SpaceOfTheories`.
-/

namespace Arche.Lessons.Next.N8Compact.Rows

open Set
open Arche.Lessons.First.W1Sentences Arche.Lessons.Next.N8Truth

universe u v w

section Signs

open Syntax Semantics Lists Quantifiers

variable {L : Syntax.Language.{u, v}}

/-- The sentences of a language. -/
def Sent (L : Syntax.Language.{u, v}) : Type max u v := {φ : Formula L // IsSentence φ}

theorem sentence_union {φ ψ : Formula L} :
    φ.free ∪ ψ.free = ∅ ↔ IsSentence φ ∧ IsSentence ψ := union_empty_iff

def Sent.bot : Sent L := ⟨.bot, rfl⟩
def Sent.and (φ ψ : Sent L) : Sent L := ⟨φ.1.and ψ.1, sentence_union.2 ⟨φ.2, ψ.2⟩⟩
def Sent.or (φ ψ : Sent L) : Sent L := ⟨φ.1.or ψ.1, sentence_union.2 ⟨φ.2, ψ.2⟩⟩
def Sent.imp (φ ψ : Sent L) : Sent L := ⟨φ.1.imp ψ.1, sentence_union.2 ⟨φ.2, ψ.2⟩⟩

/-- The rules of the claim, for a map `v` from the sentences to yes (`true`) and no (`false`). -/
def Rules (v : Sent L → Bool) : Prop :=
  v .bot = false ∧ ∀ φ ψ : Sent L,
    (v (φ.and ψ) = true ↔ v φ = true ∧ v ψ = true) ∧
    (v (φ.or ψ) = true ↔ v φ = true ∨ v ψ = true) ∧
    (v (φ.imp ψ) = true ↔ v φ = false ∨ v ψ = true)

/-- Exactly the sentences with the value yes are true in the structure. -/
def Fits (v : Sent L → Bool) {M : Type w} (S : Str L M) : Prop :=
  ∀ φ : Sent L, v φ = true ↔ True' S φ.1

/-! ### Step 1 -/

/-- In the language without symbols a sentence is `⊥`, or it begins with a quantifier, or it is a
combination of shorter sentences. -/
theorem sentence_cases (φ : Sent noSymbols) : φ = .bot ∨
    (∃ x ψ, φ.1 = .all x ψ ∨ φ.1 = .ex x ψ) ∨
    ∃ ψ χ : Sent noSymbols, φ = ψ.and χ ∨ φ = ψ.or χ ∨ φ = ψ.imp χ := by
  obtain ⟨φ, hφ⟩ := φ
  cases φ with
  | bot => exact Or.inl rfl
  | eq s t =>
    -- an equation between variables has a free variable
    cases s with
    | var x =>
      have h : x ∈ (∅ : Set ℕ) := hφ ▸ Or.inl rfl
      exact h.elim
    | app f _ => exact nomatch f
  | rel r _ => exact nomatch r
  | and ψ χ =>
    have h := sentence_union.1 hφ
    exact Or.inr (Or.inr ⟨⟨ψ, h.1⟩, ⟨χ, h.2⟩, Or.inl rfl⟩)
  | or ψ χ =>
    have h := sentence_union.1 hφ
    exact Or.inr (Or.inr ⟨⟨ψ, h.1⟩, ⟨χ, h.2⟩, Or.inr (Or.inl rfl)⟩)
  | imp ψ χ =>
    have h := sentence_union.1 hφ
    exact Or.inr (Or.inr ⟨⟨ψ, h.1⟩, ⟨χ, h.2⟩, Or.inr (Or.inr rfl)⟩)
  | all x ψ => exact Or.inr (Or.inl ⟨x, ψ, Or.inl rfl⟩)
  | ex x ψ => exact Or.inr (Or.inl ⟨x, ψ, Or.inr rfl⟩)

/-- No to `⊥` and to all formulas that begin with a quantifier; the other values by the rules. For the
atomic formulas with symbols or free variables, which are no sentences here, the value is no. -/
def deny : Formula L → Bool
  | .bot | .eq _ _ | .rel _ _ | .all _ _ | .ex _ _ => false
  | .and φ ψ => deny φ && deny ψ
  | .or φ ψ => deny φ || deny ψ
  | .imp φ ψ => !deny φ || deny ψ

/-- The map `v` of the example. -/
def example' (φ : Sent L) : Bool := deny φ.1

theorem rules_example : Rules (example' (L := L)) :=
  ⟨rfl, fun φ ψ => ⟨by simp [example', Sent.and, deny], by simp [example', Sent.or, deny],
    by simp [example', Sent.imp, deny]⟩⟩

/-- `∃ x, x = x` -/
def someone : Sent L := ⟨.ex 0 (.eq (.var 0) (.var 0)), by
  simp [IsSentence, Formula.free, Term.vars]⟩

theorem someone_true {M : Type w} [Nonempty M] (S : Str L M) : True' S (someone (L := L)).1 :=
  fun _ => ⟨Classical.arbitrary M, rfl⟩

theorem no_structure {M : Type w} [Nonempty M] (S : Str L M) : ¬ Fits (example' (L := L)) S :=
  fun h => Bool.false_ne_true ((h someone).2 (someone_true S))

/-! ### Step 2, the maps that respect the rules -/

/-- The value of a sentence does not depend on the assignment. -/
theorem true_iff {M : Type w} (S : Str L M) (φ : Sent L) (a : ℕ → M) :
    True' S φ.1 ↔ φ.1.Holds S a :=
  ⟨fun h => h a, fun h b => (free_variables S φ.1 fun x hx => by
    rw [show φ.1.free = ∅ from φ.2] at hx
    exact hx.elim).1 h⟩

/-- A map that comes from a structure respects the rules. -/
theorem rules_of_fits {v : Sent L → Bool} {M : Type w} [Nonempty M] {S : Str L M} (h : Fits v S) :
    Rules v := by
  let a : ℕ → M := fun _ => Classical.arbitrary M
  have h' : ∀ φ, v φ = true ↔ φ.1.Holds S a := fun φ => (h φ).trans (true_iff S φ a)
  refine ⟨Bool.eq_false_iff.2 fun h1 => (h' _).1 h1, fun φ ψ => ⟨?_, ?_, ?_⟩⟩
  · rw [h', h', h']
    exact Iff.rfl
  · rw [h', h', h']
    exact Iff.rfl
  · rw [← Bool.not_eq_true, h', h', h']
    exact imp_iff_not_or

/-- A condition on finitely many values describes a closed set; here on three. -/
theorem closed_three {I : Type*} (P : Bool → Bool → Bool → Prop) (i j k : I) :
    IsClosed {v : I → Bool | P (v i) (v j) (v k)} := by
  have h : Continuous fun v : I → Bool => (v i, v j, v k) :=
    (continuous_apply i).prodMk ((continuous_apply j).prodMk (continuous_apply k))
  exact (isClosed_discrete {x : Bool × Bool × Bool | P x.1 x.2.1 x.2.2}).preimage h

theorem closed_rules : IsClosed {v : Sent L → Bool | Rules v} := by
  have h : {v : Sent L → Bool | Rules v} = {v | v .bot = false} ∩ ⋂ φ : Sent L, ⋂ ψ : Sent L,
      ({v | v (φ.and ψ) = true ↔ v φ = true ∧ v ψ = true} ∩
        ({v | v (φ.or ψ) = true ↔ v φ = true ∨ v ψ = true} ∩
          {v | v (φ.imp ψ) = true ↔ v φ = false ∨ v ψ = true})) := by
    ext v
    simp only [mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [h]
  refine (closed_three (fun x _ _ => x = false) Sent.bot Sent.bot Sent.bot).inter
    (isClosed_iInter fun φ => isClosed_iInter fun ψ => ?_)
  exact (closed_three (fun x y z => x = true ↔ y = true ∧ z = true) _ φ ψ).inter
    ((closed_three (fun x y z => x = true ↔ y = true ∨ z = true) _ φ ψ).inter
      (closed_three (fun x y z => x = true ↔ y = false ∨ z = true) _ φ ψ))

end Signs

/-! ### Step 2, the space of theories in the product -/

section Space

open FirstOrder FirstOrder.Language SpaceOfTheories

variable (L : FirstOrder.Language.{u, v})

/-- The rules, for the sentences of `SpaceOfTheories`. -/
def Rules' (v : L.Sentence → Bool) : Prop :=
  v ⊥ = false ∧ ∀ φ ψ : L.Sentence,
    (v (φ ⊓ ψ) = true ↔ v φ = true ∧ v ψ = true) ∧
    (v (φ ⊔ ψ) = true ↔ v φ = true ∨ v ψ = true) ∧
    (v (φ.imp ψ) = true ↔ v φ = false ∨ v ψ = true)

open Classical in
/-- The row of a point: yes to the sentences that belong to it. -/
noncomputable def row (t : Space L) (φ : L.Sentence) : Bool := decide (φ ∈ t.1)

variable {L}

theorem row_iff (t : Space L) (φ : L.Sentence) : row L t φ = true ↔ t ∈ basic φ := by
  classical exact decide_eq_true_iff

theorem row_rules (t : Space L) : Rules' L (row L t) := by
  refine ⟨Bool.eq_false_iff.2 fun h => ?_, fun φ ψ => ⟨?_, ?_, ?_⟩⟩
  · rw [row_iff, basic_bot] at h
    exact h
  · rw [row_iff, row_iff, row_iff, basic_and]
    exact Iff.rfl
  · rw [row_iff, row_iff, row_iff, basic_or]
    exact Iff.rfl
  · rw [← Bool.not_eq_true, row_iff, row_iff, row_iff]
    obtain ⟨M, _, _, rfl⟩ := exists_model t
    rw [mem_pointOf, mem_pointOf, mem_pointOf]
    exact Formula.realize_imp.trans imp_iff_not_or

/-- The topology of the space of theories is that of the product. -/
theorem row_embedding : Topology.IsEmbedding (row L) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun s t h => ?_⟩
  · refine continuous_iff_le_induced.1 (continuous_pi fun φ => ?_)
    refine continuous_discrete_rng.2 fun b => ?_
    cases b with
    | true =>
      convert isOpen_basic φ
      ext t
      exact row_iff t φ
    | false =>
      convert isOpen_basic (∼φ)
      ext t
      rw [basic_not, mem_compl_iff, ← row_iff, Bool.not_eq_true]
      rfl
  · rintro _ ⟨A, rfl⟩
    refine @isOpen_biUnion _ _ (_) _ _ fun φ _ => ?_
    refine isOpen_induced_iff.2 ⟨{v | v φ = true}, ?_, ?_⟩
    · exact (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply (A := fun _ : L.Sentence => Bool) φ)
    · ext t
      exact row_iff t φ
  · refine Subtype.ext (Set.ext fun φ => ?_)
    have h1 := row_iff s φ
    rw [h, row_iff] at h1
    exact h1.symm

/-- That the space of theories is compact means that it is closed in the product. -/
theorem compact_iff : CompactSpace (Space L) ↔ IsClosed (range (row L)) := by
  rw [← isCompact_univ_iff, row_embedding.isCompact_iff, image_univ]
  exact ⟨IsCompact.isClosed, IsClosed.isCompact⟩

end Space

/-! ### Sentences built from letters -/

section Letters

open Values

/-- The rules for the formulas of `logic.sentences.values`. -/
def LetterRules (v : PForm → Bool) : Prop :=
  v .bot = false ∧ ∀ A B : PForm,
    (v (A.and B) = true ↔ v A = true ∧ v B = true) ∧
    (v (A.or B) = true ↔ v A = true ∨ v B = true) ∧
    (v (A.imp B) = true ↔ v A = false ∨ v B = true)

/-- Every such map comes from the values of the letters. -/
theorem from_letters {v : PForm → Bool} (h : LetterRules v) (A : PForm) :
    v A = A.value fun i => v (.var i) := by
  induction A with
  | var i => rfl
  | bot => exact h.1
  | and A B ha hb =>
    rw [Bool.eq_iff_iff, (h.2 A B).1, ha, hb]
    simp only [PForm.value]
    cases A.value _ <;> cases B.value _ <;> simp
  | or A B ha hb =>
    rw [Bool.eq_iff_iff, (h.2 A B).2.1, ha, hb]
    simp only [PForm.value]
    cases A.value _ <;> cases B.value _ <;> simp
  | imp A B ha hb =>
    rw [Bool.eq_iff_iff, (h.2 A B).2.2, ha, hb]
    simp only [PForm.value]
    cases A.value _ <;> cases B.value _ <;> simp

theorem letters_rules (a : ℕ → Bool) : LetterRules fun A => A.value a := by
  refine ⟨rfl, fun A B => ⟨?_, ?_, ?_⟩⟩ <;> simp only [PForm.value] <;>
    cases A.value a <;> cases B.value a <;> simp

theorem closed_letterRules : IsClosed {v : PForm → Bool | LetterRules v} := by
  have h : {v : PForm → Bool | LetterRules v} = {v | v .bot = false} ∩ ⋂ A : PForm, ⋂ B : PForm,
      ({v | v (A.and B) = true ↔ v A = true ∧ v B = true} ∩
        ({v | v (A.or B) = true ↔ v A = true ∨ v B = true} ∩
          {v | v (A.imp B) = true ↔ v A = false ∨ v B = true})) := by
    ext v
    simp only [mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [h]
  refine (closed_three (fun x _ _ => x = false) PForm.bot PForm.bot PForm.bot).inter
    (isClosed_iInter fun A => isClosed_iInter fun B => ?_)
  exact (closed_three (fun x y z => x = true ↔ y = true ∧ z = true) _ A B).inter
    ((closed_three (fun x y z => x = true ↔ y = true ∨ z = true) _ A B).inter
      (closed_three (fun x y z => x = true ↔ y = false ∨ z = true) _ A B))

/-- The compactness theorem for these sentences, from the compactness of the product alone. -/
theorem letters_compact (T : Set PForm)
    (h : ∀ T₀ : Finset PForm, (T₀ : Set PForm) ⊆ T → ∃ a, ∀ A ∈ T₀, A.value a = true) :
    ∃ a, ∀ A ∈ T, A.value a = true := by
  classical
  obtain ⟨v, hv, hT⟩ := closed_letterRules.isCompact.inter_iInter_nonempty
    (fun A : T => {v | v A.1 = true})
    (fun A => closed_three (fun x _ _ => x = true) A.1 A.1 A.1) fun s => by
      obtain ⟨a, ha⟩ := h (s.image Subtype.val) (by
        intro A hA
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hA
        exact B.2)
      exact ⟨_, letters_rules a, mem_iInter₂.2 fun A hA => ha _ (Finset.mem_image_of_mem _ hA)⟩
  exact ⟨fun i => v (.var i), fun A hA => (from_letters hv A).symm.trans (mem_iInter.1 hT ⟨A, hA⟩)⟩

end Letters

open Syntax Quantifiers in
/-- Certifies `logic.compact.false-rows.witness`.
* Step 1: in the language without symbols a sentence is `⊥`, or it begins with a quantifier, or it is a
  combination of shorter sentences. The map `example'` says no to `⊥` and to the sentences that begin
  with a quantifier, and it respects the rules. It says no to `∃ x, x = x`, which is true in every
  nonempty structure. So there is no structure in which exactly the sentences with the value yes are
  true, and the claim is false.
* Step 2: for every language the set of all maps from the sentences to `{yes, no}` is compact, the maps
  that respect the rules form a closed subset, and this subset is compact. The maps that come from
  structures belong to it, but not all of its members come from structures (language without symbols).
* The space of theories is embedded in the product, with values that respect the rules. That it is
  compact means that its image is closed, and this is true.
* For sentences built from letters every map that respects the rules comes from exactly one assignment of
  values to the letters, and a set of such sentences is satisfiable as soon as each finite part of it
  is. -/
theorem false_rows :
    ((∀ φ : Sent noSymbols, φ = .bot ∨ (∃ x ψ, φ.1 = .all x ψ ∨ φ.1 = .ex x ψ) ∨
        ∃ ψ χ : Sent noSymbols, φ = ψ.and χ ∨ φ = ψ.or χ ∨ φ = ψ.imp χ) ∧
      (∃ v : Sent noSymbols → Bool, Rules v ∧
        (∀ φ, (∃ x ψ, φ.1 = .all x ψ ∨ φ.1 = .ex x ψ) → v φ = false) ∧ v someone = false ∧
        ∀ (M : Type w) [Nonempty M] (S : Str noSymbols M),
          Lists.True' S someone.1 ∧ ¬ ∀ φ, v φ = true ↔ Lists.True' S φ.1)) ∧
    (∀ L : Syntax.Language.{u, v}, CompactSpace (Sent L → Bool) ∧ IsClosed {v : Sent L → Bool | Rules v} ∧
      IsCompact {v : Sent L → Bool | Rules v} ∧
      ∀ (v : Sent L → Bool) (M : Type w) [Nonempty M] (S : Str L M), Fits v S → Rules v) ∧
    (∀ L : FirstOrder.Language.{u, v}, Topology.IsEmbedding (row L) ∧ (∀ t, Rules' L (row L t)) ∧
      (CompactSpace (SpaceOfTheories.Space L) ↔ IsClosed (range (row L))) ∧
      IsClosed (range (row L))) ∧
    (∀ v : Values.PForm → Bool, LetterRules v → ∃! a : ℕ → Bool, ∀ A, v A = A.value a) ∧
    ∀ T : Set Values.PForm, (∀ T₀ : Finset Values.PForm, (T₀ : Set Values.PForm) ⊆ T →
      ∃ a, ∀ A ∈ T₀, A.value a = true) → ∃ a, ∀ A ∈ T, A.value a = true := by
  refine ⟨⟨sentence_cases, example', rules_example, ?_, rfl, fun M _ S =>
      ⟨someone_true S, no_structure S⟩⟩,
    fun L => ⟨inferInstance, closed_rules, closed_rules.isCompact, fun v M _ S => rules_of_fits⟩,
    fun L => ⟨row_embedding, row_rules, compact_iff, compact_iff.1 SpaceOfTheories.compact⟩,
    fun v hv => ⟨_, from_letters hv, fun a ha => funext fun i => (ha (.var i)).symm⟩,
    letters_compact⟩
  rintro ⟨φ, hφ⟩ ⟨x, ψ, rfl | rfl⟩ <;> rfl

end Arche.Lessons.Next.N8Compact.Rows
