import Arche.Lessons.ProofTheory.Intuitionistic

/-! `logic.proof-theory.existence.proof`: Kleene's supported formulas. -/
namespace Arche.Lessons.ProofTheory.Existence

open FirstOrder Intuitionistic Form
universe u v
variable {L : Language.{u,v}}

/-- The number of logical signs. Inserting terms does not change it. -/
def size : Form L → ℕ
  | .atom _ _ | .bot => 0
  | .and A B | .or A B | .imp A B => size A + size B + 1
  | .all A | .ex A => size A + 1

lemma size_subst (σ : ℕ → L.Term ℕ) (A : Form L) : size (A.subst σ) = size A := by
  induction A generalizing σ with
  | atom R ts | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb => simp only [subst, size, ha, hb]
  | all A ih | ex A ih => simp only [subst, size, ih]

/-- Step 1: when a closed formula is supported. -/
def Supported : Form L → Prop
  | .atom R ts => ∅ ⊢ᵢ atom R ts
  | .bot => ∅ ⊢ᵢ (bot : Form L)
  | .and A B => Supported A ∧ Supported B
  | .or A B => (Supported A ∧ ∅ ⊢ᵢ A) ∨ (Supported B ∧ ∅ ⊢ᵢ B)
  | .imp A B => (Supported A ∧ ∅ ⊢ᵢ A) → Supported B
  | .all A => ∀ t : L.Term Empty, Supported (A.inst (emb t))
  | .ex A => ∃ t : L.Term Empty, Supported (A.inst (emb t)) ∧ ∅ ⊢ᵢ A.inst (emb t)
termination_by A => size A
decreasing_by all_goals simp only [size, size_subst]; omega

/-- The end of step 1. -/
lemma not_supported_bot : ¬ Supported (bot : Form L) := by
  rw [Supported]
  exact not_bot

/-- Closed terms are inserted for all free variables. -/
abbrev close (σ : ℕ → L.Term Empty) (A : Form L) : Form L := A.subst fun n => emb (σ n)

lemma close_scons (t : L.Term Empty) (σ : ℕ → L.Term Empty) (A : Form L) :
    (A.subst (up fun n => emb (σ n))).inst (emb t) = close (scons t σ) A := by
  rw [subst_up_inst]
  congr 1
  funext n
  cases n <;> rfl

lemma close_lift (t : L.Term Empty) (σ : ℕ → L.Term Empty) (A : Form L) :
    close (scons t σ) A.lift = close σ A := subst_subst _ _ _

lemma close_inst (σ : ℕ → L.Term Empty) (A : Form L) (t : L.Term ℕ) (s : L.Term Empty)
    (hs : emb s = t.subst fun n => emb (σ n)) : close σ (A.inst t) = close (scons s σ) A := by
  rw [close, inst_subst, ← hs, close_scons]

/-- Every term with closed terms inserted is closed. -/
lemma closed_term (σ : ℕ → L.Term Empty) (t : L.Term ℕ) :
    emb (t.subst σ) = t.subst fun n => emb (σ n) := by
  induction t with
  | var n => rfl
  | func f ts ih =>
    simp only [emb, Language.Term.subst, Language.Term.relabel] at ih ⊢
    simp only [ih]

/-- What is deduced also becomes provable. -/
lemma provable {Γ : Set (Form L)} {A : Form L} (h : Γ ⊢ᵢ A) (σ : ℕ → L.Term Empty)
    (hΓ : ∀ B ∈ Γ, Supported (close σ B) ∧ ∅ ⊢ᵢ close σ B) : ∅ ⊢ᵢ close σ A := by
  refine (h.substitute _).cut ?_
  rintro _ ⟨B, hB, rfl⟩
  exact (hΓ B hB).2

/-- Step 2: if the assumptions become supported and provable, the conclusion becomes supported. -/
theorem supported {Γ : Set (Form L)} {A : Form L} (h : Γ ⊢ᵢ A) (σ : ℕ → L.Term Empty)
    (hΓ : ∀ B ∈ Γ, Supported (close σ B) ∧ ∅ ⊢ᵢ close σ B) : Supported (close σ A) := by
  have lif : ∀ {Γ : Set (Form L)} {σ : ℕ → L.Term Empty} (t : L.Term Empty),
      (∀ B ∈ Γ, Supported (close σ B) ∧ ∅ ⊢ᵢ close σ B) →
      ∀ B ∈ lift '' Γ, Supported (close (scons t σ) B) ∧ ∅ ⊢ᵢ close (scons t σ) B := by
    rintro Γ σ t h _ ⟨B, hB, rfl⟩
    rw [close_lift]
    exact h B hB
  induction h generalizing σ with
  | ax h => exact (hΓ _ h).1
  | impI _ ih =>
    rw [close, subst, Supported]
    exact fun a => ih σ (Set.forall_mem_insert.2 ⟨a, hΓ⟩)
  | impE _ d i j =>
    have i := i σ hΓ
    rw [close, subst, Supported] at i
    exact i ⟨j σ hΓ, provable d σ hΓ⟩
  | andI _ _ i j =>
    rw [close, subst, Supported]
    exact ⟨i σ hΓ, j σ hΓ⟩
  | andL _ i =>
    have i := i σ hΓ
    rw [close, subst, Supported] at i
    exact i.1
  | andR _ i =>
    have i := i σ hΓ
    rw [close, subst, Supported] at i
    exact i.2
  | orL d i =>
    rw [close, subst, Supported]
    exact .inl ⟨i σ hΓ, provable d σ hΓ⟩
  | orR d i =>
    rw [close, subst, Supported]
    exact .inr ⟨i σ hΓ, provable d σ hΓ⟩
  | orE _ _ _ i j k =>
    have i := i σ hΓ
    rw [close, subst, Supported] at i
    rcases i with a | b
    · exact j σ (Set.forall_mem_insert.2 ⟨a, hΓ⟩)
    · exact k σ (Set.forall_mem_insert.2 ⟨b, hΓ⟩)
  | botE _ i => exact (not_supported_bot (i σ hΓ)).elim
  | allI _ i =>
    rw [close, subst, Supported]
    intro t
    rw [close_scons]
    exact i (scons t σ) (lif t hΓ)
  | allE t _ i =>
    have i := i σ hΓ
    rw [close, subst, Supported] at i
    rw [close_inst σ _ t _ (closed_term σ t), ← close_scons]
    exact i _
  | exI t d i =>
    have p := provable d σ hΓ
    have i := i σ hΓ
    rw [close_inst σ _ t _ (closed_term σ t), ← close_scons] at i p
    rw [close, subst, Supported]
    exact ⟨_, i, p⟩
  | exE _ _ i j =>
    have i := i σ hΓ
    rw [close, subst, Supported] at i
    obtain ⟨t, ht⟩ := i
    rw [close_scons] at ht
    have := j (scons t σ) (Set.forall_mem_insert.2 ⟨ht, lif t hΓ⟩)
    rwa [close_lift] at this
  | dne hc => exact hc.elim

/-- Step 2 for a closed formula without assumptions. The constant is the term inserted for variables
that the deduction may contain. -/
lemma supported_closed [Nonempty L.Constants] {A : Form L} (hA : A.Closed) (h : ∅ ⊢ᵢ A) :
    Supported A := by
  obtain ⟨c⟩ := ‹Nonempty L.Constants›
  have := supported h (fun _ => c.term) (by simp)
  rwa [close, subst_closed hA] at this

/-- logic.proof-theory.existence.proof, both parts, for every language with a constant. -/
theorem existence [Nonempty L.Constants] :
    (∀ A B : Form L, A.Closed → B.Closed → (∅ ⊢ᵢ Form.or A B) → (∅ ⊢ᵢ A) ∨ (∅ ⊢ᵢ B)) ∧
    (∀ C : Form L, (ex C).Closed → (∅ ⊢ᵢ ex C) → ∃ t : L.Term Empty, ∅ ⊢ᵢ C.inst (emb t)) := by
  constructor
  · intro A B hA hB h
    have s := supported_closed (A := Form.or A B) (fun n hn => (show _ ∨ _ from hn).elim (hA n) (hB n)) h
    rw [Supported] at s
    exact s.imp And.right And.right
  · intro C hC h
    have s := supported_closed hC h
    rw [Supported] at s
    obtain ⟨t, -, ht⟩ := s
    exact ⟨t, ht⟩

end Arche.Lessons.ProofTheory.Existence
