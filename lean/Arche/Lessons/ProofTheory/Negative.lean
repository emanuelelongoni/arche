import Arche.Lessons.ProofTheory.Intuitionistic

/-! `logic.proof-theory.negative.proof`: the translation of Gödel and Gentzen. -/
namespace Arche.Lessons.ProofTheory.Negative

open FirstOrder Intuitionistic Form Ded
universe u v
variable {L : Language.{u,v}} {c : Prop} {Γ : Set (Form L)} {A B C : Form L}

/-- The translation `A ↦ A^N`. -/
def N : Form L → Form L
  | .atom R ts => neg (neg (.atom R ts))
  | .bot => .bot
  | .and A B => .and (N A) (N B)
  | .or A B => neg (.and (neg (N A)) (neg (N B)))
  | .imp A B => .imp (N A) (N B)
  | .all A => .all (N A)
  | .ex A => neg (.all (neg (N A)))

lemma N_subst (σ : ℕ → L.Term ℕ) (A : Form L) : N (A.subst σ) = (N A).subst σ := by
  induction A generalizing σ with
  | atom R ts | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb => simp only [subst, N, ha, hb]
  | all A ih | ex A ih => simp only [subst, N, ih]

lemma N_lift_image (Γ : Set (Form L)) : N '' (lift '' Γ) = lift '' (N '' Γ) := by
  simp only [Set.image_image, N_subst]

/-! Small deductions. -/

lemma up_weak (h : Ded c Γ A) (B : Form L) : Ded c (insert B Γ) A :=
  h.weaken (Set.subset_insert _ _)

lemma up_lift (h : Ded c Γ A) (B : Form L) : Ded c (insert B (lift '' Γ)) A.lift :=
  up_weak (h.substitute _) B

lemma hyp : Ded c (insert A Γ) A := ax (Set.mem_insert _ _)

lemma lifted_inst (A : Form L) : (A.subst (up fun n => .var (n+1))).inst (.var 0) = A := by
  rw [subst_up_inst]
  refine Eq.trans ?_ A.subst_var
  congr 1
  funext n
  cases n <;> rfl

/-- From `∀x A(x)` follows `A(y)` for the new variable `y`. -/
lemma all_new (h : Ded c Γ (all A).lift) : Ded c Γ A := by
  have := allE (.var 0) h
  rwa [lifted_inst] at this

lemma ex_new (h : Ded c Γ A) : Ded c Γ (ex A).lift :=
  exI (.var 0) (by rwa [lifted_inst])

/-- `¬¬¬B ⊢ ¬B`. -/
lemma triple (h : Ded c Γ (neg (neg (neg B)))) : Ded c Γ (neg B) :=
  impI (impE (up_weak h _) (impI (impE hyp (up_weak hyp _))))

/-- If `A` gives `B`, then `¬¬A` gives `¬¬B`. -/
lemma double (h : Ded c Γ (neg (neg A))) (k : Ded c (insert A (insert (neg B) Γ)) B) :
    Ded c Γ (neg (neg B)) :=
  impI (impE (up_weak h _) (impI (impE (up_weak hyp _) k)))

/-- Step 1: `¬¬A^N ⊢ A^N` intuitionistically. -/
theorem stable (A : Form L) {Γ : Set (Form L)} (h : Γ ⊢ᵢ neg (neg (N A))) : Γ ⊢ᵢ N A := by
  induction A generalizing Γ with
  | atom R ts => exact triple h
  | bot => exact impE h (impI hyp)
  | or A B => exact triple h
  | ex A => exact triple h
  | and A B ha hb => exact andI (ha (double h (andL hyp))) (hb (double h (andR hyp)))
  | imp A B _ hb =>
    exact impI (hb (double (up_weak h _) (impE hyp (up_weak (up_weak hyp _) _))))
  | all A ih => exact allI (ih (double (h.substitute _) (all_new hyp)))

/-- Step 2: a classical deduction is translated into an intuitionistic one. -/
theorem translate (h : Γ ⊢c A) : N '' Γ ⊢ᵢ N A := by
  induction h with
  | ax h => exact ax ⟨_, h, rfl⟩
  | impI _ i => exact impI (by rwa [Set.image_insert_eq] at i)
  | impE _ _ i j => exact impE i j
  | andI _ _ i j => exact andI i j
  | andL _ i => exact andL i
  | andR _ i => exact andR i
  | orL _ i => exact impI (impE (andL hyp) (up_weak i _))
  | orR _ i => exact impI (impE (andR hyp) (up_weak i _))
  | @orE Γ A B C _ _ _ i j k =>
    rw [Set.image_insert_eq] at j k
    -- from `¬C^N` follow `¬A^N` and `¬B^N`
    have no : ∀ {D : Form L}, (insert (N D) (N '' Γ) ⊢ᵢ N C) →
        insert (neg (N C)) (N '' Γ) ⊢ᵢ neg (N D) := fun d =>
      impI (impE (up_weak hyp _) (d.weaken (Set.insert_subset_insert (Set.subset_insert _ _))))
    exact stable C (impI (impE (up_weak i _) (andI (no j) (no k))))
  | botE _ i => exact botE i
  | allI _ i => exact allI (by rwa [N_lift_image] at i)
  | allE t _ i => rw [N_subst]; exact allE t i
  | exI t _ i =>
    rw [N_subst] at i
    exact impI (impE (allE t hyp) (up_weak i _))
  | @exE Γ A C _ _ i j =>
    rw [Set.image_insert_eq, N_lift_image, N_subst] at j
    -- from `¬C^N` follows `¬A^N(y)` for a new `y`
    refine stable C (impI (impE (up_weak i _) (allI (impI (impE (A := (N C).lift) ?_ ?_)))))
    · exact ax (.inr ⟨neg (N C), Set.mem_insert _ _, rfl⟩)
    · exact j.weaken (Set.insert_subset_insert (Set.image_mono (Set.subset_insert _ _)))
  | dne _ _ i => exact stable _ i

/-- Classically `A` and `A^N` are equivalent. -/
theorem equivalent (A : Form L) {Γ : Set (Form L)} : (Γ ⊢c A) ↔ (Γ ⊢c N A) := by
  induction A generalizing Γ with
  | atom R ts => exact ⟨fun h => impI (impE hyp (up_weak h _)), dne trivial⟩
  | bot => rfl
  | and A B ha hb =>
    exact ⟨fun h => andI (ha.1 (andL h)) (hb.1 (andR h)),
      fun h => andI (ha.2 (andL h)) (hb.2 (andR h))⟩
  | or A B ha hb =>
    constructor
    · intro h
      exact impI (orE (up_weak h _) (impE (andL (up_weak hyp _)) (ha.1 hyp))
        (impE (andR (up_weak hyp _)) (hb.1 hyp)))
    · intro h
      exact dne trivial (impI (impE (up_weak h _)
        (andI (impI (impE (up_weak hyp _) (orL (ha.2 hyp))))
          (impI (impE (up_weak hyp _) (orR (hb.2 hyp)))))))
  | imp A B ha hb =>
    exact ⟨fun h => impI (hb.1 (impE (up_weak h _) (ha.2 hyp))),
      fun h => impI (hb.2 (impE (up_weak h _) (ha.1 hyp)))⟩
  | all A ih =>
    exact ⟨fun h => allI (ih.1 (all_new (h.substitute _))),
      fun h => allI (ih.2 (all_new (h.substitute _)))⟩
  | ex A ih =>
    constructor
    · intro h
      refine impI (exE (up_weak h _) (impE (A := N A) ?_ (ih.1 hyp)))
      exact all_new (A := neg (N A)) (ax (.inr ⟨_, Set.mem_insert _ _, rfl⟩))
    · intro h
      refine dne trivial (impI (impE (up_weak h _)
        (allI (impI (impE (A := (ex A).lift) ?_ (ex_new (ih.2 hyp)))))))
      exact ax (.inr ⟨neg (ex A), Set.mem_insert _ _, rfl⟩)

/-- logic.proof-theory.negative.proof, for an arbitrary set of assumptions, with the remark on `⊥`. -/
theorem negative (Γ : Set (Form L)) :
    (∀ A : Form L, (Γ ⊢c A) ↔ (N '' Γ ⊢ᵢ N A)) ∧ ((Γ ⊢c bot) → (N '' Γ ⊢ᵢ bot)) := by
  refine ⟨fun A => ⟨translate, fun h => ?_⟩, translate⟩
  -- Step 3
  refine ((equivalent A).2 h.classical).cut ?_
  rintro _ ⟨B, hB, rfl⟩
  exact (equivalent B).1 (ax hB)

end Arche.Lessons.ProofTheory.Negative
