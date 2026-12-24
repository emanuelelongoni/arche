import Mathlib
namespace Arche.Lessons.TruthInStructures.Deduction

inductive F where
  | p : ℕ → F
  | neg : F → F
  | imp : F → F → F
  deriving Countable, DecidableEq
open F
infixr:60 " ⟶ₚ " => F.imp

inductive D (g : Set F) : F → Prop where
  | hyp {a} : a ∈ g → D g a
  | k (a b) : D g (a ⟶ₚ b ⟶ₚ a)
  | s (a b c) : D g ((a ⟶ₚ b ⟶ₚ c) ⟶ₚ (a ⟶ₚ b) ⟶ₚ a ⟶ₚ c)
  | contra (a b) : D g ((neg a ⟶ₚ neg b) ⟶ₚ b ⟶ₚ a)
  | mp {a b} : D g (a ⟶ₚ b) → D g a → D g b

open D
variable {g h : Set F} {a b c : F}

lemma weaken (i : g ⊆ h) (d : D g a) : D h a := by
  induction d with
  | hyp m => exact hyp (i m)
  | k => exact k _ _
  | s => exact s _ _ _
  | contra => exact contra _ _
  | mp _ _ f x => exact mp f x

lemma liftD (a : F) (d : D g b) : D g (a ⟶ₚ b) := mp (k b a) d

/-- logic.models.deduction.proof (a) -/
theorem deduct (d : D (insert a g) b) : D g (a ⟶ₚ b) := by
  induction d with
  | hyp m =>
    rcases Set.mem_insert_iff.mp m with eq | m
    · rw [eq]
      exact mp (mp (s a (a ⟶ₚ a) a) (k _ _)) (k a a)
    · exact liftD _ (hyp m)
  | k => exact liftD _ (k _ _)
  | s => exact liftD _ (s _ _ _)
  | contra => exact liftD _ (contra _ _)
  | mp _ _ f x => exact mp (mp (s _ _ _) f) x

lemma first (a : F) : D (insert a g) a := hyp (Set.mem_insert _ _)
lemma keep (d : D g b) : D (insert a g) b := weaken (Set.subset_insert _ _) d

/-- logic.models.deduction.proof (b), explosion -/
theorem explode (d : D g (neg a)) : D g (a ⟶ₚ b) :=
  mp (contra _ _) (liftD _ d)

/-- logic.models.deduction.proof (b), elimination -/
theorem elim (d : D g (neg (neg a))) : D g a :=
  mp (mp (contra _ _) (explode d)) d

/-- logic.models.deduction.proof (b), introduction -/
theorem double (d : D g a) : D g (neg (neg a)) :=
  mp (mp (contra _ _) (deduct (elim (first _)))) d

/-- logic.models.deduction.proof (c), contraposition -/
theorem cp (d : D g (a ⟶ₚ b)) : D g (neg b ⟶ₚ neg a) :=
  mp (contra _ _) (deduct (double (mp (keep d) (elim (first _)))))

/-- logic.models.deduction.proof (c), false implication -/
theorem reject (d : D g a) (e : D g (neg b)) : D g (neg (a ⟶ₚ b)) :=
  mp (cp (deduct (mp (first _) (keep d)))) e

/-- logic.models.deduction.proof (d) -/
theorem splitD (d : D g (a ⟶ₚ b)) (e : D g (neg a ⟶ₚ b)) : D g b := by
  have nb : D (insert (neg b) g) (neg b) := first _
  have db := mp (keep e) (mp (keep (cp d)) nb)
  have aux : D g (neg b ⟶ₚ neg (a ⟶ₚ a ⟶ₚ a)) :=
    deduct (mp (explode nb) db)
  exact mp (mp (contra _ _) aux) (k _ _)


/-- logic.models.deduction.proof, all four parts as sequents. -/
theorem deduction (g : Set F) (a b : F) :
    (D (insert a g) b → D g (imp a b)) ∧
    D {neg a} (imp a b) ∧ D {neg (neg a)} a ∧ D {a} (neg (neg a)) ∧
    D {imp a b} (imp (neg b) (neg a)) ∧ D {a,neg b} (neg (imp a b)) ∧
    D {imp a b,imp (neg a) b} b :=
  ⟨deduct,explode (hyp rfl),elim (hyp rfl),double (hyp rfl),cp (hyp rfl),
    reject (first _) (keep (hyp rfl)),splitD (first _) (keep (hyp rfl))⟩

end Arche.Lessons.TruthInStructures.Deduction
