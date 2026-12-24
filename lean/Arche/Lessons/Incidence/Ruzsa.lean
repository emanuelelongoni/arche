import Mathlib

open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.Ruzsa
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- comb.incidence.ruzsa.proof (a). -/
theorem triangle (A B C : Finset G) :
    A.card * (B-C).card ≤ (A-B).card * (A-C).card := by
  have rep (d : ↥(B-C)) := mem_sub.mp d.property
  choose b hb c hc eq using rep
  let f (p : A × ↥(B-C)) : ↥(A-B) × ↥(A-C) :=
    (⟨p.1.val - b p.2, sub_mem_sub p.1.property (hb _)⟩,
     ⟨p.1.val - c p.2, sub_mem_sub p.1.property (hc _)⟩)
  have inj : Function.Injective f := by
    rintro ⟨a,d⟩ ⟨a',d'⟩ h
    have l : a.val - b d = a'.val - b d' := congrArg (fun p => p.1.val) h
    have r : a.val - c d = a'.val - c d' := congrArg (fun p => p.2.val) h
    have e : d = d' := by
      apply Subtype.ext
      rw [← eq, ← eq]
      rw [show b d - c d = (a.val-c d)-(a.val-b d) by abel, l, r]
      abel
    subst d'
    exact Prod.ext (Subtype.ext (sub_left_inj.mp l)) rfl
  simpa using Fintype.card_le_of_injective f inj

def separated (A X : Finset G) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ a ∈ A, ∀ b ∈ A, x+a = y+b → x = y

/-- comb.incidence.ruzsa.proof (b). -/
theorem cover (A B : Finset G) (ha : A.Nonempty) {K : ℝ}
    (h : ((A+B).card : ℝ) ≤ K*A.card) :
    ∃ X ⊆ B, (X.card : ℝ) ≤ K ∧ B ⊆ X+A-A := by
  let S := B.powerset.filter (separated A)
  obtain ⟨X,hx,mx⟩ := exists_max_image S card
    (show S.Nonempty from ⟨∅, by simp [S,separated]⟩)
  obtain ⟨sub,sep⟩ := mem_filter.mp hx
  have xb := mem_powerset.mp sub
  have count : X.card*A.card ≤ (A+B).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun p => p.1+p.2)
    · exact fun p hp => by
        obtain ⟨u,v⟩ := mem_product.mp hp
        change p.1+p.2 ∈ A+B
        rw [add_comm p.1]
        exact add_mem_add v (xb u)
    · intro p hp q hq e
      obtain ⟨u,v⟩ := mem_product.mp hp
      obtain ⟨w,t⟩ := mem_product.mp hq
      have l := sep _ u _ w _ v _ t e
      change p.1+p.2=q.1+q.2 at e
      rw [l] at e
      exact Prod.ext l (add_left_cancel e)
  refine ⟨X,xb,le_of_mul_le_mul_right ((show (X.card : ℝ)*A.card ≤ (A+B).card by
    exact_mod_cast count).trans h) (by exact_mod_cast ha.card_pos),?_⟩
  intro b hb
  by_contra bad
  have clash (x) (hx : x ∈ X) (a) (ha' : a ∈ A) (d) (hd : d ∈ A)
      (e : b+a=x+d) : False :=
    bad (mem_sub.mpr ⟨x+d, add_mem_add hx hd, a, ha', sub_eq_iff_eq_add.mpr e.symm⟩)
  have out : b ∉ X := by
    obtain ⟨a,u⟩ := ha
    exact fun m => clash b m a u a u rfl
  have big : insert b X ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb xb),?_⟩
    intro x u y v a i d j e
    rcases mem_insert.mp u with rfl|ux <;> rcases mem_insert.mp v with rfl|v
    · rfl
    · exact (clash _ v _ i _ j e).elim
    · exact (clash _ ux _ j _ i e.symm).elim
    · exact sep _ ux _ v _ i _ j e
  simpa [card_insert_of_notMem out] using mx _ big

/-- comb.incidence.ruzsa.proof, both inequalities. -/
theorem ruzsa (A B C : Finset G) (ha : A.Nonempty) (_hb : B.Nonempty) (_hc : C.Nonempty) :
    A.card * (B-C).card ≤ (A-B).card * (A-C).card ∧
    ∀ K : ℝ, ((A+B).card : ℝ) ≤ K*A.card →
      ∃ X ⊆ B, (X.card : ℝ) ≤ K ∧ B ⊆ X+A-A :=
  ⟨triangle A B C,fun _ h => cover A B ha h⟩
end Arche.Lessons.Incidence.Ruzsa

