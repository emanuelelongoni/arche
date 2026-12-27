import Arche.Lessons.Astra.ChemShapes1.Shared
open Filter Topology
namespace Arche.Lessons.Astra.ChemShapes1.Mirror
open Finset
open scoped Classical
variable {G X A B : Type*} [Group G] [MulAction G X]

-- X is the space of labellings, A the forms, B the classes up to mirrors.
-- Use the action and plane reflection supplied by chem.shapes.forms.
theorem certificate (orientation : G →* ℤˣ) (s : G) (hs : orientation s = -1)
    (form : X → A) (onto : Function.Surjective form)
    (forget : A → B) (allB : Function.Surjective forget)
    (turn : ∀ x y, form x = form y ↔ ∃ g : G, orientation g = 1 ∧ g • x = y)
    (full : ∀ x y, forget (form x) = forget (form y) ↔ ∃ g : G, g • x = y) :
    (∀ x, form (s • x) ≠ form x ↔ ∀ g : G, g • x = x → orientation g = 1) ∧
    (∀ x, form (s • s • x) = form x ∧
      ∀ a, forget a = forget (form x) ↔ a = form x ∨ a = form (s • x)) ∧
    (∀ [Fintype A] [Fintype B],
      (univ.filter (fun b => ∃ x, forget (form x) = b ∧ form (s • x) ≠ form x)).card =
        Fintype.card A - Fintype.card B) ∧
    Shared.Flat ∧
    ((∃ reflection : G, orientation reflection = -1 ∧ ∀ x : X, reflection • x = x) →
      ∀ x, form (s • x) = form x) := by
  have pair (g : G) (hg : orientation g = -1) (x : X) : form (s • x) = form (g • x) := by
    apply (turn _ _).mpr
    exact ⟨g * s⁻¹, by simp [hg,hs], by simp [mul_smul]⟩
  have criterion (x : X) : form (s • x) ≠ form x ↔ ∀ g : G, g • x = x → orientation g = 1 := by
    constructor
    · intro h g e
      exact (Int.units_eq_one_or _).resolve_right fun hg => h ((pair g hg x).trans (congrArg form e))
    · intro h e
      obtain ⟨t,ht,he⟩ := (turn _ _).mp e
      have bad := h (t*s) (by rwa [mul_smul])
      rw [map_mul,ht,hs,one_mul] at bad
      exact (by decide : (-1 : ℤˣ) ≠ 1) bad
  have fiber (x : X) (a : A) : forget a = forget (form x) ↔ a = form x ∨ a = form (s • x) := by
    constructor
    · intro h
      obtain ⟨y,rfl⟩ := onto a
      obtain ⟨g,rfl⟩ := (full _ _).mp h.symm
      rcases Int.units_eq_one_or (orientation g) with hg|hg
      · exact Or.inl ((turn _ _).mpr ⟨g,hg,rfl⟩).symm
      · exact Or.inr (pair g hg x).symm
    · rintro (rfl|rfl)
      · rfl
      · exact ((full _ _).mpr ⟨s,rfl⟩).symm
  refine ⟨criterion, fun x => ⟨(turn _ _).mpr
    ⟨s*s,by simp [hs],mul_smul _ _ _⟩ |>.symm, fiber x⟩, ?_, Shared.flat, ?_⟩
  · intro _ _
    let handed := fun b => ∃ x, forget (form x) = b ∧ form (s • x) ≠ form x
    have card (b : B) : (univ.filter (fun a => forget a = b)).card =
        1 + if handed b then 1 else 0 := by
      obtain ⟨a,rfl⟩ := allB b
      obtain ⟨x,rfl⟩ := onto a
      have e : univ.filter (fun a => forget a = forget (form x)) =
          {form x,form (s • x)} := by ext; simp [fiber]
      rw [e]
      by_cases hx : form (s • x) = form x
      · have hn : ¬handed (forget (form x)) := by
          rintro ⟨y,hy,ne⟩
          have he := ((fiber y _).mpr (Or.inr rfl)).trans hy
          rw [fiber,hx,or_self] at he hy
          exact ne (he.trans hy.symm)
        simp [hn,hx]
      · have yes : handed (forget (form x)) := ⟨x,rfl,hx⟩
        rw [card_pair (Ne.symm hx),ite_eq_left yes]
    have total := card_eq_sum_card_fiberwise (f := forget) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    simp_rw [card] at total
    rw [sum_add_distrib, ← card_filter] at total
    simp only [card_univ,sum_const,nsmul_eq_mul,mul_one] at total
    simp only [total, Nat.cast_id, Nat.add_sub_cancel_left, handed]
  · rintro ⟨r,hr,fix⟩ x
    exact (pair r hr x).trans (congrArg form (fix x))
end Arche.Lessons.Astra.ChemShapes1.Mirror
