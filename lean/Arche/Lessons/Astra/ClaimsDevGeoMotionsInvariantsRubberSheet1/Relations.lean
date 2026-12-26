import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Relations

open Equiv Set

theorem invariant {G L Y : Type*} [Group G] [MulAction G L] (f : L → Y) :
    (∀ g : G, ∀ x, f (g • x) = f x) ↔
      ∀ a : L, ∀ x ∈ MulAction.orbit G a, ∀ y ∈ MulAction.orbit G a, f x = f y := by
  constructor
  · rintro h a _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
    exact (h g a).trans (h k a).symm
  · intro h g x
    exact h x _ ⟨g, rfl⟩ x ⟨1, one_smul _ _⟩

variable {X : Type*}

def keeps (f : Perm X) {k : ℕ} (R : Set (Fin k → X)) : Prop :=
  ∀ a ∈ R, f ∘ a ∈ R

def lists (G : Subgroup (Perm X)) {k : ℕ} (a : Fin k → X) : Set (Fin k → X) :=
  {b | ∃ g ∈ G, g ∘ a = b}

lemma stable (G : Subgroup (Perm X)) {k : ℕ} (a : Fin k → X) :
    ∀ g ∈ G, keeps g (lists G a) := by
  rintro g hg _ ⟨h, hh, rfl⟩
  exact ⟨g*h, G.mul_mem hg hh, rfl⟩

theorem recover (G : Subgroup (Perm X)) {k : ℕ} (a : Fin k → X)
    (all : Function.Surjective a) (f : Perm X) :
    keeps f (lists G a) ↔ f ∈ G := by
  refine ⟨fun h => ?_, fun hf => stable G a f hf⟩
  obtain ⟨g,hg,e⟩ := h a ⟨1,G.one_mem,rfl⟩
  have eq : g = f := by
    ext x
    obtain ⟨i,rfl⟩ := all x
    exact congrFun e i
  exact eq ▸ hg

def agrees (G : Subgroup (Perm X)) (f : Perm X) : Prop :=
  ∀ (k : ℕ) (a : Fin k → X), ∃ g ∈ G, ∀ i, g (a i) = f (a i)

def preserves (G : Subgroup (Perm X)) (f : Perm X) : Prop :=
  ∀ (k : ℕ) (R : Set (Fin k → X)), (∀ g ∈ G, keeps g R) → keeps f R

lemma criterion (G : Subgroup (Perm X)) (f : Perm X) : preserves G f ↔ agrees G f := by
  constructor
  · intro h k a
    obtain ⟨g,hg,e⟩ := h k (lists G a) (stable G a) a ⟨1,G.one_mem,rfl⟩
    exact ⟨g,hg,congrFun e⟩
  · intro h k R hR a ha
    obtain ⟨g,hg,e⟩ := h k a
    rw [show f ∘ a = g ∘ a from (funext e).symm]
    exact hR g hg a ha

def small : Subgroup (Perm ℕ) where
  carrier := {g | {x | g x ≠ x}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change {x | g x ≠ x}.Finite at hg
    change {x | h x ≠ x}.Finite at hh
    apply (hg.union hh).subset
    intro x hx
    by_contra he
    simp at he
    exact hx (by simp [he.1, he.2])
  inv_mem' := by
    intro f hf
    change {x | f x ≠ x}.Finite at hf
    exact hf.subset fun x hx he => hx (f.symm_apply_eq.mpr he.symm)

/-- Extend the finite restriction one point at a time. The transposition
of the current and desired images fixes every previously assigned image. -/
private lemma extend (f : Perm ℕ) (s : Finset ℕ) :
    ∃ g ∈ small, ∀ x ∈ s, g x = f x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, small.one_mem, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨g,hg,h⟩ := ih
    have mem : swap (g x) (f x) ∈ small := by
      apply (Set.finite_singleton (f x) |>.insert (g x)).subset
      intro y hy
      by_contra he
      simp at he
      exact hy (Equiv.swap_apply_of_ne_of_ne he.1 he.2)
    refine ⟨swap (g x) (f x) * g, small.mul_mem mem hg, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hs
    · simp
    have ne : y ≠ x := fun e => hx (e ▸ hs)
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (g.injective.ne ne)
      (by rw [h y hs]; exact f.injective.ne ne)]
    exact h y hs

theorem finite_lists :
    (∀ {Y : Type*} (G : Subgroup (Perm Y)) (f : Perm Y), preserves G f ↔ agrees G f) ∧
    ∀ f : Perm ℕ, agrees small f ∧ preserves small f := by
  refine ⟨criterion, fun f => ?_⟩
  suffices h : agrees small f from ⟨h,(criterion _ _).mpr h⟩
  intro k a
  obtain ⟨g,hg,e⟩ := extend f (Finset.univ.image a)
  exact ⟨g,hg,fun i => e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

def dual {A B : Type*} (r : A → B → Prop) (M : Set A) : Set B :=
  {b | ∀ a ∈ M, r a b}

abbrev Relation (Y : Type*) := Σ k : ℕ, Set (Fin k → Y)

def respects (f : Perm X) (R : Relation X) := keeps f R.2

def symmetries [Finite X] (S : Set (Relation X)) : Subgroup (Perm X) where
  carrier := dual (flip respects) S
  one_mem' := fun _ _ _ ha => ha
  mul_mem' := fun hf hg R hR a ha => hf R hR _ (hg R hR a ha)
  inv_mem' := by
    intro f hf R hr a ha
    let F : ↥R.2 → ↥R.2 := fun b => ⟨f ∘ b.val, hf R hr b.val b.property⟩
    have inj : Function.Injective F := by
      intro b c e
      exact Subtype.ext (funext fun i => f.injective (congrFun (congrArg Subtype.val e) i))
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective F inj ⟨a,ha⟩
    have e : f ∘ b.val = a := congrArg Subtype.val hb
    change ⇑f⁻¹ ∘ a ∈ R.2
    rw [← e, ← Function.comp_assoc, show ⇑f⁻¹ ∘ f = id from funext f.symm_apply_apply]
    exact b.property

theorem closure :
    (∀ {A B : Type*} (r : A → B → Prop) (M : Set A),
      M ⊆ dual (flip r) (dual r M) ∧ dual r (dual (flip r) (dual r M)) = dual r M) ∧
    ∀ {Y : Type*} [Finite Y] (M : Set (Perm Y)),
      dual (flip respects) (dual respects M) = M ↔ ∃ G : Subgroup (Perm Y), M = ↑G := by
  constructor
  · intro A B r M
    have sub : M ⊆ dual (flip r) (dual r M) := fun a ha b hb => hb a ha
    exact ⟨sub, Set.Subset.antisymm (fun _ h a ha => h a (sub ha)) (fun b hb a ha => ha b hb)⟩
  · intro Y inst M
    constructor
    · exact fun h => ⟨symmetries (dual respects M), h.symm⟩
    rintro ⟨G,rfl⟩
    letI := Fintype.ofFinite Y
    let a := (Fintype.equivFin Y).symm
    exact Set.Subset.antisymm
      (fun f hf => (recover G a a.surjective f).mp (hf ⟨_,lists G a⟩ (stable G a)))
      (fun g hg R hr => hr g hg)

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Relations
