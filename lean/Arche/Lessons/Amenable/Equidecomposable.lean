import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace Arche.Lessons.Amenable.Equidecomposable

open Set Function
open scoped Pointwise

variable {G H X : Type*} [Group G] [MulAction G X] [Group H] [MulAction H X]

/-- `A ∼ B`: disjoint pieces with union `A` are moved to disjoint pieces with union `B`. -/
def Equi (G : Type*) {X : Type*} [Group G] [MulAction G X] (A B : Set X) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set X) (g : Fin n → G),
    Pairwise (Disjoint on P) ∧ ⋃ i, P i = A ∧
    Pairwise (Disjoint on fun i => g i • P i) ∧ ⋃ i, g i • P i = B

/-- A nonempty set that is the disjoint union of two sets equidecomposable with it. -/
def Paradoxical (G : Type*) {X : Type*} [Group G] [MulAction G X] (A : Set X) : Prop :=
  A.Nonempty ∧ ∃ B C : Set X, Disjoint B C ∧ B ∪ C = A ∧ Equi G B A ∧ Equi G C A

/-- A piecewise motion: a bijection that uses finitely many group elements. -/
def Motion (φ : X → X) (A B : Set X) (S : Set G) : Prop :=
  BijOn φ A B ∧ S.Finite ∧ ∀ x ∈ A, ∃ s ∈ S, φ x = s • x

/-! ### The idea: pieces and piecewise motions -/

lemma motion_of_equi {A B : Set X} (h : Equi G A B) :
    ∃ (φ : X → X) (S : Set G), Motion φ A B S := by
  classical
  obtain ⟨n, P, g, hP, rfl, hQ, rfl⟩ := h
  let φ : X → X := fun x => if h : ∃ i, x ∈ P i then g h.choose • x else x
  have hφ {i x} (hx : x ∈ P i) : φ x = g i • x := by
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    have : h.choose = i := by
      by_contra hne
      exact disjoint_left.mp (hP hne) h.choose_spec hx
    simp only [φ, dite_eq_left h, this]
  refine ⟨φ, range g, ⟨?_, ?_, ?_⟩, finite_range g, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hφ hi ▸ smul_mem_smul_set hi⟩
  · intro x hx y hy e
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    rw [hφ hi, hφ hj] at e
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.mp (hQ hne) (smul_mem_smul_set hi) (e ▸ smul_mem_smul_set hj)
    exact smul_left_cancel _ e
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := hi
    exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, hφ hx⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨g i, mem_range_self i, hφ hi⟩

/-- Step 1: for each point choose the first suitable element in a list `g`. There are as many pieces
as elements in the list. -/
lemma pieces {A B : Set X} {φ : X → X} (hφ : BijOn φ A B) {n : ℕ} (g : Fin n → G)
    (hg : ∀ x ∈ A, ∃ i, φ x = g i • x) :
    ∃ P : Fin n → Set X, Pairwise (Disjoint on P) ∧ ⋃ i, P i = A ∧
      Pairwise (Disjoint on fun i => g i • P i) ∧ ⋃ i, g i • P i = B := by
  classical
  obtain ⟨maps, inj, surj⟩ := hφ
  let P : Fin n → Set X := fun i => {x | x ∈ A ∧ φ x = g i • x ∧ ∀ j < i, φ x ≠ g j • x}
  have image (i) : g i • P i = φ '' P i :=
    image_congr fun x hx => hx.2.1.symm
  have disj : Pairwise (Disjoint on P) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2.2 i h hi.2.1
    · exact hi.2.2 j h hj.2.1
  have union : ⋃ i, P i = A := by
    ext x
    refine ⟨fun hx => (mem_iUnion.mp hx).choose_spec.1, fun hx => ?_⟩
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min
      (wellFounded_lt (α := Fin n)) {i | φ x = g i • x} (hg x hx)
    exact mem_iUnion.mpr ⟨i, hx, hi, fun j hj e => hmin j e hj⟩
  refine ⟨P, disj, union, ?_, ?_⟩
  · intro i j hij
    change Disjoint (g i • P i) (g j • P j)
    rw [image, image]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rw [inj hy.1 hx.1 e] at hy
    exact disjoint_left.mp (disj hij) hx hy
  · simp_rw [image]
    rw [← image_iUnion, union]
    exact surj.image_eq_of_mapsTo maps

lemma equi_of_motion {A B : Set X} {φ : X → X} {S : Set G} (h : Motion φ A B S) :
    Equi G A B := by
  obtain ⟨hφ, fin, hS⟩ := h
  obtain ⟨n, g, -, hg⟩ := fin.fin_param
  obtain ⟨P, hP⟩ := pieces hφ g fun x hx => by
    obtain ⟨s, hs, e⟩ := hS x hx
    obtain ⟨i, rfl⟩ := hg.symm ▸ hs
    exact ⟨i, e⟩
  exact ⟨n, P, g, hP⟩

lemma equi_iff {A B : Set X} :
    Equi G A B ↔ ∃ (φ : X → X) (S : Set G), Motion φ A B S :=
  ⟨motion_of_equi, fun ⟨_, _, h⟩ => equi_of_motion h⟩

/-! ### Step 1: an equivalence relation, and restrictions -/

lemma Equi.refl (A : Set X) : Equi G A A :=
  equi_of_motion (φ := id) (S := {1})
    ⟨bijOn_id A, finite_singleton 1, fun x _ => ⟨1, rfl, (one_smul G x).symm⟩⟩

lemma Equi.symm {A B : Set X} (h : Equi G A B) : Equi G B A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, -⟩
  · obtain ⟨φ, S, hφ, -⟩ := motion_of_equi h
    have : B = ∅ := by simpa using hφ.image_eq.symm
    rw [this]; exact Equi.refl ∅
  obtain ⟨φ, S, hφ, fin, hS⟩ := motion_of_equi h
  have : Nonempty X := ⟨a⟩
  have inv := hφ.invOn_invFunOn
  refine equi_of_motion (φ := invFunOn φ A) (S := S⁻¹) ⟨?_, fin.inv, ?_⟩
  · exact hφ.symm inv.symm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hφ.surjOn hy
    obtain ⟨s, hs, e⟩ := hS x hx
    exact ⟨s⁻¹, inv_mem_inv.mpr hs, by rw [inv.1 hx, e, inv_smul_smul]⟩

lemma Equi.trans {A B C : Set X} (h : Equi G A B) (k : Equi G B C) : Equi G A C := by
  obtain ⟨φ, S, hφ, fin, hS⟩ := motion_of_equi h
  obtain ⟨ψ, T, hψ, fin', hT⟩ := motion_of_equi k
  refine equi_of_motion (φ := ψ ∘ φ) (S := T * S) ⟨hψ.comp hφ, fin'.mul fin, ?_⟩
  intro x hx
  obtain ⟨s, hs, e⟩ := hS x hx
  obtain ⟨t, ht, e'⟩ := hT _ (hφ.mapsTo hx)
  exact ⟨t * s, mul_mem_mul ht hs, by rw [comp_apply, e', e, mul_smul]⟩

lemma Motion.restrict {A B A' : Set X} {φ : X → X} {S : Set G} (h : Motion φ A B S)
    (hA : A' ⊆ A) : Motion φ A' (φ '' A') S :=
  ⟨(h.1.injOn.mono hA).bijOn_image, h.2.1, fun x hx => h.2.2 x (hA hx)⟩

/-- Two piecewise motions with disjoint domains and disjoint images fit together. -/
lemma Equi.union {A B A' B' : Set X} (h : Equi G A B) (h' : Equi G A' B')
    (hA : Disjoint A A') (hB : Disjoint B B') : Equi G (A ∪ A') (B ∪ B') := by
  classical
  obtain ⟨φ, S, hφ, fin, hS⟩ := motion_of_equi h
  obtain ⟨ψ, T, hψ, fin', hT⟩ := motion_of_equi h'
  let θ : X → X := fun x => if x ∈ A then φ x else ψ x
  have e : EqOn φ θ A := fun x hx => (ite_eq_left hx).symm
  have e' : EqOn ψ θ A' := fun x hx => (ite_eq_right fun h => disjoint_left.mp hA h hx).symm
  have b := hφ.congr e
  have b' := hψ.congr e'
  refine equi_of_motion (φ := θ) (S := S ∪ T) ⟨b.union b' ?_, fin.union fin', ?_⟩
  · rintro x (hx | hx) y (hy | hy) heq
    · exact b.injOn hx hy heq
    · exact (disjoint_left.mp hB (b.mapsTo hx) (heq ▸ b'.mapsTo hy)).elim
    · exact (disjoint_left.mp hB (b.mapsTo hy) (heq ▸ b'.mapsTo hx)).elim
    · exact b'.injOn hx hy heq
  · rintro x (hx | hx)
    · obtain ⟨s, hs, h⟩ := hS x hx
      exact ⟨s, .inl hs, (e hx).symm.trans h⟩
    · obtain ⟨s, hs, h⟩ := hT x hx
      exact ⟨s, .inr hs, (e' hx).symm.trans h⟩

/-- One group element moves a set as a whole. -/
lemma Equi.smul (g : G) (A : Set X) : Equi G A (g • A) :=
  equi_of_motion (φ := (g • ·)) (S := {g})
    ⟨(MulAction.injective g).injOn.bijOn_image, finite_singleton g, fun _ _ => ⟨g, rfl, rfl⟩⟩

/-- A decomposition for `G` is one for every group through which `G` acts. -/
lemma Equi.map (f : G → H) (hf : ∀ g (x : X), f g • x = g • x) {A B : Set X}
    (h : Equi G A B) : Equi H A B := by
  obtain ⟨n, P, g, h₁, h₂, h₃, h₄⟩ := h
  have e (i) : f (g i) • P i = g i • P i := image_congr fun x _ => hf _ x
  exact ⟨n, P, fun i => f (g i), h₁, h₂, by simpa only [e] using h₃, by simpa only [e] using h₄⟩

/-! ### Step 2: Banach's theorem -/

/-- The points missed by `ψ`, followed back and forth. -/
def chain (φ ψ : X → X) (M : Set X) : ℕ → Set X
  | 0 => M
  | n + 1 => ψ '' (φ '' chain φ ψ M n)

theorem banach {A B A₁ B₁ : Set X} (h : Equi G A B₁) (hB : B₁ ⊆ B)
    (k : Equi G B A₁) (hA : A₁ ⊆ A) : Equi G A B := by
  obtain ⟨φ, S, hφ⟩ := motion_of_equi h
  obtain ⟨ψ, T, hψ⟩ := motion_of_equi k
  let C := ⋃ n, chain φ ψ (A \ A₁) n
  have stage : ∀ n, chain φ ψ (A \ A₁) n ⊆ A := by
    intro n
    induction n with
    | zero => exact sdiff_subset
    | succ n ih =>
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hA (hψ.1.mapsTo (hB (hφ.1.mapsTo (ih hx))))
  have hC : C ⊆ A := iUnion_subset stage
  have hφC : φ '' C ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hB (hφ.1.mapsTo (hC hx))
  have outside : A \ C ⊆ A₁ := by
    intro x hx
    by_contra hn
    exact hx.2 (mem_iUnion.mpr ⟨0, hx.1, hn⟩)
  have back {y} (hy : y ∈ B) : ψ y ∈ C ↔ y ∈ φ '' C := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      cases n with
      | zero => exact (hn.2 (hψ.1.mapsTo hy)).elim
      | succ n =>
        obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hn
        have hxC : x ∈ C := mem_iUnion.mpr ⟨n, hx⟩
        exact ⟨x, hxC, hψ.1.injOn (hφC ⟨x, hxC, rfl⟩) hy e⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n + 1, _, ⟨x, hn, rfl⟩, rfl⟩
  have onto : ψ '' (B \ φ '' C) = A \ C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hA (hψ.1.mapsTo hy.1), fun h => hy.2 ((back hy.1).mp h)⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hψ.1.surjOn (outside hx)
      exact ⟨y, ⟨hy, fun h => hx.2 ((back hy).mpr h)⟩, rfl⟩
  have first : Equi G C (φ '' C) := equi_of_motion (hφ.restrict hC)
  have second : Equi G (A \ C) (B \ φ '' C) :=
    Equi.symm (onto ▸ equi_of_motion (hψ.restrict sdiff_subset))
  have := Equi.union first second disjoint_sdiff_right disjoint_sdiff_right
  rwa [union_sdiff_cancel hC, union_sdiff_cancel hφC] at this

/-! ### Step 3: paradoxical sets -/

lemma Equi.nonempty {A B : Set X} (h : Equi G A B) (hA : A.Nonempty) : B.Nonempty := by
  obtain ⟨φ, S, hφ, -⟩ := motion_of_equi h
  exact hφ.image_eq ▸ hA.image φ

theorem Paradoxical.transfer {A B : Set X} (h : Equi G A B) (p : Paradoxical G A) :
    Paradoxical G B := by
  obtain ⟨ne, A', A'', disj, rfl, h', h''⟩ := p
  obtain ⟨φ, S, hφ⟩ := motion_of_equi h
  refine ⟨h.nonempty ne, φ '' A', φ '' A'', ?_, ?_, ?_, ?_⟩
  · exact disj.image hφ.1.injOn subset_union_left subset_union_right
  · rw [← image_union, hφ.1.image_eq]
  · exact Equi.trans (Equi.symm (equi_of_motion (hφ.restrict subset_union_left))) (Equi.trans h' h)
  · exact Equi.trans (Equi.symm (equi_of_motion (hφ.restrict subset_union_right))) (Equi.trans h'' h)

theorem paradoxical_of_two {A A' A'' : Set X} (h₁ : A' ⊆ A) (h₂ : A'' ⊆ A)
    (disj : Disjoint A' A'') (h' : Equi G A' A) (h'' : Equi G A'' A) :
    Paradoxical G A ∨ A = ∅ := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · exact .inr rfl
  have sub : A'' ⊆ A \ A' := fun x hx => ⟨h₂ hx, fun h => disjoint_left.mp disj h hx⟩
  have rest : Equi G A (A \ A') := banach (Equi.symm h'') sub (Equi.refl _) sdiff_subset
  exact .inl ⟨ne, A', A \ A', disjoint_sdiff_right, union_sdiff_cancel h₁, h', rest.symm⟩

/-- grp.amenable.equidecomposable.proof: parts (a), (b) and (c). -/
theorem equidecomposable (G X : Type*) [Group G] [MulAction G X] :
    Equivalence (Equi G : Set X → Set X → Prop) ∧
    (∀ A B A₁ B₁ : Set X, Equi G A B₁ → B₁ ⊆ B → Equi G B A₁ → A₁ ⊆ A → Equi G A B) ∧
    (∀ A B : Set X, Equi G A B → Paradoxical G A → Paradoxical G B) ∧
    (∀ A A' A'' : Set X, A' ⊆ A → A'' ⊆ A → Disjoint A' A'' →
      Equi G A' A → Equi G A'' A → Paradoxical G A ∨ A = ∅) :=
  ⟨⟨Equi.refl, Equi.symm, Equi.trans⟩, fun _ _ _ _ h hB k hA => banach h hB k hA,
    fun _ _ h p => p.transfer h, fun _ _ _ => paradoxical_of_two⟩

end Arche.Lessons.Amenable.Equidecomposable
