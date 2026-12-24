import Arche.Lessons.Species.FixedPairs

/-! Lists of blocks with the places `I`, and the pairs of such a list and a permutation `σ` of the
points that permutes the blocks as a given permutation `ρ` of the places. Their series is the
product over the cycles of `ρ` of the series for one cycle of blocks. -/

namespace Arche.Lessons.Species.BlockLists
open Shared Shared.Joyal Operations SumProduct CycleProducts FixedPairs Equiv PowerSeries
set_option linter.unusedSectionVars false

variable {G : Joyal} {I J : Type} [Finite I] [Finite J] {U V : Type} [Finite U] [Finite V]
  {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Families of disjoint blocks with union `U`, one block for each place in `I`, and a structure
of `G` on each. The family is given by the map that sends a point to the place of its block. -/
def fam (G : Joyal) (I : Type) [Finite I] : Joyal where
  Str U _ := Σ f : U → I, ∀ i, G.Str {x // f x = i}
  map σ s := ⟨s.1 ∘ σ.symm, fun i => G.map
    (σ.subtypeEquiv (q := fun y => (s.1 ∘ σ.symm) y = i) fun x => by simp) (s.2 i)⟩
  fin U _ := inferInstance
  map_id := by
    rintro U _ ⟨f, b⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun i => G.map_eq_self (fun _ => rfl) _))
  map_comp := by
    rintro U V W _ _ _ σ τ ⟨f, b⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    exact ((G.map_comp (σ.subtypeEquiv _) (τ.subtypeEquiv _) (b i)).symm.trans
      (G.map_eq_map (fun _ => rfl) _)).symm

/-- The structures `a` on `B` and `a'` on `B'` are the same if `B` and `B'` are identified with
subsets of `U` by `φ` and `φ'`. -/
def Same {B B' : Type} [Finite B] [Finite B'] (φ : B → U) (φ' : B' → U) (a : G.Str B)
    (a' : G.Str B') : Prop := ∃ e : B ≃ B', (∀ x, φ' (e x) = φ x) ∧ G.map e a = a'

section Same
variable {B B' B'' : Type} [Finite B] [Finite B'] [Finite B''] {φ : B → U} {φ' : B' → U}
  {φ'' : B'' → U} {a a₁ : G.Str B} {a' : G.Str B'} {a'' : G.Str B''}

lemma same_map (e : B ≃ B') (h : ∀ x, φ' (e x) = φ x) : Same φ φ' a (G.map e a) := ⟨e, h, rfl⟩

lemma Same.symm : Same φ φ' a a' → Same φ' φ a' a := by
  rintro ⟨e, h, rfl⟩
  exact ⟨e.symm, fun x => by rw [← h, Equiv.apply_symm_apply], G.map_symm_map _ _⟩

lemma Same.trans : Same φ φ' a a' → Same φ' φ'' a' a'' → Same φ φ'' a a'' := by
  rintro ⟨e, h, rfl⟩ ⟨f, h', rfl⟩
  exact ⟨e.trans f, fun x => (h' _).trans (h x), G.map_comp _ _ _⟩

lemma Same.eq (inj : Function.Injective φ) : Same φ φ a a₁ → a = a₁ := by
  rintro ⟨e, h, rfl⟩
  exact (G.map_eq_self (fun x => inj (h x)) _).symm

lemma Same.comp (ψ : U → V) : Same φ φ' a a' → Same (ψ ∘ φ) (ψ ∘ φ') a a' :=
  fun ⟨e, h, r⟩ => ⟨e, fun x => congrArg ψ (h x), r⟩

lemma Same.of_comp {ψ : U → V} (inj : Function.Injective ψ) :
    Same (ψ ∘ φ) (ψ ∘ φ') a a' → Same φ φ' a a' :=
  fun ⟨e, h, r⟩ => ⟨e, fun x => inj (h x), r⟩
end Same

/-- Two families are equal if the places are equal and the structures are the same. -/
lemma fam_ext {s t : (fam G I).Str U} (h : s.1 = t.1)
    (h₂ : ∀ i, Same Subtype.val Subtype.val (s.2 i) (t.2 i)) : s = t := by
  obtain ⟨A, a⟩ := s
  obtain ⟨B, c⟩ := t
  obtain rfl : A = B := h
  exact Sigma.ext rfl (heq_of_eq (funext fun i => (h₂ i).eq Subtype.val_injective))

lemma fam_same {s t : (fam G I).Str U} (h : s = t) {i j : I} (hij : i = j) :
    Same Subtype.val Subtype.val (s.2 i) (t.2 j) := by
  subst h hij
  exact ⟨Equiv.refl _, fun _ => rfl, G.map_id _⟩

/-- The structure on a block after a transport. -/
lemma fam_map (σ : U ≃ V) (s : (fam G I).Str U) (i : I) :
    Same (fun x => σ x.1) Subtype.val (s.2 i) (((fam G I).map σ s).2 i) :=
  same_map _ fun _ => rfl

/-- The same points, for a place and its new name. -/
def rename (e : I ≃ J) (f : U → I) (j : J) : {x // f x = e.symm j} ≃ {x // e (f x) = j} :=
  Equiv.subtypeEquivRight fun x => by rw [Equiv.eq_symm_apply]

/-- New names for the places. -/
def relabelFun (e : I ≃ J) (s : (fam G I).Str U) : (fam G J).Str U :=
  ⟨fun x => e (s.1 x), fun j => G.map (rename e s.1 j) (s.2 (e.symm j))⟩

lemma relabel_same (e : I ≃ J) (s : (fam G I).Str U) (j : J) :
    Same Subtype.val Subtype.val (s.2 (e.symm j)) ((relabelFun e s).2 j) := same_map _ fun _ => rfl

lemma relabel_trans {K : Type} [Finite K] (e : I ≃ J) (f : J ≃ K) (s : (fam G I).Str U) :
    relabelFun f (relabelFun e s) = relabelFun (e.trans f) s :=
  fam_ext rfl fun k => (relabel_same f _ k).symm.trans
    ((relabel_same e s _).symm.trans (relabel_same (e.trans f) s k))

lemma relabel_refl (s : (fam G I).Str U) : relabelFun (Equiv.refl I) s = s :=
  fam_ext rfl fun i => (relabel_same (Equiv.refl I) s i).symm

/-- New names for the places, as an isomorphism. -/
def relabel (e : I ≃ J) : Iso (fam G I) (fam G J) where
  app U _ := ⟨relabelFun e, relabelFun e.symm,
    fun s => by rw [relabel_trans, Equiv.self_trans_symm, relabel_refl],
    fun s => by rw [relabel_trans, Equiv.symm_trans_self, relabel_refl]⟩
  nat σ s := fam_ext rfl fun j => (relabel_same e _ j).symm.trans
    ((fam_map σ s _).symm.trans (((relabel_same e s j).comp σ).trans (fam_map σ _ j)))

/-- The pairs `(σ, s)` for which `σ` carries the block at `i` with its structure to the block
at `ρ i`. -/
noncomputable def blockSeries (G : Joyal) (ρ : Perm I) (g : ℕ+ → R) : R⟦X⟧ :=
  fixedSeries (fam G I) (relabel ρ) g

lemma blockSeries_conj (e : I ≃ J) (ρ : Perm I) (g : ℕ+ → R) :
    blockSeries G (e.permCongr ρ) g = blockSeries G ρ g := by
  refine (fixedSeries_iso (relabel e) _ _ g fun U _ s => ?_).symm
  change relabelFun e (relabelFun ρ s) = relabelFun (e.permCongr ρ) (relabelFun e s)
  rw [relabel_trans, relabel_trans]
  congr 1
  ext i; simp

lemma blockSeries_empty [IsEmpty I] (ρ : Perm I) (g : ℕ+ → R) : blockSeries G ρ g = 1 := by
  refine (eq_series _ _ fun n => ?_).symm
  rcases n with _ | n
  · have : Unique ((fixed (fam G I) (relabel ρ)).Str (Fin 0)) :=
      { default := ⟨(Equiv.refl _, ⟨fun x => x.elim0, fun i => isEmptyElim i⟩),
          Sigma.ext (Subsingleton.elim _ _) (Function.hfunext rfl fun i => isEmptyElim i)⟩
        uniq := fun z => Subtype.ext (Prod.ext (Subsingleton.elim _ _)
          (Sigma.ext (Subsingleton.elim _ _) (Function.hfunext rfl fun i => isEmptyElim i))) }
    rw [total, finsum_unique]
    simp [fixedWeight, cycleProd_empty]
  · have : IsEmpty ((fixed (fam G I) (relabel ρ)).Str (Fin (n + 1))) :=
      ⟨fun z => isEmptyElim (z.1.2.1 0)⟩
    rw [total, finsum_of_isEmpty]
    simp [coeff_one]

/-! ### Different cycles of blocks -/

section split
variable (A : Set I)

/-- The block at a place in `A`. -/
def partBlock (f : U → I) (i : A) :
    {x // f x = i} ≃ {x : (f ⁻¹' A : Set U) // (⟨f x, x.2⟩ : A) = i} where
  toFun x := ⟨⟨x, by rw [Set.mem_preimage, x.2]; exact i.2⟩, Subtype.ext x.2⟩
  invFun y := ⟨y.1, congrArg Subtype.val y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The blocks with places in `A`. -/
def part (s : (fam G I).Str U) : (fam G A).Str (s.1 ⁻¹' A : Set U) :=
  ⟨fun x => ⟨s.1 x, x.2⟩, fun i => G.map (partBlock A s.1 i) (s.2 i)⟩

/-- The blocks with places in `A` and the other blocks. -/
def parts (U : Type) [Finite U] (s : (fam G I).Str U) :
    (mul (fam G A) (fam G (Aᶜ : Set I))).Str U :=
  ⟨s.1 ⁻¹' A, part A s, part Aᶜ s⟩

lemma part_same (s : (fam G I).Str U) (i : A) :
    Same Subtype.val (fun x => (x.1 : U)) (s.2 i) ((part A s).2 i) := same_map _ fun _ => rfl

/-- Compare the parts of two families. -/
lemma part_eq {s t : (fam G I).Str U} (h : s.1 ⁻¹' A = t.1 ⁻¹' A)
    (e : (fam G A).map (castSet h) (part A s) = part A t) :
    (∀ x, s.1 x ∈ A → s.1 x = t.1 x) ∧
      ∀ i ∈ A, Same Subtype.val Subtype.val (s.2 i) (t.2 i) := by
  constructor
  · intro x hx
    have hx' : x ∈ t.1 ⁻¹' A := h ▸ hx
    exact congrArg Subtype.val (congrFun (congrArg Sigma.fst e) ⟨x, hx'⟩)
  · intro i hi
    exact (part_same A s ⟨i, hi⟩).trans (((fam_map (castSet h) (part A s) ⟨i, hi⟩).comp
      Subtype.val).trans (((fam_same e rfl).comp Subtype.val).trans (part_same A t ⟨i, hi⟩).symm))

open Classical in
lemma parts_bijective (U : Type) [Finite U] : Function.Bijective (parts (G := G) A U) := by
  constructor
  · intro s t e
    obtain ⟨h, h₁, h₂⟩ := eq_mul e
    obtain ⟨e₁, b₁⟩ := part_eq A h h₁
    obtain ⟨e₂, b₂⟩ := part_eq Aᶜ (congrArg compl h) h₂
    refine fam_ext (funext fun x => ?_) fun i => ?_
    · by_cases hx : s.1 x ∈ A
      exacts [e₁ x hx, e₂ x hx]
    · by_cases hi : i ∈ A
      exacts [b₁ i hi, b₂ i hi]
  · rintro ⟨B, ⟨f, a⟩, ⟨f', a'⟩⟩
    let F (x : U) : I := if h : x ∈ B then f ⟨x, h⟩ else f' ⟨x, h⟩
    have Fin (x : B) : F x = f x := by simp [F]
    have Fout (x : (Bᶜ : Set U)) : F x = f' x := dite_eq_right x.2
    have mem (x : U) : F x ∈ A ↔ x ∈ B := by
      by_cases h : x ∈ B
      · exact iff_of_true (Fin ⟨x, h⟩ ▸ (f _).2) h
      · exact iff_of_false (Fout ⟨x, h⟩ ▸ (f' _).2) h
    have ex (i : I) : ∃ c : G.Str {x // F x = i},
        (∀ h : i ∈ A, Same (fun x => (x.1 : U)) Subtype.val (a ⟨i, h⟩) c) ∧
          ∀ h : i ∉ A, Same (fun x => (x.1 : U)) Subtype.val (a' ⟨i, h⟩) c := by
      by_cases h : i ∈ A
      · let e : {x : B // f x = ⟨i, h⟩} ≃ {x // F x = i} :=
          ⟨fun x => ⟨x.1, (Fin x.1).trans (congrArg Subtype.val x.2)⟩,
            fun y => ⟨⟨y, (mem y).mp (y.2.symm ▸ h)⟩, Subtype.ext ((Fin _).symm.trans y.2)⟩,
            fun _ => rfl, fun _ => rfl⟩
        exact ⟨G.map e (a ⟨i, h⟩), fun _ => same_map e fun _ => rfl, fun h' => absurd h h'⟩
      · let e : {x : (Bᶜ : Set U) // f' x = ⟨i, h⟩} ≃ {x // F x = i} :=
          ⟨fun x => ⟨x.1, (Fout x.1).trans (congrArg Subtype.val x.2)⟩,
            fun y => ⟨⟨y, fun hy => h (y.2 ▸ (mem y).mpr hy)⟩,
              Subtype.ext ((Fout ⟨y, fun hy => h (y.2 ▸ (mem y).mpr hy)⟩).symm.trans y.2)⟩,
            fun _ => rfl, fun _ => rfl⟩
        exact ⟨G.map e (a' ⟨i, h⟩), fun h' => absurd h' h, fun _ => same_map e fun _ => rfl⟩
    choose c c₁ c₂ using ex
    have hB : F ⁻¹' A = B := Set.ext mem
    refine ⟨⟨F, c⟩, mul_ext hB ?_ ?_⟩
    · refine fam_ext (funext fun x => Subtype.ext (Fin x)) fun i => ?_
      refine Same.of_comp Subtype.val_injective (((fam_map _ _ i).comp Subtype.val).symm.trans ?_)
      exact (part_same A (⟨F, c⟩ : (fam G I).Str U) i).symm.trans (c₁ i i.2).symm
    · refine fam_ext (funext fun x => Subtype.ext (Fout x)) fun i => ?_
      refine Same.of_comp Subtype.val_injective (((fam_map _ _ i).comp Subtype.val).symm.trans ?_)
      exact (part_same Aᶜ (⟨F, c⟩ : (fam G I).Str U) i).symm.trans (c₂ i i.2).symm

/-- The blocks with places in `A` and the others are two families. -/
noncomputable def splitPlaces (G : Joyal) : Iso (fam G I) (mul (fam G A) (fam G (Aᶜ : Set I))) :=
  Iso.ofBijective (fun U _ => parts A U) (fun σ s => by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · refine fam_ext rfl fun i => ?_
      refine Same.of_comp Subtype.val_injective ((part_same A _ i).symm.trans ?_)
      refine (fam_map σ s i).symm.trans (Same.trans ((part_same A s i).comp σ) ?_)
      exact (fam_map (restrict σ (s.1 ⁻¹' A)) (part A s) i).comp Subtype.val
    · refine fam_ext rfl fun i => ?_
      refine Same.of_comp Subtype.val_injective ((part_same Aᶜ _ i).symm.trans ?_)
      refine (fam_map σ s i).symm.trans (Same.trans ((part_same Aᶜ s i).comp σ) ?_)
      exact (fam_map (restrict σ (s.1 ⁻¹' A)ᶜ) (part Aᶜ s) i).comp Subtype.val)
    fun U _ => parts_bijective A U

/-- The series for different cycles of blocks are multiplied. -/
lemma blockSeries_split (ρ : Perm I) (α : Perm A) (β : Perm (Aᶜ : Set I))
    (hα : ∀ x, (α x : I) = ρ x) (hβ : ∀ x, (β x : I) = ρ x) (g : ℕ+ → R) :
    blockSeries G ρ g = blockSeries G α g * blockSeries G β g := by
  unfold blockSeries
  rw [← fixedSeries_mul]
  refine fixedSeries_iso (splitPlaces A G) _ _ g fun U _ s => ?_
  have inv (i : I) : ρ i ∈ A ↔ i ∈ A := by
    by_cases h : i ∈ A
    · exact iff_of_true (hα ⟨i, h⟩ ▸ (α _).2) h
    · exact iff_of_false (hβ ⟨i, h⟩ ▸ (β _).2) h
  have inv' (B : Set I) (γ : Perm B) (hγ : ∀ x, (γ x : I) = ρ x) (i : B) :
      ρ.symm i = (γ.symm i : I) := by
    rw [Equiv.symm_apply_eq, ← hγ, Equiv.apply_symm_apply]
  have h : (relabelFun ρ s).1 ⁻¹' A = s.1 ⁻¹' A := Set.ext fun x => inv _
  refine mul_ext h ?_ ?_
  · refine fam_ext (funext fun x => Subtype.ext (hα ⟨s.1 x, x.2⟩).symm) fun i => ?_
    refine Same.of_comp Subtype.val_injective (((fam_map _ _ i).comp Subtype.val).symm.trans ?_)
    refine (part_same A (relabelFun ρ s) i).symm.trans ((relabel_same ρ s i).symm.trans ?_)
    exact (fam_same rfl (inv' A α hα i)).trans ((part_same A s _).trans
      ((relabel_same α (part A s) i).comp Subtype.val))
  · refine fam_ext (funext fun x => Subtype.ext (hβ ⟨s.1 x, x.2⟩).symm) fun i => ?_
    refine Same.of_comp Subtype.val_injective (((fam_map _ _ i).comp Subtype.val).symm.trans ?_)
    refine (part_same Aᶜ (relabelFun ρ s) i).symm.trans ((relabel_same ρ s i).symm.trans ?_)
    exact (fam_same rfl (inv' Aᶜ β hβ i)).trans ((part_same Aᶜ s _).trans
      ((relabel_same β (part Aᶜ s) i).comp Subtype.val))
end split

end Arche.Lessons.Species.BlockLists
