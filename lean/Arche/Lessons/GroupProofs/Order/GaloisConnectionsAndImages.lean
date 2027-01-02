import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic

/-!
# Galois connections, and images against preimages

Certificates for three proofs of the order cluster: the closed elements of a Galois connection, the
bounds its two maps preserve, and the behaviour of images and preimages under the operations on sets.

The two conventions are written out as hypotheses: `y ≤ f x ↔ x ≤ g y` for a Galois connection and
`f x ≤ y ↔ x ≤ g y` for an adjunction. The second is the first for `P` and the dual of `Q`.
-/

namespace Arche.Lessons.GroupProofs.Order.GaloisConnectionsAndImages

/-- A closure operator: extensive, monotone and idempotent. -/
def IsClosure {P : Type*} [PartialOrder P] (c : P → P) : Prop :=
  (∀ x, x ≤ c x) ∧ (∀ x x', x ≤ x' → c x ≤ c x') ∧ ∀ x, c (c x) = c x

/-- An interior operator: a closure operator for the dual order. -/
def IsInterior {P : Type*} [PartialOrder P] (c : P → P) : Prop :=
  (∀ x, c x ≤ x) ∧ (∀ x x', x ≤ x' → c x ≤ c x') ∧ ∀ x, c (c x) = c x

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Statement 1: the maps are extensive together and reverse the order. -/
theorem extensive {f : P → Q} {g : Q → P} (h : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) : x ≤ g (f x) :=
  (h x (f x)).mp le_rfl

theorem antitone_left {f : P → Q} {g : Q → P} (h : ∀ x y, y ≤ f x ↔ x ≤ g y) (x x' : P)
    (hx : x ≤ x') : f x' ≤ f x :=
  (h x (f x')).mpr (hx.trans (extensive h x'))

/-- Statement 2: `f g f = f`, by antisymmetry. -/
theorem triple {f : P → Q} {g : Q → P} (h : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) :
    f (g (f x)) = f x :=
  le_antisymm (antitone_left h _ _ (extensive h x)) (extensive (fun y x => (h x y).symm) (f x))

/-- Statement 3 for one composite. -/
theorem closure_comp {f : P → Q} {g : Q → P} (h : ∀ x y, y ≤ f x ↔ x ≤ g y) :
    IsClosure fun x => g (f x) :=
  ⟨extensive h, fun _ _ hx => antitone_left (fun y x => (h x y).symm) _ _ (antitone_left h _ _ hx),
    fun x => congrArg g (triple h x)⟩

/-- Statement 4: the closed elements are the values of `g`. -/
theorem closed_eq_range {f : P → Q} {g : Q → P} (h : ∀ x y, y ≤ f x ↔ x ≤ g y) :
    {x | g (f x) = x} = Set.range g := by
  ext x
  constructor
  · intro hx
    exact ⟨f x, hx⟩
  · rintro ⟨y, rfl⟩
    exact triple (fun y x => (h x y).symm) y

/-- Statement 4: the restrictions to the closed elements are mutually inverse and reverse the order. -/
theorem closed_correspond {f : P → Q} {g : Q → P} (h : ∀ x y, y ≤ f x ↔ x ≤ g y) :
    ∃ e : {x // g (f x) = x} ≃ {y // f (g y) = y},
      (∀ x, (e x : Q) = f x) ∧ (∀ y, (e.symm y : P) = g y) ∧
      ∀ x x' : {x // g (f x) = x}, (x : P) ≤ x' ↔ (e x' : Q) ≤ e x := by
  refine ⟨⟨fun x => ⟨f x, triple h x⟩, fun y => ⟨g y, triple (fun y x => (h x y).symm) y⟩,
    fun x => Subtype.ext x.2, fun y => Subtype.ext y.2⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  intro x x'
  refine ⟨fun hx => antitone_left h _ _ hx, fun hx => ?_⟩
  have : g (f x) ≤ g (f x') := antitone_left (fun y x => (h x y).symm) _ _ hx
  rwa [x.2, x'.2] at this

/-- `grp.order.galois-closure.proof-apply-the-maps-three-times`.
Putting `y = f x` in the equivalence gives `x ≤ g (f x)`; hence `f` and `g` reverse the order, and
`f g f = f` by antisymmetry. The rest follows from these. The adjunction is the same connection between
`P` and the dual of `Q`. -/
theorem closed_elements_correspond (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (g : Q → P) :
    ((∀ x y, y ≤ f x ↔ x ≤ g y) →
      (∀ x x', x ≤ x' → f x' ≤ f x) ∧ (∀ y y', y ≤ y' → g y' ≤ g y) ∧
      (∀ x, x ≤ g (f x)) ∧ (∀ y, y ≤ f (g y)) ∧
      IsClosure (fun x => g (f x)) ∧ IsClosure (fun y => f (g y)) ∧
      (∀ x, f (g (f x)) = f x) ∧ (∀ y, g (f (g y)) = g y) ∧
      {x | g (f x) = x} = Set.range g ∧ {y | f (g y) = y} = Set.range f ∧
      ∃ e : {x // g (f x) = x} ≃ {y // f (g y) = y},
        (∀ x, (e x : Q) = f x) ∧ (∀ y, (e.symm y : P) = g y) ∧
        ∀ x x' : {x // g (f x) = x}, (x : P) ≤ x' ↔ (e x' : Q) ≤ e x) ∧
    ((∀ x y, f x ≤ y ↔ x ≤ g y) →
      IsClosure (fun x => g (f x)) ∧ IsInterior (fun y => f (g y)) ∧
      (∀ x, f (g (f x)) = f x) ∧ (∀ y, g (f (g y)) = g y) ∧
      {x | g (f x) = x} = Set.range g ∧ {y | f (g y) = y} = Set.range f ∧
      ∃ e : {x // g (f x) = x} ≃ {y // f (g y) = y},
        (∀ x, (e x : Q) = f x) ∧ (∀ y, (e.symm y : P) = g y) ∧
        ∀ x x' : {x // g (f x) = x}, (x : P) ≤ x' ↔ (e x : Q) ≤ e x') := by
  constructor
  · intro h
    have h' : ∀ y x, x ≤ g y ↔ y ≤ f x := fun y x => (h x y).symm
    exact ⟨antitone_left h, antitone_left h', extensive h, extensive h', closure_comp h,
      closure_comp h', triple h, triple h', closed_eq_range h, closed_eq_range h',
      closed_correspond h⟩
  · intro h
    let f' : P → Qᵒᵈ := fun x => OrderDual.toDual (f x)
    let g' : Qᵒᵈ → P := fun y => g (OrderDual.ofDual y)
    have k : ∀ (x : P) (y : Qᵒᵈ), y ≤ f' x ↔ x ≤ g' y := fun x y => h x (OrderDual.ofDual y)
    have k' : ∀ (y : Qᵒᵈ) (x : P), x ≤ g' y ↔ y ≤ f' x := fun y x => (k x y).symm
    obtain ⟨i1, i2, i3⟩ := closure_comp (P := Qᵒᵈ) (Q := P) k'
    refine ⟨closure_comp (Q := Qᵒᵈ) k, ⟨i1, fun y y' hy => i2 y' y hy, i3⟩, triple (Q := Qᵒᵈ) k,
      triple (P := Qᵒᵈ) (Q := P) k',
      closed_eq_range (Q := Qᵒᵈ) k, closed_eq_range (P := Qᵒᵈ) (Q := P) k', ?_⟩
    obtain ⟨e, he, he', hord⟩ := closed_correspond (Q := Qᵒᵈ) k
    exact ⟨e, he, he', hord⟩

/-- The chain of equivalences: `f s*` lies below exactly the upper bounds of the `f s`. -/
theorem lower_adjoint_isLUB {f : P → Q} {g : Q → P} (h : ∀ x y, f x ≤ y ↔ x ≤ g y) {S : Set P}
    {s : P} (hs : IsLUB S s) : IsLUB (f '' S) (f s) := by
  have key : ∀ y, f s ≤ y ↔ ∀ x ∈ S, f x ≤ y := fun y =>
    calc f s ≤ y ↔ s ≤ g y := h s y
      _ ↔ ∀ x ∈ S, x ≤ g y := ⟨fun hy _ hx => (hs.1 hx).trans hy, fun hy => hs.2 hy⟩
      _ ↔ ∀ x ∈ S, f x ≤ y := forall₂_congr fun x _ => (h x y).symm
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact (key (f s)).mp le_rfl x hx
  · intro y hy
    exact (key y).mpr fun x hx => hy ⟨x, hx, rfl⟩

/-- `grp.order.galois-closure.proof-compare-the-upper-bounds`.
`f s* ≤ y` holds exactly when every `f s ≤ y`, by a chain of equivalences through `g`. The other three
claims are this one in dual posets. -/
theorem adjoints_preserve_bounds (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    (f : P → Q) (g : Q → P) :
    ((∀ x y, f x ≤ y ↔ x ≤ g y) →
      (∀ (S : Set P) (s : P), IsLUB S s → IsLUB (f '' S) (f s)) ∧
      ∀ (T : Set Q) (t : Q), IsGLB T t → IsGLB (g '' T) (g t)) ∧
    ((∀ x y, y ≤ f x ↔ x ≤ g y) →
      (∀ (S : Set P) (s : P), IsLUB S s → IsGLB (f '' S) (f s)) ∧
      ∀ (T : Set Q) (t : Q), IsLUB T t → IsGLB (g '' T) (g t)) := by
  refine ⟨fun h => ⟨fun S s hs => lower_adjoint_isLUB h hs, fun T t ht => ?_⟩,
    fun h => ⟨fun S s hs => ?_, fun T t ht => ?_⟩⟩
  · exact lower_adjoint_isLUB (P := Qᵒᵈ) (Q := Pᵒᵈ) (f := g) (g := f)
      (fun y x => (h x y).symm) ht
  · exact lower_adjoint_isLUB (P := P) (Q := Qᵒᵈ) (f := f) (g := g) h hs
  · exact lower_adjoint_isLUB (P := Q) (Q := Pᵒᵈ) (f := g) (g := f) (fun y x => (h x y).symm) ht

/-- The indicator map of a subset, with values in the two-element lattice `Bool`. -/
noncomputable def ind {Y : Type*} (B : Set Y) : Y → Bool := by
  classical exact fun y => decide (y ∈ B)

theorem ind_eq_true {Y : Type*} (B : Set Y) (y : Y) : ind B y = true ↔ y ∈ B := by
  simp [ind]

/-- A subset is determined by its indicator. -/
theorem ind_injective {Y : Type*} : Function.Injective (ind : Set Y → Y → Bool) := by
  intro B B' h
  ext y
  rw [← ind_eq_true B, ← ind_eq_true B', h]

/-- The indicator of the preimage is the composite. -/
theorem ind_preimage {X Y : Type*} (f : X → Y) (B : Set Y) : ind (f ⁻¹' B) = ind B ∘ f := by
  funext x
  rw [Bool.eq_iff_iff, ind_eq_true, Function.comp_apply, ind_eq_true]
  exact Iff.rfl

theorem ind_iUnion {Y : Type*} {I : Type*} (B : I → Set Y) :
    ind (⋃ i, B i) = fun y => ⨆ i, ind (B i) y := by
  funext y
  apply le_antisymm
  · by_cases h : y ∈ ⋃ i, B i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      have : ind (B i) y ≤ ⨆ i, ind (B i) y := le_iSup (fun i => ind (B i) y) i
      rw [(ind_eq_true _ _).mpr hi] at this
      exact (Bool.le_true _).trans this
    · rw [← ind_eq_true, Bool.not_eq_true] at h
      rw [h]
      exact Bool.false_le _
  · refine iSup_le fun i => ?_
    rw [Bool.le_iff_imp, ind_eq_true, ind_eq_true]
    exact fun h => Set.mem_iUnion.mpr ⟨i, h⟩

theorem ind_iInter {Y : Type*} {I : Type*} (B : I → Set Y) :
    ind (⋂ i, B i) = fun y => ⨅ i, ind (B i) y := by
  funext y
  apply le_antisymm
  · refine le_iInf fun i => ?_
    rw [Bool.le_iff_imp, ind_eq_true, ind_eq_true]
    exact fun h => Set.mem_iInter.mp h i
  · by_cases h : y ∈ ⋂ i, B i
    · rw [(ind_eq_true _ _).mpr h]
      exact Bool.le_true _
    · obtain ⟨i, hi⟩ : ∃ i, y ∉ B i := by
        by_contra hno
        exact h (Set.mem_iInter.mpr fun i => not_not.mp fun hi => hno ⟨i, hi⟩)
      rw [← ind_eq_true, Bool.not_eq_true] at hi
      have : ⨅ i, ind (B i) y ≤ ind (B i) y := iInf_le (fun i => ind (B i) y) i
      rw [hi] at this
      exact this.trans (Bool.false_le _)

theorem ind_compl {Y : Type*} (B : Set Y) : ind Bᶜ = fun y => !ind B y := by
  funext y
  rw [Bool.eq_iff_iff, ind_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ind_eq_true]
  exact Iff.rfl

/-- The one equivalence from which the laws for images are read. -/
theorem image_adjunction {X Y : Type*} (f : X → Y) (A : Set X) (C : Set Y) :
    f '' A ⊆ C ↔ A ⊆ f ⁻¹' C := by
  constructor
  · intro h a ha
    exact h ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h ha

theorem union_adjunction {X : Type*} {I : Type*} (A : I → Set X) (C : Set X) :
    ⋃ i, A i ⊆ C ↔ ∀ i, A i ⊆ C := Set.iUnion_subset_iff

/-- `grp.order.image-and-preimage.proof-indicators-and-adjunction`.
The preimage is composition with the indicator, and union, intersection and complement are computed one
point at a time. The laws for images are read off `f(A) ⊆ C ↔ A ⊆ f⁻¹(C)`: two sets contained in the
same sets `C` are equal. For the last statement `f⁻¹(f(A)) = A` for injective `f` and `f(f⁻¹(C)) = C` for
`C` in the image are combined with the law for preimages. -/
theorem image_and_preimage {X Y I : Type*} [Nonempty I] (f : X → Y) (A : I → Set X)
    (B : I → Set Y) :
    (f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i ∧ f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i ∧
      ∀ C : Set Y, f ⁻¹' Cᶜ = (f ⁻¹' C)ᶜ) ∧
    (f '' (⋃ i, A i) = ⋃ i, f '' A i ∧ f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i) ∧
    ((∀ S T : Set X, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f) ∧
    ∃ (u : Fin 2 → Fin 1) (S : Set (Fin 2)), u '' Sᶜ = Set.univ ∧ (u '' S)ᶜ = ∅ := by
  have pre_inter : ∀ C C' : Set Y, f ⁻¹' (C ∩ C') = f ⁻¹' C ∩ f ⁻¹' C' := by
    intro C C'
    rw [Set.inter_eq_iInter, Set.inter_eq_iInter]
    apply ind_injective
    rw [ind_preimage, ind_iInter, ind_iInter]
    funext x
    refine iInf_congr fun b => ?_
    cases b <;> exact (congrFun (ind_preimage f _) x).symm
  refine ⟨⟨?_, ?_, fun C => ?_⟩, ⟨?_, ?_⟩, ⟨fun h => ?_, fun hf S T => ?_⟩, ?_⟩
  · apply ind_injective
    rw [ind_preimage, ind_iUnion, ind_iUnion]
    funext x
    exact iSup_congr fun i => (congrFun (ind_preimage f (B i)) x).symm
  · apply ind_injective
    rw [ind_preimage, ind_iInter, ind_iInter]
    funext x
    exact iInf_congr fun i => (congrFun (ind_preimage f (B i)) x).symm
  · apply ind_injective
    rw [ind_preimage, ind_compl, ind_compl, ind_preimage]
    rfl
  · have same : ∀ C : Set Y, f '' (⋃ i, A i) ⊆ C ↔ ⋃ i, f '' A i ⊆ C := fun C => by
      rw [image_adjunction, union_adjunction, union_adjunction]
      exact forall_congr' fun i => (image_adjunction f (A i) C).symm
    exact Set.Subset.antisymm ((same _).mpr Set.Subset.rfl) ((same _).mp Set.Subset.rfl)
  · refine Set.subset_iInter fun i => ?_
    exact (image_adjunction f _ _).mpr
      ((Set.iInter_subset A i).trans ((image_adjunction f _ _).mp Set.Subset.rfl))
  · intro x y hxy
    have hmem : f x ∈ f '' ({x} ∩ {y}) := by
      rw [h]
      exact ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    obtain ⟨z, ⟨hzx, hzy⟩, _⟩ := hmem
    exact (Set.mem_singleton_iff.mp hzx).symm.trans (Set.mem_singleton_iff.mp hzy)
  · have back : ∀ S : Set X, f ⁻¹' (f '' S) = S := by
      intro S
      apply Set.Subset.antisymm
      · rintro x ⟨a, ha, hax⟩
        exact hf hax ▸ ha
      · exact (image_adjunction f S _).mp Set.Subset.rfl
    have forth : ∀ C ⊆ Set.range f, f '' (f ⁻¹' C) = C := by
      intro C hC
      apply Set.Subset.antisymm
      · exact (image_adjunction f _ C).mpr Set.Subset.rfl
      · intro c hc
        obtain ⟨x, rfl⟩ := hC hc
        exact ⟨x, hc, rfl⟩
    have hC : f '' S ∩ f '' T ⊆ Set.range f := by
      rintro _ ⟨⟨a, _, rfl⟩, _⟩
      exact ⟨a, rfl⟩
    rw [← forth _ hC, pre_inter, back, back]
  · refine ⟨fun _ => 0, {0}, ?_, ?_⟩
    · refine Set.eq_univ_of_forall fun y => ⟨1, fun h => ?_, Subsingleton.elim _ _⟩
      exact absurd (Set.mem_singleton_iff.mp h) (by decide)
    · refine Set.eq_empty_of_forall_notMem fun y hy => hy ⟨0, rfl, Subsingleton.elim _ _⟩

end Arche.Lessons.GroupProofs.Order.GaloisConnectionsAndImages
