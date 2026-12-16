import Arche.Lessons.Separation
import Arche.Lessons.Family

/-! M059. Keep the two columns named. The value 'b' is the open
singleton's label. True is B's 1, false is the other team's 0. -/
namespace Arche.Sierpinski

open Set
open scoped Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- In the reverse key an open containing 1 must contain 0. -/
@[instance_reducible] def reversed : TopologicalSpace Bool where
  IsOpen U := true ∈ U → false ∈ U
  isOpen_univ := fun _ => trivial
  isOpen_inter _ _ hu hv h := ⟨hu h.1, hv h.2⟩
  isOpen_sUnion _ ho := by
    rintro ⟨U, hu, h⟩
    exact ⟨U, hu, ho U hu h⟩

@[instance_reducible] def key : Bool → TopologicalSpace Bool
  | true => Separation.oneWay
  | false => reversed

theorem opens (b : Bool) (V : Set Bool) :
    (key b).IsOpen V ↔ V = ∅ ∨ V = {b} ∨ V = univ := by
  cases b
  · change (true ∈ V → false ∈ V) ↔ _
    constructor
    · intro h
      by_cases h₁ : true ∈ V
      · exact .inr (.inr (Set.ext fun x => by cases x <;> simp [h₁, h h₁]))
      by_cases h₀ : false ∈ V
      · exact .inr (.inl (Set.ext fun x => by cases x <;> simp [h₀, h₁]))
      exact .inl (Set.ext fun x => by cases x <;> simp [h₀, h₁])
    · rintro (rfl | rfl | rfl) <;> simp
  · exact Separation.readings V

/-- Only one open does work. No assumption on the source. -/
theorem test (b : Bool) (f : X → Bool) :
    Continuous[_, key b] f ↔ IsOpen (f ⁻¹' {b}) := by
  let : TopologicalSpace Bool := key b
  constructor
  · exact fun h => h.isOpen_preimage _ ((opens b _).mpr (.inr (.inl rfl)))
  · intro h
    apply continuous_def.mpr
    intro V hv
    rcases (opens b V).mp hv with rfl | rfl | rfl
    · rw [preimage_empty]
      exact isOpen_empty
    · exact h
    · rw [preimage_univ]
      exact isOpen_univ

open Classical in
noncomputable def write (b : Bool) (U : Set X) (x : X) : Bool :=
  if x ∈ U then b else !b

omit [TopologicalSpace X] in
theorem readWrite (b : Bool) (U : Set X) : write b U ⁻¹' {b} = U := by
  ext x
  change write b U x = b ↔ x ∈ U
  by_cases hx : x ∈ U <;> cases b <;> simp [write, hx]

/-- Mark the given subset exactly, then use its openness to qualify the row. -/
theorem record (b : Bool) (U : Set X) (h : IsOpen U) :
    Continuous[_, key b] (write b U) ∧ write b U ⁻¹' {b} = U := by
  have marked := readWrite b U
  refine ⟨(test b _).mpr ?_, marked⟩
  rw [marked]
  exact h

theorem restore (b : Bool) (X : Type*) [TopologicalSpace X] :
    {U : Set X | IsOpen U} =
      {U | ∃ f : X → Bool, Continuous[_, key b] f ∧ f ⁻¹' {b} = U} := by
  ext U
  constructor
  · intro ho
    exact ⟨write b U, record b U ho⟩
  · rintro ⟨f, hf, rfl⟩
    exact (test b f).mp hf

omit [TopologicalSpace X] in
theorem writeRead (b : Bool) (f : X → Bool) : write b (f ⁻¹' {b}) = f := by
  funext x
  cases b <;> cases h : f x <;> simp [write, h]

/-- Supply both inverse laws, the actual decoder and the entry rule at every site. -/
theorem classify (b : Bool) (X : Type*) [TopologicalSpace X] :
    ∃ e : {f : X → Bool // Continuous[_, key b] f} ≃ {U : Set X // IsOpen U},
      (∀ f, (e f).val = f.val ⁻¹' {b}) ∧
      (∀ U x, (e.symm U).val x = b ↔ x ∈ U.val) := by
  let e : {f : X → Bool // Continuous[_, key b] f} ≃ {U : Set X // IsOpen U} :=
    { toFun := fun f => ⟨f.val ⁻¹' {b}, (test b f.val).mp f.property⟩
      invFun := fun U => ⟨write b U.val, (record b U.val U.property).1⟩
      left_inv := fun f => Subtype.ext (writeRead b f.val)
      right_inv := fun U => Subtype.ext (readWrite b U.val) }
  refine ⟨e, fun _ => rfl, ?_⟩
  intro U x
  change x ∈ write b U.val ⁻¹' {b} ↔ _
  rw [readWrite]

/-- There is a row even with no columns, and neither rows nor patches can differ. -/
theorem noSites (b : Bool) (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    (∃! f : X → Bool, Continuous[_, key b] f) ∧ (∃! U : Set X, IsOpen U) ∧
    (∀ f : X → Bool, f ⁻¹' {b} = ∅) ∧ (∅ : Set X) = univ := by
  have empty (U : Set X) : U = ∅ := Set.ext fun x => isEmptyElim x
  let row : X → Bool := fun x => isEmptyElim x
  have hc : Continuous[_, key b] row := by
    apply (test b row).mpr
    rw [empty (row ⁻¹' {b})]
    exact isOpen_empty
  exact ⟨⟨row, hc, fun _ _ => funext fun x => isEmptyElim x⟩,
    ⟨∅, isOpen_empty, fun U _ => empty U⟩, fun _ => empty _, (empty univ).symm⟩

/-- Keeping the old decoder gives a closed subset. -/
theorem wrongFibre (g : X → Bool) (h : Continuous[_, reversed] g) :
    IsClosed (g ⁻¹' {true}) := by
  have complement : (g ⁻¹' {true})ᶜ = g ⁻¹' {false} := by
    ext x
    cases hx : g x <;> simp [hx]
  apply isOpen_compl_iff.mp
  rw [complement]
  exact (test false g).mp h

/-- Witness: the sites keep the original topology. The output key changes. -/
theorem wrongKey :
    Continuous[Separation.oneWay, reversed] Bool.not ∧
    Bool.not ⁻¹' {false} = {true} ∧ Bool.not ⁻¹' {true} = {false} ∧
    ¬ Separation.oneWay.IsOpen (Bool.not ⁻¹' {true}) := by
  let : TopologicalSpace Bool := Separation.oneWay
  have zeros : Bool.not ⁻¹' {false} = {true} := Set.ext fun x => by cases x <;> simp
  have ones : Bool.not ⁻¹' {true} = {false} := Set.ext fun x => by cases x <;> simp
  refine ⟨(test false _).mpr ?_, zeros, ones, ?_⟩
  · rw [zeros]
    exact (Separation.readings _).mpr (.inr (.inl rfl))
  · rw [ones]
    intro h
    exact Bool.noConfusion (h rfl)

section
local instance : TopologicalSpace Bool := Separation.oneWay

/- Site x receives a 1 just when h x lies in the prescribed patch. -/
omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem copyOnes (h : X → Y) (U : Set Y) :
    (write true U ∘ h) ⁻¹' {true} = h ⁻¹' U := by
  change h ⁻¹' (write true U ⁻¹' {true}) = _
  rw [readWrite]

/-- Pull back twice in the forward direction. Choose a row for each open in reverse. -/
theorem audit (h : X → Y) : Continuous h ↔
    ∀ f : Y → Bool, Continuous f → Continuous (f ∘ h) := by
  constructor
  · intro hc f hf
    apply continuous_def.mpr
    intro V hv
    exact hc.isOpen_preimage (f ⁻¹' V) (hf.isOpen_preimage V hv)
  · intro allRows
    apply continuous_def.mpr
    intro U ho
    have hc := allRows (write true U) (record true U ho).1
    rw [← copyOnes h U]
    exact (test true _).mp hc

/-- The particular failed open gives a particular qualifying row and a failed copy. -/
theorem catchRow (h : X → Y) (U : Set Y) (o : IsOpen U) (bad : ¬ IsOpen (h ⁻¹' U)) :
    Continuous (write true U) ∧ ¬ Continuous (write true U ∘ h) := by
  refine ⟨(record true U o).1, fun hc => bad ?_⟩
  rw [← copyOnes h U]
  exact (test true _).mp hc

/-- M064 supplies the pointwise test. Read the marked settings of each fixed site. -/
theorem columns (a : Z → C(X, Bool)) :
    Continuous[_, MapFamily.pointwise X Bool] a ↔
      ∀ x : X, IsOpen {z | a z x = true} := by
  rw [MapFamily.pointTest]
  exact forall_congr' fun x => test true (fun z => a z x)

end

end Arche.Sierpinski
