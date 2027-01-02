import Mathlib.Order.Cover
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.Interval.Set.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic

/-!
# Extremal elements, and what an order isomorphism carries across

`Greatest`, `Least`, `Maximal'`, `Minimal'`, `Chain` and `Antichain` are the notions of the library,
written out; a chain is non-empty. The dual of a poset `P` is `Pᵒᵈ`.
-/

namespace Arche.Lessons.GroupProofs.Order.PosetTransport

open Set Cardinal

universe u v

section Notions
variable {P : Type u} [PartialOrder P]

/-- `g` lies above every element. -/
def Greatest (g : P) : Prop := ∀ x, x ≤ g
/-- `g` lies below every element. -/
def Least (g : P) : Prop := ∀ x, g ≤ x
/-- Nothing lies strictly above `m`. -/
def Maximal' (m : P) : Prop := ∀ x, ¬ m < x
/-- Nothing lies strictly below `m`. -/
def Minimal' (m : P) : Prop := ∀ x, ¬ x < m
/-- A non-empty set of pairwise comparable elements. -/
def Chain (C : Set P) : Prop := C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x
/-- A set with no two distinct comparable elements. -/
def Antichain (C : Set P) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ x ≤ y ∧ ¬ y ≤ x

end Notions

/-! ## Greatest against maximal -/

/-- Statements 1 to 3, by antisymmetry. -/
lemma greatest_against_maximal (P : Type u) [PartialOrder P] :
    (∀ g g' : P, Greatest g → Greatest g' → g = g') ∧
    (∀ g : P, Greatest g → Maximal' g ∧ ∀ m : P, Maximal' m → m = g) ∧
    ((∀ x y : P, x ≤ y ∨ y ≤ x) → ∀ m : P, Maximal' m ↔ Greatest m) := by
  have two (g : P) (hg : Greatest g) : Maximal' g ∧ ∀ m : P, Maximal' m → m = g := by
    refine ⟨fun x hx => ?_, fun m hm => ?_⟩
    · exact hx.ne (le_antisymm hx.le (hg x))
    · by_contra ne
      exact hm g (lt_of_le_of_ne (hg m) ne)
  refine ⟨fun g g' hg hg' => le_antisymm (hg' g) (hg g'), two, fun tot m => ⟨fun hm x => ?_, fun h => (two m h).1⟩⟩
  rcases tot x m with h | h
  · exact h
  · by_contra ne
    exact hm x (lt_of_le_of_ne h fun e => ne e.ge)

/-- `grp.order.maximal-and-greatest.proof-antisymmetry-twice`: antisymmetry for a greatest element and
anything above it; the statements on least and minimal elements are those for the dual poset. -/
theorem maximal_and_greatest (P : Type u) [PartialOrder P] :
    ((∀ g g' : P, Greatest g → Greatest g' → g = g') ∧
      (∀ g : P, Greatest g → Maximal' g ∧ ∀ m : P, Maximal' m → m = g) ∧
      ((∀ x y : P, x ≤ y ∨ y ≤ x) → ∀ m : P, Maximal' m ↔ Greatest m)) ∧
    ((∀ g g' : P, Least g → Least g' → g = g') ∧
      (∀ g : P, Least g → Minimal' g ∧ ∀ m : P, Minimal' m → m = g) ∧
      ((∀ x y : P, x ≤ y ∨ y ≤ x) → ∀ m : P, Minimal' m ↔ Least m)) := by
  refine ⟨greatest_against_maximal P, ?_⟩
  obtain ⟨one, two, three⟩ := greatest_against_maximal Pᵒᵈ
  exact ⟨one, two, fun tot => three fun x y => tot y x⟩

/-! ## Transport along an isomorphism -/

section Claims
variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- The cardinals of the chains of `P`, in a universe large enough to compare with `Q`. -/
def chainSizes (P : Type u) [PartialOrder P] : Set Cardinal.{max u v} :=
  {κ | ∃ C : Set P, Chain C ∧ lift.{v} #C = κ}

/-- The cardinals of the antichains of `P`. -/
def antichainSizes (P : Type u) [PartialOrder P] : Set Cardinal.{max u v} :=
  {κ | ∃ C : Set P, Antichain C ∧ lift.{v} #C = κ}

/-- `X` and `Y` have the same number of elements. -/
def SameNumber (X : Type u) (Y : Type v) : Prop := lift.{v} #X = lift.{u} #Y

/-- Statements 1 to 6 for a map `f : P → Q`. -/
def CarriesAcross (f : P → Q) : Prop :=
  -- 1
  (∀ (S : Set P) (u : P), (u ∈ upperBounds S ↔ f u ∈ upperBounds (f '' S)) ∧
    (IsLUB S u ↔ IsLUB (f '' S) (f u)) ∧
    (u ∈ lowerBounds S ↔ f u ∈ lowerBounds (f '' S)) ∧
    (IsGLB S u ↔ IsGLB (f '' S) (f u))) ∧
  (∀ S : Set P, ((∃ s, IsLUB S s) ↔ ∃ w, IsLUB (f '' S) w) ∧
    (∀ s w, IsLUB S s → IsLUB (f '' S) w → f s = w) ∧
    ((∃ s, IsGLB S s) ↔ ∃ w, IsGLB (f '' S) w) ∧
    (∀ s w, IsGLB S s → IsGLB (f '' S) w → f s = w)) ∧
  -- 2
  (∀ x : P, (Maximal' x ↔ Maximal' (f x)) ∧ (Minimal' x ↔ Minimal' (f x)) ∧
    (Greatest x ↔ Greatest (f x)) ∧ (Least x ↔ Least (f x))) ∧
  -- 3
  (∀ x y : P, x ⋖ y ↔ f x ⋖ f y) ∧
  -- 4
  (∀ C : Set P, (Chain C ↔ Chain (f '' C)) ∧ (Antichain C ↔ Antichain (f '' C))) ∧
  -- 5
  ((∀ x : P, f '' Iic x = Iic (f x) ∧ f '' Ici x = Ici (f x)) ∧
    (∀ x y : P, f '' Icc x y = Icc (f x) (f y)) ∧
    (∀ x : P, (∃ g : Iic x ≃o Iic (f x), ∀ z, (g z : Q) = f z) ∧
      ∃ g : Ici x ≃o Ici (f x), ∀ z, (g z : Q) = f z) ∧
    (∀ x y : P, ∃ g : Icc x y ≃o Icc (f x) (f y), ∀ z, (g z : Q) = f z)) ∧
  -- 6
  (SameNumber P Q ∧
    SameNumber {p : P × P // p.1 < p.2} {q : Q × Q // q.1 < q.2} ∧
    SameNumber {p : P × P // p.1 ⋖ p.2} {q : Q × Q // q.1 ⋖ q.2} ∧
    SameNumber {x : P // Maximal' x} {w : Q // Maximal' w} ∧
    SameNumber {x : P // Minimal' x} {w : Q // Minimal' w} ∧
    ((∃ x : P, Greatest x) ↔ ∃ w : Q, Greatest w) ∧
    ((∃ x : P, Least x) ↔ ∃ w : Q, Least w) ∧
    (∀ κ, IsGreatest (chainSizes.{u, v} P) κ ↔ IsGreatest (chainSizes.{v, u} Q) κ) ∧
    (∀ κ, IsGreatest (antichainSizes.{u, v} P) κ ↔ IsGreatest (antichainSizes.{v, u} Q) κ))

/-- Statements 1′ to 6′ for a map `f : P → Q`. The restrictions are bijections `g` that
reverse the order. -/
def CarriesAcrossReversed (f : P → Q) : Prop :=
  -- 1′
  (∀ (S : Set P) (u : P), (u ∈ upperBounds S ↔ f u ∈ lowerBounds (f '' S)) ∧
    (IsLUB S u ↔ IsGLB (f '' S) (f u)) ∧
    (u ∈ lowerBounds S ↔ f u ∈ upperBounds (f '' S)) ∧
    (IsGLB S u ↔ IsLUB (f '' S) (f u))) ∧
  (∀ S : Set P, ((∃ s, IsLUB S s) ↔ ∃ w, IsGLB (f '' S) w) ∧
    (∀ s w, IsLUB S s → IsGLB (f '' S) w → f s = w) ∧
    ((∃ s, IsGLB S s) ↔ ∃ w, IsLUB (f '' S) w) ∧
    (∀ s w, IsGLB S s → IsLUB (f '' S) w → f s = w)) ∧
  -- 2′
  (∀ x : P, (Maximal' x ↔ Minimal' (f x)) ∧ (Minimal' x ↔ Maximal' (f x)) ∧
    (Greatest x ↔ Least (f x)) ∧ (Least x ↔ Greatest (f x))) ∧
  -- 3′
  (∀ x y : P, x ⋖ y ↔ f y ⋖ f x) ∧
  -- 4′
  (∀ C : Set P, (Chain C ↔ Chain (f '' C)) ∧ (Antichain C ↔ Antichain (f '' C))) ∧
  -- 5′
  ((∀ x : P, f '' Iic x = Ici (f x) ∧ f '' Ici x = Iic (f x)) ∧
    (∀ x y : P, f '' Icc x y = Icc (f y) (f x)) ∧
    (∀ x : P, (∃ g : Iic x ≃ Ici (f x), (∀ z, (g z : Q) = f z) ∧ ∀ z z', z ≤ z' ↔ g z' ≤ g z) ∧
      ∃ g : Ici x ≃ Iic (f x), (∀ z, (g z : Q) = f z) ∧ ∀ z z', z ≤ z' ↔ g z' ≤ g z) ∧
    (∀ x y : P, ∃ g : Icc x y ≃ Icc (f y) (f x),
      (∀ z, (g z : Q) = f z) ∧ ∀ z z', z ≤ z' ↔ g z' ≤ g z)) ∧
  -- 6′
  (SameNumber P Q ∧
    SameNumber {p : P × P // p.1 < p.2} {q : Q × Q // q.1 < q.2} ∧
    SameNumber {p : P × P // p.1 ⋖ p.2} {q : Q × Q // q.1 ⋖ q.2} ∧
    SameNumber {x : P // Maximal' x} {w : Q // Minimal' w} ∧
    SameNumber {x : P // Minimal' x} {w : Q // Maximal' w} ∧
    ((∃ x : P, Greatest x) ↔ ∃ w : Q, Least w) ∧
    ((∃ x : P, Least x) ↔ ∃ w : Q, Greatest w) ∧
    (∀ κ, IsGreatest (chainSizes.{u, v} P) κ ↔ IsGreatest (chainSizes.{v, u} Q) κ) ∧
    (∀ κ, IsGreatest (antichainSizes.{u, v} P) κ ↔ IsGreatest (antichainSizes.{v, u} Q) κ))

lemma sameNumber_of_equiv {X : Type u} {Y : Type v} (e : X ≃ Y) : SameNumber X Y :=
  Cardinal.lift_mk_eq'.mpr ⟨e⟩

/-! ### The six statements -/

lemma upper (f : P ≃o Q) (S : Set P) (u : P) :
    u ∈ upperBounds S ↔ f u ∈ upperBounds (f '' S) := by
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    exact f.le_iff_le.mpr (h hs)
  · intro h s hs
    exact f.le_iff_le.mp (h ⟨s, hs, rfl⟩)

lemma supremum (f : P ≃o Q) (S : Set P) (u : P) : IsLUB S u ↔ IsLUB (f '' S) (f u) := by
  constructor
  · rintro ⟨h, least⟩
    refine ⟨(upper f S u).mp h, fun w hw => ?_⟩
    obtain ⟨v, rfl⟩ := f.surjective w
    exact f.le_iff_le.mpr (least ((upper f S v).mpr hw))
  · rintro ⟨h, least⟩
    exact ⟨(upper f S u).mpr h, fun v hv => f.le_iff_le.mp (least ((upper f S v).mp hv))⟩

lemma supremum_exists (f : P ≃o Q) (S : Set P) :
    ((∃ s, IsLUB S s) ↔ ∃ w, IsLUB (f '' S) w) ∧
    (∀ s w, IsLUB S s → IsLUB (f '' S) w → f s = w) := by
  refine ⟨⟨fun ⟨s, hs⟩ => ⟨f s, (supremum f S s).mp hs⟩, fun ⟨w, hw⟩ => ?_⟩,
    fun s w hs hw => ((supremum f S s).mp hs).unique hw⟩
  obtain ⟨s, rfl⟩ := f.surjective w
  exact ⟨s, (supremum f S s).mpr hw⟩

lemma maximal_iff (f : P ≃o Q) (x : P) : Maximal' x ↔ Maximal' (f x) := by
  constructor
  · intro h w hw
    obtain ⟨z, rfl⟩ := f.surjective w
    exact h z (f.lt_iff_lt.mp hw)
  · exact fun h z hz => h (f z) (f.lt_iff_lt.mpr hz)

lemma greatest_iff (f : P ≃o Q) (x : P) : Greatest x ↔ Greatest (f x) := by
  constructor
  · intro h w
    obtain ⟨z, rfl⟩ := f.surjective w
    exact f.le_iff_le.mpr (h z)
  · exact fun h z => f.le_iff_le.mp (h (f z))

lemma covers_iff (f : P ≃o Q) (x y : P) : x ⋖ y ↔ f x ⋖ f y := by
  constructor
  · rintro ⟨h, none⟩
    refine ⟨f.lt_iff_lt.mpr h, fun w hw hw' => ?_⟩
    obtain ⟨z, rfl⟩ := f.surjective w
    exact none (f.lt_iff_lt.mp hw) (f.lt_iff_lt.mp hw')
  · rintro ⟨h, none⟩
    exact ⟨f.lt_iff_lt.mp h, fun z hz hz' => none (f.lt_iff_lt.mpr hz) (f.lt_iff_lt.mpr hz')⟩

lemma chain_iff (f : P ≃o Q) (C : Set P) : Chain C ↔ Chain (f '' C) := by
  unfold Chain
  simp only [image_nonempty, forall_mem_image, f.le_iff_le]

lemma antichain_iff (f : P ≃o Q) (C : Set P) : Antichain C ↔ Antichain (f '' C) := by
  unfold Antichain
  simp only [forall_mem_image, f.le_iff_le, ne_eq, f.injective.eq_iff]

lemma image_down (f : P ≃o Q) (x : P) : f '' Iic x = Iic (f x) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact f.le_iff_le.mpr hz
  · intro hw
    obtain ⟨z, rfl⟩ := f.surjective w
    exact ⟨z, f.le_iff_le.mp hw, rfl⟩

lemma image_up (f : P ≃o Q) (x : P) : f '' Ici x = Ici (f x) := image_down f.dual x

lemma image_interval (f : P ≃o Q) (x y : P) : f '' Icc x y = Icc (f x) (f y) := by
  rw [← Ici_inter_Iic, image_inter f.injective, image_up, image_down, Ici_inter_Iic]

/-- The restriction of `f` to a subset, onto any set known to be its image. -/
lemma restriction (f : P ≃o Q) {A : Set P} {B : Set Q} (h : f '' A = B) :
    ∃ g : A ≃o B, ∀ z, (g z : Q) = f z := by
  subst h
  exact ⟨⟨f.toEquiv.image A, fun {a b} => f.le_iff_le (x := a.1) (y := b.1)⟩, fun _ => rfl⟩

/-- `f` carries the elements with a property onto those with the corresponding property. -/
lemma count {X : Type u} {Y : Type v} (e : X ≃ Y) {p : X → Prop} {q : Y → Prop}
    (h : ∀ x, p x ↔ q (e x)) : SameNumber {x // p x} {y // q y} :=
  sameNumber_of_equiv (e.subtypeEquiv h)

lemma exists_iff (f : P ≃o Q) {p : P → Prop} {q : Q → Prop} (h : ∀ x, p x ↔ q (f x)) :
    (∃ x, p x) ↔ ∃ w, q w := by
  rw [f.surjective.exists]
  exact exists_congr h

/-- Sets of `P` with a property and sets of `Q` with the corresponding one have the same sizes. -/
lemma sizes (f : P ≃o Q) {p : Set P → Prop} {q : Set Q → Prop} (h : ∀ C, p C ↔ q (f '' C)) :
    {κ : Cardinal.{max u v} | ∃ C : Set P, p C ∧ lift.{v} #C = κ} =
      {κ | ∃ D : Set Q, q D ∧ lift.{u} #D = κ} := by
  have size (C : Set P) : lift.{v} #C = lift.{u} #(f '' C) :=
    sameNumber_of_equiv (f.toEquiv.image C)
  ext κ
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact ⟨f '' C, (h C).mp hC, (size C).symm⟩
  · rintro ⟨D, hD, rfl⟩
    have back : f '' (f ⁻¹' D) = D := image_preimage_eq D f.surjective
    refine ⟨f ⁻¹' D, (h _).mpr (by rwa [back]), ?_⟩
    rw [size, back]

lemma carries_across (f : P ≃o Q) : CarriesAcross f := by
  refine ⟨fun S u => ⟨upper f S u, supremum f S u, upper f.dual S u, supremum f.dual S u⟩,
    fun S => ⟨(supremum_exists f S).1, (supremum_exists f S).2,
      (supremum_exists f.dual S).1, (supremum_exists f.dual S).2⟩,
    fun x => ⟨maximal_iff f x, maximal_iff f.dual x, greatest_iff f x, greatest_iff f.dual x⟩,
    covers_iff f, fun C => ⟨chain_iff f C, antichain_iff f C⟩,
    ⟨fun x => ⟨image_down f x, image_up f x⟩, image_interval f,
      fun x => ⟨restriction f (image_down f x), restriction f (image_up f x)⟩,
      fun x y => restriction f (image_interval f x y)⟩, ?_⟩
  refine ⟨sameNumber_of_equiv f.toEquiv,
    count (f.toEquiv.prodCongr f.toEquiv) fun p => f.lt_iff_lt.symm,
    count (f.toEquiv.prodCongr f.toEquiv) fun p => covers_iff f p.1 p.2,
    count f.toEquiv (maximal_iff f), count f.toEquiv (maximal_iff f.dual),
    exists_iff f (greatest_iff f), exists_iff f (greatest_iff f.dual), fun κ => ?_, fun κ => ?_⟩
  · rw [show chainSizes.{u, v} P = chainSizes.{v, u} Q from sizes f (chain_iff f)]
  · rw [show antichainSizes.{u, v} P = antichainSizes.{v, u} Q from sizes f (antichain_iff f)]

/-! ### Reading the statements for `Qᵒᵈ` in `Q` -/

lemma chain_dual (D : Set Q) : @Chain Qᵒᵈ _ D ↔ @Chain Q _ D :=
  and_congr Iff.rfl ⟨fun h x hx y hy => h y hy x hx, fun h x hx y hy => h y hy x hx⟩

lemma antichain_dual (D : Set Q) : @Antichain Qᵒᵈ _ D ↔ @Antichain Q _ D :=
  ⟨fun h x hx y hy ne => (h x hx y hy ne).symm, fun h x hx y hy ne => (h x hx y hy ne).symm⟩

lemma covers_dual (x y : Q) : (OrderDual.toDual x ⋖ OrderDual.toDual y) ↔ y ⋖ x :=
  toDual_covBy_toDual_iff

/-- `grp.order.isomorphism-invariants.proof-transport-the-defining-property`: each notion is applied
through `f`, every element of `Q` being some `f v`; lower bounds, minimal and least elements come from
the dual posets, and an anti-isomorphism is an isomorphism onto `Qᵒᵈ`, read back in `Q`. -/
theorem isomorphism_invariants :
    (∀ f : P ≃ Q, (∀ x y, x ≤ y ↔ f x ≤ f y) → CarriesAcross f) ∧
    (∀ f : P ≃ Q, (∀ x y, x ≤ y ↔ f y ≤ f x) → CarriesAcrossReversed f) := by
  refine ⟨fun f h => carries_across ⟨f, fun {x y} => (h x y).symm⟩, fun f h => ?_⟩
  let g : P ≃o Qᵒᵈ := ⟨f.trans OrderDual.toDual, fun {x y} => (h x y).symm⟩
  obtain ⟨h1, h1', h2, h3, h4, ⟨h5a, h5b, h5c, h5d⟩, h6⟩ := carries_across g
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := h6
  have interval (x y : P) : f '' Icc x y = Icc (f y) (f x) :=
    Set.ext fun w => (Set.ext_iff.mp (h5b x y) w).trans and_comm
  refine ⟨h1, h1', h2, fun x y => (h3 x y).trans (covers_dual (Q := Q) (f x) (f y)),
    fun C => ⟨(h4 C).1.trans (chain_dual (Q := Q) _), (h4 C).2.trans (antichain_dual (Q := Q) _)⟩,
    ⟨h5a, interval, fun x => ⟨?_, ?_⟩, fun x y => ?_⟩,
    n1, ?_, ?_, n4, n5, n6, n7, ?_, ?_⟩
  · obtain ⟨e, he⟩ := (h5c x).1
    exact ⟨e.toEquiv, he, fun z z' => e.le_iff_le.symm⟩
  · obtain ⟨e, he⟩ := (h5c x).2
    exact ⟨e.toEquiv, he, fun z z' => e.le_iff_le.symm⟩
  · obtain ⟨e, he⟩ := restriction g (interval x y)
    exact ⟨e.toEquiv, he, fun z z' => e.le_iff_le.symm⟩
  · -- `(w, w')` with `w < w'` in `Qᵒᵈ` is `(w', w)` in `Q`
    have flip : {q : Qᵒᵈ × Qᵒᵈ // q.1 < q.2} ≃ {q : Q × Q // q.1 < q.2} :=
      (Equiv.prodComm Q Q).subtypeEquiv fun _ => Iff.rfl
    exact n2.trans (congrArg Cardinal.lift.{u} (Cardinal.mk_congr flip))
  · have flip : {q : Qᵒᵈ × Qᵒᵈ // q.1 ⋖ q.2} ≃ {q : Q × Q // q.1 ⋖ q.2} :=
      (Equiv.prodComm Q Q).subtypeEquiv fun q => covers_dual (Q := Q) q.1 q.2
    exact n3.trans (congrArg Cardinal.lift.{u} (Cardinal.mk_congr flip))
  · intro κ
    rw [n8, show chainSizes.{v, u} (Qᵒᵈ) = chainSizes.{v, u} Q from
      Set.ext fun κ => exists_congr fun D => and_congr (chain_dual (Q := Q) D) Iff.rfl]
  · intro κ
    rw [n9, show antichainSizes.{v, u} (Qᵒᵈ) = antichainSizes.{v, u} Q from
      Set.ext fun κ => exists_congr fun D => and_congr (antichain_dual (Q := Q) D) Iff.rfl]

end Claims

end Arche.Lessons.GroupProofs.Order.PosetTransport
