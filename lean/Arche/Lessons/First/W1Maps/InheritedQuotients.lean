import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic
import Arche.Lessons.Order.Partitions

/-!
Maps and equivalence relations. Classes are literal sets (`cls`, `classes` of
`Arche.Lessons.Order.Partitions`), and the set of classes is the subtype `Classes r`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.InheritedQuotients

open Function Arche.Lessons.Order.Partitions

universe u v w

variable {X : Type u} {Y : Type v}

/-- grp.order.classes-equal-or-disjoint, statements 1 and 2. The class test. -/
theorem class_test {r : X → X → Prop} (h : Equivalence r) {x y : X} :
    cls r x = cls r y ↔ r x y := by
  constructor
  · intro e
    have hy : y ∈ cls r x := e.symm ▸ h.refl y
    exact hy
  · intro xy
    exact Set.Subset.antisymm (fun _ hz => h.trans (h.symm xy) hz) (fun _ hz => h.trans xy hz)

/-- The set `X/∼` of classes. -/
abbrev Classes (r : X → X → Prop) : Type u := {C : Set X // C ∈ classes r}

/-- The projection `x ↦ [x]`. -/
def proj (r : X → X → Prop) (x : X) : Classes r := ⟨cls r x, x, rfl⟩

theorem proj_eq_iff {r : X → X → Prop} (h : Equivalence r) {x y : X} :
    proj r x = proj r y ↔ r x y :=
  Subtype.ext_iff.trans (class_test h)

theorem proj_onto (r : X → X → Prop) (C : Classes r) : ∃ x, C = proj r x := by
  obtain ⟨_, x, rfl⟩ := C
  exact ⟨x, rfl⟩

/-- A relation that is total and single-valued: the graph of a map. -/
def IsMap (R : X → Y → Prop) : Prop := ∀ x, ∃! y, R x y

/-- A total single-valued relation is the graph of a Lean function. Only the unique value is
taken; Lean needs its choice axiom for that. -/
theorem IsMap.exists_function {R : X → Y → Prop} (h : IsMap R) :
    ∃ f : X → Y, ∀ x y, R x y ↔ f x = y := by
  refine ⟨fun x => (h x).choose, fun x y => ⟨fun hy => ((h x).choose_spec.2 y hy).symm, ?_⟩⟩
  rintro rfl
  exact (h x).choose_spec.1

/-! ### The kernel of a map -/

/-- `x ≡_f y` when `f x = f y`. -/
def kernel (f : X → Y) (x y : X) : Prop := f x = f y

theorem kernel_equivalence (f : X → Y) : Equivalence (kernel f) :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

theorem kernel_class (f : X → Y) (x : X) : cls (kernel f) x = f ⁻¹' {f x} :=
  Set.ext fun _ => ⟨fun h => Eq.symm h, fun h => Eq.symm h⟩

theorem kernel_classes (f : X → Y) (C : Set X) :
    C ∈ classes (kernel f) ↔ C.Nonempty ∧ ∃ b, C = f ⁻¹' {b} := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, f x, kernel_class f x⟩
  · rintro ⟨⟨x, hx⟩, b, rfl⟩
    have e : f x = b := hx
    subst e
    exact ⟨x, (kernel_class f x).symm⟩

/-- grp.order.kernel-of-a-map.proof-equality-is-an-equivalence. -/
theorem kernel_of_a_map (f : X → Y) :
    Equivalence (kernel f) ∧
    ((∀ x, cls (kernel f) x = f ⁻¹' {f x} ∧ f ⁻¹' {f x} = {y | f y = f x}) ∧
      ∀ C : Set X, C ∈ classes (kernel f) ↔ C.Nonempty ∧ ∃ b, C = f ⁻¹' {b}) ∧
    ∀ r : X → X → Prop, Equivalence r → r = kernel (proj r) :=
  ⟨kernel_equivalence f, ⟨fun x => ⟨kernel_class f x, rfl⟩, kernel_classes f⟩,
    fun _ h => funext fun _ => funext fun _ => propext (proj_eq_iff h).symm⟩

/-! ### Maps on classes -/

/-- The relation `Γ = {([x], f x) : x ∈ X}` from `X/∼` to `Y`. -/
def Gam (r : X → X → Prop) (f : X → Y) (C : Classes r) (y : Y) : Prop :=
  ∃ x, C = proj r x ∧ y = f x

theorem gam_total (r : X → X → Prop) (f : X → Y) (C : Classes r) : ∃ y, Gam r f C y := by
  obtain ⟨x, hx⟩ := proj_onto r C
  exact ⟨f x, x, hx, rfl⟩

theorem gam_single_valued {r : X → X → Prop} (h : Equivalence r) (f : X → Y) :
    (∀ C y y', Gam r f C y → Gam r f C y' → y = y') ↔ ∀ x x', r x x' → f x = f x' := by
  constructor
  · intro s x x' xx'
    exact s (proj r x) _ _ ⟨x, rfl, rfl⟩ ⟨x', (proj_eq_iff h).mpr xx', rfl⟩
  · rintro c C _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
    exact c x x' ((proj_eq_iff h).mp (hx.symm.trans hx'))

/-- Every candidate has graph `Γ`: its graph contains `Γ`, which is total. -/
theorem graph_eq_gam {r : X → X → Prop} {f : X → Y} {g : Classes r → Y}
    (hg : g ∘ proj r = f) (C : Classes r) (y : Y) : g C = y ↔ Gam r f C y := by
  have contains : ∀ C y, Gam r f C y → g C = y := by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact congrFun hg x
  refine ⟨fun e => ?_, contains C y⟩
  obtain ⟨y', hy'⟩ := gam_total r f C
  have : y = y' := e.symm.trans (contains C y' hy')
  exact this ▸ hy'

/-- grp.order.well-defined-map.proof-graph-is-single-valued. -/
theorem well_defined_map {r : X → X → Prop} (h : Equivalence r) (f : X → Y) :
    ((∃ g : Classes r → Y, ∀ x, g (proj r x) = f x) ↔ ∀ x y, r x y → f x = f y) ∧
    ∀ g : Classes r → Y, g ∘ proj r = f →
      (∀ g' : Classes r → Y, g' ∘ proj r = f → g' = g) ∧
      Set.range g = Set.range f ∧ (Surjective g ↔ Surjective f) ∧
      (Injective g ↔ ∀ x y, f x = f y → r x y) ∧ (Injective g ↔ r = kernel f) := by
  constructor
  · constructor
    · rintro ⟨g, hg⟩
      -- the graph of `g` is `Γ`, so `Γ` is single-valued
      refine (gam_single_valued h f).mp fun C y y' hy hy' => ?_
      have G := graph_eq_gam (funext hg : g ∘ proj r = f) C
      exact ((G y).mpr hy).symm.trans ((G y').mpr hy')
    · intro c
      have m : IsMap (Gam r f) := fun C => by
        obtain ⟨y, hy⟩ := gam_total r f C
        exact ⟨y, hy, fun y' hy' => (gam_single_valued h f).mpr c C y' y hy' hy⟩
      obtain ⟨g, hg⟩ := m.exists_function
      exact ⟨g, fun x => (hg _ _).mp ⟨x, rfl, rfl⟩⟩
  · intro g hg
    have G := graph_eq_gam hg
    have im : Set.range g = Set.range f := by
      ext y
      constructor
      · rintro ⟨C, e⟩
        obtain ⟨x, _, hx⟩ := (G C y).mp e
        exact ⟨x, hx.symm⟩
      · rintro ⟨x, e⟩
        exact ⟨proj r x, (G _ y).mpr ⟨x, rfl, e.symm⟩⟩
    have val : ∀ x, g (proj r x) = f x := congrFun hg
    have inj : Injective g ↔ ∀ x y, f x = f y → r x y := by
      constructor
      · intro i x y e
        exact (proj_eq_iff h).mp (i ((val x).trans (e.trans (val y).symm)))
      · intro c C D e
        obtain ⟨x, rfl⟩ := proj_onto r C
        obtain ⟨y, rfl⟩ := proj_onto r D
        exact (proj_eq_iff h).mpr (c x y ((val x).symm.trans (e.trans (val y))))
    have const : ∀ x y, r x y → f x = f y := fun x y xy =>
      (val x).symm.trans ((congrArg g ((proj_eq_iff h).mpr xy)).trans (val y))
    refine ⟨fun g' hg' => funext fun C => ?_, im, ?_, inj, inj.trans ⟨fun c => ?_, ?_⟩⟩
    · exact (graph_eq_gam hg' C (g C)).mpr ((G C (g C)).mp rfl)
    · rw [← Set.range_eq_univ, im, Set.range_eq_univ]
    · exact funext fun x => funext fun y => propext ⟨const x y, c x y⟩
    · rintro e x y xy
      rw [e]
      exact xy

/-! ### The canonical factorisation -/

/-- grp.order.counting-by-classes, first formula: a finite set is the disjoint union of the
classes, so the sizes of the classes add up to its size. -/
theorem counting_by_classes [Finite X] {r : X → X → Prop} (h : Equivalence r) :
    Nat.card X = ∑ᶠ C ∈ classes r, C.ncard := by
  have P := classes_form_a_partition h
  have e := finsum_mem_sUnion (f := fun _ : X => (1 : ℕ)) (t := classes r)
    (fun B hB C hC ne => P.disjoint B hB C hC ne) (Set.toFinite _) (fun _ _ => Set.toFinite _)
  rw [P.cover, finsum_one, Set.ncard_univ] at e
  rw [e]
  exact finsum_mem_congr rfl fun _ _ => finsum_one

/-- grp.order.canonical-factorisation.proof-quotient-by-the-kernel. -/
theorem canonical_factorisation (f : X → Y) :
    (∃ b : Classes (kernel f) → Set.range f,
      (∀ x, b (proj (kernel f) x) = ⟨f x, x, rfl⟩) ∧ Bijective b ∧
      f = Subtype.val ∘ b ∘ proj (kernel f) ∧
      ∀ C : Classes (kernel f), C.val = f ⁻¹' {(b C).val}) ∧
    (∀ x, cls (kernel f) x = f ⁻¹' {f x}) ∧
    (∀ F : Set X, F ∈ classes (kernel f) ↔ F.Nonempty ∧ ∃ y, F = f ⁻¹' {y}) ∧
    (Finite X → Nat.card X = ∑ᶠ y ∈ Set.range f, (f ⁻¹' {y}).ncard) := by
  have K := kernel_equivalence f
  obtain ⟨W, props⟩ := well_defined_map K f
  -- `f` is constant on the classes of its kernel, so it induces `g` on the classes
  obtain ⟨g, hg⟩ := W.mpr fun _ _ e => e
  obtain ⟨_, im, _, _, inj⟩ := props g (funext hg)
  -- cut the target of `g` down to the image
  let b : Classes (kernel f) → Set.range f := fun C => ⟨g C, im ▸ ⟨C, rfl⟩⟩
  have bval : ∀ x, b (proj (kernel f) x) = ⟨f x, x, rfl⟩ := fun x => Subtype.ext (hg x)
  have bi : Bijective b := by
    refine ⟨fun C D e => inj.mpr rfl (congrArg Subtype.val e), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨_, bval x⟩
  have fib : ∀ C : Classes (kernel f), C.val = f ⁻¹' {(b C).val} := by
    intro C
    obtain ⟨x, rfl⟩ := proj_onto _ C
    rw [bval]
    exact kernel_class f x
  refine ⟨⟨b, bval, bi, funext fun x => (congrArg Subtype.val (bval x)).symm, fib⟩,
    kernel_class f, kernel_classes f, fun _ => ?_⟩
  rw [counting_by_classes K]
  -- one class for each point of the image
  refine (finsum_mem_eq_of_bijOn (fun y => f ⁻¹' {y}) ⟨?_, ?_, ?_⟩ fun _ _ => rfl).symm
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, (kernel_class f x).symm⟩
  · rintro _ ⟨x, rfl⟩ y _ e
    have : x ∈ f ⁻¹' {y} := (show f ⁻¹' {f x} = f ⁻¹' {y} from e) ▸ (rfl : f x = f x)
    exact this
  · intro C hC
    exact ⟨_, (b ⟨C, hC⟩).2, (fib ⟨C, hC⟩).symm⟩

/-! ### The generated equivalence relation -/

/-- `p 0, …, p n` is a zigzag of `R`-steps from `x` to `y`. The values of `p` after `n` play
no part. -/
def IsZigzag (R : X → X → Prop) (n : ℕ) (p : ℕ → X) (x y : X) : Prop :=
  p 0 = x ∧ p n = y ∧ ∀ i, 1 ≤ i → i ≤ n → R (p (i - 1)) (p i) ∨ R (p i) (p (i - 1))

/-- `x Z y`: some zigzag of some length `n ≥ 0` joins `x` to `y`. -/
def Joined (R : X → X → Prop) (x y : X) : Prop := ∃ n p, IsZigzag R n p x y

/-- `S` is the smallest equivalence relation containing `R`. -/
def IsLeast (R S : X → X → Prop) : Prop :=
  Equivalence S ∧ (∀ x y, R x y → S x y) ∧
    ∀ T : X → X → Prop, Equivalence T → (∀ x y, R x y → T x y) → ∀ x y, S x y → T x y

theorem joined_equivalence (R : X → X → Prop) : Equivalence (Joined R) where
  refl x := ⟨0, fun _ => x, rfl, rfl, fun i h h' => by omega⟩
  symm := by
    rintro x y ⟨n, p, h0, hn, s⟩
    refine ⟨n, fun i => p (n - i), by simpa using hn, by simpa using h0, fun i h h' => ?_⟩
    have := s (n - (i - 1)) (by omega) (by omega)
    rw [show n - (i - 1) - 1 = n - i by omega] at this
    exact this.symm
  trans := by
    rintro x y z ⟨n, p, h0, hn, s⟩ ⟨m, q, k0, km, t⟩
    refine ⟨n + m, fun i => if i ≤ n then p i else q (i - n), by simpa using h0, ?_, ?_⟩
    · by_cases hm : m = 0
      · subst hm
        simp [hn, ← k0, km]
      · have : ¬ n + m ≤ n := by omega
        simp [this, km]
    · intro i h h'
      by_cases hi : i ≤ n
      · have : i - 1 ≤ n := by omega
        simpa only [hi, this, ite_true] using s i h hi
      · have st := t (i - n) (by omega) (by omega)
        by_cases e : i - 1 ≤ n
        · have e' : i = n + 1 := by omega
          subst e'
          simpa [hn, ← k0] using st
        · rw [show i - n - 1 = i - 1 - n by omega] at st
          simpa only [hi, e, ite_false] using st

theorem joined_contains (R : X → X → Prop) (x y : X) (h : R x y) : Joined R x y := by
  refine ⟨1, fun i => if i = 0 then x else y, rfl, rfl, fun i h1 h2 => ?_⟩
  obtain rfl : i = 1 := by omega
  exact Or.inl h

theorem zigzag_in {R T : X → X → Prop} (hT : Equivalence T) (hR : ∀ x y, R x y → T x y)
    (p : ℕ → X) (n : ℕ)
    (s : ∀ i, 1 ≤ i → i ≤ n → R (p (i - 1)) (p i) ∨ R (p i) (p (i - 1))) : T (p 0) (p n) := by
  induction n with
  | zero => exact hT.refl _
  | succ n ih =>
    have before : T (p 0) (p n) := ih fun i h h' => s i h (by omega)
    have last : T (p n) (p (n + 1)) := by
      rcases s (n + 1) (by omega) le_rfl with a | a
      · exact hR _ _ a
      · exact hT.symm (hR _ _ a)
    exact hT.trans before last

/-- grp.order.generated-equivalence.proof-zigzags-from-below. The least equivalence relation
containing `R` exists, is unique, and relates `x` and `y` exactly when a zigzag joins them. -/
theorem generated_by_zigzags (R : X → X → Prop) :
    (∃! S, IsLeast R S) ∧
    ∀ S, IsLeast R S → ∀ x y, S x y ↔ ∃ (n : ℕ) (p : ℕ → X), p 0 = x ∧ p n = y ∧
      ∀ i, 1 ≤ i → i ≤ n → R (p (i - 1)) (p i) ∨ R (p i) (p (i - 1)) := by
  have Z : IsLeast R (Joined R) := by
    refine ⟨joined_equivalence R, joined_contains R, ?_⟩
    rintro T hT hR _ _ ⟨n, p, rfl, rfl, s⟩
    exact zigzag_in hT hR p n s
  have same : ∀ S, IsLeast R S → S = Joined R := fun S hS =>
    funext fun x => funext fun y => propext
      ⟨hS.2.2 _ Z.1 Z.2.1 x y, Z.2.2 _ hS.1 hS.2.1 x y⟩
  refine ⟨⟨_, Z, same⟩, fun S hS x y => ?_⟩
  rw [same S hS]
  rfl

/-! ### Symmetric and transitive, not reflexive -/

/-- What the tempting argument does prove. -/
theorem reflexive_where_related {r : X → X → Prop} (s : ∀ x y, r x y → r y x)
    (t : ∀ x y z, r x y → r y z → r x z) :
    (∀ x, (∃ y, r x y) → r x x) ∧
    Equivalence fun a b : {x // ∃ y, r x y} => r a.val b.val := by
  have refl : ∀ x, (∃ y, r x y) → r x x := fun x ⟨y, xy⟩ => t x y x xy (s x y xy)
  exact ⟨refl, fun a => refl _ a.2, fun h => s _ _ h, fun h k => t _ _ _ h k⟩

/-- grp.order.false-symmetric-transitive-reflexive.witness. -/
theorem symmetric_transitive_not_reflexive :
    -- the empty relation on a set with one element
    (let r : Unit → Unit → Prop := fun _ _ => False
     (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ ¬ r () ()) ∧
    -- no smaller witness
    (∀ (E : Type u), IsEmpty E → ∀ r : E → E → Prop, ∀ x, r x x) ∧
    -- `xy > 0` on the integers
    (let r : ℤ → ℤ → Prop := fun x y => 0 < x * y
     (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ (0 : ℤ) * 0 = 0 ∧ ¬ r 0 0) ∧
    -- what the argument does prove
    (∀ (A : Type u) (r : A → A → Prop), (∀ x y, r x y → r y x) →
      (∀ x y z, r x y → r y z → r x z) →
      (∀ x, (∃ y, r x y) → r x x) ∧
        Equivalence fun a b : {x // ∃ y, r x y} => r a.val b.val) ∧
    -- the relation `x⁻¹y ∈ H` of a group, with `H` empty
    (∀ (G : Type u) [Group G],
      let r : G → G → Prop := fun x y => x⁻¹ * y ∈ (∅ : Set G)
      (∀ x y, ¬ r x y) ∧ (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
        ¬ ∀ x, r x x) := by
  refine ⟨⟨fun _ _ h => h, fun _ _ _ h _ => h, fun h => h⟩, fun E _ r x => isEmptyElim x,
    ⟨fun x y h => ?_, fun x y z h k => ?_, by norm_num, by norm_num⟩,
    fun A r s t => reflexive_where_related s t,
    fun G _ => ⟨fun _ _ h => h, fun _ _ h => h.elim, fun _ _ _ h _ => h.elim,
      fun h => h 1⟩⟩
  · show 0 < y * x
    rwa [mul_comm]
  · -- the three integers are non-zero of one sign
    show 0 < x * z
    rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases mul_pos_iff.mp k with ⟨hy', hz⟩ | ⟨hy', hz⟩
    · exact mul_pos hx hz
    · exact absurd hy (not_lt.mpr hy'.le)
    · exact absurd hy (not_lt.mpr hy'.le)
    · exact mul_pos_of_neg_of_neg hx hz

end Arche.Lessons.First.W1Maps.InheritedQuotients
