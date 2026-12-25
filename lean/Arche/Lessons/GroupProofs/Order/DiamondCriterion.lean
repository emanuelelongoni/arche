import Mathlib.Order.Sublattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# The criterion with the pentagon and the diamond

`N5` and `M3` are the two lattices with five elements of the library. "`L` has a sublattice isomorphic
to `K`" is `Contains K L`.
-/

namespace Arche.Lessons.GroupProofs.Order.DiamondCriterion

universe u

/-! ## The two lattices -/

/-- The elements of the pentagon, `0 < a < c < 1` and `0 < b < 1`. -/
inductive N5 | zero | a | c | b | one
  deriving DecidableEq, Fintype

/-- The elements of the diamond, `0 < p, q, r < 1`. -/
inductive M3 | zero | p | q | r | one
  deriving DecidableEq, Fintype

namespace N5
/-- The order of the pentagon: `b` is incomparable with `a` and with `c`. -/
def le : N5 → N5 → Bool
  | zero, _ => true
  | _, one => true
  | a, c => true
  | x, y => x == y
/-- The meet of the pentagon. -/
def inf : N5 → N5 → N5
  | zero, _ => zero | _, zero => zero
  | one, y => y | x, one => x
  | a, a => a | a, c => a | c, a => a | c, c => c | b, b => b
  | a, b => zero | b, a => zero | c, b => zero | b, c => zero
/-- The join of the pentagon. -/
def sup : N5 → N5 → N5
  | one, _ => one | _, one => one
  | zero, y => y | x, zero => x
  | a, a => a | a, c => c | c, a => c | c, c => c | b, b => b
  | a, b => one | b, a => one | c, b => one | b, c => one
instance : Lattice N5 where
  le x y := le x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := inf
  sup := sup
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
end N5

namespace M3
/-- The order of the diamond: `p`, `q`, `r` are pairwise incomparable. -/
def le : M3 → M3 → Bool
  | zero, _ => true
  | _, one => true
  | x, y => x == y
/-- The meet of the diamond. -/
def inf : M3 → M3 → M3
  | one, y => y
  | x, one => x
  | x, y => if x = y then x else zero
/-- The join of the diamond. -/
def sup : M3 → M3 → M3
  | zero, y => y
  | x, zero => x
  | x, y => if x = y then x else one
instance : Lattice M3 where
  le x y := le x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := inf
  sup := sup
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
end M3

section
variable {L : Type u} [Lattice L]

/-- `L` has a sublattice isomorphic to `K`. -/
def Contains (K : Type) [Lattice K] (L : Type u) [Lattice L] : Prop :=
  ∃ S : Sublattice L, Nonempty (S ≃o K)

/-- The distributive law (D). -/
def Distributive (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

/-- The modular law (M). -/
def Modular (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

/-- Cancellation, statement 2. -/
def Cancels (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊓ z = y ⊓ z → x ⊔ z = y ⊔ z → x = y

/-- An injective map that respects meet and join has a sublattice as its range, isomorphic to the
source. -/
lemma sublattice_of_map {K : Type} [Lattice K] (φ : K → L) (inj : Function.Injective φ)
    (inf : ∀ s t, φ (s ⊓ t) = φ s ⊓ φ t) (sup : ∀ s t, φ (s ⊔ t) = φ s ⊔ φ t) :
    ∃ S : Sublattice L, (S : Set L) = Set.range φ ∧ Nonempty (S ≃o K) := by
  let S : Sublattice L :=
    { carrier := Set.range φ
      supClosed' := by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s ⊔ t, sup s t⟩
      infClosed' := by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s ⊓ t, inf s t⟩ }
  have le_iff (s t : K) : φ s ≤ φ t ↔ s ≤ t := by
    rw [← inf_eq_left, ← inf, inj.eq_iff, inf_eq_left]
  let e : K ≃ S := Equiv.ofInjective φ inj
  exact ⟨S, rfl, ⟨(⟨e, fun {s t} => le_iff s t⟩ : K ≃o S).symm⟩⟩

/-- A sublattice isomorphic to `K` carries a failure of cancellation in `K` into `L`. -/
lemma not_cancels_of_contains {K : Type} [Lattice K] {s t w : K} (hi : s ⊓ w = t ⊓ w)
    (hs : s ⊔ w = t ⊔ w) (ne : s ≠ t) (h : Contains K L) : ¬ Cancels L := by
  obtain ⟨S, ⟨e⟩⟩ := h
  intro can
  apply ne
  apply e.symm.injective
  apply Subtype.ext
  refine can _ _ (e.symm w : L) ?_ ?_
  · have := congrArg (fun k => (e.symm k : L)) hi
    simpa only [map_inf, Sublattice.coe_inf] using this
  · have := congrArg (fun k => (e.symm k : L)) hs
    simpa only [map_sup, Sublattice.coe_sup] using this

/-! ## The pentagon -/

/-- The cited half of the pentagon criterion: a failure of (M) spans a pentagon. -/
lemma modular_of_no_pentagon (h : ¬ Contains N5 L) : Modular L := by
  intro x y z xz
  by_contra ne
  apply h
  obtain ⟨o, ho⟩ : ∃ o, o = y ⊓ z := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = x ⊔ y := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = x ⊔ (y ⊓ z) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (x ⊔ y) ⊓ z := ⟨_, rfl⟩
  rw [← ha, ← hc] at ne
  have ac : a ≤ c := ha ▸ hc ▸
    sup_le (le_inf le_sup_left xz) (inf_le_inf_right z le_sup_right)
  have oa : o ≤ a := ho ▸ ha ▸ le_sup_right
  have oy : o ≤ y := ho ▸ inf_le_left
  have yi : y ≤ i := hi ▸ le_sup_right
  have ci : c ≤ i := hc ▸ hi ▸ inf_le_left
  have cy : c ⊓ y = o := by
    refine le_antisymm ?_ (le_inf (oa.trans ac) oy)
    rw [ho, hc]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  have ay : a ⊓ y = o := le_antisymm ((inf_le_inf_right y ac).trans cy.le) (le_inf oa oy)
  have ay' : a ⊔ y = i := by
    refine le_antisymm (sup_le (ac.trans ci) yi) ?_
    rw [hi, ha]
    exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have cy' : c ⊔ y = i := le_antisymm (sup_le ci yi) (ay'.ge.trans (sup_le_sup_right ac y))
  -- the five elements are distinct
  have n1 : ¬ a ≤ y := fun l => ne (le_antisymm ac (by
    have e : i = y := by rw [← ay', sup_eq_right.mpr l]
    have : c ⊓ y = c := inf_eq_left.mpr (ci.trans e.le)
    rw [← this, cy]
    exact oa))
  have n2 : ¬ y ≤ c := fun l => ne (le_antisymm ac (by
    have e : o = y := by rw [← cy, inf_eq_right.mpr l]
    have : a ⊔ y = a := sup_eq_left.mpr (e.symm.le.trans oa)
    rw [← this, ay']
    exact ci))
  let φ : N5 → L
    | .zero => o | .a => a | .c => c | .b => y | .one => i
  have oi := oy.trans yi
  have oc := oa.trans ac
  have ai := ac.trans ci
  have inj : Function.Injective φ := by
    have d1 : o ≠ a := fun e => n1 (e ▸ oy)
    have d2 : o ≠ c := fun e => n1 (ac.trans (e ▸ oy))
    have d3 : o ≠ y := fun e => n2 (e ▸ oc)
    have d4 : o ≠ i := fun e => n1 (ai.trans (e ▸ oy))
    have d5 : a ≠ y := fun e => n1 e.le
    have d6 : a ≠ i := fun e => n2 (yi.trans (e ▸ ac))
    have d7 : c ≠ y := fun e => n2 e.ge
    have d8 : c ≠ i := fun e => n2 (yi.trans e.ge)
    have d9 : y ≠ i := fun e => n1 (ai.trans e.ge)
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) e <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  obtain ⟨S, -, e⟩ := sublattice_of_map φ inj
    (by
      rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> symm <;>
        first
        | exact inf_idem _ | exact inf_eq_left.mpr ‹_› | exact inf_eq_right.mpr ‹_›
        | exact ay | exact cy | exact (inf_comm _ _).trans ay | exact (inf_comm _ _).trans cy)
    (by
      rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> symm <;>
        first
        | exact sup_idem _ | exact sup_eq_left.mpr ‹_› | exact sup_eq_right.mpr ‹_›
        | exact ay' | exact cy' | exact (sup_comm _ _).trans ay' | exact (sup_comm _ _).trans cy')
  exact ⟨S, e⟩

/-! ## The diamond -/

/-- The join of the pairwise meets. -/
def lower (x y z : L) : L := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
/-- The meet of the pairwise joins. -/
def upper (x y z : L) : L := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
/-- `x₁ = (x ∧ u) ∨ d`; the other two are `middle y z x` and `middle z x y`. -/
def middle (x y z : L) : L := (x ⊓ upper x y z) ⊔ lower x y z

lemma lower_rotate (x y z : L) : lower y z x = lower x y z := by
  unfold lower
  rw [sup_comm, ← sup_assoc]

lemma upper_rotate (x y z : L) : upper y z x = upper x y z := lower_rotate (L := Lᵒᵈ) x y z

/-- (a) -/
lemma lower_le_upper (x y z : L) : lower x y z ≤ upper x y z := by
  have pair (s t w : L) : s ⊓ t ≤ (s ⊔ t) ⊓ (t ⊔ w) ⊓ (w ⊔ s) :=
    le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (inf_le_left.trans le_sup_right)
  refine sup_le (sup_le (pair x y z) ?_) ?_
  · exact (pair y z x).trans (upper_rotate x y z).le
  · exact (pair z x y).trans ((upper_rotate y z x).trans (upper_rotate x y z)).le

/-- (b), first half: `x ∧ u = x ∧ (y ∨ z)`. -/
lemma inf_upper (x y z : L) : x ⊓ upper x y z = x ⊓ (y ⊔ z) := by
  refine le_antisymm (inf_le_inf_left x (inf_le_left.trans inf_le_right)) ?_
  exact le_inf inf_le_left (le_inf (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
    (inf_le_left.trans le_sup_right))

/-- (b), first half: `x ∨ d = x ∨ (y ∧ z)`. -/
lemma sup_lower (x y z : L) : x ⊔ lower x y z = x ⊔ (y ⊓ z) := inf_upper (L := Lᵒᵈ) x y z

/-- (b), second half: `x₁ = (x ∨ d) ∧ u`, by (M). -/
lemma middle_eq (M : Modular L) (x y z : L) :
    middle x y z = (x ⊔ lower x y z) ⊓ upper x y z := by
  unfold middle
  rw [sup_comm, M _ x _ (lower_le_upper x y z), sup_comm]

lemma lower_le_middle (x y z : L) : lower x y z ≤ middle x y z := le_sup_right

lemma middle_le_upper (x y z : L) : middle x y z ≤ upper x y z :=
  sup_le inf_le_right (lower_le_upper x y z)

/-- (c): `x₁ ∧ y₁ = d`. -/
lemma middle_inf (M : Modular L) (x y z : L) :
    middle x y z ⊓ middle y z x = lower x y z := by
  have second : middle y z x = (y ⊔ lower x y z) ⊓ upper x y z := by
    rw [middle_eq M, lower_rotate, upper_rotate]
  have y_sup : y ⊔ lower x y z = y ⊔ (z ⊓ x) := by rw [← lower_rotate, sup_lower]
  have small : (x ⊓ upper x y z) ⊓ (y ⊔ lower x y z) = (z ⊓ x) ⊔ (y ⊓ x) := by
    calc (x ⊓ upper x y z) ⊓ (y ⊔ lower x y z)
        = (x ⊓ (y ⊔ z)) ⊓ (y ⊔ (z ⊓ x)) := by rw [inf_upper, y_sup]
      _ = x ⊓ ((y ⊔ z) ⊓ (y ⊔ (z ⊓ x))) := inf_assoc _ _ _
      _ = x ⊓ (y ⊔ (z ⊓ x)) := by
          rw [inf_eq_right.mpr (sup_le_sup_left (inf_le_left : z ⊓ x ≤ z) y)]
      _ = ((z ⊓ x) ⊔ y) ⊓ x := by rw [inf_comm, sup_comm]
      _ = (z ⊓ x) ⊔ (y ⊓ x) := (M _ y _ inf_le_right).symm
  calc middle x y z ⊓ middle y z x
      = middle x y z ⊓ (y ⊔ lower x y z) := by
        rw [second, inf_comm (y ⊔ lower x y z), ← inf_assoc, inf_eq_left.mpr (middle_le_upper x y z)]
    _ = (lower x y z ⊔ (x ⊓ upper x y z)) ⊓ (y ⊔ lower x y z) := by rw [middle, sup_comm]
    _ = lower x y z ⊔ ((x ⊓ upper x y z) ⊓ (y ⊔ lower x y z)) := (M _ _ _ le_sup_right).symm
    _ = lower x y z := by
        rw [small]
        refine sup_eq_left.mpr (sup_le le_sup_right ?_)
        rw [inf_comm]
        exact le_sup_left.trans le_sup_left

/-- The dual of a modular lattice is modular. -/
lemma Modular.dual (M : Modular L) : Modular Lᵒᵈ := fun x y z xz => by
  have := M (OrderDual.ofDual z) (OrderDual.ofDual y) (OrderDual.ofDual x) xz
  change (OrderDual.ofDual x ⊓ (OrderDual.ofDual y ⊔ OrderDual.ofDual z) : L) =
    (OrderDual.ofDual x ⊓ OrderDual.ofDual y) ⊔ OrderDual.ofDual z
  rw [inf_comm, sup_comm (OrderDual.ofDual y), ← this, sup_comm, inf_comm (OrderDual.ofDual y)]

/-- (d): `x₁ ∨ y₁ = u`, which is (c) in the dual lattice. -/
lemma middle_sup (M : Modular L) (x y z : L) :
    middle x y z ⊔ middle y z x = upper x y z := by
  rw [middle_eq M x y z, middle_eq M y z x]
  exact middle_inf (L := Lᵒᵈ) M.dual x y z

/-- (e): where (D) fails, `d ≠ u`. -/
lemma lower_ne_upper (M : Modular L) {x y z : L} (bad : x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) :
    lower x y z ≠ upper x y z := by
  intro e
  apply bad
  have le_x : (x ⊓ y) ⊔ (z ⊓ x) ≤ x := sup_le inf_le_left inf_le_right
  calc x ⊓ (y ⊔ z) = x ⊓ upper x y z := (inf_upper x y z).symm
    _ = x ⊓ lower x y z := by rw [e]
    _ = (((x ⊓ y) ⊔ (z ⊓ x)) ⊔ (y ⊓ z)) ⊓ x := by rw [inf_comm, lower, sup_right_comm]
    _ = ((x ⊓ y) ⊔ (z ⊓ x)) ⊔ ((y ⊓ z) ⊓ x) := (M _ _ _ le_x).symm
    _ = (x ⊓ y) ⊔ (z ⊓ x) := sup_eq_left.mpr
        ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans le_sup_left)
    _ = (x ⊓ y) ⊔ (x ⊓ z) := by rw [inf_comm z x]

/-- (f) and (g): five elements, the three middle ones meeting in `d` and joining to `u` two at a time,
with `d ≠ u`, are distinct and form a diamond. -/
lemma diamond {d a b c u : L} (du : d ≠ u) (da : d ≤ a) (db : d ≤ b) (dc : d ≤ c)
    (au : a ≤ u) (bu : b ≤ u) (cu : c ≤ u) (ab : a ⊓ b = d) (bc : b ⊓ c = d) (ca : c ⊓ a = d)
    (ab' : a ⊔ b = u) (bc' : b ⊔ c = u) (ca' : c ⊔ a = u) :
    [d, a, b, c, u].Nodup ∧
      ∃ S : Sublattice L, (S : Set L) = {d, a, b, c, u} ∧ Nonempty (S ≃o M3) := by
  -- two of the middle elements are distinct
  have ne {s t : L} (h : s ⊓ t = d) (h' : s ⊔ t = u) : s ≠ t := by
    rintro rfl
    exact du (h.symm.trans ((inf_idem s).trans ((sup_idem s).symm.trans h')))
  -- none is `d`
  have low {s t w : L} (dt : d ≤ t) (dw : d ≤ w) (st : s ⊔ t = u) (ws : w ⊔ s = u)
      (tw : t ⊓ w = d) : d ≠ s := by
    rintro rfl
    have t' : t = u := by rw [← st, sup_eq_right.mpr dt]
    have w' : w = u := by rw [← ws, sup_eq_left.mpr dw]
    rw [t', w', inf_idem] at tw
    exact du tw.symm
  -- none is `u`
  have high {s t w : L} (tu : t ≤ u) (wu : w ≤ u) (st : s ⊓ t = d) (ws : w ⊓ s = d)
      (tw : t ⊔ w = u) : s ≠ u := by
    rintro rfl
    have t' : t = d := by rw [← st, inf_eq_right.mpr tu]
    have w' : w = d := by rw [← ws, inf_eq_left.mpr wu]
    rw [t', w', sup_idem] at tw
    exact du tw
  have n1 := low db dc ab' ca' bc
  have n2 := low dc da bc' ab' ca
  have n3 := low da db ca' bc' ab
  have n4 := high bu cu ab ca bc'
  have n5 := high cu au bc ab ca'
  have n6 := high au bu ca bc ab'
  have n7 := ne ab ab'
  have n8 := ne bc bc'
  have n9 := ne ca ca'
  have du' := da.trans au
  let φ : M3 → L
    | .zero => d | .p => a | .q => b | .r => c | .one => u
  have inj : Function.Injective φ := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) e <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  refine ⟨by simp [du, n1, n2, n3, n4, n5, n6, n7, n8, n9.symm], ?_⟩
  obtain ⟨S, hS, e⟩ := sublattice_of_map φ inj
    (by
      rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> symm <;>
        first
        | exact inf_idem _ | exact inf_eq_left.mpr ‹_› | exact inf_eq_right.mpr ‹_›
        | assumption | exact (inf_comm _ _).trans ‹_›)
    (by
      rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> symm <;>
        first
        | exact sup_idem _ | exact sup_eq_left.mpr ‹_› | exact sup_eq_right.mpr ‹_›
        | assumption | exact (sup_comm _ _).trans ‹_›)
  refine ⟨S, hS.trans ?_, e⟩
  ext w
  constructor
  · rintro ⟨_ | _ | _ | _ | _, rfl⟩ <;> simp [φ]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨.zero, rfl⟩, ⟨.p, rfl⟩, ⟨.q, rfl⟩, ⟨.r, rfl⟩, ⟨.one, rfl⟩]

/-- The last assertion: a failure of (D) in a modular lattice spans a diamond. -/
lemma failure_spans_diamond (M : Modular L) {x y z : L}
    (bad : x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) :
    [lower x y z, middle x y z, middle y z x, middle z x y, upper x y z].Nodup ∧
      ∃ S : Sublattice L,
        (S : Set L) = {lower x y z, middle x y z, middle y z x, middle z x y, upper x y z} ∧
        Nonempty (S ≃o M3) := by
  have d1 := lower_rotate x y z
  have d2 := (lower_rotate y z x).trans d1
  have u1 := upper_rotate x y z
  have u2 := (upper_rotate y z x).trans u1
  exact diamond (lower_ne_upper M bad)
    (lower_le_middle x y z) (d1 ▸ lower_le_middle y z x) (d2 ▸ lower_le_middle z x y)
    (middle_le_upper x y z) (u1 ▸ middle_le_upper y z x) (u2 ▸ middle_le_upper z x y)
    (middle_inf M x y z) ((middle_inf M y z x).trans d1) ((middle_inf M z x y).trans d2)
    (middle_sup M x y z) ((middle_sup M y z x).trans u1) ((middle_sup M z x y).trans u2)

/-- 1 implies 2. -/
lemma cancels_of_distributive (D : Distributive L) : Cancels L := by
  intro x y z hi hs
  calc x = x ⊓ (x ⊔ z) := inf_sup_self.symm
    _ = x ⊓ (y ⊔ z) := by rw [hs]
    _ = (x ⊓ y) ⊔ (x ⊓ z) := D x y z
    _ = (y ⊓ x) ⊔ (y ⊓ z) := by rw [hi, inf_comm x y]
    _ = y ⊓ (x ⊔ z) := (D y x z).symm
    _ = y ⊓ (y ⊔ z) := by rw [hs]
    _ = y := inf_sup_self

end

/-- `grp.order.m3-n5-criterion.proof-a-modular-failure-spans-a-diamond`: 1 implies 2 by one expansion,
2 implies 3 because neither five-element lattice cancels, and 3 implies 1 because a lattice without a
pentagon is modular, and there a failure of (D) spans the displayed diamond. -/
theorem pentagon_diamond_criterion (L : Type u) [Lattice L] :
    [Distributive L, Cancels L, ¬ Contains N5 L ∧ ¬ Contains M3 L].TFAE ∧
    (Modular L → ∀ x y z : L, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) →
      ∀ d u : L, d = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) → u = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x) →
      [d, (x ⊓ u) ⊔ d, (y ⊓ u) ⊔ d, (z ⊓ u) ⊔ d, u].Nodup ∧
      ∃ S : Sublattice L, (S : Set L) = {d, (x ⊓ u) ⊔ d, (y ⊓ u) ⊔ d, (z ⊓ u) ⊔ d, u} ∧
        Nonempty (S ≃o M3)) := by
  constructor
  · tfae_have 1 → 2 := cancels_of_distributive
    tfae_have 2 → 3 := fun can =>
      ⟨fun h => not_cancels_of_contains (s := N5.a) (t := N5.c) (w := N5.b) rfl rfl (by decide) h can,
        fun h => not_cancels_of_contains (s := M3.p) (t := M3.q) (w := M3.r) rfl rfl (by decide) h can⟩
    tfae_have 3 → 1 := by
      rintro ⟨noN5, noM3⟩ x y z
      by_contra bad
      obtain ⟨-, S, -, e⟩ := failure_spans_diamond (modular_of_no_pentagon noN5) bad
      exact noM3 ⟨S, e⟩
    tfae_finish
  · rintro M x y z bad d u rfl rfl
    have key := failure_spans_diamond M bad
    have y' : middle y z x = (y ⊓ upper x y z) ⊔ lower x y z := by
      rw [middle, upper_rotate, lower_rotate]
    have z' : middle z x y = (z ⊓ upper x y z) ⊔ lower x y z := by
      rw [middle, upper_rotate, lower_rotate, upper_rotate, lower_rotate]
    rw [y', z'] at key
    exact key

end Arche.Lessons.GroupProofs.Order.DiamondCriterion
