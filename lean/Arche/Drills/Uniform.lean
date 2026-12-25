import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Arche.Drills.Json

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Uniform

open Arche.Drills.Json

/-!
Certificate and rows for the drill family `uniform`: whether all non-empty fibres of a map have the
same size, for squares and multiples on `ℤ/n` and squares on the units of `ℤ/n`.
-/

/-- All non-empty fibres of `f` have the same number of elements. -/
def SameSize {X Y : Type*} (f : X → Y) : Prop :=
  ∀ y ∈ Set.range f, ∀ z ∈ Set.range f, (f ⁻¹' {y}).ncard = (f ⁻¹' {z}).ncard

section Homomorphisms

variable {G M : Type*} [Group G] [Group M]

/-- The fibre through `g` is the coset `g • ker f`. -/
@[to_additive addFibre_eq_coset]
theorem fibre_eq_coset (f : G →* M) (g : G) : f ⁻¹' {f g} = g • (f.ker : Set G) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, MonoidHom.mem_ker]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul, map_mul, map_inv]
  rw [inv_mul_eq_one, eq_comm]

@[to_additive addFibre_card]
theorem fibre_card (f : G →* M) (y : M) (hy : y ∈ Set.range f) :
    (f ⁻¹' {y}).ncard = Nat.card f.ker := by
  obtain ⟨g, rfl⟩ := hy
  rw [fibre_eq_coset, Set.ncard_smul_set]; rfl

@[to_additive addHom_sameSize]
theorem hom_sameSize (f : G →* M) : SameSize f := fun y hy z hz => by
  rw [fibre_card f y hy, fibre_card f z hz]

end Homomorphisms

/-- `x ↦ x²` on `ℤ/n`, `x ↦ kx` on `ℤ/n`, `x ↦ x²` on the units of `ℤ/n`. -/
inductive Kind
  | square
  | multiple
  | units
  deriving DecidableEq

/-- One case. `fibres` lists each value with the elements that are sent to it. `k` is only used for
`multiple`. -/
structure Row where
  kind : Kind
  n : ℕ
  k : ℕ
  fibres : List (ℕ × List ℕ)
  key : Bool

/-- The numbers on which the map is defined. -/
def domain (kind : Kind) (n : ℕ) : List ℕ :=
  (List.range n).filter fun x => kind ≠ .units ∨ Nat.Coprime x n

/-- The map, on numbers. -/
def step (kind : Kind) (n k x : ℕ) : ℕ :=
  match kind with
  | .multiple => k * x % n
  | _ => x * x % n

def fibresOf (kind : Kind) (n k : ℕ) : List (ℕ × List ℕ) :=
  ((List.range n).map fun v => (v, (domain kind n).filter fun x => step kind n k x = v)).filter
    fun p => p.2 ≠ []

def mkRow (kind : Kind) (n k : ℕ) : Row :=
  let fs := fibresOf kind n k
  ⟨kind, n, k, fs, decide (∀ p ∈ fs, ∀ q ∈ fs, p.2.length = q.2.length)⟩

/-- `n` from 5 to 12, for `square` also 4 and 16, and `k` from 2 to 4 for `multiple`. -/
def rows : List Row :=
  (List.range' 4 9 ++ [16]).map (fun n => mkRow .square n 0) ++
  (List.range' 5 8).flatMap (fun n => [2, 3, 4].map fun k => mkRow .multiple n k) ++
  (List.range' 5 8).map (fun n => mkRow .units n 0)

/-- `fs` lists the values of `f` and their fibres, where `val` names elements by numbers. -/
def Lists {X : Type*} (val : X → ℕ) (f : X → X) (fs : List (ℕ × List ℕ)) : Prop :=
  (∀ p ∈ fs, ∀ x, val x ∈ p.2 ↔ val (f x) = p.1) ∧
  (∀ x, ∃ p ∈ fs, val (f x) = p.1) ∧
  (∀ p ∈ fs, p.2 ≠ [] ∧ p.2.Nodup ∧ ∀ a ∈ p.2, ∃ x, val x = a)

theorem sameSize_iff {X : Type*} {val : X → ℕ} (hval : Function.Injective val) {f : X → X}
    {fs : List (ℕ × List ℕ)} (h : Lists val f fs) :
    SameSize f ↔ ∀ p ∈ fs, ∀ q ∈ fs, p.2.length = q.2.length := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have size : ∀ p ∈ fs, ∀ y, val y = p.1 → (f ⁻¹' {y}).ncard = p.2.length := by
    intro p hp y hy
    rw [← Set.ncard_image_of_injective _ hval, ← List.toFinset_card_of_nodup (h3 p hp).2.1,
      ← Set.ncard_coe_finset]
    congr 1
    ext a
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, List.coe_toFinset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact (h1 p hp x).2 hy
    · intro ha
      obtain ⟨x, rfl⟩ := (h3 p hp).2.2 a ha
      exact ⟨x, hval (((h1 p hp x).1 ha).trans hy.symm), rfl⟩
  have reached : ∀ p ∈ fs, ∃ x, val (f x) = p.1 := by
    intro p hp
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h3 p hp).1
    obtain ⟨x, rfl⟩ := (h3 p hp).2.2 a ha
    exact ⟨x, (h1 p hp x).1 ha⟩
  constructor
  · intro s p hp q hq
    obtain ⟨x, hx⟩ := reached p hp
    obtain ⟨y, hy⟩ := reached q hq
    rw [← size p hp _ hx, ← size q hq _ hy]
    exact s _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  · rintro s _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    obtain ⟨p, hp, hx⟩ := h2 x
    obtain ⟨q, hq, hy⟩ := h2 y
    rw [size p hp _ hx, size q hq _ hy]
    exact s p hp q hq

/-- What a row says to the reader: the fibres are those listed, and the key is right. -/
def Meaning (r : Row) : Prop :=
  match r.kind with
  | .square => Lists ZMod.val (fun x : ZMod r.n => x ^ 2) r.fibres ∧
      (r.key = true ↔ SameSize fun x : ZMod r.n => x ^ 2)
  | .multiple => Lists ZMod.val (fun x : ZMod r.n => (r.k : ZMod r.n) * x) r.fibres ∧
      (r.key = true ↔ SameSize fun x : ZMod r.n => (r.k : ZMod r.n) * x)
  | .units => Lists (fun u : (ZMod r.n)ˣ => (u : ZMod r.n).val) (fun u => u ^ 2) r.fibres ∧
      (r.key = true ↔ SameSize fun u : (ZMod r.n)ˣ => u ^ 2)

/-- What is checked in a row, in terms of numbers. -/
def Checked (r : Row) : Prop :=
  1 < r.n ∧ r.k < r.n ∧
  (∀ p ∈ r.fibres, ∀ x ∈ domain r.kind r.n, x ∈ p.2 ↔ step r.kind r.n r.k x = p.1) ∧
  (∀ x ∈ domain r.kind r.n, ∃ p ∈ r.fibres, step r.kind r.n r.k x = p.1) ∧
  (∀ p ∈ r.fibres, p.2 ≠ [] ∧ p.2.Nodup ∧ ∀ a ∈ p.2, a ∈ domain r.kind r.n) ∧
  (r.key = true ↔ ∀ p ∈ r.fibres, ∀ q ∈ r.fibres, p.2.length = q.2.length)

instance (r : Row) : Decidable (Checked r) := by unfold Checked; infer_instance

theorem rows_ok : ∀ r ∈ rows, Checked r := by decide +kernel

theorem lists_of_checked {X : Type*} {val : X → ℕ} {f : X → X} (r : Row) (h : Checked r)
    (hd : ∀ x, val x ∈ domain r.kind r.n) (hs : ∀ a ∈ domain r.kind r.n, ∃ x, val x = a)
    (hf : ∀ x, val (f x) = step r.kind r.n r.k (val x)) : Lists val f r.fibres := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := h
  refine ⟨fun p hp x => ?_, fun x => ?_, fun p hp => ⟨(h3 p hp).1, (h3 p hp).2.1, fun a ha =>
    hs a ((h3 p hp).2.2 a ha)⟩⟩
  · rw [hf]; exact h1 p hp _ (hd x)
  · rw [hf]; exact h2 _ (hd x)

theorem meaning_of_checked (r : Row) (h : Checked r) : Meaning r := by
  have hn := h.1
  have hk := h.2.1
  have hkey := h.2.2.2.2.2
  have : NeZero r.n := ⟨by omega⟩
  have hinj : Function.Injective (ZMod.val : ZMod r.n → ℕ) := ZMod.val_injective r.n
  have hsur : ∀ a < r.n, ∃ x : ZMod r.n, x.val = a := fun a ha =>
    ⟨a, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]⟩
  unfold Meaning
  split
  next e =>
    have l : Lists ZMod.val (fun x : ZMod r.n => x ^ 2) r.fibres := by
      refine lists_of_checked r h (fun x => ?_) (fun a ha => ?_) (fun x => ?_)
      · simp [domain, e, x.val_lt]
      · exact hsur a (by simpa [domain, e] using ha)
      · simp only [e, step, pow_two, ZMod.val_mul]
    exact ⟨l, hkey.trans (sameSize_iff hinj l).symm⟩
  next e =>
    have l : Lists ZMod.val (fun x : ZMod r.n => (r.k : ZMod r.n) * x) r.fibres := by
      refine lists_of_checked r h (fun x => ?_) (fun a ha => ?_) (fun x => ?_)
      · simp [domain, e, x.val_lt]
      · exact hsur a (by simpa [domain, e] using ha)
      · simp only [e, step, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    exact ⟨l, hkey.trans (sameSize_iff hinj l).symm⟩
  next e =>
    have l : Lists (fun u : (ZMod r.n)ˣ => (u : ZMod r.n).val) (fun u => u ^ 2) r.fibres := by
      refine lists_of_checked r h (fun x => ?_) (fun a ha => ?_) (fun x => ?_)
      · simpa [domain, e, ZMod.val_lt] using ZMod.val_coe_unit_coprime x
      · have ha' : a < r.n ∧ Nat.Coprime a r.n := by simpa [domain, e] using ha
        exact ⟨ZMod.unitOfCoprime a ha'.2, by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt ha'.1]⟩
      · simp only [e, step, pow_two, Units.val_mul, ZMod.val_mul]
    exact ⟨l, hkey.trans (sameSize_iff (hinj.comp Units.val_injective) l).symm⟩

/-- The key is `true` for the two homomorphisms. For squares on `ℤ/n` it is `true` for `n = 4` and
`n = 16`, which are the rows of the variant `square-yes`, and `false` for the other `n`. -/
theorem rows_keys : ∀ r ∈ rows, r.key = decide (r.kind ≠ .square ∨ r.n = 4 ∨ r.n = 16) := by
  decide +kernel

/-- Certificate of the family `uniform`. For every homomorphism of groups, each non-empty fibre is a
coset of the kernel and has its size. Multiplication by `k` on `ℤ/n` and squaring on the units are
homomorphisms. For each row the fibres are those listed, and the key says whether all have the same
size. -/
theorem certificate :
    (∀ (G M : Type*) [Group G] [Group M] (f : G →* M),
      (∀ g, f ⁻¹' {f g} = g • (f.ker : Set G)) ∧
      (∀ y ∈ Set.range f, (f ⁻¹' {y}).ncard = Nat.card f.ker) ∧ SameSize f) ∧
    (∀ n k : ℕ, (∃ f : ZMod n →+ ZMod n, ∀ x, f x = (k : ZMod n) * x) ∧
      SameSize (fun x : ZMod n => (k : ZMod n) * x)) ∧
    (∀ n : ℕ, (∃ f : (ZMod n)ˣ →* (ZMod n)ˣ, ∀ u, f u = u ^ 2) ∧
      SameSize (fun u : (ZMod n)ˣ => u ^ 2)) ∧
    (∀ r ∈ rows, Meaning r) :=
  ⟨fun _ _ _ _ f => ⟨fibre_eq_coset f, fibre_card f, hom_sameSize f⟩,
   fun n k => ⟨⟨AddMonoidHom.mulLeft (k : ZMod _), fun _ => rfl⟩,
    addHom_sameSize (AddMonoidHom.mulLeft (k : ZMod n))⟩,
   fun n => ⟨⟨powMonoidHom 2, fun _ => rfl⟩,
    hom_sameSize (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ)⟩,
   fun r hr => meaning_of_checked r (rows_ok r hr)⟩

def Row.json (r : Row) : String :=
  let variant := match r.kind with
    | .square => if r.key then "square-yes" else "square-no"
    | .multiple => "multiple"
    | .units => "units"
  let fibres := "; ".intercalate
    (r.fibres.map fun p => s!"${p.1}$ comes from ${elements p.2}$")
  let name := match r.kind with
    | .square => s!"square-n{r.n}"
    | .multiple => s!"multiple-n{r.n}-k{r.k}"
    | .units => s!"units-n{r.n}"
  rowObject name "Z/n" (some variant)
    ([("n", toString r.n)] ++ (if r.kind = .multiple then [("k", toString r.k)] else [])
      ++ [("fibres", fibres)])
    none (toString r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Uniform
