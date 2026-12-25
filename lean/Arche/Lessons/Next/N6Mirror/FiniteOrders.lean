import Arche.Lessons.Next.N6Mirror.Irreducible
import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
Monotone maps between finite partially ordered sets, read backwards on lower sets.
`LowerSet P` is `D(P)`; its operations `⊔`, `⊓`, `⊥`, `⊤` are union, intersection, `∅` and `P`.
Birkhoff's representation theorem is not used. Step 5, on irreducible lower sets, is in
`Irreducible.lean`. The row of `n` points is `Fin n`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.FiniteOrders

universe u v w

variable {P : Type u} {Q : Type v} {R : Type w} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- Step 1. The inverse image `u⁻¹(U)` of a lower set is a lower set: from `p ≤ q` and `u(q) ∈ U`
follow `u(p) ≤ u(q)` and `u(p) ∈ U`. -/
def inv (f : P →o Q) (U : LowerSet Q) : LowerSet P where
  carrier := f ⁻¹' U
  lower' _ _ hpq hq := U.lower (f.monotone hpq) hq

@[simp] theorem mem_inv (f : P →o Q) (U : LowerSet Q) (p : P) : p ∈ inv f U ↔ f p ∈ U := Iff.rfl

/-- The map respects unions and intersections of two sets and the two extreme sets. -/
structure Respects (h : LowerSet Q → LowerSet P) : Prop where
  union : ∀ U V, h (U ⊔ V) = h U ⊔ h V
  inter : ∀ U V, h (U ⊓ V) = h U ⊓ h V
  empty : h ⊥ = ⊥
  whole : h ⊤ = ⊤

/-- Step 1, part (a). -/
theorem inv_respects (f : P →o Q) : Respects (inv f) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem inv_id : inv (OrderHom.id : P →o P) = id := rfl

theorem inv_comp (g : Q →o R) (f : P →o Q) : inv (g.comp f) = inv f ∘ inv g := rfl

/-! ### Step 2: the smallest accepted set -/

section Accepted

variable {h : LowerSet Q → LowerSet P} (hh : Respects h)
include hh

/-- `h` respects the intersection of finitely many sets. -/
theorem mem_inf (p : P) (s : Finset (LowerSet Q)) (hs : ∀ U ∈ s, p ∈ h U) : p ∈ h (s.inf id) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, hh.whole]; trivial
  | insert U s _ ih =>
    rw [Finset.inf_insert, hh.inter]
    exact ⟨hs U (Finset.mem_insert_self U s), ih fun V hV => hs V (Finset.mem_insert_of_mem hV)⟩

/-- `h` respects the union of finitely many sets `↓q`. -/
theorem exists_mem_sup (p : P) (s : Finset Q) (hs : p ∈ h (s.sup LowerSet.Iic)) :
    ∃ q ∈ s, p ∈ h (LowerSet.Iic q) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, hh.empty] at hs; exact hs.elim
  | insert q s _ ih =>
    rw [Finset.sup_insert, hh.union] at hs
    rcases hs with hs | hs
    · exact ⟨q, Finset.mem_insert_self q s, hs⟩
    · obtain ⟨r, hr, hp⟩ := ih hs
      exact ⟨r, Finset.mem_insert_of_mem hr, hp⟩

/-- If `p ∈ h(U)` and `U ⊆ V`, then `p ∈ h(V)`, because `h(U) = h(U ∩ V) = h(U) ∩ h(V)`. -/
theorem mem_mono (p : P) {U V : LowerSet Q} (hUV : U ≤ V) (hp : p ∈ h U) : p ∈ h V := by
  have e : h U = h U ⊓ h V := by rw [← hh.inter, inf_eq_left.2 hUV]
  rw [e] at hp
  exact hp.2

/-- Step 2. There is exactly one `q` with `p ∈ h(U) ↔ q ∈ U` for all lower sets `U`. -/
theorem existsUnique_point [Finite Q] (p : P) : ∃! q : Q, ∀ U, p ∈ h U ↔ q ∈ U := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Finite (LowerSet Q) := Finite.of_injective (fun U => (U : Set Q)) SetLike.coe_injective
  have : Fintype (LowerSet Q) := Fintype.ofFinite _
  -- `U_p` is the intersection of all `U` with `p ∈ h(U)`
  let A : Finset (LowerSet Q) := Finset.univ.filter fun U => p ∈ h U
  let Up : LowerSet Q := A.inf id
  have hUp : p ∈ h Up := mem_inf hh p A fun U hU => (Finset.mem_filter.1 hU).2
  have key (U : LowerSet Q) : p ∈ h U ↔ Up ≤ U :=
    ⟨fun hU => Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ U, hU⟩),
      fun hU => mem_mono hh p hU hUp⟩
  -- `U_p` is the union of the `↓q` with `q ∈ U_p`
  let s : Finset Q := Finset.univ.filter fun q => q ∈ Up
  have hs : Up = s.sup LowerSet.Iic := by
    refine le_antisymm (fun q hq => ?_) (Finset.sup_le fun q hq => ?_)
    · have : LowerSet.Iic q ≤ s.sup LowerSet.Iic :=
        Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
      exact this (LowerSet.mem_Iic_iff.2 le_rfl)
    · exact fun r hr => Up.lower (LowerSet.mem_Iic_iff.1 hr) (Finset.mem_filter.1 hq).2
  obtain ⟨q, hq, hpq⟩ := exists_mem_sup hh p s (hs ▸ hUp)
  have hqUp : q ∈ Up := (Finset.mem_filter.1 hq).2
  have below : LowerSet.Iic q ≤ Up := fun r hr => Up.lower (LowerSet.mem_Iic_iff.1 hr) hqUp
  have eq : Up = LowerSet.Iic q := le_antisymm ((key _).1 hpq) below
  have prop (U : LowerSet Q) : p ∈ h U ↔ q ∈ U := by
    rw [key, eq]
    exact ⟨fun hU => hU (LowerSet.mem_Iic_iff.2 le_rfl),
      fun hU r hr => U.lower (LowerSet.mem_Iic_iff.1 hr) hU⟩
  refine ⟨q, prop, fun q' hq' => ?_⟩
  have one : q ∈ LowerSet.Iic q' :=
    (prop _).1 ((hq' _).2 (LowerSet.mem_Iic_iff.2 le_rfl))
  have two : q' ∈ LowerSet.Iic q :=
    (hq' _).1 ((prop _).2 (LowerSet.mem_Iic_iff.2 le_rfl))
  exact le_antisymm (LowerSet.mem_Iic_iff.1 two) (LowerSet.mem_Iic_iff.1 one)

/-- Step 3. The points of step 2 form a monotone map `u` with `h = u⁻¹`. -/
theorem exists_map [Finite Q] : ∃ f : P →o Q, inv f = h := by
  choose f hf _ using fun p => existsUnique_point hh p
  refine ⟨⟨f, fun p p' hpp' => ?_⟩, ?_⟩
  · have h1 : p' ∈ h (LowerSet.Iic (f p')) := (hf p' _).2 (LowerSet.mem_Iic_iff.2 le_rfl)
    have h2 : p ∈ h (LowerSet.Iic (f p')) := (h _).lower hpp' h1
    exact LowerSet.mem_Iic_iff.1 ((hf p _).1 h2)
  · funext U
    ext p
    exact (hf p U).symm

end Accepted

/-- Step 4. If `u⁻¹ = w⁻¹`, then `u = w`. -/
theorem inv_injective : Function.Injective (inv : (P →o Q) → LowerSet Q → LowerSet P) := by
  intro f g e
  have half {f g : P →o Q} (e : inv f = inv g) (p : P) : f p ≤ g p := by
    have : p ∈ inv g (LowerSet.Iic (g p)) := LowerSet.mem_Iic_iff.2 le_rfl
    rw [← e] at this
    exact LowerSet.mem_Iic_iff.1 this
  ext p : 2
  exact le_antisymm (half e p) (half e.symm p)

/-! ### Step 6: points in a row -/

/-- The set of the first `j` of `n` points in a row. -/
def first (n : ℕ) (j : Fin (n + 1)) : LowerSet (Fin n) where
  carrier := {i | (i : ℕ) < j}
  lower' _ _ hab ha := lt_of_le_of_lt (Fin.le_def.1 hab) ha

@[simp] theorem mem_first {n : ℕ} {j : Fin (n + 1)} {i : Fin n} :
    i ∈ first n j ↔ (i : ℕ) < j := Iff.rfl

theorem first_zero (n : ℕ) : first n 0 = ⊥ := by ext i; simp [first]

theorem first_last (n : ℕ) : first n (Fin.last n) = ⊤ := by ext i; simp [first]

theorem first_le {n : ℕ} {a b : Fin (n + 1)} : first n a ≤ first n b ↔ a ≤ b := by
  constructor
  · intro hab
    by_contra hlt
    have hlt : (b : ℕ) < a := by simpa using hlt
    have := @hab ⟨b, by omega⟩ (show (b : ℕ) < a from hlt)
    exact lt_irrefl (b : ℕ) this
  · exact fun hab i (hi : (i : ℕ) < a) => lt_of_lt_of_le hi (Fin.le_def.1 hab)

/-- Every lower set of the row consists of the first `j` points, for some `j`. -/
theorem first_surjective (n : ℕ) : Function.Surjective (first n) := by
  classical
  intro U
  by_cases hU : ∃ i : ℕ, ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∉ U
  · obtain ⟨hj, hjU⟩ := Nat.find_spec hU
    refine ⟨⟨Nat.find hU, by omega⟩, ?_⟩
    ext i
    change (i : ℕ) < Nat.find hU ↔ i ∈ U
    constructor
    · intro hi
      by_contra hiU
      exact Nat.find_min hU hi ⟨i.2, hiU⟩
    · intro hi
      by_contra hlt
      exact hjU (U.lower (Fin.le_def.2 (not_lt.1 hlt)) hi)
  · push Not at hU
    refine ⟨Fin.last n, ?_⟩
    ext i
    exact ⟨fun _ => hU i i.2, fun _ => i.2⟩

/-- The lower sets of `n` points in a row form a row of `n + 1` sets. -/
noncomputable def rowIso (n : ℕ) : Fin (n + 1) ≃o LowerSet (Fin n) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (first n) fun _ _ => first_le) (first_surjective n)

@[simp] theorem rowIso_apply (n : ℕ) (j : Fin (n + 1)) : rowIso n j = first n j := rfl

/-- A map between two rows of sets respects unions, intersections and the extreme sets exactly if
it is monotone and sends the first set to the first and the last to the last. -/
theorem respects_iff {m n : ℕ} (h : LowerSet (Fin n) → LowerSet (Fin m)) :
    Respects h ↔ Monotone h ∧ h ⊥ = ⊥ ∧ h ⊤ = ⊤ := by
  constructor
  · exact fun hh => ⟨fun U V hUV p => mem_mono hh p hUV, hh.empty, hh.whole⟩
  · rintro ⟨hm, h0, h1⟩
    -- in a row the union is the larger set and the intersection the smaller one
    have cases (U V : LowerSet (Fin n)) : U ≤ V ∨ V ≤ U := by
      obtain ⟨a, rfl⟩ := first_surjective n U
      obtain ⟨b, rfl⟩ := first_surjective n V
      exact (le_total a b).imp first_le.2 first_le.2
    refine ⟨fun U V => ?_, fun U V => ?_, h0, h1⟩ <;> rcases cases U V with hUV | hUV
    · rw [sup_eq_right.2 hUV, sup_eq_right.2 (hm hUV)]
    · rw [sup_eq_left.2 hUV, sup_eq_left.2 (hm hUV)]
    · rw [inf_eq_left.2 hUV, inf_eq_left.2 (hm hUV)]
    · rw [inf_eq_right.2 hUV, inf_eq_right.2 (hm hUV)]

/-- The `j`-th of the `k` sets in the middle of the row of `k + 2` sets. -/
def middle {k : ℕ} (j : Fin k) : Fin (k + 1 + 1) := ⟨j + 1, by omega⟩

/-- The values of `u⁻¹` at the `k` sets in the middle, a monotone list. -/
noncomputable def values {m k : ℕ} (f : Fin m →o Fin (k + 1)) : Fin k →o Fin (m + 1) where
  toFun j := (rowIso m).symm (inv f (first (k + 1) (middle j)))
  monotone' _ _ hab := (rowIso m).symm.monotone
    (((respects_iff _).1 (inv_respects f)).1 (first_le.2
      (Fin.le_def.2 (Nat.succ_le_succ (Fin.le_def.1 hab)))))

/-- A list of values in the middle, completed by the first and the last set. -/
def complete {m k : ℕ} (l : Fin k →o Fin (m + 1)) (j : Fin (k + 1 + 1)) : Fin (m + 1) :=
  if h0 : (j : ℕ) = 0 then 0 else if h1 : (j : ℕ) = k + 1 then Fin.last m
    else l ⟨j - 1, by omega⟩

theorem complete_monotone {m k : ℕ} (l : Fin k →o Fin (m + 1)) : Monotone (complete l) := by
  intro a b hab
  have hab : (a : ℕ) ≤ b := hab
  unfold complete
  split_ifs
  all_goals first
    | exact le_rfl
    | exact Fin.zero_le _
    | exact Fin.le_last _
    | omega
    | exact l.monotone (Fin.le_def.2 (show (a : ℕ) - 1 ≤ b - 1 by omega))

theorem first_values {m k : ℕ} (f : Fin m →o Fin (k + 1)) (j : Fin k) :
    first m (values f j) = inv f (first (k + 1) (middle j)) :=
  (rowIso m).apply_symm_apply _

/-- Step 6. Part (b) and the choice of the values in the middle. -/
theorem values_bijective (m k : ℕ) :
    Function.Bijective (values : (Fin m →o Fin (k + 1)) → (Fin k →o Fin (m + 1))) := by
  constructor
  · intro f g e
    refine inv_injective (funext fun U => ?_)
    obtain ⟨j, rfl⟩ := first_surjective (k + 1) U
    by_cases h0 : (j : ℕ) = 0
    · obtain rfl : j = 0 := Fin.ext h0
      rw [first_zero, (inv_respects f).empty, (inv_respects g).empty]
    · by_cases h1 : (j : ℕ) = k + 1
      · obtain rfl : j = Fin.last (k + 1) := Fin.ext h1
        rw [first_last, (inv_respects f).whole, (inv_respects g).whole]
      · obtain ⟨i, rfl⟩ : ∃ i : Fin k, middle i = j :=
          ⟨⟨j - 1, by omega⟩, Fin.ext (by simp [middle]; omega)⟩
        rw [← first_values, ← first_values, e]
  · intro l
    let h : LowerSet (Fin (k + 1)) → LowerSet (Fin m) :=
      fun U => first m (complete l ((rowIso (k + 1)).symm U))
    have hfirst (j) : h (first (k + 1) j) = first m (complete l j) := by
      change first m (complete l ((rowIso (k + 1)).symm (rowIso (k + 1) j))) = _
      rw [OrderIso.symm_apply_apply]
    have hh : Respects h := by
      refine (respects_iff h).2 ⟨fun U V hUV =>
        first_le.2 (complete_monotone l ((rowIso (k + 1)).symm.monotone hUV)), ?_, ?_⟩
      · rw [← first_zero, hfirst, ← first_zero]; rfl
      · rw [← first_last, hfirst, ← first_last]; simp [complete]
    obtain ⟨f, hf⟩ := exists_map hh
    refine ⟨f, ?_⟩
    ext j : 2
    apply (rowIso m).injective
    rw [rowIso_apply, first_values, hf, hfirst, rowIso_apply]
    congr 1
    have : ¬ ((j : ℕ) = k) := by omega
    simp [complete, middle, this]

/-- `cat.mirror.finite-orders.proof`. Unions and intersections of lower sets are lower sets.
(a) A monotone `f : P → Q` gives `inv f : D(Q) → D(P)`, the inverse image, which respects unions,
intersections and the extreme sets, and identities and composites are kept, with the order reversed.
(b) If `Q` is finite, each such map of lower sets is `inv f` for exactly one monotone `f`.
(c) If `Q` is finite, the irreducible lower sets of `Q` are exactly the sets `↓q = {r | r ≤ q}`, and
`↓q ⊆ ↓q'` iff `q ≤ q'`; so different `q` have different `↓q`.
(d) The monotone maps from `m` points to `k + 1` points correspond to those from `k` points to
`m + 1` points: the first `e f j` of the `m` points are those that `f` sends to the first `j + 1`
points, where `j` counts from `0`. -/
theorem finite_orders :
    (∀ (P : Type u) [PartialOrder P] (U V : LowerSet P),
      IsLowerSet ((U : Set P) ∪ V) ∧ IsLowerSet ((U : Set P) ∩ V)) ∧
    ((∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] (f : P →o Q),
        (∀ U : LowerSet Q, (inv f U : Set P) = f ⁻¹' U) ∧
        (∀ U V, (inv f (U ⊔ V) : Set P) = (inv f U : Set P) ∪ inv f V) ∧
        (∀ U V, (inv f (U ⊓ V) : Set P) = (inv f U : Set P) ∩ inv f V) ∧
        (inv f ⊥ : Set P) = ∅ ∧ (inv f ⊤ : Set P) = Set.univ) ∧
      (∀ (P : Type u) [PartialOrder P], inv (OrderHom.id : P →o P) = id) ∧
      ∀ (P : Type u) (Q : Type v) (R : Type w) [PartialOrder P] [PartialOrder Q] [PartialOrder R]
        (f : P →o Q) (g : Q →o R), inv (g.comp f) = inv f ∘ inv g) ∧
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] [Finite Q]
      (h : LowerSet Q → LowerSet P), Respects h → ∃! f : P →o Q, inv f = h) ∧
    (∀ (Q : Type v) [PartialOrder Q] [Finite Q],
      (∀ q : Q, (LowerSet.Iic q : Set Q) = {r | r ≤ q}) ∧
      (∀ E : LowerSet Q, Irreducible.IsIrreducible E ↔ ∃ q, E = LowerSet.Iic q) ∧
      (∀ q q' : Q, LowerSet.Iic q ≤ LowerSet.Iic q' ↔ q ≤ q') ∧
      Function.Injective (LowerSet.Iic : Q → LowerSet Q)) ∧
    ∀ m k : ℕ, ∃ e : (Fin m →o Fin (k + 1)) ≃ (Fin k →o Fin (m + 1)),
      ∀ f j (i : Fin m), (i : ℕ) < e f j ↔ (f i : ℕ) < j + 1 := by
  refine ⟨fun P _ U V => ⟨U.lower.union V.lower, U.lower.inter V.lower⟩,
    ⟨fun P Q _ _ f => ⟨fun _ => rfl, fun U V => ?_, fun U V => ?_, ?_, ?_⟩, fun P _ => inv_id,
      fun P Q R _ _ _ f g => inv_comp g f⟩, fun P Q _ _ _ h hh => ?_,
    fun Q _ _ => ⟨fun _ => rfl, fun E => ⟨Irreducible.exists_eq_Iic, ?_⟩,
      fun _ _ => Irreducible.Iic_le_Iic, Irreducible.Iic_injective⟩, fun m k => ?_⟩
  · rw [(inv_respects f).union, LowerSet.coe_sup]
  · rw [(inv_respects f).inter, LowerSet.coe_inf]
  · rw [(inv_respects f).empty, LowerSet.coe_bot]
  · rw [(inv_respects f).whole, LowerSet.coe_top]
  · obtain ⟨f, hf⟩ := exists_map hh
    exact ⟨f, hf, fun g hg => inv_injective (hg.trans hf.symm)⟩
  · rintro ⟨q, rfl⟩
    exact Irreducible.irreducible_Iic q
  · refine ⟨Equiv.ofBijective values (values_bijective m k), fun f j i => ?_⟩
    change i ∈ first m (values f j) ↔ _
    rw [first_values]
    rfl

end Arche.Lessons.Next.N6Mirror.FiniteOrders
