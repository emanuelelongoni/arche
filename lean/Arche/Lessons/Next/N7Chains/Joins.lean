import Arche.Lessons.Next.N7Chains.Shared
import Arche.Lessons.Counting.Signs

namespace Arche.Lessons.Next.N7Chains.Joins
open Finset Matchings.Mobius Shared OrderDual

/-! ## The reversed order -/

section Reverse
variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P]
  [DecidableEq P] [DecidableLE P]
  [LocallyFiniteOrder Pᵒᵈ] [LocallyFiniteOrderBot Pᵒᵈ] [DecidableEq Pᵒᵈ] [DecidableLE Pᵒᵈ]

omit [LocallyFiniteOrderBot P] [LocallyFiniteOrderBot Pᵒᵈ] in
/-- A chain from `y` to `x` becomes a chain from `x` to `y` with the same number of steps. -/
lemma chains_dual (k : ℕ) (y x : P) : chains (toDual x) k (toDual y) = chains y k x := by
  have pow (k : ℕ) (y x : P) : ((1 - IncidenceAlgebra.zeta ℤ : IncidenceAlgebra ℤ Pᵒᵈ) ^ k)
      (toDual x) (toDual y) = ((1 - IncidenceAlgebra.zeta ℤ : IncidenceAlgebra ℤ P) ^ k) y x := by
    induction k generalizing y x with
    | zero => simp [IncidenceAlgebra.one_apply, eq_comm]
    | succ k ih =>
      -- split one chain at its last step and the reversed one at its first
      rw [pow_succ, pow_succ', IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
      refine sum_bij' (fun z _ => ofDual z) (fun z _ => toDual z) ?_ ?_ ?_ ?_ ?_
      · intro z hz; have := mem_Icc.mp hz; exact mem_Icc.mpr ⟨this.2, this.1⟩
      · intro z hz; have := mem_Icc.mp hz; exact mem_Icc.mpr ⟨this.2, this.1⟩
      · intros; rfl
      · intros; rfl
      · intro z hz
        have h : y ≤ ofDual z := (mem_Icc.mp hz).2
        have h' : z ≤ toDual y := h
        have e := ih (ofDual z) x
        rw [toDual_ofDual] at e
        rw [e, mul_comm]
        congr 1
        have e : z = toDual y ↔ y = ofDual z := by
          rw [eq_comm]; exact Iff.rfl
        simp [IncidenceAlgebra.sub_apply, IncidenceAlgebra.one_apply, h, h', e]
  have a := pow k y x
  rw [signed, signed] at a
  have := mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0)) a
  exact_mod_cast this

/-- By part (b) of `comb.order.mobius`. -/
lemma mu_dual (y x : P) : mu (toDual x) (toDual y) = mu y x := by
  rw [mu_chains _ _ _ (le_max_left _ #(Iic x)), mu_chains _ _ _ (le_max_right #(Iic (toDual y)) _)]
  exact sum_congr rfl fun k _ => by rw [chains_dual]

end Reverse

/-! ## Sets of atoms with a given join -/

section Atoms
variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L]
  [LocallyFiniteOrderBot L] [DecidableEq L] [DecidableLE L]

open scoped Classical in
/-- The sets of atoms with join `x`. The join of no elements is `⊥`. -/
noncomputable def atomSets (x : L) : Finset (Finset L) :=
  univ.filter fun S => (∀ a ∈ S, IsAtom a) ∧ S.sup id = x

open scoped Classical in
/-- The sets of coatoms with meet `x`. The meet of no elements is `⊤`. -/
noncomputable def coatomSets (x : L) : Finset (Finset L) :=
  univ.filter fun S => (∀ a ∈ S, IsCoatom a) ∧ S.inf id = x

omit [LocallyFiniteOrder L] in
open scoped Classical in
/-- Step 1: the values `h` satisfy the equations. -/
lemma equations (x : L) : ∑ y ∈ Iic x, ∑ S ∈ atomSets y, (-1 : ℤ) ^ #S = if x = ⊥ then 1 else 0 := by
  let A : Finset L := univ.filter fun a => IsAtom a ∧ a ≤ x
  have sort : ∑ y ∈ Iic x, ∑ S ∈ atomSets y, (-1 : ℤ) ^ #S = ∑ S ∈ A.powerset, (-1 : ℤ) ^ #S := by
    rw [← sum_fiberwise_of_maps_to (s := A.powerset) (t := Iic x) (g := fun S => S.sup id)]
    · refine sum_congr rfl fun y hy => sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [atomSets, mem_filter, mem_univ, true_and, mem_powerset, subset_iff, A]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨fun s hs => ⟨a s hs, (le_sup (f := id) hs).trans (mem_Iic.mp hy)⟩, rfl⟩
      · rintro ⟨a, b⟩
        exact ⟨fun s hs => (a hs).1, b⟩
    · intro S hS
      exact mem_Iic.mpr (Finset.sup_le fun s hs => (mem_filter.mp (mem_powerset.mp hS hs)).2.2)
  have empty : A = ∅ ↔ x = ⊥ := by
    constructor
    · intro h
      by_contra n
      -- a minimal element of the set of all `z` with `0 < z ≤ x`
      obtain ⟨m, hm, min⟩ := (univ.filter fun z : L => z ≠ ⊥ ∧ z ≤ x).exists_minimal
        ⟨x, by simpa using n⟩
      have hm' := (mem_filter.mp hm).2
      have : m ∈ A := by
        refine mem_filter.mpr ⟨mem_univ _, ⟨hm'.1, fun b hb => ?_⟩, hm'.2⟩
        by_contra nb
        exact hb.not_ge (min (mem_filter.mpr ⟨mem_univ _, nb, hb.le.trans hm'.2⟩) hb.le)
      rw [h] at this
      simp at this
    · rintro rfl
      refine eq_empty_of_forall_notMem fun a ha => ?_
      have := (mem_filter.mp ha).2
      exact this.1.1 (le_bot_iff.mp this.2)
  rw [sort, parity]
  exact if_congr empty rfl rfl

/-- Step 2: part (a). -/
lemma from_bottom (x : L) : mu ⊥ x = ∑ S ∈ atomSets x, (-1 : ℤ) ^ #S := by
  refine row_unique ⊥ (fun x => ∑ S ∈ atomSets x, (-1 : ℤ) ^ #S) (fun x _ => ?_) x bot_le
  rw [show Icc ⊥ x = Iic x by ext; simp, equations]
  exact if_congr eq_comm rfl rfl

/-- Step 3: part (b), by reversing the order. -/
lemma from_top (x : L) : mu x ⊤ = ∑ S ∈ coatomSets x, (-1 : ℤ) ^ #S := by
  classical
  let _ : LocallyFiniteOrderBot Lᵒᵈ :=
    LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)
  rw [← mu_dual x ⊤]
  exact from_bottom (L := Lᵒᵈ) (toDual x)

end Atoms

/-- comb.chains.joins.proof. Both parts for every finite lattice. -/
theorem joins (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderBot L] [DecidableEq L] [DecidableLE L] (x : L) :
    mu ⊥ x = ∑ S ∈ atomSets x, (-1 : ℤ) ^ #S ∧
    ((∀ S : Finset L, (∀ a ∈ S, IsAtom a) → S.sup id ≠ x) → mu ⊥ x = 0) ∧
    mu x ⊤ = ∑ S ∈ coatomSets x, (-1 : ℤ) ^ #S ∧
    ((∀ S : Finset L, (∀ a ∈ S, IsCoatom a) → S.inf id ≠ x) → mu x ⊤ = 0) := by
  classical
  refine ⟨from_bottom x, fun h => ?_, from_top x, fun h => ?_⟩
  · rw [from_bottom, show atomSets x = ∅ from filter_eq_empty_iff.mpr fun S _ c => h S c.1 c.2]
    rfl
  · rw [from_top, show coatomSets x = ∅ from filter_eq_empty_iff.mpr fun S _ c => h S c.1 c.2]
    rfl

/-! ## Three atoms and two sets that cancel -/

/-- The seven elements of the example. -/
inductive Seven | o | a | b | c | u | v | i
deriving DecidableEq, Fintype

namespace Seven
/-- `u` lies above `a` and `b`, and `v` lies above `b` and `c`. -/
def le (x y : Seven) : Bool :=
  x == o || y == i || x == y || (x == a && y == u) || (x == b && y == u) ||
    (x == b && y == v) || (x == c && y == v)

def join (x y : Seven) : Seven :=
  if le x y then y else if le y x then x else if le x u && le y u then u
  else if le x v && le y v then v else i

def meet (x y : Seven) : Seven :=
  if le x y then x else if le y x then y else if le b x && le b y then b else o

instance : Lattice Seven where
  le x y := le x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := join
  inf := meet
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : DecidableLE Seven := fun x y => inferInstanceAs (Decidable (le x y = true))

instance : BoundedOrder Seven where
  bot := o
  bot_le := by decide
  top := i
  le_top := by decide

instance : DecidableLT Seven := fun _ _ => decidable_of_iff _ lt_iff_le_not_ge.symm
instance : LocallyFiniteOrder Seven := Fintype.toLocallyFiniteOrder
instance : LocallyFiniteOrderBot Seven :=
  LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)

lemma atom (x : Seven) : IsAtom x ↔ x ∈ ({a, b, c} : Finset Seven) := by
  have h : IsAtom x ↔ x ≠ o ∧ ∀ y, y < x → y = o := Iff.rfl
  rw [h]; clear h; revert x; decide

lemma sets : atomSets i = {{a, c}, {a, b, c}} := by
  ext S
  simp only [atomSets, mem_filter, mem_univ, true_and, atom]
  constructor
  · rintro ⟨h, j⟩
    have h : S ∈ ({a, b, c} : Finset Seven).powerset := mem_powerset.mpr h
    revert S; decide
  · intro h
    rcases mem_insert.mp h with rfl | h
    · decide
    · obtain rfl := mem_singleton.mp h; decide
end Seven

open Seven in
/-- comb.chains.false-join-of-atoms.witness. The lattice, its two sets of atoms with join `1`,
the weight `0` calculated twice, and the refutation. -/
theorem joinOfAtoms :
    (∀ x : Seven, IsAtom x ↔ x = a ∨ x = b ∨ x = c) ∧
    (a ≤ u ∧ b ≤ u ∧ ¬ c ≤ u ∧ b ≤ v ∧ c ≤ v ∧ ¬ a ≤ v ∧ ¬ u ≤ v ∧ ¬ v ≤ u) ∧
    (a ⊔ b = u ∧ b ⊔ c = v ∧ a ⊔ c = ⊤ ∧ u ⊓ v = b) ∧
    atomSets (⊤ : Seven) = {{a, c}, {a, b, c}} ∧
    mu (⊥ : Seven) ⊤ = 1 - 1 ∧ (1 : ℤ) - 1 = 0 ∧
    -- the defining equation says the same
    (mu (⊥ : Seven) ⊥ = 1 ∧ mu ⊥ a = -1 ∧ mu ⊥ b = -1 ∧ mu ⊥ c = -1 ∧ mu ⊥ u = 1 ∧ mu ⊥ v = 1 ∧
      ∑ z ∈ Iio (⊤ : Seven), mu ⊥ z = 1 - 3 + 2 ∧ mu (⊥ : Seven) ⊤ = -∑ z ∈ Iio (⊤ : Seven), mu ⊥ z) ∧
    ¬ ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L]
      [LocallyFiniteOrderBot L] [DecidableEq L] [DecidableLE L] (x : L),
      (∃ S : Finset L, (∀ a ∈ S, IsAtom a) ∧ S.sup id = x) → mu ⊥ x ≠ 0 := by
  have w : mu (⊥ : Seven) ⊤ = 1 - 1 := by
    rw [(joins Seven ⊤).1, show atomSets (⊤ : Seven) = _ from sets]
    decide
  have r (x : Seven) := mu_row (bot_le (a := x))
  have p {x : Seven} {s : Finset Seven} (h : Icc ⊥ x = s) :
      ∑ z ∈ s, mu ⊥ z = if ⊥ = x then 1 else 0 := h ▸ r x
  have m0 : mu (⊥ : Seven) o = 1 := mu_self _
  have ma := p (x := a) (s := {o, a}) (by decide)
  have mb := p (x := b) (s := {o, b}) (by decide)
  have mc := p (x := c) (s := {o, c}) (by decide)
  have mu' := p (x := u) (s := {o, a, b, u}) (by decide)
  have mv := p (x := v) (s := {o, b, c, v}) (by decide)
  have mi := p (x := i) (s := insert i {o, a, b, c, u, v}) (by decide)
  have e : Iio (⊤ : Seven) = {o, a, b, c, u, v} := by decide
  rw [sum_insert (by decide)] at mi
  rw [e]
  have ne (x : Seven) (h : x ≠ o) : ¬ (⊥ : Seven) = x := fun e => h e.symm
  simp only [ne a (by decide), ne b (by decide), ne c (by decide), ne u (by decide),
    ne v (by decide), ne i (by decide), ite_false] at ma mb mc mu' mv mi
  have six : ∑ z ∈ ({o, a, b, c, u, v} : Finset Seven), mu ⊥ z =
      mu ⊥ o + (mu ⊥ a + (mu ⊥ b + (mu ⊥ c + (mu ⊥ u + mu ⊥ v)))) := by
    simp [sum_insert]
  simp [sum_insert, m0] at ma mb mc mu' mv
  refine ⟨fun x => by rw [atom]; simp, by decide, by decide, sets, w, by norm_num,
    ⟨m0, by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [six]; linarith, ?_⟩, fun h => ?_⟩
  · change mu ⊥ i = _
    linarith
  · refine h Seven ⊤ ⟨{a, c}, fun x hx => ?_, by decide⟩ (by rw [w]; norm_num)
    rw [atom]; revert x; decide

end Arche.Lessons.Next.N7Chains.Joins
