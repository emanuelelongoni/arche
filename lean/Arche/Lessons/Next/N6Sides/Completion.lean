import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# The completion of a partially ordered set by bounds of bounds

`C P` is the family of all `A ⊆ P` that are the lower bounds of their upper bounds, ordered by
inclusion. The definition is written out here, and Mathlib's Dedekind-MacNeille completion is
not used.
-/

namespace Arche.Lessons.Next.N6Sides.Completion

open Set

universe u v

/-- An embedding of ordered sets, as in the prose: `x ≤ x'` if and only if `j x ≤ j x'`. -/
def IsEmb {P : Type u} {L : Type v} [PartialOrder P] [PartialOrder L] (j : P → L) : Prop :=
  ∀ x x', x ≤ x' ↔ j x ≤ j x'

/-- The family `C(P)` of all `A ⊆ P` with `(A^u)^l = A`, ordered by inclusion. -/
abbrev C (P : Type u) [PartialOrder P] : Type u :=
  {A : Set P // lowerBounds (upperBounds A) = A}

section General

variable {P : Type u} [PartialOrder P]

/-- `A ⊆ A^{ul}`. -/
theorem subset_ul (A : Set P) : A ⊆ lowerBounds (upperBounds A) :=
  fun _ ha _ hu => hu ha

/-- `A ↦ A^{ul}` is monotone. -/
theorem ul_mono {A B : Set P} (h : A ⊆ B) :
    lowerBounds (upperBounds A) ⊆ lowerBounds (upperBounds B) :=
  fun _ hx _ hu => hx fun _ ha => hu (h ha)

/-- Step 1: an intersection of members is a member (of no members: `P` is one). -/
theorem inter_mem (S : Set (C P)) :
    lowerBounds (upperBounds (⋂ A ∈ S, A.1)) = ⋂ A ∈ S, A.1 := by
  refine Subset.antisymm (fun x hx => ?_) (subset_ul _)
  refine mem_iInter₂.2 fun A hA => ?_
  rw [← A.2]
  exact ul_mono (biInter_subset_of_mem hA) hx

/-- Step 1: the intersection is the infimum. -/
theorem isGLB_inter (S : Set (C P)) : IsGLB S (⟨⋂ A ∈ S, A.1, inter_mem S⟩ : C P) :=
  ⟨fun _ hA => biInter_subset_of_mem (t := fun B : C P => B.1) hA,
    fun _ hB => subset_iInter₂ fun _ hA => hB hA⟩

/-- Step 1: the supremum is the infimum of the upper bounds. -/
theorem exists_isLUB (S : Set (C P)) : ∃ s, IsLUB S s :=
  ⟨_, isGLB_upperBounds.1 (isGLB_inter (upperBounds S))⟩

/-- Step 2: the bounds of the bounds of `↓x`. -/
theorem down_mem (x : P) : lowerBounds (upperBounds (Iic x)) = Iic x := by
  have h : upperBounds (Iic x) = Ici x :=
    Subset.antisymm (fun _ hu => hu (le_refl x)) (fun _ hu _ hy => le_trans hy hu)
  rw [h]
  exact Subset.antisymm (fun _ hy => hy (le_refl x)) (fun _ hy _ hu => le_trans hy hu)

/-- The element `↓x` of `C(P)`. -/
def down (x : P) : C P := ⟨Iic x, down_mem x⟩

/-- Step 2: `x ↦ ↓x` is an embedding. -/
theorem isEmb_down : IsEmb (down : P → C P) := fun x _ =>
  ⟨fun h _ hy => le_trans hy h, fun h => h (show x ∈ Iic x from le_refl x)⟩

/-- Step 3: if `s` is the supremum of `T`, then `T^{ul} = ↓s`. -/
theorem ul_eq_down {T : Set P} {s : P} (h : IsLUB T s) :
    lowerBounds (upperBounds T) = Iic s := by
  have hT : upperBounds T = Ici s :=
    Subset.antisymm (fun _ hu => h.2 hu) (fun _ hu _ ht => le_trans (h.1 ht) hu)
  rw [hT]
  exact Subset.antisymm (fun _ hy => hy (le_refl s)) (fun _ hy _ hu => le_trans hy hu)

/-- Step 3, suprema. -/
theorem down_isLUB {T : Set P} {s : P} (h : IsLUB T s) : IsLUB (down '' T) (down s) := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    exact (isEmb_down t s).1 (h.1 ht)
  · intro B hB
    have hT : T ⊆ B.1 := fun t ht => hB ⟨t, ht, rfl⟩ (show t ∈ Iic t from le_refl t)
    have h1 := ul_mono hT
    rw [ul_eq_down h, B.2] at h1
    exact h1

/-- Step 3, infima: `↓m` is the intersection of the sets `↓t`. -/
theorem down_isGLB {T : Set P} {m : P} (h : IsGLB T m) : IsGLB (down '' T) (down m) := by
  have e : down m = ⟨⋂ A ∈ down '' T, A.1, inter_mem _⟩ := by
    refine Subtype.ext (Set.ext fun y => ?_)
    have h1 : y ≤ m ↔ ∀ t ∈ T, y ≤ t :=
      ⟨fun hy t ht => le_trans hy (h.1 ht), fun hy => h.2 fun t ht => hy t ht⟩
    simpa [down] using h1
  rw [e]
  exact isGLB_inter _

variable {L : Type v} [CompleteLattice L]

/-- The map `φ(A) = sup j(A)`. -/
def phi (j : P → L) (A : C P) : L := sSup (j '' A.1)

/-- Step 4: `φ` is an embedding. -/
theorem isEmb_phi {j : P → L} (hj : IsEmb j) : IsEmb (phi j) := by
  intro A B
  constructor
  · intro h
    exact sSup_le_sSup (image_mono h)
  · intro h a ha
    rw [← B.2]
    intro u hu
    have h1 : j a ≤ phi j A := le_sSup ⟨a, ha, rfl⟩
    have h2 : phi j B ≤ j u := by
      refine sSup_le ?_
      rintro _ ⟨b, hb, rfl⟩
      exact (hj b u).1 (hu hb)
    exact (hj a u).2 (h1.trans (h.trans h2))

/-- Step 4: `φ(↓x) = j(x)`, the greatest element of `j(↓x)`. -/
theorem phi_down {j : P → L} (hj : IsEmb j) (x : P) : phi j (down x) = j x := by
  refine IsGreatest.csSup_eq ⟨⟨x, show x ∈ Iic x from le_refl x, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hj y x).1 hy

/-- Step 5: under the hypothesis of (c) `φ` is surjective. -/
theorem phi_surjective {j : P → L} (hj : IsEmb j)
    (hs : ∀ l : L, ∃ T : Set P, IsLUB (j '' T) l) (hi : ∀ l : L, ∃ U : Set P, IsGLB (j '' U) l) :
    Function.Surjective (phi j) := by
  intro l
  obtain ⟨T, hT⟩ := hs l
  obtain ⟨U, hU⟩ := hi l
  have hUA : U ⊆ upperBounds {x : P | j x ≤ l} := fun u hu a ha =>
    (hj a u).2 (le_trans ha (hU.1 ⟨u, hu, rfl⟩))
  have hA : lowerBounds (upperBounds {x : P | j x ≤ l}) = {x : P | j x ≤ l} := by
    refine Subset.antisymm (fun x hx => ?_) (subset_ul _)
    refine hU.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hj x u).1 (hx (hUA hu))
  refine ⟨⟨_, hA⟩, le_antisymm (sSup_le ?_) (hT.2 ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · rintro _ ⟨t, ht, rfl⟩
    exact le_sSup ⟨t, hT.1 ⟨t, ht, rfl⟩, rfl⟩

/-- Step 5: a surjective embedding is an isomorphism. -/
theorem iso_of_surjective {A : Type u} {B : Type v} [PartialOrder A] [PartialOrder B]
    {f : A → B} (hf : IsEmb f) (hs : Function.Surjective f) : ∃ e : A ≃o B, ∀ a, e a = f a := by
  have hi : Function.Injective f := fun a b h =>
    le_antisymm ((hf a b).2 h.le) ((hf b a).2 h.ge)
  exact ⟨⟨Equiv.ofBijective f ⟨hi, hs⟩, fun {a b} => (hf a b).symm⟩, fun _ => rfl⟩

end General

/-! ### Finite sets of numbers with divisibility -/

/-- The numbers in the finite set `S`, ordered by divisibility. -/
def Dv (S : Finset ℕ) : Type := {n : ℕ // n ∈ S}

namespace Dv
variable {S : Finset ℕ}

instance : Fintype (Dv S) := inferInstanceAs (Fintype {n : ℕ // n ∈ S})
instance : DecidableEq (Dv S) := inferInstanceAs (DecidableEq {n : ℕ // n ∈ S})

instance : PartialOrder (Dv S) where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_refl a.1
  le_trans _ _ _ h h' := dvd_trans h h'
  le_antisymm _ _ h h' := Subtype.ext (Nat.dvd_antisymm h h')

instance : DecidableLE (Dv S) := fun a b => inferInstanceAs (Decidable (a.1 ∣ b.1))

theorem le_def (a b : Dv S) : a ≤ b ↔ a.1 ∣ b.1 := Iff.rfl

/-- If `S` consists of the divisors of `n`, then `S` with divisibility is a complete lattice:
it is finite, with `lcm`, `gcd`, the least element `1` and the greatest element `n`. -/
@[implicit_reducible]
noncomputable def completeLattice (n : ℕ) (hS : ∀ d, d ∈ S ↔ d ∣ n) :
    CompleteLattice (Dv S) :=
  letI : Lattice (Dv S) :=
    { (inferInstance : PartialOrder (Dv S)) with
      sup := fun a b => ⟨Nat.lcm a.1 b.1,
        (hS _).2 (Nat.lcm_dvd ((hS _).1 a.2) ((hS _).1 b.2))⟩
      inf := fun a b => ⟨Nat.gcd a.1 b.1,
        (hS _).2 ((Nat.gcd_dvd_left _ _).trans ((hS _).1 a.2))⟩
      le_sup_left := fun a b => Nat.dvd_lcm_left a.1 b.1
      le_sup_right := fun a b => Nat.dvd_lcm_right a.1 b.1
      sup_le := fun _ _ _ h h' => Nat.lcm_dvd h h'
      inf_le_left := fun a b => Nat.gcd_dvd_left a.1 b.1
      inf_le_right := fun a b => Nat.gcd_dvd_right a.1 b.1
      le_inf := fun _ _ _ h h' => Nat.dvd_gcd h h' }
  letI : BoundedOrder (Dv S) :=
    { top := ⟨n, (hS n).2 dvd_rfl⟩
      le_top := fun a => (hS _).1 a.2
      bot := ⟨1, (hS 1).2 (one_dvd n)⟩
      bot_le := fun a => one_dvd a.1 }
  Fintype.toCompleteLattice (Dv S)

end Dv

/-- The four numbers `2, 3, 12, 18` with divisibility. -/
abbrev Four : Type := Dv {2, 3, 12, 18}

/-- The elements of `Four`. -/
def n2 : Four := ⟨2, by decide⟩
@[inherit_doc n2] def n3 : Four := ⟨3, by decide⟩
@[inherit_doc n2] def n12 : Four := ⟨12, by decide⟩
@[inherit_doc n2] def n18 : Four := ⟨18, by decide⟩

/-- A subset of a finite type is a finite set. -/
theorem exists_finset {α : Type u} [Finite α] (A : Set α) : ∃ F : Finset α, (F : Set α) = A :=
  ⟨A.toFinite.toFinset, by simp⟩

/-- For finite sets the condition `F^{ul} = F` can be decided. -/
theorem finset_mem_iff {α : Type u} [PartialOrder α] (F : Finset α) :
    lowerBounds (upperBounds (F : Set α)) = F ↔
      ∀ x, (∀ u, (∀ a ∈ F, a ≤ u) → x ≤ u) → x ∈ F := by
  constructor
  · intro h x hx
    have : x ∈ lowerBounds (upperBounds (F : Set α)) := fun u hu => hx u fun a ha => hu ha
    rw [h] at this
    exact this
  · intro h
    exact Subset.antisymm (fun x hx => h x fun u hu => hx fun a ha => hu a ha) (subset_ul _)

/-- The seven members of `C({2,3,12,18})`. -/
theorem four_members (A : Set Four) : lowerBounds (upperBounds A) = A ↔
    A = ∅ ∨ A = {n2} ∨ A = {n3} ∨ A = {n2, n3} ∨ A = {n2, n3, n12} ∨ A = {n2, n3, n18} ∨
      A = univ := by
  obtain ⟨F, rfl⟩ := exists_finset A
  rw [finset_mem_iff]
  have key : ∀ F : Finset Four, (∀ x, (∀ u, (∀ a ∈ F, a ≤ u) → x ≤ u) → x ∈ F) ↔
      F = ∅ ∨ F = {n2} ∨ F = {n3} ∨ F = {n2, n3} ∨ F = {n2, n3, n12} ∨ F = {n2, n3, n18} ∨
        F = Finset.univ := by decide
  rw [key]
  simp only [← Finset.coe_inj, Finset.coe_empty, Finset.coe_singleton, Finset.coe_insert,
    Finset.coe_univ]

/-- The sets `↓x` in `{2,3,12,18}`. -/
theorem four_down : Iic n2 = {n2} ∧ Iic n3 = {n3} ∧ Iic n12 = {n2, n3, n12} ∧
    Iic n18 = {n2, n3, n18} := by
  have h : (∀ x, x ≤ n2 ↔ x = n2) ∧ (∀ x, x ≤ n3 ↔ x = n3) ∧
      (∀ x, x ≤ n12 ↔ x = n2 ∨ x = n3 ∨ x = n12) ∧
      (∀ x, x ≤ n18 ↔ x = n2 ∨ x = n3 ∨ x = n18) := by decide
  exact ⟨Set.ext h.1, Set.ext h.2.1, Set.ext h.2.2.1, Set.ext h.2.2.2⟩

/-- The members of `C({2,3,12,18})` that are not of the form `↓x`. -/
theorem four_new : {A : C Four | ∀ x, A ≠ down x} =
    {A : C Four | A.1 = ∅ ∨ A.1 = {n2, n3} ∨ A.1 = univ} := by
  have hx : ∀ x : Four, x = n2 ∨ x = n3 ∨ x = n12 ∨ x = n18 := by decide
  have hne : ∀ x : Four, (∅ : Finset Four) ≠ Finset.univ.filter (· ≤ x) ∧
      ({n2, n3} : Finset Four) ≠ Finset.univ.filter (· ≤ x) ∧
      Finset.univ ≠ Finset.univ.filter (· ≤ x) := by decide
  obtain ⟨d2, d3, d12, d18⟩ := four_down
  ext A
  constructor
  · intro h
    have h' : ∀ x, A.1 ≠ Iic x := fun x e => h x (Subtype.ext e)
    rcases (four_members A.1).1 A.2 with e | e | e | e | e | e | e
    · exact Or.inl e
    · exact absurd (e.trans d2.symm) (h' _)
    · exact absurd (e.trans d3.symm) (h' _)
    · exact Or.inr (Or.inl e)
    · exact absurd (e.trans d12.symm) (h' _)
    · exact absurd (e.trans d18.symm) (h' _)
    · exact Or.inr (Or.inr e)
  · intro h x e
    have e' : A.1 = Iic x := congrArg Subtype.val e
    obtain ⟨h0, h1, h2⟩ := hne x
    rcases h with h | h | h <;> rw [h] at e'
    · exact h0 (Finset.coe_injective (by simpa [Set.ext_iff] using e'))
    · exact h1 (Finset.coe_injective (by simpa [Set.ext_iff] using e'))
    · exact h2 (Finset.coe_injective (by simpa [Set.ext_iff] using e'))

/-- Three members are new. -/
theorem four_new_ncard : {A : C Four | ∀ x, A ≠ down x}.ncard = 3 := by
  have h0 := (four_members ∅).2 (by simp)
  have h1 := (four_members {n2, n3}).2 (by simp)
  have h2 := (four_members univ).2 (by simp)
  have e : {A : C Four | ∀ x, A ≠ down x} = {⟨∅, h0⟩, ⟨{n2, n3}, h1⟩, ⟨univ, h2⟩} := by
    rw [four_new]; ext A; simp [Subtype.ext_iff]
  have n : ({n2, n3} : Set Four) ≠ univ := fun h => by
    have : n12 ∈ ({n2, n3} : Set Four) := h ▸ mem_univ _
    revert this
    simp only [mem_insert_iff, mem_singleton_iff]; decide
  rw [e, ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact fun h => (insert_nonempty n2 {n3}).ne_empty (congrArg Subtype.val h).symm
  · exact fun h => (Set.nonempty_of_mem (mem_univ n2)).ne_empty (congrArg Subtype.val h).symm
  · exact fun h => n (congrArg Subtype.val h)

/-- **cat.sides.completion.proof.** Parts (a), (b), (c), and the remark on `{2,3,12,18}`. -/
theorem completion (P : Type u) [PartialOrder P] :
    -- (a) `C(P)` is a complete lattice, with intersections as infima
    ((∀ S : Set (C P), (∃ s, IsLUB S s) ∧ ∃ i, IsGLB S i ∧ i.1 = ⋂ A ∈ S, A.1) ∧
      IsEmb (down : P → C P) ∧ (∀ x : P, (down x).1 = {y | y ≤ x}) ∧
      (∀ (T : Set P) (s : P), IsLUB T s → IsLUB (down '' T) (down s)) ∧
      (∀ (T : Set P) (m : P), IsGLB T m → IsGLB (down '' T) (down m))) ∧
    -- (b)
    (∀ (L : Type v) [CompleteLattice L] (j : P → L), IsEmb j →
      IsEmb (fun A : C P => sSup (j '' A.1)) ∧ ∀ x, sSup (j '' (down x).1) = j x) ∧
    -- (c)
    (∀ (L : Type v) [CompleteLattice L] (j : P → L), IsEmb j →
      (∀ l : L, (∃ T : Set P, IsLUB (j '' T) l) ∧ ∃ U : Set P, IsGLB (j '' U) l) →
      ∃ e : C P ≃o L, ∀ A : C P, e A = sSup (j '' A.1)) ∧
    -- the remark
    ((∀ A : Set Four, lowerBounds (upperBounds A) = A ↔
        A = ∅ ∨ A = {n2} ∨ A = {n3} ∨ A = {n2, n3} ∨ A = {n2, n3, n12} ∨ A = {n2, n3, n18} ∨
          A = univ) ∧
      {A : C Four | ∀ x, A ≠ down x}.ncard = 3 ∧
      ∃ A : C Four, A.1 = {n2, n3} ∧ (∀ x, A ≠ down x) ∧
        down n2 < A ∧ down n3 < A ∧ A < down n12 ∧ A < down n18) := by
  refine ⟨⟨fun S => ⟨exists_isLUB S, _, isGLB_inter S, rfl⟩, isEmb_down, fun _ => rfl,
    fun _ _ => down_isLUB, fun _ _ => down_isGLB⟩,
    fun L _ j hj => ⟨isEmb_phi hj, phi_down hj⟩,
    fun L _ j hj h => iso_of_surjective (isEmb_phi hj)
      (phi_surjective hj (fun l => (h l).1) (fun l => (h l).2)),
    four_members, four_new_ncard, ?_⟩
  have h1 := (four_members {n2, n3}).2 (by simp)
  have hn : ∀ x, (⟨{n2, n3}, h1⟩ : C Four) ≠ down x := by
    have : (⟨{n2, n3}, h1⟩ : C Four) ∈ {A : C Four | ∀ x, A ≠ down x} := by
      rw [four_new]; exact Or.inr (Or.inl rfl)
    exact this
  obtain ⟨d2, d3, d12, d18⟩ := four_down
  refine ⟨⟨{n2, n3}, h1⟩, rfl, hn, lt_of_le_of_ne ?_ (hn _).symm, lt_of_le_of_ne ?_ (hn _).symm,
    lt_of_le_of_ne ?_ (hn _), lt_of_le_of_ne ?_ (hn _)⟩
  · change Iic n2 ⊆ _; rw [d2]; simp
  · change Iic n3 ⊆ _; rw [d3]; simp
  · change _ ⊆ Iic n12; rw [d12]; intro x; simp; tauto
  · change _ ⊆ Iic n18; rw [d18]; intro x; simp; tauto

end Arche.Lessons.Next.N6Sides.Completion
