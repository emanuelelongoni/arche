import Arche.Lessons.Next.N7Chains.Joins
import Arche.Lessons.Next.N7Chains.Powers

namespace Arche.Lessons.Next.N7Chains.Sorting
open Finset

/-! ## Inclusion and exclusion over the coatoms -/

section Coatoms
open Shared Joins OrderDual

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L]
  [LocallyFiniteOrderBot L] [DecidableEq L] [DecidableLE L]

open scoped Classical in
/-- The set `K` of the coatoms. -/
noncomputable def K (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] : Finset L :=
  univ.filter fun c => IsCoatom c

omit [LocallyFiniteOrder L] [LocallyFiniteOrderBot L] in
/-- `K_z` is empty only for the greatest element. -/
lemma above_empty (z : L) : (K L).filter (z ≤ ·) = ∅ ↔ z = ⊤ := by
  classical
  constructor
  · intro h
    by_contra n
    -- a maximal element of the set of all `w` with `z ≤ w < 1`
    obtain ⟨m, hm, max⟩ := (univ.filter fun w : L => z ≤ w ∧ w ≠ ⊤).exists_maximal
      ⟨z, by simpa using n⟩
    have hm' := (mem_filter.mp hm).2
    have : m ∈ (K L).filter (z ≤ ·) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm'.2, fun b hb => ?_⟩, hm'.1⟩
      by_contra nb
      exact hb.not_ge (max (mem_filter.mpr ⟨mem_univ _, hm'.1.trans hb.le, nb⟩) hb.le)
    rw [h] at this
    simp at this
  · rintro rfl
    refine eq_empty_of_forall_notMem fun a ha => ?_
    have h := mem_filter.mp ha
    exact (mem_filter.mp h.1).2.1 (top_le_iff.mp h.2)

omit [LocallyFiniteOrder L] in
/-- Step 1. The value at the top from the totals at the meets of coatoms. -/
lemma top_value (f g : L → ℤ) (hf : ∀ y, f y = ∑ z ∈ Iic y, g z) :
    g ⊤ = ∑ S ∈ (K L).powerset, (-1 : ℤ) ^ #S * f (S.inf id) := by
  have coeff (z : L) : ∑ S ∈ (K L).powerset, (if z ≤ S.inf id then (-1 : ℤ) ^ #S else 0) =
      if z = ⊤ then 1 else 0 := by
    rw [← sum_filter, show (K L).powerset.filter (fun S => z ≤ S.inf id) =
      ((K L).filter (z ≤ ·)).powerset by
        ext S
        simp only [mem_filter, mem_powerset, Finset.le_inf_iff, id, subset_iff]
        exact ⟨fun h s hs => ⟨h.1 hs, h.2 s hs⟩, fun h => ⟨fun s hs => (h hs).1,
          fun s hs => (h hs).2⟩⟩, Matchings.Mobius.parity]
    exact if_congr (above_empty z) rfl rfl
  symm
  calc ∑ S ∈ (K L).powerset, (-1 : ℤ) ^ #S * f (S.inf id)
      = ∑ S ∈ (K L).powerset, ∑ z, g z * (if z ≤ S.inf id then (-1 : ℤ) ^ #S else 0) := by
        refine sum_congr rfl fun S _ => ?_
        rw [hf, mul_sum, show Iic (S.inf id) = univ.filter (· ≤ S.inf id) by ext; simp, sum_filter]
        exact sum_congr rfl fun z _ => by split_ifs <;> ring
    _ = ∑ z, g z * (if z = ⊤ then 1 else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [← mul_sum, coeff]
    _ = g ⊤ := by simp

/-- Step 2: part (b). Collect equal meets and compare with the inversion formula. -/
lemma upper (x : L) : ∑ S ∈ coatomSets x, (-1 : ℤ) ^ #S = mu x ⊤ := by
  classical
  let w (y : L) : ℤ := ∑ S ∈ coatomSets y, (-1 : ℤ) ^ #S
  have collected (f g : L → ℤ) (hf : ∀ y, f y = ∑ z ∈ Iic y, g z) : g ⊤ = ∑ y, w y * f y := by
    rw [top_value f g hf, ← sum_fiberwise (K L).powerset (fun S => S.inf id)]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr ?_ fun S hS => by rw [(mem_filter.mp hS).2.2]
    ext S
    simp [coatomSets, K, subset_iff]
  -- the function that is `1` at `x` and `0` elsewhere, and the `g` it comes from
  let f : L → ℤ := fun y => if y = x then 1 else 0
  let g : L → ℤ := fun y => ∑ z ∈ Iic y, mu z y • f z
  have hf := (invert f g).mpr fun _ => rfl
  have a := collected f g hf
  have b := (invert f g).mp hf ⊤
  rw [a] at b
  simpa [f, w] using b

/-- Step 3: part (a), by reversing the order. -/
lemma lower (x : L) : ∑ S ∈ atomSets x, (-1 : ℤ) ^ #S = mu ⊥ x := by
  classical
  let _ : LocallyFiniteOrderBot Lᵒᵈ :=
    LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)
  rw [← mu_dual ⊥ x]
  exact upper (L := Lᵒᵈ) (toDual x)

end Coatoms

open Shared Joins in
/-- comb.chains.joins.proof-by-sorting. Both parts for every finite lattice, from the formula for
the value at the top. -/
theorem sorting (L : Type*) [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L]
    [LocallyFiniteOrderBot L] [DecidableEq L] [DecidableLE L] :
    (∀ f g : L → ℤ, (∀ y, f y = ∑ z ∈ Iic y, g z) →
      g ⊤ = ∑ S ∈ (K L).powerset, (-1 : ℤ) ^ #S * f (S.inf id)) ∧
    ∀ x : L,
      mu ⊥ x = ∑ S ∈ atomSets x, (-1 : ℤ) ^ #S ∧
      ((∀ S : Finset L, (∀ a ∈ S, IsAtom a) → S.sup id ≠ x) → mu ⊥ x = 0) ∧
      mu x ⊤ = ∑ S ∈ coatomSets x, (-1 : ℤ) ^ #S ∧
      ((∀ S : Finset L, (∀ a ∈ S, IsCoatom a) → S.inf id ≠ x) → mu x ⊤ = 0) := by
  classical
  refine ⟨top_value, fun x => ⟨(lower x).symm, fun h => ?_, (upper x).symm, fun h => ?_⟩⟩
  · rw [← lower, show atomSets x = ∅ from filter_eq_empty_iff.mpr fun S _ c => h S c.1 c.2]
    rfl
  · rw [← upper, show coatomSets x = ∅ from filter_eq_empty_iff.mpr fun S _ c => h S c.1 c.2]
    rfl

/-! ## The group with two elements -/

section Two
open Subgroup Powers commutatorElement

/-- The group with two elements, written multiplicatively: `1` is the `0` of the text. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The other element. -/
def t : C2 := Multiplicative.ofAdd 1

lemma two (x : C2) : x = 1 ∨ x = t := by revert x; decide
lemma t_ne : t ≠ 1 := by decide
lemma card_C2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; decide

/-- Step 1. A list generates unless all its members are trivial. -/
lemma generates {k : ℕ} (h : Fin k → C2) : Subgroup.closure (Set.range h) = ⊤ ↔ h ≠ 1 := by
  constructor
  · rintro e rfl
    have : t ∈ Subgroup.closure (Set.range (1 : Fin k → C2)) := by rw [e]; trivial
    have le : Subgroup.closure (Set.range (1 : Fin k → C2)) ≤ ⊥ := by
      rw [closure_le]; rintro _ ⟨i, rfl⟩; exact mem_bot.mpr rfl
    exact t_ne (mem_bot.mp (le this))
  · intro n
    obtain ⟨i, hi⟩ := Function.ne_iff.mp n
    have hi : h i = t := (two _).resolve_left hi
    rw [eq_top_iff]
    intro x _
    rcases two x with rfl | rfl
    · exact one_mem _
    · exact hi ▸ subset_closure ⟨i, rfl⟩

lemma count (k : ℕ) : Shared.tuples k C2 = 2 ^ k - 1 := by
  classical
  rw [Shared.tuples, Nat.card_congr (Equiv.subtypeEquivRight generates), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, card_C2]

/-- An automorphism fixes `1`, so it fixes the other element. -/
lemma rigid (α : MulAut C2) : α = 1 := by
  ext x
  rcases two x with rfl | rfl
  · simp
  · exact (two (α t)).resolve_left fun h => t_ne (α.injective (h.trans (map_one α).symm))

/-- Step 2. The members of a list generate only the products of its subsets. -/
lemma products {n k : ℕ} (a : Fin k → Fin n → C2) {x : Fin n → C2}
    (hx : x ∈ Subgroup.closure (Set.range a)) : ∃ T : Finset (Fin k), ∏ i ∈ T, a i = x := by
  classical
  have sq (y : Fin n → C2) : y * y = 1 := by
    funext i
    have : ∀ z : C2, z * z = 1 := by decide
    exact this (y i)
  induction hx using Subgroup.closure_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact ⟨{i}, by simp⟩
  | one => exact ⟨∅, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T, rfl⟩ := hx
    obtain ⟨U, rfl⟩ := hy
    refine ⟨symmDiff T U, ?_⟩
    rw [← prod_sdiff (inter_subset_left : T ∩ U ⊆ T), ← prod_sdiff (inter_subset_right : T ∩ U ⊆ U),
      mul_mul_mul_comm, sq, mul_one, sdiff_inter_self_left, sdiff_inter_self_right,
      ← prod_union disjoint_sdiff_sdiff]
    rfl
  | inv x _ hx =>
    obtain ⟨T, rfl⟩ := hx
    exact ⟨T, (inv_eq_of_mul_eq_one_left (sq _)).symm⟩

lemma needed {n k : ℕ} (a : Fin k → Fin n → C2) (h : Subgroup.closure (Set.range a) = ⊤) : n ≤ k := by
  have onto : Function.Surjective fun T : Finset (Fin k) => ∏ i ∈ T, a i := fun x =>
    products a (by rw [h]; trivial)
  have := Nat.card_le_card_of_surjective _ onto
  rw [Nat.card_fun, card_C2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-- The `n` elements with a single nontrivial coordinate, and then trivial elements. -/
def units (n k : ℕ) (i : Fin k) : Fin n → C2 :=
  if h : i.val < n then Pi.mulSingle ⟨i, h⟩ t else 1

lemma enough {n k : ℕ} (h : n ≤ k) : Subgroup.closure (Set.range (units n k)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine pi_mem_of_mulSingle_mem x fun j => ?_
  rcases two (x j) with e | e <;> rw [e]
  · rw [Pi.mulSingle_one]; exact one_mem _
  · exact subset_closure ⟨⟨j, j.isLt.trans_le h⟩, by simp [units]⟩

/-- Step 3. The rows `(1,0,1)` and `(0,1,1)`. -/
def rows : Fin 2 → Fin 3 → C2 := ![![t, 1, t], ![1, t, t]]

/-- The subgroup `H` of the proof of `comb.chains.generate-powers`. -/
def H : Subgroup (Fin 3 → C2) := Subgroup.closure (Set.range rows)

lemma third (x : Fin 3 → C2) : x ∈ H ↔ x 2 = x 0 * x 1 := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x h => obtain ⟨i, rfl⟩ := h; revert i; decide
    | one => rfl
    | mul x y _ _ hx hy => simp only [Pi.mul_apply, hx, hy]; exact mul_mul_mul_comm ..
    | inv x _ hx => simp only [Pi.inv_apply, hx, mul_inv]
  · intro h
    have r (i) : rows i ∈ H := subset_closure ⟨i, rfl⟩
    have e : x = (if x 0 = t then rows 0 else 1) * (if x 1 = t then rows 1 else 1) := by
      revert x; decide
    rw [e]
    refine mul_mem ?_ ?_ <;> split_ifs <;> first | exact r _ | exact one_mem _

lemma card_H : Nat.card H = 4 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight third), Nat.card_eq_fintype_card]
  decide

end Two

open Subgroup Powers commutatorElement in
/-- x.comb.chains.two-letters.solution. The generating lists of `C₂`, the powers with `k`
generators, and the failure of the fourth step for the three columns of the text. -/
theorem twoLetters :
    -- step 1
    (∀ k : ℕ, 1 ≤ k → Shared.tuples k C2 = 2 ^ k - 1 ∧
      (∀ h : Fin k → C2, Subgroup.closure (Set.range h) = ⊤ ↔ h ≠ 1) ∧
      ∀ (α : MulAut C2) (h h' : Lists k C2), (∀ i, α (h.1 i) = h'.1 i) → h = h') ∧
    (∀ α : MulAut C2, α = 1) ∧
    -- step 2
    (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      (∃ a : Fin k → Fin n → C2, Subgroup.closure (Set.range a) = ⊤) ↔ n ≤ k) ∧
    -- step 3: the columns
    (column rows 0 = ![t, 1] ∧ column rows 1 = ![1, t] ∧ column rows 2 = ![t, t]) ∧
    (∀ i, Subgroup.closure (Set.range (column rows i)) = ⊤) ∧
    (∀ i j, i ≠ j → ∀ α : MulAut C2, ¬ ∀ s, α (column rows i s) = column rows j s) ∧
    -- the rows
    (∀ x, x ∈ H ↔ x 2 = x 0 * x 1) ∧ Nat.card H = 4 ∧ H ≠ ⊤ ∧
    (∀ x ∈ H, x 0 = 1 → x 1 = 1 → x 2 = 1) ∧
    -- `p₃(M₁) = C₂` still holds, `p₃(M₂) = C₂` does not, and all commutators are trivial
    (M H 1).map (p H 2) = ⊤ ∧ (M H 2).map (p H 2) = ⊥ ∧ (M H 2).map (p H 2) ≠ ⊤ ∧
    ∀ x y : Fin 3 → C2, ⁅x, y⁆ = 1 := by
  have last : ∀ x ∈ H, x 0 = 1 → x 1 = 1 → x 2 = 1 := fun x hx a b => by
    rw [(third x).mp hx, a, b, one_mul]
  have bot : (M H 2).map (p H 2) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨h, hh, rfl⟩
    have := (mem_M H).mp hh
    exact mem_bot.mpr (last h h.2 (this 0 (by decide)) (this 1 (by decide)))
  have nt : (⊥ : Subgroup C2) ≠ ⊤ := fun e => t_ne (mem_bot.mp (by rw [e]; trivial))
  refine ⟨fun k _ => ⟨count k, generates, fun α h h' e => Subtype.ext (funext fun i => ?_)⟩, rigid,
    fun k _ n => ⟨fun ⟨a, h⟩ => needed a h, fun h => ⟨_, enough h⟩⟩, by decide, fun i => ?_,
    fun i j ne α e => ?_, third, card_H, fun e => ?_, last, ?_, bot, bot ▸ nt, fun x y => ?_⟩
  · rw [← e i, rigid α]; rfl
  · rw [generates]; revert i; decide
  · rw [rigid α] at e
    revert i j; decide
  · have : (![1, 1, t] : Fin 3 → C2) ∈ H := by rw [e]; trivial
    exact t_ne (last _ this rfl rfl)
  · rw [eq_top_iff]
    intro x _
    refine ⟨⟨![1, x, x], (third _).mpr (one_mul x).symm⟩, (mem_M H).mpr fun j hj => ?_, rfl⟩
    rw [show j = 0 from Fin.ext (by simpa using hj)]; rfl
  · exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y)

end Arche.Lessons.Next.N7Chains.Sorting
