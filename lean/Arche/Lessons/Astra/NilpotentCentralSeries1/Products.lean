import Mathlib

namespace Arche.Lessons.Astra.NilpotentCentralSeries1.Products
open Subgroup commutatorElement

/-- Mathlib starts at index zero, so this is γ_(i+1). -/
abbrev lower (P : Type*) [Group P] (i : ℕ) := (⊤ : Subgroup P).lowerCentralSeries i

lemma lower_map {P Q : Type*} [Group P] [Group Q] (f : P →* Q) (i : ℕ) {x : P}
    (hx : x ∈ lower P i) : f x ∈ lower Q i := by
  have h : (lower P i).map f ≤ lower Q i := by
    unfold lower
    rw [map_lowerCentralSeries]
    exact lowerCentralSeries_mono i le_top
  exact h ⟨x,hx,rfl⟩

lemma binary {P Q : Type*} [Group P] [Group Q] (i : ℕ) (x : P × Q) :
    x ∈ upperCentralSeries (P × Q) i ↔ x.1 ∈ upperCentralSeries P i ∧
      x.2 ∈ upperCentralSeries Q i := by
  induction i generalizing x with
  | zero => simp [upperCentralSeries_zero,Prod.ext_iff]
  | succ i ih =>
    simp only [mem_upperCentralSeries_succ_iff,ih]
    exact ⟨fun h => ⟨fun y => (h (y,1)).1,fun z => (h (1,z)).2⟩,
      fun h y => ⟨h.1 y.1,h.2 y.2⟩⟩

variable {J : Type*} (G : J → Type*) [∀ j, Group (G j)]

/-- Finite support, with no commutativity assumption on the factors. -/
def restricted : Subgroup (∀ j, G j) where
  carrier := {x | ∃ s : Finset J, ∀ j ∉ s, x j = 1}
  one_mem' := ⟨∅,fun _ _ => rfl⟩
  mul_mem' := by
    classical
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t,fun j hj => ?_⟩
    simp only [Finset.mem_union,not_or] at hj
    simp [hs j hj.1,ht j hj.2]
  inv_mem' := by
    rintro x ⟨s,hs⟩
    exact ⟨s,fun j hj => by simp [hs j hj]⟩

open Classical in
noncomputable def axis (j : J) : G j →* restricted G :=
  (MonoidHom.mulSingle G j).codRestrict (restricted G) (fun x =>
    ⟨{j},fun k hk => by simp [Pi.mulSingle_eq_of_ne (show k ≠ j by simpa using hk)]⟩)

lemma axis_same (j : J) (y : G j) : (axis G j y).val j = y := by
  classical
  change (MonoidHom.mulSingle G j y) j = y
  simp

lemma axis_other (j k : J) (h : k ≠ j) (y : G j) : (axis G j y).val k = 1 := by
  classical
  change (MonoidHom.mulSingle G j y) k = 1
  simp [Pi.mulSingle_eq_of_ne h]

/-- Jointly faithful, individually surjective projections suffice for the upper series. -/
lemma upper {P : Type*} [Group P] (pr : ∀ j, P →* G j)
    (sep : ∀ x, (∀ j, pr j x = 1) → x = 1) (onto : ∀ j, Function.Surjective (pr j))
    (i : ℕ) (x : P) :
    x ∈ upperCentralSeries P i ↔ ∀ j, pr j x ∈ upperCentralSeries (G j) i := by
  induction i generalizing x with
  | zero =>
    simp only [upperCentralSeries_zero,mem_bot]
    exact ⟨by rintro rfl j; exact map_one _,sep x⟩
  | succ i ih =>
    simp only [mem_upperCentralSeries_succ_iff,ih,map_commutatorElement]
    constructor
    · intro h j y
      obtain ⟨z,rfl⟩ := onto j y
      exact h z j
    · exact fun h y j => h j (pr j y)

lemma lower_restricted (i : ℕ) (x : restricted G) :
    x ∈ lower (restricted G) i ↔ ∀ j, x.val j ∈ lower (G j) i := by
  classical
  constructor
  · intro hx j
    exact lower_map ((Pi.evalMonoidHom G j).comp (restricted G).subtype) i hx
  intro h
  obtain ⟨s,hs⟩ := x.property
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = 1 := Subtype.ext (funext fun j => hs j (by simp))
    exact he.symm ▸ (lower _ i).one_mem
  | @insert j s hj ih =>
    let a := axis G j (x.val j)
    have ha : a ∈ lower (restricted G) i := lower_map (axis G j) i (h j)
    have atj : (a⁻¹*x).val j = 1 := by
      change (a.val j)⁻¹ * x.val j = 1
      rw [show a.val j = x.val j from axis_same _ _ _,inv_mul_cancel]
    have off (k : J) (hk : k ≠ j) : (a⁻¹*x).val k = x.val k := by
      change (a.val k)⁻¹ * x.val k = x.val k
      rw [show a.val k = 1 from axis_other _ _ _ hk _, inv_one, one_mul]
    have hb : a⁻¹*x ∈ lower (restricted G) i := by
      apply ih
      · intro k
        by_cases hk : k = j
        · rw [hk,atj]; exact one_mem _
        rw [off k hk]
        exact h k
      · intro k hk
        by_cases e : k = j
        · exact e.symm ▸ atj
        rw [off k e,hs k (by simp [e,hk])]
    simpa using (lower _ i).mul_mem ha hb

lemma binary_lower {P Q : Type*} [Group P] [Group Q] (i : ℕ) :
    lower (P × Q) i = (lower P i).prod (lower Q i) := by
  ext x
  constructor
  · intro hx
    exact ⟨lower_map (MonoidHom.fst P Q) i hx, lower_map (MonoidHom.snd P Q) i hx⟩
  · rintro ⟨hp,hq⟩
    have a := lower_map (MonoidHom.inl P Q) i hp
    have b := lower_map (MonoidHom.inr P Q) i hq
    simpa using (lower _ i).mul_mem a b

theorem certificate (i : ℕ) :
    (∀ (P Q : Type*) [Group P] [Group Q],
      lower (P × Q) i = (lower P i).prod (lower Q i) ∧
      upperCentralSeries (P × Q) i = (upperCentralSeries P i).prod (upperCentralSeries Q i)) ∧
    (∀ x : ∀ j, G j, x ∈ upperCentralSeries (∀ j, G j) i ↔
      ∀ j, x j ∈ upperCentralSeries (G j) i) ∧
    (∀ x : restricted G, x ∈ upperCentralSeries (restricted G) i ↔
      ∀ j, x.val j ∈ upperCentralSeries (G j) i) ∧
    (∀ x : restricted G, x ∈ lower (restricted G) i ↔ ∀ j, x.val j ∈ lower (G j) i) ∧
    lower (∀ j, G j) i ≤ Subgroup.pi Set.univ (fun j => lower (G j) i) := by
  classical
  refine ⟨fun P Q _ _ => ⟨binary_lower i,SetLike.ext fun x => binary i x⟩,
    ?_,?_,lower_restricted G i,?_⟩
  · exact upper G (Pi.evalMonoidHom G) (fun _ h => funext h)
      (fun j y => ⟨(axis G j y).val,axis_same G j y⟩) i
  · exact upper G (fun j => (Pi.evalMonoidHom G j).comp (restricted G).subtype)
      (fun _ h => Subtype.ext (funext h)) (fun j y => ⟨axis G j y,axis_same G j y⟩) i
  · intro x hx
    exact Subgroup.mem_pi.mpr fun j _ => lower_map (Pi.evalMonoidHom G j) i hx

end Arche.Lessons.Astra.NilpotentCentralSeries1.Products
