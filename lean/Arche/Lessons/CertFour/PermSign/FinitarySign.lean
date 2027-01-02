import Arche.Lessons.CertFour.PermSign.SignOnFiniteSet

set_option autoImplicit false

/-! `grp.permutations.finitary-sign`: the sign of a permutation that moves finitely many points. -/

namespace Arche.Lessons.CertFour.PermSign.FinitarySign

open Equiv Equiv.Perm Shared ParityReduces
open scoped Classical

variable {X : Type*}

/-- The support: the points that `σ` moves. -/
def supp (σ : Perm X) : Set X := {x | σ x ≠ x}

/-! ### Part 1: subgroups -/

lemma supp_mul (σ τ : Perm X) : supp (σ * τ) ⊆ supp σ ∪ supp τ := by
  intro x hx
  by_contra h
  simp only [supp, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (by rw [Perm.mul_apply, h.2, h.1])

lemma supp_inv (σ : Perm X) : supp σ⁻¹ = supp σ := by
  ext x
  change σ⁻¹ x ≠ x ↔ σ x ≠ x
  rw [Ne, inv_eq_iff_eq, eq_comm]

lemma supp_one : supp (1 : Perm X) = ∅ := by ext x; simp [supp]

/-- `FSym(X)`, the permutations with finite support. -/
def FSym (X : Type*) : Subgroup (Perm X) where
  carrier := {σ | (supp σ).Finite}
  one_mem' := by change (supp 1).Finite; rw [supp_one]; exact Set.finite_empty
  mul_mem' {σ τ} hσ hτ := (Set.Finite.union hσ hτ).subset (supp_mul σ τ)
  inv_mem' {σ} hσ := by change (supp σ⁻¹).Finite; rw [supp_inv]; exact hσ

/-- `Sym_Y`, the permutations of `X` that fix every point outside `Y`. -/
def SymOn (Y : Set X) : Subgroup (Perm X) where
  carrier := {σ | supp σ ⊆ Y}
  one_mem' := by change supp 1 ⊆ Y; rw [supp_one]; exact Set.empty_subset _
  mul_mem' {σ τ} hσ hτ := (supp_mul σ τ).trans (Set.union_subset hσ hτ)
  inv_mem' {σ} hσ := by change supp σ⁻¹ ⊆ Y; rw [supp_inv]; exact hσ

lemma mem_SymOn {Y : Set X} {σ : Perm X} : σ ∈ SymOn Y ↔ supp σ ⊆ Y := Iff.rfl

lemma mem_FSym {σ : Perm X} : σ ∈ FSym X ↔ (supp σ).Finite := Iff.rfl

lemma SymOn_le {Y : Set X} (hY : Y.Finite) : SymOn Y ≤ FSym X := fun _ h => hY.subset h

/-! ### Part 2: restriction -/

/-- `σ` maps `Y` into `Y`: a point sent outside `Y` would have the same image as that point. -/
lemma maps_into {Y : Set X} {σ : Perm X} (h : σ ∈ SymOn Y) {y : X} (hy : y ∈ Y) : σ y ∈ Y := by
  by_contra out
  have fix : σ (σ y) = σ y := by
    by_contra moved
    exact out (h moved)
  exact out (by rw [σ.injective fix]; exact hy)

/-- Restriction to `Y`, with inverse the extension by the identity. -/
noncomputable def restrict (Y : Set X) : SymOn Y ≃* Perm Y where
  toFun σ :=
    { toFun := fun y => ⟨σ.val y, maps_into σ.property y.property⟩
      invFun := fun y => ⟨σ.val⁻¹ y, maps_into ((SymOn Y).inv_mem σ.property) y.property⟩
      left_inv := fun y => Subtype.ext (σ.val.symm_apply_apply y.val)
      right_inv := fun y => Subtype.ext (σ.val.apply_symm_apply y.val) }
  invFun π := ⟨ofSubtype π, fun x hx => by
    by_contra h
    exact hx (ofSubtype_apply_of_not_mem π h)⟩
  left_inv σ := by
    apply Subtype.ext
    ext1 x
    by_cases h : x ∈ Y
    · exact ofSubtype_apply_of_mem _ h
    · refine (ofSubtype_apply_of_not_mem _ h).trans ?_
      by_contra moved
      exact h (σ.property (Ne.symm moved))
  right_inv π := by
    ext y
    exact ofSubtype_apply_coe π y
  map_mul' σ τ := rfl

lemma restrict_apply (Y : Set X) (σ : SymOn Y) (y : Y) : (restrict Y σ y : X) = σ.val y := rfl

/-- Two points of `Y` lie on one cycle of the restriction exactly if they do for `σ`. -/
lemma same_restrict {Y : Set X} (σ : SymOn Y) (x y : Y) :
    (restrict Y σ).SameCycle x y ↔ σ.val.SameCycle x y := by
  refine exists_congr fun i => ?_
  rw [← map_zpow, ← Subtype.coe_inj, restrict_apply]
  rfl

/-! ### Part 3: the sign does not depend on the finite set -/

/-- The sign of the restriction to `Y`. -/
noncomputable def sgnOn (Y : Set X) (σ : Perm X) (h : supp σ ⊆ Y) : ℤˣ := sgn (restrict Y ⟨σ, h⟩)

/-- A new point is a fixed point, so it is one more cycle. -/
lemma cycles_insert {Y : Set X} (hY : Y.Finite) {p : X} (hp : p ∉ Y) {σ : Perm X}
    (h : supp σ ⊆ Y) (h' : supp σ ⊆ insert p Y) :
    cycles (restrict (insert p Y) ⟨σ, h'⟩) = cycles (restrict Y ⟨σ, h⟩) + 1 := by
  have fixed : σ p = p := by
    by_contra moved
    exact hp (h moved)
  have : Finite Y := hY
  let inc : Y → (insert p Y : Set X) := fun y => ⟨y.val, Set.mem_insert_of_mem _ y.property⟩
  let f : Option (Cyc (restrict Y ⟨σ, h⟩)) → Cyc (restrict (insert p Y) ⟨σ, h'⟩) := fun o =>
    o.elim (Quotient.mk _ ⟨p, Set.mem_insert _ _⟩) (Quotient.map inc fun x y k =>
      (same_restrict ⟨σ, h'⟩ (inc x) (inc y)).mpr ((same_restrict ⟨σ, h⟩ x y).mp k))
  have alone : ∀ y : Y, ¬ (restrict (insert p Y) ⟨σ, h'⟩).SameCycle ⟨p, Set.mem_insert _ _⟩ (inc y) := by
    intro y k
    obtain ⟨i, hi⟩ := (same_restrict _ _ _).mp k
    have : p = y.val := (zpow_apply_eq_self_of_apply_eq_self fixed i).symm.trans hi
    exact hp (this ▸ y.property)
  have bij : Function.Bijective f := by
    constructor
    · rintro (_ | ⟨⟨x⟩⟩) (_ | ⟨⟨y⟩⟩) e
      · rfl
      · exact absurd (mk_eq.mp e) (alone y)
      · exact absurd (mk_eq.mp e.symm) (alone x)
      · have k := (same_restrict ⟨σ, h'⟩ (inc x) (inc y)).mp (mk_eq.mp e)
        exact congrArg some (mk_eq.mpr ((same_restrict ⟨σ, h⟩ x y).mpr k))
    · rintro ⟨⟨x, hx⟩⟩
      rcases hx with rfl | hx
      · exact ⟨none, rfl⟩
      · exact ⟨some (Quotient.mk _ ⟨x, hx⟩), rfl⟩
  rw [cycles, ← Nat.card_congr (Equiv.ofBijective f bij), Finite.card_option]
  rfl

/-- Adding one point does not change the sign, by `sgn = (-1)^(N - c)`. -/
lemma sgnOn_insert {Y : Set X} (hY : Y.Finite) {p : X} (hp : p ∉ Y) {σ : Perm X}
    (h : supp σ ⊆ Y) (h' : supp σ ⊆ insert p Y) : sgnOn (insert p Y) σ h' = sgnOn Y σ h := by
  have : Fintype Y := hY.fintype
  have : Fintype (insert p Y : Set X) := (hY.insert p).fintype
  have points : Fintype.card (insert p Y : Set X) = Fintype.card Y + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hp hY]
  rw [sgnOn, sgnOn, ((SignOnFiniteSet.byNumbering _).2.2.2.2.2 _).1,
    ((SignOnFiniteSet.byNumbering _).2.2.2.2.2 _).1, cycles_insert hY hp h h', points,
    Nat.add_sub_add_right]

/-- Add the points of a finite set one at a time. -/
lemma sgnOn_union {Y : Set X} (hY : Y.Finite) {σ : Perm X} (h : supp σ ⊆ Y) {Z : Set X}
    (hZ : Z.Finite) : ∀ h' : supp σ ⊆ Z ∪ Y, sgnOn (Z ∪ Y) σ h' = sgnOn Y σ h := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => intro h'; congr 1; exact Set.empty_union Y
  | @insert p Z _ hZ ih =>
    intro h'
    have old : supp σ ⊆ Z ∪ Y := h.trans Set.subset_union_right
    by_cases hp : p ∈ Z ∪ Y
    · rw [← ih old]
      congr 1
      rw [Set.insert_union, Set.insert_eq_of_mem hp]
    · rw [← ih old, ← sgnOn_insert (hZ.union hY) hp old (old.trans (Set.subset_insert _ _))]
      congr 1
      exact Set.insert_union

/-- Any two finite sets are compared through their union. -/
lemma sgnOn_eq {Y Y' : Set X} (hY : Y.Finite) (hY' : Y'.Finite) {σ : Perm X} (h : supp σ ⊆ Y)
    (h' : supp σ ⊆ Y') : sgnOn Y σ h = sgnOn Y' σ h' := by
  rw [← sgnOn_union hY h hY' (h.trans Set.subset_union_right),
    ← sgnOn_union hY' h' hY (h.trans Set.subset_union_left)]
  congr 1
  exact Set.union_comm _ _

/-! ### Part 4: the sign on `FSym(X)` -/

/-- The common value of the signs on the finite sets that contain the support. -/
noncomputable def finSgn (σ : FSym X) : ℤˣ := sgnOn (supp σ.val) σ.val subset_rfl

lemma finSgn_eq (σ : FSym X) {Y : Set X} (hY : Y.Finite) (h : supp σ.val ⊆ Y) :
    finSgn σ = sgnOn Y σ.val h := sgnOn_eq σ.property hY _ _

/-- All three signs are computed on one finite set that contains both supports. -/
lemma finSgn_mul (σ τ : FSym X) : finSgn (σ * τ) = finSgn σ * finSgn τ := by
  have fin : (supp σ.val ∪ supp τ.val).Finite := Set.Finite.union σ.property τ.property
  have : Fintype (supp σ.val ∪ supp τ.val : Set X) := fin.fintype
  rw [finSgn_eq (σ * τ) fin (supp_mul _ _), finSgn_eq σ fin Set.subset_union_left,
    finSgn_eq τ fin Set.subset_union_right, sgnOn, sgnOn, sgnOn, ← sgn_mul part_two_known,
    ← map_mul]
  rfl

/-- The sign as a homomorphism. -/
noncomputable def finSgnHom (X : Type*) : FSym X →* ℤˣ := MonoidHom.mk' finSgn finSgn_mul

lemma formPerm_supp (l : List X) : supp l.formPerm ⊆ {x | x ∈ l} := fun _ hx =>
  List.mem_of_formPerm_apply_ne hx

lemma formPerm_mem (l : List X) : l.formPerm ∈ FSym X :=
  (List.finite_toSet l).subset (formPerm_supp l)

/-- On the set of its entries, a cycle is one cycle: `N = k`, `c = 1`. -/
lemma finSgn_cycle (l : List X) (ne : l ≠ []) (nd : l.Nodup) :
    finSgn ⟨l.formPerm, formPerm_mem l⟩ = (-1) ^ (l.length - 1) := by
  have fin : {x | x ∈ l}.Finite := List.finite_toSet l
  have : Fintype {x | x ∈ l} := fin.fintype
  rw [finSgn_eq _ fin (formPerm_supp l), sgnOn, ((SignOnFiniteSet.byNumbering _).2.2.2.2.2 _).1]
  have points : Fintype.card {x | x ∈ l} = l.length := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← List.coe_toFinset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup nd]
  have one : cycles (restrict {x | x ∈ l} ⟨l.formPerm, formPerm_supp l⟩) = 1 := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l ne
    rw [cycles, Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨Quotient.mk _ ⟨a, ha⟩⟩⟩
    rintro ⟨x⟩ ⟨y⟩
    refine mk_eq.mpr ((same_restrict _ _ _).mpr ?_)
    obtain ⟨i, hi, ex⟩ := List.getElem_of_mem x.property
    obtain ⟨j, hj, ey⟩ := List.getElem_of_mem y.property
    have start : ∀ (k : ℕ) (hk : k < l.length),
        l.formPerm.SameCycle (l[0]'(List.length_pos_iff.mpr ne)) l[k] := by
      intro k hk
      refine ⟨k, ?_⟩
      rw [zpow_natCast, List.formPerm_pow_apply_getElem l nd]
      simp [Nat.mod_eq_of_lt hk]
    change l.formPerm.SameCycle x.val y.val
    rw [← ex, ← ey]
    exact (start i hi).symm.trans (start j hj)
  rw [points, one]

/-! ### The proposition -/

/-- Source: grp.permutations.finitary-sign.proof-enlarge-the-finite-set. Parts 1 to 5 and the last
sentence. -/
theorem finitarySign (X : Type*) :
    -- 1. subgroups
    ((FSym X : Set (Perm X)) = {σ | {x | σ x ≠ x}.Finite} ∧
      (∀ Y : Set X, (SymOn Y : Set (Perm X)) = {σ | {x | σ x ≠ x} ⊆ Y}) ∧
      ∀ Y : Set X, Y.Finite → SymOn Y ≤ FSym X) ∧
    -- 2. restriction
    (∀ Y : Set X, (∀ σ ∈ SymOn Y, σ '' Y = Y) ∧
      ∀ (σ : SymOn Y) (y : Y), (restrict Y σ y : X) = σ.val y) ∧
    -- 3. the sign does not depend on the finite set
    (∀ (σ : Perm X) (Y Y' : Set X), Y.Finite → Y'.Finite → ∀ (h : σ ∈ SymOn Y) (h' : σ ∈ SymOn Y'),
      sgn (restrict Y ⟨σ, h⟩) = sgn (restrict Y' ⟨σ, h'⟩)) ∧
    -- 4. the common value is a homomorphism, with the known values on cycles
    ∃ s : FSym X →* ℤˣ,
      (∀ (σ : FSym X) (Y : Set X), Y.Finite → ∀ h : σ.val ∈ SymOn Y,
        s σ = sgn (restrict Y ⟨σ.val, h⟩)) ∧
      (∀ (σ : FSym X) (l : List X), l ≠ [] → l.Nodup → σ.val = l.formPerm →
        s σ = (-1) ^ (l.length - 1)) ∧
      (∀ (σ : FSym X) (a b : X), a ≠ b → σ.val = swap a b → s σ = -1) ∧
      (∀ (σ : FSym X) (a b c : X), [a, b, c].Nodup → σ.val = [a, b, c].formPerm → s σ = 1) ∧
      -- 5. finite pieces
      (∀ (Y : Set X) (hY : Y.Finite) (m : ℕ) (β : Y ≃ Fin m), ∃ e : SymOn Y ≃* Perm (Fin m),
        (∀ σ, e σ = (β.symm.trans (restrict Y σ)).trans β) ∧
        (∀ σ, sgn (e σ) = s ⟨σ.val, SymOn_le hY σ.property⟩) ∧
        e '' {σ | s ⟨σ.val, SymOn_le hY σ.property⟩ = 1} = (alternatingGroup (Fin m) : Set _)) ∧
      -- if `X` is finite, this is the sign on `X`
      (Finite X → ∀ σ : FSym X, s σ = sgn σ.val) := by
  have cycle : ∀ (σ : FSym X) (l : List X), l ≠ [] → l.Nodup → σ.val = l.formPerm →
      finSgnHom X σ = (-1) ^ (l.length - 1) := by
    rintro ⟨σ, hσ⟩ l ne nd rfl
    exact finSgn_cycle l ne nd
  refine ⟨⟨rfl, fun Y => rfl, fun Y hY => SymOn_le hY⟩, fun Y => ⟨fun σ h => ?_, fun σ y => rfl⟩,
    fun σ Y Y' hY hY' h h' => sgnOn_eq hY hY' h h', finSgnHom X,
    fun σ Y hY h => finSgn_eq σ hY h, cycle, ?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun y hy => maps_into h hy) fun y hy => ?_
    exact ⟨σ⁻¹ y, maps_into ((SymOn Y).inv_mem h) hy, σ.apply_symm_apply y⟩
  · intro σ a b ab e
    simpa using cycle σ [a, b] (by simp) (by simpa using ab) (by rw [e, List.formPerm_pair])
  · intro σ a b c nd e
    simpa using cycle σ [a, b, c] (by simp) nd e
  · intro Y hY m β
    have : Fintype Y := hY.fintype
    let e : SymOn Y ≃* Perm (Fin m) := (restrict Y).trans (SymmetricGroup.Φ β)
    have sign_kept : ∀ σ, sgn (e σ) = finSgnHom X ⟨σ.val, SymOn_le hY σ.property⟩ := by
      intro σ
      refine Eq.trans ?_ (finSgn_eq ⟨σ.val, SymOn_le hY σ.property⟩ hY σ.property).symm
      exact ((SignOnFiniteSet.byNumbering Y).2.2.2.1 m β (restrict Y σ)).symm
    refine ⟨e, fun σ => rfl, sign_kept, ?_⟩
    ext ρ
    rw [SetLike.mem_coe, mem_alternatingGroup, ← sgn_eq_sign]
    constructor
    · rintro ⟨σ, h, rfl⟩
      exact (sign_kept σ).trans h
    · intro h
      refine ⟨e.symm ρ, ?_, e.apply_symm_apply ρ⟩
      refine (sign_kept _).symm.trans ?_
      rw [e.apply_symm_apply, h]
  · intro fin σ
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (Set.univ : Set X) := Fintype.ofFinite _
    have all : supp σ.val ⊆ Set.univ := Set.subset_univ _
    refine (finSgn_eq σ Set.finite_univ all).trans ?_
    -- rename the points of `Set.univ`
    let u : X ≃ (Set.univ : Set X) := (Equiv.Set.univ X).symm
    have num := (SignOnFiniteSet.byNumbering X).2.2.2.1 _ (Fintype.equivFin X) σ.val
    have num' := (SignOnFiniteSet.byNumbering (Set.univ : Set X)).2.2.2.1 _
      (u.symm.trans (Fintype.equivFin X)) (restrict Set.univ ⟨σ.val, all⟩)
    rw [sgnOn, num, num']
    rfl

end Arche.Lessons.CertFour.PermSign.FinitarySign
