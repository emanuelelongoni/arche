import Arche.Lessons.Category.EqualiserExamples
import Arche.Lessons.Category.FunctionCategories
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
Every subgroup is the set where two homomorphisms agree: cat.match.subgroup.proof.
In Lean `f ≫ g` is the prose `g ∘ f`, and an equaliser is `Universal.Equaliser`, the textbook
condition "exactly one factor". The set `X` of the cosets of `K` and one further point is
`Option (H ⧸ K)`; the further point `∞` is `none`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.Subgroups

open CategoryTheory Arche.Lessons.Category
open Universal (Equaliser)

universe u

section Cosets

variable {H : Type u} [Group H] (K : Subgroup H)

/-- The cosets of `K` and one further point. -/
abbrev Points : Type u := Option (H ⧸ K)

/-- The point `K` of `X`. -/
def base : Points K := some ((1 : H) : H ⧸ K)

/-- Step 1. `λ(y)` sends `xK` to `yxK` and fixes `∞`. -/
def lam : H →* Equiv.Perm (Points K) where
  toFun y := Equiv.optionCongr (MulAction.toPerm y)
  map_one' := by
    ext p : 1
    cases p with
    | none => rfl
    | some c => exact congrArg some (one_smul H c)
  map_mul' y z := by
    ext p : 1
    cases p with
    | none => rfl
    | some c => exact congrArg some (mul_smul y z c)

theorem lam_coset (y x : H) :
    lam K y (some (x : H ⧸ K)) = some ((y * x : H) : H ⧸ K) := rfl

theorem lam_infinity (y : H) : lam K y none = none := rfl

open Classical in
/-- Step 1. `τ` exchanges the points `K` and `∞` and fixes the others. -/
noncomputable def tau : Equiv.Perm (Points K) := Equiv.swap (base K) none

open Classical in
theorem tau_base : tau K (base K) = none := Equiv.swap_apply_left _ _

open Classical in
theorem tau_infinity : tau K none = base K := Equiv.swap_apply_right _ _

open Classical in
theorem tau_other {p : Points K} (h : p ≠ base K) (h' : p ≠ none) : tau K p = p :=
  Equiv.swap_apply_of_ne_of_ne h h'

open Classical in
theorem tau_inv : (tau K)⁻¹ = tau K := Equiv.swap_inv _ _

/-- Step 1. `μ(y) = τ λ(y) τ⁻¹`. -/
noncomputable def mu : H →* Equiv.Perm (Points K) where
  toFun y := tau K * lam K y * (tau K)⁻¹
  map_one' := by rw [map_one, mul_one, mul_inv_cancel]
  map_mul' y z := by rw [map_mul]; group

theorem mu_apply (y : H) : mu K y = tau K * lam K y * (tau K)⁻¹ := rfl

/-- `λ(y)` sends the point `K` to `yK`, and this is `K` only for `y ∈ K`. -/
theorem lam_base (y : H) : lam K y (base K) = base K ↔ y ∈ K := by
  have value : lam K y (base K) = some (y : H ⧸ K) := by
    rw [base, lam_coset, mul_one]
  rw [value, base, Option.some_inj, eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- Step 2, `y ∈ K`. Then `λ(y)` fixes `K` and `∞`, so it commutes with `τ`. -/
theorem agree_of_mem {y : H} (hy : y ∈ K) : lam K y = mu K y := by
  have fixes : lam K y (base K) = base K := (lam_base K y).2 hy
  have commutes : tau K * lam K y = lam K y * tau K := by
    ext p : 1
    change tau K (lam K y p) = lam K y (tau K p)
    by_cases h : p = base K
    · rw [h, fixes, tau_base, lam_infinity]
    by_cases h' : p = none
    · rw [h', lam_infinity, tau_infinity, fixes]
    rw [tau_other K h h']
    -- The image is neither `K` nor `∞`, because `λ(y)` is injective.
    exact tau_other K (fun e => h ((lam K y).injective (e.trans fixes.symm)))
      fun e => h' ((lam K y).injective (e.trans (lam_infinity K y).symm))
  rw [mu_apply, commutes, mul_inv_cancel_right]

/-- Step 2. `μ(y)` sends the point `K` first to `∞`, then to `∞`, then to `K`. -/
theorem mu_base (y : H) : mu K y (base K) = base K := by
  rw [mu_apply, tau_inv]
  change tau K (lam K y (tau K (base K))) = base K
  rw [tau_base, lam_infinity, tau_infinity]

/-- Step 2. `λ(y) = μ(y)` if and only if `y ∈ K`. -/
theorem agree_iff (y : H) : y ∈ K ↔ lam K y = mu K y := by
  refine ⟨agree_of_mem K, fun same => ?_⟩
  by_contra hy
  have moved : lam K y (base K) ≠ base K := fun h => hy ((lam_base K y).1 h)
  exact moved (by rw [same, mu_base])

end Cosets

/-! ### Step 3 -/

/-- cat.equaliser-examples.monoids for a subgroup that is given in another way: the inclusion of the
subgroup where `f` and `g` agree is an equaliser. -/
theorem inclusionEqualiser {H L : Type u} [Group H] [Group L] (K : Subgroup H) (f g : H →* L)
    (agree : ∀ y, y ∈ K ↔ f y = g y) :
    Equaliser (GrpCat.ofHom K.subtype) (GrpCat.ofHom f) (GrpCat.ofHom g) := by
  have same : K = EqualiserExamples.agreeGroup f g := Subgroup.ext agree
  subst same
  exact EqualiserExamples.groupEqualiser (GrpCat.ofHom f) (GrpCat.ofHom g)

/-- An equaliser after an isomorphism is an equaliser of the same pair. -/
theorem afterIso {C : Type*} [Category C] {E E' X Y : C} {e : E ⟶ X} {f g : X ⟶ Y}
    (h : Equaliser e f g) (i : E' ≅ E) : Equaliser (i.hom ≫ e) f g where
  fork := by rw [Category.assoc, h.fork, Category.assoc]
  mediate S k hk := by
    obtain ⟨u, hu, only⟩ := h.mediate S k hk
    refine ⟨u ≫ i.inv, ?_, fun v hv => ?_⟩
    · change (u ≫ i.inv) ≫ i.hom ≫ e = k
      rw [Category.assoc, i.inv_hom_id_assoc, hu]
    · rw [← only (v ≫ i.hom) ((Category.assoc _ _ _).trans hv), Category.assoc, i.hom_inv_id,
        Category.comp_id]

/-- Step 3. An equaliser is monic, so it is injective. -/
theorem injective_of_equaliser {G H L : GrpCat.{u}} {j : G ⟶ H} {f g : H ⟶ L}
    (h : Equaliser j f g) : Function.Injective j :=
  (FunctionCategories.monicAllGroups j).1 ⟨fun a b same => Equalisers.monic h a b same⟩

/-- Step 3. An injective `j` is the isomorphism to its image `K`, followed by the inclusion. -/
theorem equaliser_of_injective {G H : GrpCat.{u}} (j : G ⟶ H) (hj : Function.Injective j) :
    ∃ (L : GrpCat.{u}) (f g : H ⟶ L), Equaliser j f g := by
  let K : Subgroup H := j.hom.range
  let i : G ≅ GrpCat.of K := (MonoidHom.ofInjective (f := j.hom) hj).toGrpIso
  have factor : i.hom ≫ GrpCat.ofHom K.subtype = j := rfl
  refine ⟨GrpCat.of (Equiv.Perm (Points K)), GrpCat.ofHom (lam K), GrpCat.ofHom (mu K), ?_⟩
  rw [← factor]
  exact afterIso (inclusionEqualiser K (lam K) (mu K) (agree_iff K)) i

/-! ### The remark: the subgroup `{e, (1 2)}` of `S₃`

The digits `1, 2, 3, 4` are `0, 1, 2, 3` in Lean. -/

section Three

/-- `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The subgroup `{e, (1 2)}`. -/
def two : Subgroup S3 where
  carrier := {y | y = 1 ∨ y = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (Equiv.swap_mul_self _ _)
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Equiv.swap_inv _ _)

theorem mem_two (y : S3) : y ∈ two ↔ y = 1 ∨ y = Equiv.swap 0 1 := Iff.rfl

theorem mem_two_iff (y : S3) : y ∈ two ↔ y 2 = 2 := by
  rw [mem_two]
  revert y
  decide

/-- `S₃` permutes `1, 2, 3` and leaves `4` alone. -/
def lam3 : S3 →* Equiv.Perm (Fin 4) where
  toFun y := finSuccEquivLast.symm.permCongr (Equiv.optionCongr y)
  map_one' := by decide
  map_mul' := by decide

/-- `3` and `4` in exchanged parts: `(3 4) λ(y) (3 4)`. -/
def mu3 : S3 →* Equiv.Perm (Fin 4) where
  toFun y := Equiv.swap 2 3 * lam3 y * Equiv.swap 2 3
  map_one' := by decide
  map_mul' := by decide

theorem lam3_values (y : S3) : (∀ i : Fin 3, lam3 y i.castSucc = (y i).castSucc) ∧
    lam3 y 3 = 3 := by
  revert y
  decide

/-- A coset `xK` is known from the number `x(3)`. -/
theorem sameCoset (x y : S3) : (x : S3 ⧸ two) = y ↔ x 2 = y 2 := by
  rw [QuotientGroup.eq, mem_two_iff, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, eq_comm]

/-- The coset `xK` is called `x(3)`. -/
noncomputable def cosetName : S3 ⧸ two ≃ Fin 3 :=
  Equiv.ofBijective (Quotient.lift (fun x : S3 => x 2) fun x y h =>
    (sameCoset x y).1 (Quotient.sound h)) (by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      exact (sameCoset x y).2 h
    · intro i
      exact ⟨((Equiv.swap 2 i : S3) : S3 ⧸ two), Equiv.swap_apply_left _ _⟩)

theorem cosetName_mk (x : S3) : cosetName (x : S3 ⧸ two) = x 2 := rfl

/-- The further point is called `4`. -/
noncomputable def name : Points two ≃ Fin 4 :=
  (Equiv.optionCongr cosetName).trans finSuccEquivLast.symm

theorem name_coset (x : S3) : name (some (x : S3 ⧸ two)) = (x 2).castSucc :=
  finSuccEquivLast_symm_some _

theorem name_infinity : name none = 3 := finSuccEquivLast_symm_none

/-- With these names `λ` is the action on `1, 2, 3`. -/
theorem name_lam (y : S3) (p : Points two) : name (lam two y p) = lam3 y (name p) := by
  match p with
  | none => rw [lam_infinity, name_infinity, (lam3_values y).2]
  | some c =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rw [lam_coset, name_coset, name_coset, (lam3_values y).1]
    rfl

theorem name_tau (p : Points two) : name (tau two p) = Equiv.swap 2 3 (name p) := by
  have base3 : name (base two) = 2 := name_coset 1
  by_cases h : p = base two
  · rw [h, tau_base, name_infinity, base3, Equiv.swap_apply_left]
  by_cases h' : p = none
  · rw [h', tau_infinity, name_infinity, base3, Equiv.swap_apply_right]
  rw [tau_other two h h', Equiv.swap_apply_of_ne_of_ne
    (fun e => h (name.injective (e.trans base3.symm)))
    (fun e => h' (name.injective (e.trans name_infinity.symm)))]

/-- With these names `μ` is `(3 4) λ (3 4)`. -/
theorem name_mu (y : S3) (p : Points two) : name (mu two y p) = mu3 y (name p) := by
  rw [mu_apply, tau_inv]
  change name (tau two (lam two y (tau two p))) = Equiv.swap 2 3 (lam3 y (Equiv.swap 2 3 (name p)))
  rw [name_tau, name_lam, name_tau]

/-- The two agree exactly at `e` and `(1 2)`, by step 2 and the names. -/
theorem agree3 (y : S3) : y ∈ two ↔ lam3 y = mu3 y := by
  rw [agree_iff two y]
  constructor
  · intro same
    ext p : 1
    rw [← name.apply_symm_apply p, ← name_lam, ← name_mu, same]
  · intro same
    ext p : 1
    exact name.injective (by rw [name_lam, name_mu, same])

end Three

/-- cat.match.subgroup.proof, parts (a), (b), (c) and the remark. -/
theorem subgroup :
    -- (a) Every subgroup is the set where two homomorphisms agree.
    (∀ (H : Type u) [Group H] (K : Subgroup H), ∃ (L : Type u) (_ : Group L) (f g : H →* L),
      (K : Set H) = {y | f y = g y}) ∧
    -- (b) A homomorphism is injective if and only if it is an equaliser.
    (∀ {G H : GrpCat.{u}} (j : G ⟶ H), Function.Injective j ↔
      ∃ (L : GrpCat.{u}) (f g : H ⟶ L), Equaliser j f g) ∧
    -- (c) The kernels are the normal subgroups.
    (∀ (H : Type u) [Group H] (K : Subgroup H),
      (∃ (L : Type u) (_ : Group L) (f : H →* L), f.ker = K) ↔ K.Normal) ∧
    -- The remark, with the names `x(3)` for `xK` and `4` for the further point.
    ((∀ x : S3, name (some (x : S3 ⧸ two)) = (x 2).castSucc) ∧ name none = 3 ∧
      (∀ y : S3, (∀ i : Fin 3, lam3 y i.castSucc = (y i).castSucc) ∧ lam3 y 3 = 3) ∧
      (∀ y : S3, mu3 y = Equiv.swap 2 3 * lam3 y * Equiv.swap 2 3) ∧
      (∀ (y : S3) (p : Points two),
        name (lam two y p) = lam3 y (name p) ∧ name (mu two y p) = mu3 y (name p)) ∧
      ∀ y : S3, lam3 y = mu3 y ↔ y = 1 ∨ y = Equiv.swap 0 1) := by
  refine ⟨fun H _ K => ?_, fun j => ?_, fun H _ K => ?_, name_coset, name_infinity, lam3_values,
    fun _ => rfl, fun y p => ⟨name_lam y p, name_mu y p⟩, fun y => (agree3 y).symm⟩
  · exact ⟨Equiv.Perm (Points K), inferInstance, lam K, mu K, Set.ext (agree_iff K)⟩
  · exact ⟨equaliser_of_injective j, fun ⟨_, _, _, h⟩ => injective_of_equaliser h⟩
  -- Step 4.
  · constructor
    · rintro ⟨L, _, f, rfl⟩
      exact f.normal_ker
    · intro normal
      exact ⟨H ⧸ K, inferInstance, QuotientGroup.mk' K, QuotientGroup.ker_mk' K⟩

end Arche.Lessons.Next.N6Match.Subgroups
