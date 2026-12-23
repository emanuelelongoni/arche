import Arche.Lessons.Induction.Clifford
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The affine group of a finite field (`grp.induction.eg-affine`)

Clifford's theorem is imported from `Induction.Clifford`; `Ind` is Mathlib's `Representation.coind`.
-/
noncomputable section
namespace Arche.Lessons.Examples.Affine
open Representation Module Induction.Support Induction.Clifford
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

section Group
variable (F : Type*) [Field F]

/-- The group `G` of the maps `x ↦ ax + b` with `a ≠ 0`. -/
def G : Subgroup (Equiv.Perm F) where
  carrier := {g | ∃ a b : F, a ≠ 0 ∧ ∀ x, g x = a * x + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, ha, hg⟩ ⟨c, d, hc, hh⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => by
      rw [Equiv.Perm.mul_apply, hh, hg]; ring⟩
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hg]
    field_simp; ring

variable {F}
/-- The map `x ↦ ax + b`. -/
def aff (a : Fˣ) (b : F) : G F :=
  ⟨⟨fun x => a * x + b, fun x => a⁻¹ * (x - b), fun x => by simp, fun x => by simp⟩,
    a, b, a.ne_zero, fun _ => rfl⟩

@[simp] lemma aff_apply (a : Fˣ) (b x : F) : (aff a b).1 x = a * x + b := rfl

lemma ext {g h : G F} (e : ∀ x, g.1 x = h.1 x) : g = h := Subtype.ext (Equiv.ext e)

lemma exists_aff (g : G F) : ∃ a b, g = aff a b := by
  obtain ⟨g, a, b, ha, h⟩ := g
  exact ⟨Units.mk0 a ha, b, ext h⟩

lemma aff_mul (a c : Fˣ) (b d : F) : aff a b * aff c d = aff (a * c) (a * d + b) :=
  ext fun x => by
    change (a : F) * (c * x + d) + b = (a * c : Fˣ) * x + (a * d + b)
    push_cast; ring

lemma aff_inj {a c : Fˣ} {b d : F} (h : aff a b = aff c d) : a = c ∧ b = d := by
  have h0 := congrArg (fun g : G F => g.1 0) h
  have h1 := congrArg (fun g : G F => g.1 1) h
  simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  exact ⟨Units.ext (add_right_cancel h1), rfl⟩

/-- `G` has the elements `(a, b)`. -/
def coords : Fˣ × F ≃ G F := Equiv.ofBijective (fun p => aff p.1 p.2)
  ⟨fun _ _ h => Prod.ext (aff_inj h).1 (aff_inj h).2, fun g => by
    obtain ⟨a, b, rfl⟩ := exists_aff g; exact ⟨(a, b), rfl⟩⟩

/-- `x ↦ ax + b` goes to `a`. -/
def slope : G F →* Fˣ where
  toFun g := (coords.symm g).1
  map_one' := by
    rw [show (1 : G F) = coords (1, 0) from ext fun x => by
      change x = ((1 : Fˣ) : F) * x + 0; simp]
    simp
  map_mul' g h := by
    obtain ⟨p, rfl⟩ := coords.surjective g
    obtain ⟨r, rfl⟩ := coords.surjective h
    rw [show coords p * coords r = coords (p.1 * r.1, p.1 * r.2 + p.2) from aff_mul _ _ _ _]
    simp

@[simp] lemma slope_aff (a : Fˣ) (b : F) : slope (aff a b) = a :=
  congrArg Prod.fst (coords.symm_apply_apply (a, b))

variable (F) in
/-- The subgroup `N` of the translations. -/
def N : Subgroup (G F) := (slope (F := F)).ker

/-- The translation `τ_b : x ↦ x + b`. -/
def τ (b : F) : N F := ⟨aff 1 b, slope_aff 1 b⟩

lemma τ_apply (b x : F) : (τ b).1.1 x = x + b := by simp [τ]

lemma exists_τ (y : N F) : ∃ b, y = τ b := by
  obtain ⟨g, hg⟩ := y
  obtain ⟨a, b, rfl⟩ := exists_aff g
  have : a = 1 := (slope_aff a b).symm.trans hg
  subst this
  exact ⟨b, rfl⟩

lemma τ_add (b c : F) : τ (b + c) = τ b * τ c := Subtype.ext (by
  change aff 1 (b + c) = aff 1 b * aff 1 c
  rw [aff_mul]; congr 1 <;> simp [add_comm])

lemma τ_inj {b c : F} (h : τ b = τ c) : b = c := (aff_inj (congrArg Subtype.val h)).2

instance : (N F).Normal := MonoidHom.normal_ker _

instance : IsMulCommutative (N F) := ⟨⟨fun x y => by
  obtain ⟨b, rfl⟩ := exists_τ x
  obtain ⟨c, rfl⟩ := exists_τ y
  rw [← τ_add, add_comm, τ_add]⟩⟩

/-- `g τ_b g⁻¹ = τ_{ab}` for `g : x ↦ ax + c`. -/
lemma conj (a : Fˣ) (b c : F) : MulAut.conjNormal (aff a c) (τ b) = τ (a * b) := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
  change aff a c * aff 1 b = aff 1 (a * b) * aff a c
  rw [aff_mul, aff_mul]; congr 1 <;> simp [add_comm]

lemma card_N : Nat.card (N F) = Nat.card F :=
  (Nat.card_congr (Equiv.ofBijective τ ⟨fun _ _ => τ_inj, fun y => by
    obtain ⟨b, rfl⟩ := exists_τ y; exact ⟨b, rfl⟩⟩)).symm

variable [Finite F]
instance : Finite (G F) := .of_equiv _ coords

omit [Finite F] in
lemma card_G : Nat.card (G F) = (Nat.card F - 1) * Nat.card F := by
  rw [← Nat.card_congr coords, Nat.card_prod, Nat.card_units]

lemma index_N : (N F).index = Nat.card F - 1 := by
  have h := (N F).card_mul_index
  rw [card_N, card_G, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
end Group

section Characters
variable {F : Type*} [Field F]

/-- `θ_a(τ_b) = θ(τ_{ab})`. -/
def tw (θ : N F →* ℂˣ) (a : Fˣ) : N F →* ℂˣ :=
  θ.comp (MulAut.conjNormal (aff a 0) : MulAut (N F)).toMonoidHom

lemma tw_τ (θ : N F →* ℂˣ) (a : Fˣ) (b : F) : tw θ a (τ b) = θ (τ (a * b)) :=
  congrArg θ (conj a b 0)

/-- If `θ(τ_{ab}) = θ(τ_{a'b})` for all `b`, then `θ` is trivial on all `τ_{(a-a')b}`. -/
lemma tw_inj {θ : N F →* ℂˣ} (h : θ ≠ 1) : Function.Injective (tw θ) := by
  intro a a' e
  by_contra ne
  apply h
  have d : (a : F) - a' ≠ 0 := sub_ne_zero.mpr fun h => ne (Units.ext h)
  have triv (b : F) : θ (τ ((a - a') * b)) = 1 := by
    have h1 := DFunLike.congr_fun e (τ b)
    rw [tw_τ, tw_τ, show (a : F) * b = (a - a') * b + a' * b by ring, τ_add, map_mul] at h1
    exact mul_eq_right.mp h1
  ext y
  obtain ⟨b, rfl⟩ := exists_τ y
  rw [show b = (a - a') * ((a - a' : F)⁻¹ * b) by field_simp, triv]; rfl

lemma tw_ne {θ : N F →* ℂˣ} (h : θ ≠ 1) (a : Fˣ) : tw θ a ≠ 1 := by
  intro e
  apply h
  ext y
  obtain ⟨b, rfl⟩ := exists_τ y
  have := DFunLike.congr_fun e (τ ((a⁻¹ : Fˣ) * b))
  rw [tw_τ, Units.mul_inv_cancel_left] at this
  rw [this]; rfl

variable [Finite F]

lemma card_nontrivial : Nat.card {χ : N F →* ℂˣ // χ ≠ 1} = Nat.card F - 1 := by
  let : CommGroup (N F) := { mul_comm := fun x y => mul_comm' x y }
  have : Finite (N F →* ℂˣ) := inferInstance
  have h : Nat.card (N F →* ℂˣ) = Nat.card F :=
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (N F) ℂ).trans card_N
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, h]

/-- The `θ_a` are different and `q - 1` in number, so they are all nontrivial characters. -/
lemma tw_all {θ : N F →* ℂˣ} (h : θ ≠ 1) (χ : N F →* ℂˣ) (hχ : χ ≠ 1) : ∃ a, tw θ a = χ := by
  let : CommGroup (N F) := { mul_comm := fun x y => mul_comm' x y }
  have : Finite (N F →* ℂˣ) := inferInstance
  let f : Fˣ → {χ : N F →* ℂˣ // χ ≠ 1} := fun a => ⟨tw θ a, tw_ne h a⟩
  have bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b e => tw_inj h (congrArg Subtype.val e), by rw [card_nontrivial, Nat.card_units]⟩
  obtain ⟨a, ha⟩ := bij.2 ⟨χ, hχ⟩
  exact ⟨a, congrArg Subtype.val ha⟩
end Characters

section Degree1
variable {H : Type*} [Group H]

/-- The representation of degree `1` with the character `χ`. -/
def lin (χ : H →* ℂˣ) : Representation ℂ H ℂ :=
  (algebraMap ℂ (End ℂ ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

lemma lin_apply (χ : H →* ℂˣ) (h : H) (z : ℂ) : lin χ h z = (χ h : ℂ) * z := rfl

lemma lin_char (χ : H →* ℂˣ) (h : H) : (lin χ).character h = χ h := by
  rw [character, show lin χ h = (χ h : ℂ) • LinearMap.id from rfl, map_smul, LinearMap.trace_id]
  simp

lemma irr_of_degree {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (h : finrank ℂ V = 1) : IsIrreducible ρ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have s : IsSimpleOrder (Submodule ℂ V) := is_simple_module_of_finrank_eq_one h
  have nt : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h =>
    bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)⟩
  refine { eq_bot_or_eq_top := fun A => ?_ }
  exact (s.eq_bot_or_eq_top A.toSubmodule).imp (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

instance (χ : H →* ℂˣ) : IsIrreducible (lin χ) := irr_of_degree _ (finrank_self ℂ)

/-- A representation of degree `1` acts by a homomorphism to `ℂˣ`. -/
lemma scalar {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    (h : finrank ℂ V = 1) : ∃ χ : H →* ℂˣ, ∀ g v, ρ g v = (χ g : ℂ) • v := by
  have hf : FiniteDimensional ℂ V := .of_finrank_pos (by omega)
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [h, finrank_self])
  have act (g : H) (v : V) : ρ g v = e (ρ g (e.symm 1)) • v := by
    apply e.injective
    rw [map_smul, smul_eq_mul]
    conv_lhs => rw [show v = e v • e.symm 1 from e.injective (by simp)]
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  let f : H →* ℂ :=
    { toFun := fun g => e (ρ g (e.symm 1))
      map_one' := by simp
      map_mul' := fun g k => by
        rw [map_mul, mul_apply_eq_comp, act g, map_smul, smul_eq_mul] }
  exact ⟨f.toHomUnits, act⟩

lemma char_scalar {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}
    (h : finrank ℂ V = 1) {χ : H →* ℂˣ} (hχ : ∀ g v, ρ g v = (χ g : ℂ) • v) :
    ρ.character = fun g => (χ g : ℂ) := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (by omega)
  ext g
  rw [character, show ρ g = (χ g : ℂ) • LinearMap.id from LinearMap.ext (hχ g), map_smul,
    LinearMap.trace_id, h]
  simp
end Degree1

section Main
variable {F : Type*} [Field F] [Finite F]

/-- The representation `Ind_N^G θ`. -/
abbrev Ind (θ : N F →* ℂˣ) := coind (N F).subtype (lin θ)

/-- The character `θ` as a function. -/
abbrev fn (θ : N F →* ℂˣ) : N F → ℂ := (lin θ).character

omit [Finite F] in
lemma cj_fn (θ : N F →* ℂˣ) (a : Fˣ) (c : F) : cj (fn θ) (aff a c) = fn (tw θ a) := by
  ext y
  obtain ⟨b, rfl⟩ := exists_τ y
  change (lin θ).character _ = (lin (tw θ a)).character _
  rw [lin_char, lin_char, conj, tw_τ]

omit [Finite F] in
lemma fn_inj {θ η : N F →* ℂˣ} (h : fn θ = fn η) : θ = η := by
  ext y; rw [← lin_char, ← lin_char]; exact congrFun h y

omit [Finite F] in
/-- The stabiliser of `θ` is `N`. -/
lemma stab_eq {θ : N F →* ℂˣ} (h : θ ≠ 1) : stab (N F) (fn θ) = N F := by
  ext g
  obtain ⟨a, c, rfl⟩ := exists_aff g
  change cj (fn θ) (aff a c) = fn θ ↔ slope (aff a c) = 1
  have one : tw θ 1 = θ := by
    ext y; obtain ⟨b, rfl⟩ := exists_τ y; rw [tw_τ, Units.val_one, one_mul]
  rw [cj_fn, slope_aff]
  exact ⟨fun e => tw_inj h ((fn_inj e).trans one.symm), fun e => by rw [e, one]⟩

lemma degree_Ind (θ : N F →* ℂˣ) : finrank ℂ (coindV (N F).subtype (lin θ)) = Nat.card F - 1 := by
  have h : (finrank ℂ (coindV (N F).subtype (lin θ)) : ℂ) = (N F).index := by
    rw [← char_one (Ind θ), coind_character, ind_one _ Subtype.val_injective, char_one,
      ← (N F).card_mul_index, finrank_self]
    have : (Nat.card (N F) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    push_cast
    field_simp
  rw [← index_N]; exact_mod_cast h

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ (G F) V)

/-- If `N` acts trivially, `V` is a representation of `G/N ≅ Fˣ` and has the degree `1`. -/
lemma first [IsIrreducible ρ] (h : ∀ y : N F, ρ y.1 = 1) :
    finrank ℂ V = 1 ∧ ∃! ψ : Fˣ →* ℂˣ, ∀ g v, ρ g v = (ψ (slope g) : ℂ) • v := by
  -- the representation of `Fˣ`
  have fac (g : G F) : ρ g = ρ (aff (slope g) 0) := by
    obtain ⟨a, b, rfl⟩ := exists_aff g
    have : aff a b = (τ b).1 * aff a 0 := by
      change _ = aff 1 b * aff a 0
      rw [aff_mul]; congr 1 <;> simp
    rw [slope_aff, this, map_mul, h, one_mul]
  let σ : Representation ℂ Fˣ V :=
    { toFun := fun a => ρ (aff a 0)
      map_one' := h (τ 0)
      map_mul' := fun a b => by rw [← map_mul, aff_mul, mul_zero, add_zero] }
  have irr : IsIrreducible σ := by
    let up (A : Subrepresentation σ) : Subrepresentation ρ := ⟨A.toSubmodule, fun g v hv => by
      rw [fac]; exact A.apply_mem_toSubmodule _ hv⟩
    have nt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G F)) ρ.asModule
    have : Nontrivial (Subrepresentation σ) := ⟨⊥, ⊤, fun h =>
      bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)⟩
    refine { eq_bot_or_eq_top := fun A => ?_ }
    rcases eq_bot_or_eq_top (up A) with h | h
    · exact .inl (Subrepresentation.toSubmodule_injective
        (show (up A).toSubmodule = _ by rw [h]; rfl))
    · exact .inr (Subrepresentation.toSubmodule_injective
        (show (up A).toSubmodule = _ by rw [h]; rfl))
  have d : finrank ℂ V = 1 := IsIrreducible.finrank_eq_one_of_isMulCommutative σ
  obtain ⟨ψ, hψ⟩ := scalar σ d
  refine ⟨d, ψ, fun g v => by rw [fac]; exact hψ _ v, fun φ hφ => ?_⟩
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  ext a
  have h1 := hφ (aff a 0) v
  rw [slope_aff] at h1
  exact smul_left_injective ℂ hv (h1.symm.trans (hψ a v))

/-- If `N` acts nontrivially, `Res V` contains `θ`, and `V ≅ Ind_N^G V_θ` with `V_θ` of degree 1. -/
lemma second [IsIrreducible ρ] (h : ¬ ∀ y : N F, ρ y.1 = 1) {θ : N F →* ℂˣ} (hθ : θ ≠ 1) :
    finrank ℂ (part (N F) ρ (fn θ)) = 1 ∧ Nonempty (ρ.Equiv (Ind θ)) := by
  -- a nontrivial character `η` in the restriction
  obtain ⟨η, hη, h0⟩ : ∃ η : N F →* ℂˣ, η ≠ 1 ∧ part (N F) ρ (fn η) ≠ ⊥ := by
    by_contra! no
    apply h
    obtain ⟨n, S, p, j, hS, hp, hj⟩ := splitSimple (res (N F) ρ)
    intro y
    ext v
    have := hj v
    conv_lhs => rw [← this]
    conv_rhs => rw [← this]
    rw [map_sum, one_apply_eq_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hS i
    have d := IsIrreducible.finrank_eq_one_of_isMulCommutative (S i).toRepresentation
    obtain ⟨χ, hχ⟩ := scalar (S i).toRepresentation d
    have one : χ = 1 := by
      by_contra ne
      have ch : (S i).toRepresentation.character = fn χ := by
        exact (char_scalar d hχ).trans (funext fun y => (lin_char χ y).symm)
      exact part_ne (N F) ρ (S i) (ch ▸ no χ ne)
    have e := IntertwiningMap.isIntertwining (S i).toRepresentation (res (N F) ρ) (j i) y (p i v)
    rw [hχ, one, MonoidHom.one_apply, Units.val_one, one_smul] at e
    exact e.symm
  -- `η` is one of the `θ_a`, so `V_θ ≠ 0`
  obtain ⟨a, rfl⟩ := tw_all hθ η hη
  have h1 : part (N F) ρ (fn θ) ≠ ⊥ := by
    rw [← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := ℂ)] at h0 ⊢
    rwa [← cj_fn θ a 0, dim_cj] at h0
  obtain ⟨U, hU⟩ : ∃ U : Subrepresentation (res (N F) ρ), U.toRepresentation.character = fn θ := by
    by_contra! no
    exact h1 (by unfold part; rw [iSup_eq_bot]; exact fun U => absurd U.2 (no U.1))
  have irr : IsIrreducible U.toRepresentation := by
    obtain ⟨e⟩ := iso_of_char (lin θ) U.toRepresentation hU
    exact irr_congr _ _ e
  -- Clifford's theorem, and the stabiliser is `N`
  obtain ⟨iT, ⟨e⟩⟩ := partB (N F) ρ U
  rw [hU] at iT e
  have move : ∀ (T : Subgroup (G F)) (_ : T = N F) {W : Type _} [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W] (σ : Representation ℂ T W) (_ : IsIrreducible σ)
      (_ : ∃ n : ℕ, ∀ (y : G F) (m : y ∈ T) (m' : y ∈ N F), σ.character ⟨y, m⟩ = n * fn θ ⟨y, m'⟩),
      finrank ℂ W = 1 ∧ (coind T.subtype σ).character = (Ind θ).character := by
    rintro _ rfl W _ _ _ σ hσ ⟨n, hn⟩
    have d := IsIrreducible.finrank_eq_one_of_isMulCommutative σ
    have h1 := hn 1 (one_mem _) (one_mem _)
    have n1 : (n : ℂ) = 1 := by
      have a1 : σ.character ⟨1, one_mem _⟩ = 1 := (char_one σ).trans (by rw [d]; simp)
      have a2 : fn θ ⟨1, one_mem _⟩ = 1 := (char_one (lin θ)).trans (by simp)
      rw [a1, a2, mul_one] at h1; exact h1.symm
    refine ⟨d, ?_⟩
    rw [coind_character, coind_character]
    congr 1
    ext y
    rw [show y = ⟨y.1, y.2⟩ from rfl, hn y.1 y.2 y.2, n1, one_mul]
  obtain ⟨n, hn⟩ := partN_char (N F) ρ (irr_mem (lin θ))
  obtain ⟨d, c⟩ := move _ (stab_eq hθ) _ iT ⟨n, fun y _ m' => hn ⟨y, m'⟩⟩
  refine ⟨d, ?_⟩
  obtain ⟨f⟩ := iso_of_char ρ (Ind θ) (c.symm.trans (char_iso e).symm)
  exact ⟨f⟩

omit [Finite F] in
/-- `N` acts nontrivially on `Ind θ`. -/
lemma Ind_nontrivial {θ : N F →* ℂˣ} (hθ : θ ≠ 1) : ¬ ∀ y : N F, Ind θ y.1 = 1 := by
  intro h
  apply hθ
  ext y
  let f : coindV (N F).subtype (lin θ) := ⟨fun g => if m : g ∈ N F then (θ ⟨g, m⟩ : ℂ) else 0, by
    intro n g
    by_cases m : g ∈ N F
    · have m' : n.1 * g ∈ N F := mul_mem n.2 m
      change (if m : n.1 * g ∈ N F then (θ ⟨n.1 * g, m⟩ : ℂ) else 0) =
        lin θ n (if m : g ∈ N F then (θ ⟨g, m⟩ : ℂ) else 0)
      rw [dite_eq_left m', dite_eq_left m, lin_apply,
        show (⟨n.1 * g, m'⟩ : N F) = n * ⟨g, m⟩ from rfl, map_mul, Units.val_mul]
    · have m' : n.1 * g ∉ N F := fun q => m ((Subgroup.mul_mem_cancel_left _ n.2).mp q)
      change (if m : n.1 * g ∈ N F then (θ ⟨n.1 * g, m⟩ : ℂ) else 0) =
        lin θ n (if m : g ∈ N F then (θ ⟨g, m⟩ : ℂ) else 0)
      rw [dite_eq_right m', dite_eq_right m, map_zero]⟩
  have h1 : f.1 (1 * y.1) = f.1 1 := congrArg (fun k => (k f).1 1) (h y)
  change (if m : 1 * y.1 ∈ N F then (θ ⟨1 * y.1, m⟩ : ℂ) else 0) =
    (if m : (1 : G F) ∈ N F then (θ ⟨1, m⟩ : ℂ) else 0) at h1
  rw [dite_eq_left (by rw [one_mul]; exact y.2), dite_eq_left (one_mem _)] at h1
  have e1 : (⟨1 * y.1, by rw [one_mul]; exact y.2⟩ : N F) = y := Subtype.ext (one_mul _)
  rw [e1, show (⟨1, one_mem _⟩ : N F) = 1 from rfl, map_one] at h1
  exact h1

omit [Finite F] [FiniteDimensional ℂ V] in
lemma trivial_congr {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (G F) V}
    {σ : Representation ℂ (G F) W} (e : ρ.Equiv σ) (h : ∀ y : N F, σ y.1 = 1) (y : N F) :
    ρ y.1 = 1 := by
  ext v
  apply e.toLinearEquiv.injective
  have := IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap y.1 v
  rw [h] at this
  exact this

/-- If `N` acts nontrivially on `V`, it does so on an irreducible part of `V`. -/
lemma exists_part (h : ¬ ∀ y : N F, ρ y.1 = 1) : ∃ (n : ℕ) (σ : Representation ℂ (G F) (Fin n → ℂ)),
    IsIrreducible σ ∧ ¬ ∀ y : N F, σ y.1 = 1 := by
  obtain ⟨n, S, p, j, hS, hp, hj⟩ := splitSimple ρ
  by_contra! all
  apply h
  intro y
  apply LinearMap.ext
  intro v
  have := hj v
  conv_lhs => rw [← this]
  conv_rhs => rw [← this]
  rw [map_sum, one_apply_eq_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hS i
  obtain ⟨σ, ⟨f⟩⟩ := model (S i).toRepresentation
  have e := IntertwiningMap.isIntertwining (S i).toRepresentation ρ (j i) y.1 (p i v)
  rw [trivial_congr f (all _ σ (irr_congr _ _ f)) y] at e
  exact e.symm

/-- `Ind θ` is irreducible: it has an irreducible part on which `N` acts nontrivially, and this
part has the full degree. -/
lemma Ind_irr {θ : N F →* ℂˣ} (hθ : θ ≠ 1) : IsIrreducible (Ind θ) := by
  obtain ⟨n, σ, hσ, h⟩ := exists_part (Ind θ) (Ind_nontrivial hθ)
  obtain ⟨-, ⟨e⟩⟩ := second σ h hθ
  exact irr_congr _ _ e

/-- The representation of degree `1` of `G` that belongs to a character `ψ` of `G/N ≅ Fˣ`. -/
abbrev inf (ψ : Fˣ →* ℂˣ) : Representation ℂ (G F) ℂ := lin (ψ.comp slope)

omit [Finite F] in
lemma inf_char_inj {ψ φ : Fˣ →* ℂˣ} (h : (inf ψ).character = (inf φ).character) : ψ = φ := by
  ext a
  have := congrFun h (aff a 0)
  rwa [lin_char, lin_char, MonoidHom.comp_apply, MonoidHom.comp_apply, slope_aff] at this

lemma card_dual : Nat.card (Fˣ →* ℂˣ) = Nat.card F - 1 := by
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Fˣ ℂ, Nat.card_units]

/-- All irreducible characters: those of `G/N`, and one more. -/
lemma irr_eq {θ : N F →* ℂˣ} (hθ : θ ≠ 1) :
    Irr ℂ (G F) = insert (Ind θ).character (Set.range fun ψ : Fˣ →* ℂˣ => (inf ψ).character) := by
  ext f
  constructor
  · rintro ⟨n, ρ, hρ, rfl⟩
    by_cases h : ∀ y : N F, ρ y.1 = 1
    · obtain ⟨d, ψ, hψ, -⟩ := first ρ h
      right
      refine ⟨ψ, ?_⟩
      rw [char_scalar d (χ := ψ.comp slope) hψ]
      ext g; exact lin_char _ g
    · obtain ⟨-, ⟨e⟩⟩ := second ρ h hθ
      exact .inl (char_iso e)
  · rintro (rfl | ⟨ψ, rfl⟩)
    · have := Ind_irr hθ; exact irr_mem _
    · exact irr_mem _

/-- `grp.induction.eg-affine`. The irreducible complex representations of the affine group `G` of a
field with `q > 2` elements, found from the restriction to the translations `N`. -/
theorem affine (hq : 2 < Nat.card F) :
    -- conjugation of translations, `G/N ≅ Fˣ`
    (∀ (a : Fˣ) (b c : F), aff a c * (τ b).1 * (aff a c)⁻¹ = (τ (a * b)).1) ∧
    Nonempty (G F ⧸ N F ≃* Fˣ) ∧
    -- the characters `θ_a` are different, and they are all `q - 1` nontrivial characters of `N`;
    -- the stabiliser of `θ` is `N`
    Nat.card {χ : N F →* ℂˣ // χ ≠ 1} = Nat.card F - 1 ∧
    (∀ θ : N F →* ℂˣ, θ ≠ 1 → (∀ a b, tw θ a (τ b) = θ (τ (a * b))) ∧
      Function.Injective (tw θ) ∧ (∀ χ : N F →* ℂˣ, χ ≠ 1 ↔ ∃ a, tw θ a = χ) ∧
      ∀ g : G F, (∀ y : N F, θ (MulAut.conjNormal g y) = θ y) ↔ g ∈ N F) ∧
    -- the `q - 1` representations of degree `1`, pairwise not isomorphic
    Nat.card (Fˣ →* ℂˣ) = Nat.card F - 1 ∧
    (∀ ψ : Fˣ →* ℂˣ, IsIrreducible (inf ψ) ∧ ∀ y : N F, inf ψ y.1 = 1) ∧
    (∀ ψ φ : Fˣ →* ℂˣ, Nonempty ((inf ψ).Equiv (inf φ)) → ψ = φ) ∧
    -- the induced representation of degree `q - 1`
    (∀ θ : N F →* ℂˣ, θ ≠ 1 → IsIrreducible (Ind θ) ∧
      finrank ℂ (coindV (N F).subtype (lin θ)) = Nat.card F - 1 ∧ ¬ ∀ y : N F, Ind θ y.1 = 1) ∧
    -- every irreducible representation is one of these
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (G F) V) [IsIrreducible ρ],
      ((∀ y : N F, ρ y.1 = 1) →
        finrank ℂ V = 1 ∧ ∃! ψ : Fˣ →* ℂˣ, Nonempty (ρ.Equiv (inf ψ))) ∧
      ((¬ ∀ y : N F, ρ y.1 = 1) → finrank ℂ V = Nat.card F - 1 ∧
        ∀ θ : N F →* ℂˣ, θ ≠ 1 → finrank ℂ (part (N F) ρ (fn θ)) = 1 ∧
          Nonempty (ρ.Equiv (Ind θ)))) ∧
    -- the count of the irreducible characters by degree, and the sum of the squares
    {f ∈ Irr ℂ (G F) | f 1 = 1}.ncard = Nat.card F - 1 ∧
    {f ∈ Irr ℂ (G F) | f 1 ≠ 1}.ncard = 1 ∧
    (∀ f ∈ Irr ℂ (G F), f 1 ≠ 1 → f 1 = (Nat.card F - 1 : ℕ)) ∧
    ∑ᶠ f ∈ Irr ℂ (G F), f 1 ^ 2 = Nat.card (G F) ∧
    (Nat.card F - 1) * 1 ^ 2 + (Nat.card F - 1) ^ 2 = Nat.card F * (Nat.card F - 1) ∧
    Nat.card F * (Nat.card F - 1) = Nat.card (G F) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : N F →* ℂˣ, θ ≠ 1 := by
    have h := card_nontrivial (F := F)
    have : Nonempty {χ : N F →* ℂˣ // χ ≠ 1} := (Nat.card_pos_iff.mp (by omega)).1
    exact ⟨this.some.1, this.some.2⟩
  have irr := irr_eq hθ
  have v1 : (Ind θ).character 1 = (Nat.card F - 1 : ℕ) := by rw [char_one, degree_Ind]
  have v2 (ψ : Fˣ →* ℂˣ) : (inf ψ).character 1 = 1 := by rw [char_one]; simp
  have ne : ((Nat.card F - 1 : ℕ) : ℂ) ≠ 1 := by exact_mod_cast (by omega : Nat.card F - 1 ≠ 1)
  have inj : Function.Injective fun ψ : Fˣ →* ℂˣ => (inf ψ).character := fun _ _ => inf_char_inj
  have out : (Ind θ).character ∉ Set.range fun ψ : Fˣ →* ℂˣ => (inf ψ).character := by
    rintro ⟨ψ, h⟩
    exact ne (v1.symm.trans ((congrFun h 1).symm.trans (v2 ψ)))
  have sq : (Nat.card F - 1) * 1 ^ 2 + (Nat.card F - 1) ^ 2 = Nat.card F * (Nat.card F - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, Nat.card F = m + 1 := ⟨Nat.card F - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]; ring
  have cG : Nat.card F * (Nat.card F - 1) = Nat.card (G F) := by rw [card_G, mul_comm]
  have fin : Finite (Fˣ →* ℂˣ) := inferInstance
  refine ⟨fun a b c => congrArg Subtype.val (conj a b c), ⟨?_⟩, card_nontrivial,
    fun θ h => ⟨tw_τ θ, tw_inj h, fun χ => ⟨tw_all h χ, ?_⟩, fun g => ?_⟩, card_dual,
    fun ψ => ⟨inferInstance, fun y => ?_⟩, fun ψ φ ⟨e⟩ => inf_char_inj (char_iso e),
    fun θ h => ⟨Ind_irr h, degree_Ind θ, Ind_nontrivial h⟩, fun ρ _ => ⟨fun h => ?_, fun h => ?_⟩,
    ?_, ?_, ?_, ?_, sq, cG⟩
  · exact QuotientGroup.quotientKerEquivOfSurjective slope fun a => ⟨aff a 0, slope_aff a 0⟩
  · rintro ⟨a, rfl⟩; exact tw_ne h a
  · conv_rhs => rw [← stab_eq h]
    change _ ↔ cj (fn θ) g = fn θ
    rw [funext_iff]
    refine forall_congr' fun y => ?_
    change _ ↔ (lin θ).character _ = (lin θ).character _
    rw [lin_char, lin_char, Units.val_inj]
  · ext
    rw [lin_apply, MonoidHom.comp_apply, show slope y.1 = 1 from y.2]; simp
  · obtain ⟨d, ψ, hψ, -⟩ := first ρ h
    have c : (inf ψ).character = ρ.character := by
      rw [char_scalar d (χ := ψ.comp slope) hψ]
      ext g; rw [lin_char]
    exact ⟨d, ψ, iso_of_char ρ _ c, fun φ ⟨e⟩ => inf_char_inj ((char_iso e).symm.trans c.symm)⟩
  · refine ⟨?_, fun θ h' => second ρ h h'⟩
    obtain ⟨-, ⟨e⟩⟩ := second ρ h hθ
    rw [← degree_Ind θ]
    exact e.toLinearEquiv.finrank_eq
  · have : {f ∈ Irr ℂ (G F) | f 1 = 1} = Set.range fun ψ : Fˣ →* ℂˣ => (inf ψ).character := by
      rw [irr]; ext f
      constructor
      · rintro ⟨rfl | h, h1⟩
        · exact absurd (v1.symm.trans h1) ne
        · exact h
      · rintro ⟨ψ, rfl⟩; exact ⟨.inr ⟨ψ, rfl⟩, v2 ψ⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, card_dual]
  · have : {f ∈ Irr ℂ (G F) | f 1 ≠ 1} = {(Ind θ).character} := by
      rw [irr]; ext f
      constructor
      · rintro ⟨rfl | ⟨ψ, rfl⟩, h1⟩
        · rfl
        · exact absurd (v2 ψ) h1
      · rintro rfl; exact ⟨.inl rfl, by rw [v1]; exact ne⟩
    rw [this, Set.ncard_singleton]
  · rw [irr]
    rintro f (rfl | ⟨ψ, rfl⟩) h
    · exact v1
    · exact absurd (v2 ψ) h
  · rw [irr, finsum_mem_insert _ out (Set.finite_range _), finsum_mem_range inj, v1,
      finsum_congr (fun ψ => by rw [v2 ψ]), finsum_eq_sum_of_fintype, ← cG, ← sq]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_dual]
    push_cast
    simp [add_comm]

end Main
end Arche.Lessons.Examples.Affine
