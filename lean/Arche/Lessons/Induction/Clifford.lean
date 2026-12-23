import Arche.Lessons.Induction.Support

/-!
# Clifford's theorem (`grp.induction.clifford`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Clifford
open Representation Module Support
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup G) [N.Normal] (ρ : Representation ℂ G V)

/-- The restriction to `N`. -/
abbrev res : Representation ℂ N V := ρ.comp N.subtype

variable {N} in
/-- `θ^g (y) = θ (g y g⁻¹)`. -/
def cj (θ : N → ℂ) (g : G) (y : N) : ℂ := θ (MulAut.conjNormal g y)

omit [Finite G] in
lemma cj_mul (θ : N → ℂ) (g h : G) : cj (cj θ g) h = cj θ (g * h) := by
  ext y; simp [cj, map_mul]

omit [Finite G] in
lemma cj_one (θ : N → ℂ) : cj θ 1 = θ := by ext y; simp [cj]

omit [Finite G] in
lemma cj_val (θ : N → ℂ) (g : G) : cj θ g 1 = θ 1 := by simp [cj]

/-- The stabiliser `T` of `θ`. -/
def stab (θ : N → ℂ) : Subgroup G where
  carrier := {g | cj θ g = θ}
  one_mem' := cj_one N θ
  mul_mem' {a b} ha hb := by
    change cj θ (a * b) = θ
    rw [← cj_mul, show cj θ a = θ from ha, show cj θ b = θ from hb]
  inv_mem' {a} ha := by
    change cj θ a⁻¹ = θ
    conv_lhs => rw [← show cj θ a = θ from ha]
    rw [cj_mul, mul_inv_cancel, cj_one]

omit [Finite G] in
/-- `N ≤ T`, as characters are class functions. -/
lemma le_stab {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ N W) :
    N ≤ stab N σ.character := by
  intro n hn
  ext y
  have : MulAut.conjNormal n y = ⟨n, hn⟩ * y * (⟨n, hn⟩ : N)⁻¹ := Subtype.ext rfl
  rw [cj, this, char_conj]

lemma cj_irr {θ : N → ℂ} (h : θ ∈ Irr ℂ N) (g : G) : cj θ g ∈ Irr ℂ N := by
  obtain ⟨n, _, hn⟩ := irr_one h
  refine irr_of_norm (AddSubgroup.subset_closure
    (chars_comp (MulAut.conjNormal g).toMonoidHom (irr_sub h))) ?_ ((cj_val N θ g).trans hn)
  rw [← pr_self h]
  unfold pr
  congr 1
  simp only [cj, map_inv]
  exact Equiv.sum_comp (MulAut.conjNormal g : MulAut N).toEquiv (fun y => θ y * θ y⁻¹)

/-- `V_θ`: the sum of the subrepresentations of the restriction with the character `θ`. -/
def part (θ : N → ℂ) : Submodule ℂ V :=
  ⨆ U : {U : Subrepresentation (res N ρ) // U.toRepresentation.character = θ}, U.1.toSubmodule

/-- The projection to `V_θ` along the other parts. -/
def proj (θ : N → ℂ) : V →ₗ[ℂ] V := (θ 1 * (Nat.card N : ℂ)⁻¹) • ∑ y : N, θ y⁻¹ • ρ y.1

omit [FiniteDimensional ℂ V] [N.Normal] in
/-- Schur's lemma: on an irreducible subspace with the character `θ'` the operator `proj θ` is the
identity if `θ' = θ`, and `0` otherwise. -/
lemma proj_irr {θ : N → ℂ} (hθ : θ ∈ Irr ℂ N) {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (τ : Representation ℂ N U) [IsIrreducible τ]
    (f : τ.IntertwiningMap (res N ρ)) (u : U) :
    proj N ρ θ (f u) = if τ.character = θ then f u else 0 := by
  have hc : (Nat.card N : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let A : U →ₗ[ℂ] U := (θ 1 * (Nat.card N : ℂ)⁻¹) • ∑ y : N, θ y⁻¹ • τ y
  have hA (u : U) : proj N ρ θ (f u) = f (A u) := by
    simp only [proj, A, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [f.isIntertwining]; rfl
  have cls (z y : N) : θ (z * y * z⁻¹) = θ y :=
    virt_conj (AddSubgroup.subset_closure (irr_sub hθ)) z y
  have comm (z : N) : A ∘ₗ τ z = τ z ∘ₗ A := by
    ext u
    simp only [A, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (MulAut.conj z).toEquiv]
    refine Finset.sum_congr rfl fun y _ => ?_
    change θ (z * y * z⁻¹)⁻¹ • τ (z * y * z⁻¹) (τ z u) = _
    rw [show (z * y * z⁻¹)⁻¹ = z * y⁻¹ * z⁻¹ by group, cls, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, inv_mul_cancel_right]
  obtain ⟨c, hc'⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (k := ℂ) (ρ := τ)).2 ⟨A, comm⟩
  have hs (u : U) : A u = c • u :=
    (congrArg (fun F : τ.IntertwiningMap τ => F u) hc').symm
  have tr : c * finrank ℂ U = θ 1 * pr τ.character θ := by
    have h1 : LinearMap.trace ℂ U A = c * finrank ℂ U := by
      rw [show A = c • LinearMap.id from LinearMap.ext hs, map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [← h1]
    simp only [A, map_smul, map_sum, smul_eq_mul, pr, mul_assoc]
    congr 2
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hU : (finrank ℂ U : ℂ) ≠ 0 := by
    have : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) τ.asModule
    exact_mod_cast finrank_pos.ne'
  rw [hA, hs, map_smul]
  split_ifs with e
  · rw [e, pr_self hθ, mul_one, ← e, char_one] at tr
    rw [mul_right_cancel₀ hU (tr.trans (one_mul _).symm), one_smul]
  · have : pr τ.character θ = 0 := by
      obtain ⟨n, σ, _, rfl⟩ := hθ
      exact pr_ne σ τ e
    rw [this, mul_zero] at tr
    rw [(mul_eq_zero.mp tr).resolve_right hU, zero_smul]

omit [N.Normal] in
lemma proj_part {θ θ' : N → ℂ} (hθ : θ ∈ Irr ℂ N) (hθ' : θ' ∈ Irr ℂ N) {v : V}
    (hv : v ∈ part N ρ θ') : proj N ρ θ v = if θ' = θ then v else 0 := by
  unfold part at hv
  induction hv using Submodule.iSup_induction' with
  | mem U v hv =>
    have : IsIrreducible U.1.toRepresentation := by
      obtain ⟨n, σ, _, h⟩ := hθ'
      obtain ⟨e⟩ := iso_of_char σ U.1.toRepresentation (U.2.trans h.symm)
      exact irr_congr _ _ e
    have := proj_irr N ρ hθ U.1.toRepresentation ⟨U.1.toSubmodule.subtype, fun _ => rfl⟩ ⟨v, hv⟩
    rw [U.2] at this
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp

omit [Finite G] [FiniteDimensional ℂ V] in
/-- `gU` for a subrepresentation `U` of the restriction, with the character `y ↦ θ (g⁻¹ y g)`. -/
lemma translate (θ : N → ℂ) (g : G) {v : V} (hv : v ∈ part N ρ θ) :
    ρ g v ∈ part N ρ (cj θ g⁻¹) := by
  unfold part at hv
  induction hv using Submodule.iSup_induction' with
  | mem U v hv =>
    have key (y : N) (u : V) : ρ y.1 (ρ g u) = ρ g (ρ (MulAut.conjNormal g⁻¹ y : N).1 u) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
      congr 2
      rw [MulAut.conjNormal_apply]; group
    let gU : Subrepresentation (res N ρ) := ⟨U.1.toSubmodule.map (ρ g), by
      rintro y _ ⟨u, hu, rfl⟩
      exact ⟨_, U.1.apply_mem_toSubmodule (MulAut.conjNormal g⁻¹ y) hu, (key y u).symm⟩⟩
    have inj : Function.Injective (ρ g) := (ρ.apply_bijective g).1
    let e : U.1.toSubmodule ≃ₗ[ℂ] gU.toSubmodule := Submodule.equivMapOfInjective (ρ g) inj _
    have ch : gU.toRepresentation.character = cj θ g⁻¹ := by
      rw [← U.2]
      ext y
      change LinearMap.trace ℂ _ (gU.toRepresentation y) =
        LinearMap.trace ℂ _ (U.1.toRepresentation (MulAut.conjNormal g⁻¹ y))
      rw [← LinearMap.trace_conj' (U.1.toRepresentation (MulAut.conjNormal g⁻¹ y)) e]
      congr 1
      ext w
      obtain ⟨u, rfl⟩ := e.surjective w
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact key y u
    exact Submodule.mem_iSup_of_mem ⟨gU, ch⟩ ⟨v, hv, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

variable [IsIrreducible ρ]

omit [Finite G] [FiniteDimensional ℂ V] in
/-- The sum of all `g V_θ` is invariant and not `0`, so it is `V`. -/
lemma span (θ : N → ℂ) (h0 : part N ρ θ ≠ ⊥) : ⨆ g : G, part N ρ (cj θ g) = ⊤ := by
  let S : Subrepresentation ρ := ⟨⨆ g : G, part N ρ (cj θ g), by
    intro g v hv
    induction hv using Submodule.iSup_induction' with
    | mem a v hv =>
      have := translate N ρ _ g hv
      rw [cj_mul] at this
      exact Submodule.mem_iSup_of_mem _ this
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy⟩
  rcases eq_bot_or_eq_top S with h | h
  · exfalso
    apply h0
    have h1 : (⨆ g : G, part N ρ (cj θ g)) = ⊥ := congrArg Subrepresentation.toSubmodule h
    have := (iSup_eq_bot.mp h1) 1
    rwa [cj_one] at this
  · exact congrArg Subrepresentation.toSubmodule h

/-- The different characters `θ^g`. -/
def conjugates (θ : N → ℂ) : Finset (N → ℂ) := Finset.univ.image (cj θ)

/-- `V` is the direct sum of the parts: the projections add up to the identity. -/
lemma sum_proj {θ : N → ℂ} (hθ : θ ∈ Irr ℂ N) (h0 : part N ρ θ ≠ ⊥) (v : V) :
    ∑ η ∈ conjugates N θ, proj N ρ η v = v := by
  have hv : v ∈ ⨆ g : G, part N ρ (cj θ g) := by rw [span N ρ θ h0]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem g v hv =>
    rw [Finset.sum_eq_single (cj θ g)]
    · rw [proj_part N ρ (cj_irr N hθ g) (cj_irr N hθ g) hv, ite_eq_left rfl]
    · intro η hη ne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hη
      rw [proj_part N ρ (cj_irr N hθ a) (cj_irr N hθ g) hv, ite_eq_right ne.symm]
    · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ g)) h
  | zero => simp
  | add x y _ _ hx hy => simp_rw [map_add]; rw [Finset.sum_add_distrib, hx, hy]

lemma proj_mem {θ : N → ℂ} (hθ : θ ∈ Irr ℂ N) (h0 : part N ρ θ ≠ ⊥) (v : V) :
    proj N ρ θ v ∈ part N ρ θ := by
  have hv : v ∈ ⨆ g : G, part N ρ (cj θ g) := by rw [span N ρ θ h0]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem g v hv =>
    rw [proj_part N ρ hθ (cj_irr N hθ g) hv]
    split_ifs with e
    · rwa [e] at hv
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- `V_θ` as a representation of `N`. -/
def partN (θ : N → ℂ) : Subrepresentation (res N ρ) := ⟨part N ρ θ, by
  intro y v hv
  unfold part at hv
  induction hv using Submodule.iSup_induction' with
  | mem U v hv => exact Submodule.mem_iSup_of_mem U (U.1.apply_mem_toSubmodule y hv)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb⟩

omit [N.Normal] [IsIrreducible ρ] in
/-- `N` acts on `V_θ` with a multiple of the character `θ`. -/
lemma partN_char {θ : N → ℂ} (hθ : θ ∈ Irr ℂ N) :
    ∃ n : ℕ, ∀ y, (partN N ρ θ).toRepresentation.character y = n * θ y := by
  obtain ⟨n, S, p, j, hS, hp, hj⟩ := splitSimple (partN N ρ θ).toRepresentation
  have ch (i : Fin n) : (S i).toRepresentation.character = θ := by
    by_contra ne
    have := hS i
    have : Nontrivial (S i).toSubmodule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) (S i).toRepresentation.asModule
    obtain ⟨u, hu⟩ := exists_ne (0 : (S i).toSubmodule)
    let f : (S i).toRepresentation.IntertwiningMap (res N ρ) :=
      ⟨(part N ρ θ).subtype.comp (S i).toSubmodule.subtype, fun _ => rfl⟩
    have h1 := proj_irr N ρ hθ _ f u
    have h2 : proj N ρ θ (f u) = u.1.1 := by
      rw [show f u = u.1.1 from rfl, proj_part N ρ hθ hθ u.1.2, ite_eq_left rfl]
    rw [ite_eq_right ne, h2] at h1
    exact hu (Subtype.ext (Subtype.ext h1))
  refine ⟨n, fun y => ?_⟩
  rw [character, splitTrace (fun i => (p i).toLinearMap) (fun i => (j i).toLinearMap) hj]
  have (i : Fin n) : LinearMap.trace ℂ _ ((p i).toLinearMap.comp
      (((partN N ρ θ).toRepresentation y).comp (j i).toLinearMap)) = θ y := by
    refine Eq.trans ?_ (congrFun (ch i) y)
    unfold character
    congr 1
    apply LinearMap.ext
    intro u
    change p i ((partN N ρ θ).toRepresentation y (j i u)) = _
    rw [(p i).isIntertwining, hp]
  simp_rw [this]
  simp

omit [Finite G] [IsIrreducible ρ] in
/-- All `g V_θ` have the same dimension. -/
lemma dim_cj (θ : N → ℂ) (g : G) : finrank ℂ (part N ρ (cj θ g)) = finrank ℂ (part N ρ θ) := by
  have le (η : N → ℂ) (a : G) : finrank ℂ (part N ρ η) ≤ finrank ℂ (part N ρ (cj η a)) := by
    let f : part N ρ η →ₗ[ℂ] part N ρ (cj η a) := (ρ a⁻¹).restrict fun v hv => by
      simpa using translate N ρ η a⁻¹ hv
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun u v h => ?_
    exact Subtype.ext ((ρ.apply_bijective a⁻¹).1 (congrArg Subtype.val h))
  refine le_antisymm ?_ (le θ g)
  have := le (cj θ g) g⁻¹
  rwa [cj_mul, mul_inv_cancel, cj_one] at this

/-- The trace is the sum of the traces on the parts. -/
lemma char_sum {θ : N → ℂ} (hθ : θ ∈ Irr ℂ N) (h0 : part N ρ θ ≠ ⊥)
    (h0' : ∀ g, part N ρ (cj θ g) ≠ ⊥) (y : N) :
    ρ.character y.1 = ∑ η ∈ conjugates N θ, (partN N ρ η).toRepresentation.character y := by
  have hη (η : conjugates N θ) : η.1 ∈ Irr ℂ N ∧ part N ρ η.1 ≠ ⊥ := by
    obtain ⟨a, _, h⟩ := Finset.mem_image.mp η.2
    rw [← h]; exact ⟨cj_irr N hθ a, h0' a⟩
  rw [← Finset.sum_coe_sort, character,
    splitTrace (I := conjugates N θ) (U := fun η => part N ρ η.1)
    (fun η => (proj N ρ η.1).codRestrict _ (proj_mem N ρ (hη η).1 (hη η).2))
    (fun η => (part N ρ η.1).subtype)
    (fun v => (Finset.sum_coe_sort _ (fun η => proj N ρ η v)).trans (sum_proj N ρ hθ h0 v))]
  refine Finset.sum_congr rfl fun η _ => ?_
  unfold character
  congr 1
  ext v
  change proj N ρ η.1 (ρ y.1 v.1) = ρ y.1 v.1
  have : ρ y.1 v.1 ∈ part N ρ η.1 := (partN N ρ η.1).apply_mem_toSubmodule y v.2
  rw [proj_part N ρ (hη η).1 (hη η).1 this, ite_eq_left rfl]

omit [Finite G] in
/-- The number of conjugates is the index of the stabiliser. -/
lemma card_range (θ : N → ℂ) : Nat.card (Set.range (cj θ)) = (stab N θ).index := by
  let F : G ⧸ stab N θ → Set.range (cj θ) := Quotient.lift (fun g => ⟨cj θ g⁻¹, g⁻¹, rfl⟩) (by
    intro a b h
    have h1 : cj θ (a⁻¹ * b) = θ := QuotientGroup.leftRel_apply.mp h
    apply Subtype.ext
    change cj θ a⁻¹ = cj θ b⁻¹
    conv_rhs => rw [← h1, cj_mul]
    simp)
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · intro a b
    refine Quotient.inductionOn₂ a b fun a b h => Quotient.sound ?_
    have h1 : cj θ a⁻¹ = cj θ b⁻¹ := congrArg Subtype.val h
    apply QuotientGroup.leftRel_apply.mpr
    change cj θ (a⁻¹ * b) = θ
    rw [← cj_mul, h1, cj_mul, inv_mul_cancel, cj_one]
  · rintro ⟨_, g, rfl⟩
    exact ⟨QuotientGroup.mk g⁻¹, Subtype.ext (congrArg (cj θ) (inv_inv g))⟩

lemma card_conjugates (θ : N → ℂ) : (conjugates N θ).card = (stab N θ).index := by
  rw [← card_range, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext; simp [conjugates]

section Theorem
variable (U : Subrepresentation (res N ρ)) [IsIrreducible U.toRepresentation]

omit [Finite G] [N.Normal] [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma part_ne : part N ρ U.toRepresentation.character ≠ ⊥ := by
  intro h
  have : Nontrivial U.toSubmodule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) U.toRepresentation.asModule
  obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
  have : u.1 ∈ part N ρ U.toRepresentation.character :=
    Submodule.mem_iSup_of_mem ⟨U, rfl⟩ u.2
  rw [h] at this
  exact hu (Subtype.ext this)

/-- `grp.induction.clifford.proof`, part (a). The conjugates of `θ` are `[G:T]` in number, and the
restriction of the character is a positive multiple of their sum. -/
theorem partA :
    (conjugates N U.toRepresentation.character).card = (stab N U.toRepresentation.character).index ∧
    ∃ e : ℕ, 1 ≤ e ∧ ∀ y : N, ρ.character y.1 =
      e * ∑ η ∈ conjugates N U.toRepresentation.character, η y := by
  set θ := U.toRepresentation.character with hdef
  have hθ : θ ∈ Irr ℂ N := irr_mem _
  have h0 : part N ρ θ ≠ ⊥ := part_ne N ρ U
  have pos : 0 < finrank ℂ (part N ρ θ) := by
    rw [Module.finrank_pos_iff]; exact Submodule.nontrivial_iff_ne_bot.mpr h0
  have h0' (g : G) : part N ρ (cj θ g) ≠ ⊥ := by
    rw [← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := ℂ), dim_cj]
    exact pos
  refine ⟨card_conjugates N θ, ?_⟩
  obtain ⟨e, he⟩ := partN_char N ρ hθ
  have dim (η : N → ℂ) : (partN N ρ η).toRepresentation.character 1 = finrank ℂ (part N ρ η) :=
    char_one _
  obtain ⟨d, hd, hd'⟩ := irr_one hθ
  refine ⟨e, ?_, fun y => ?_⟩
  · by_contra! q
    have := he 1
    rw [dim, show e = 0 by omega, Nat.cast_zero, zero_mul] at this
    exact pos.ne' (by exact_mod_cast this)
  · rw [char_sum N ρ hθ h0 h0', Finset.mul_sum]
    refine Finset.sum_congr rfl fun η hη => ?_
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hη
    obtain ⟨e', he'⟩ := partN_char N ρ (cj_irr N hθ g)
    have h1 := he' 1
    rw [dim, dim_cj, ← dim, he 1, cj_val, hd'] at h1
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [he', mul_right_cancel₀ hd0 h1]

/-- `V_θ` as a representation of the stabiliser `T`. -/
def partT (θ : N → ℂ) : Subrepresentation (ρ.comp (stab N θ).subtype) := ⟨part N ρ θ, by
  intro t v hv
  have := translate N ρ θ t.1 hv
  rwa [show cj θ t.1⁻¹ = θ from (stab N θ).inv_mem t.2] at this⟩

omit [FiniteDimensional ℂ V] [IsIrreducible ρ] in
/-- The projection and `g` : `π_θ ∘ g = g ∘ π_{θ^g}`. -/
lemma proj_move (θ : N → ℂ) (g : G) (v : V) :
    proj N ρ θ (ρ g v) = ρ g (proj N ρ (cj θ g) v) := by
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, cj_val]
  congr 1
  rw [← Equiv.sum_comp (MulAut.conjNormal g : MulAut N).toEquiv]
  refine Finset.sum_congr rfl fun y _ => ?_
  change θ (MulAut.conjNormal g y)⁻¹ • ρ (MulAut.conjNormal g y : N).1 (ρ g v) = _
  rw [← map_inv]
  change cj θ g y⁻¹ • _ = _
  congr 1
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 2
  rw [MulAut.conjNormal_apply]; group

/-- `grp.induction.clifford.proof`, part (b): `V_θ` is an irreducible representation of `T`, and
`V` is induced from it by `v ↦ (g ↦ π (g v))`. -/
theorem partB :
    IsIrreducible (partT N ρ U.toRepresentation.character).toRepresentation ∧
    Nonempty (ρ.Equiv (coind (stab N U.toRepresentation.character).subtype
      (partT N ρ U.toRepresentation.character).toRepresentation)) := by
  have hcard := (partA N ρ U).1
  set θ := U.toRepresentation.character with hdef
  have hθ : θ ∈ Irr ℂ N := irr_mem _
  have h0 : part N ρ θ ≠ ⊥ := part_ne N ρ U
  have h0' (g : G) : part N ρ (cj θ g) ≠ ⊥ := by
    rw [← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := ℂ), dim_cj,
      Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr h0
  let T := stab N θ
  let σ := (partT N ρ θ).toRepresentation
  let π : V →ₗ[ℂ] part N ρ θ := (proj N ρ θ).codRestrict _ (proj_mem N ρ hθ h0)
  have hπ (t : T) (v : V) : π (ρ t.1 v) = σ t (π v) := by
    apply Subtype.ext
    change proj N ρ θ (ρ t.1 v) = ρ t.1 (proj N ρ θ v)
    rw [proj_move, show cj θ t.1 = θ from t.2]
  constructor
  · -- a subrepresentation `A` of `V_θ` gives the vectors `v` with `π (g v) ∈ A` for all `g`
    have nt : Nontrivial (Subrepresentation σ) :=
      ⟨⊥, ⊤, fun h => by
        have : Nontrivial (part N ρ θ) := Submodule.nontrivial_iff_ne_bot.mpr h0
        exact (bot_ne_top : (⊥ : Submodule ℂ (part N ρ θ)) ≠ ⊤)
          (congrArg Subrepresentation.toSubmodule h)⟩
    refine { eq_bot_or_eq_top := fun A => ?_ }
    let I : Subrepresentation ρ :=
      ⟨⨅ g : G, A.toSubmodule.comap (π.comp (ρ g)), by
        intro g v hv
        rw [Submodule.mem_iInf] at hv ⊢
        intro a
        have := hv (a * g)
        rw [map_mul] at this
        exact this⟩
    have hI (v : V) : v ∈ I.toSubmodule ↔ ∀ g : G, π (ρ g v) ∈ A.toSubmodule := Submodule.mem_iInf _
    rcases eq_bot_or_eq_top I with h | h
    · left
      apply Subrepresentation.toSubmodule_injective
      refine (Submodule.eq_bot_iff _).mpr fun a ha => ?_
      have : a.1 ∈ I.toSubmodule := by
        rw [hI]
        intro g
        by_cases hg : g ∈ T
        · rw [hπ ⟨g, hg⟩]
          have : π a.1 = a := Subtype.ext (by
            change proj N ρ θ a.1 = a.1
            rw [proj_part N ρ hθ hθ a.2, ite_eq_left rfl])
          rw [this]
          exact A.apply_mem_toSubmodule _ ha
        · have : π (ρ g a.1) = 0 := Subtype.ext (by
            change proj N ρ θ (ρ g a.1) = 0
            rw [proj_move, proj_part N ρ (cj_irr N hθ g) hθ a.2, ite_eq_right (fun e => hg e.symm),
              map_zero])
          rw [this]; exact zero_mem _
      rw [h] at this
      exact Subtype.ext this
    · right
      apply Subrepresentation.toSubmodule_injective
      refine Submodule.eq_top_iff'.mpr fun a => ?_
      have h1 : a.1 ∈ I.toSubmodule := by rw [h]; trivial
      have h2 := (hI _).mp h1 1
      have : π (ρ 1 a.1) = a := Subtype.ext (by
        change proj N ρ θ (ρ 1 a.1) = a.1
        rw [map_one, one_apply_eq_self, proj_part N ρ hθ hθ a.2, ite_eq_left rfl])
      rwa [this] at h2
  · let F : ρ.IntertwiningMap (coind T.subtype σ) :=
      { toFun := fun v => ⟨fun g => π (ρ g v), fun t g => by
          change π (ρ (t.1 * g) v) = σ t (π (ρ g v))
          rw [map_mul, ← hπ]; rfl⟩
        map_add' := fun a b => Subtype.ext (funext fun g => by
          change π (ρ g (a + b)) = π (ρ g a) + π (ρ g b)
          rw [map_add, map_add])
        map_smul' := fun a b => Subtype.ext (funext fun g => by
          change π (ρ g (a • b)) = a • π (ρ g b)
          rw [map_smul, map_smul])
        isIntertwining' := fun x => by
          ext v g
          change (π (ρ g (ρ x v))).1 = (π (ρ (g * x) v)).1
          rw [map_mul]; rfl }
    have inj : Function.Injective F := by
      refine (injective_iff_map_eq_zero F).mpr fun v hv => ?_
      rw [← sum_proj N ρ hθ h0 v]
      refine Finset.sum_eq_zero fun η hη => ?_
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hη
      have h1 : π (ρ g v) = 0 := congrArg (fun f : coindV T.subtype σ => f.1 g) hv
      have h2 : proj N ρ θ (ρ g v) = 0 := congrArg Subtype.val h1
      rw [proj_move] at h2
      exact (ρ.apply_bijective g).1 (h2.trans (map_zero _).symm)
    have d1 : (finrank ℂ V : ℂ) = T.index * finrank ℂ (part N ρ θ) := by
      rw [← char_one ρ, ← hcard]
      have := char_sum N ρ hθ h0 h0' 1
      rw [show ((1 : N) : G) = 1 from rfl] at this
      rw [this, Finset.sum_congr rfl (g := fun _ => (finrank ℂ (part N ρ θ) : ℂ))]
      · simp
      · intro η hη
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hη
        rw [← dim_cj N ρ θ g]
        exact char_one _
    have d2 : (finrank ℂ (coindV T.subtype σ) : ℂ) = T.index * finrank ℂ (part N ρ θ) := by
      rw [← char_one (coind T.subtype σ), coind_character, ind_one _ Subtype.val_injective,
        char_one, ← T.card_mul_index]
      have : (Nat.card T : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      push_cast
      field_simp
      rfl
    have d : finrank ℂ V = finrank ℂ (coindV T.subtype σ) := by exact_mod_cast d1.trans d2.symm
    exact ⟨IntertwiningMap.ofBijective F
      ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) d).mp inj⟩⟩

end Theorem
end Arche.Lessons.Induction.Clifford
