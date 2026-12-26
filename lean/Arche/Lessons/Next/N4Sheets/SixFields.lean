import Arche.Lessons.Next.N4Sheets.SixFieldsAlgebra
import Arche.Lessons.Next.N4Sheets.FalseNoFixedPoints
import Arche.Lessons.Next.N4Sheets.SharedC
import Arche.Lessons.Coverings.HomotopyLifting

set_option autoImplicit false

/-! `top.sheets.six-fields`: the coverings between `Ê` and the plane without two points belong to the
subgroups of `G`, as the fields of `SixFieldsAlgebra.lean` do. -/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Sheets.SixFields
open Set Topology IntermediateField
open Arche.Lessons.Next.N4Sheets.Cubic Arche.Lessons.Next.N4Sheets.SixFieldsAlgebra
open Arche.Lessons.Next.N4Sheets.SharedC (Orb down mk_eq)
open Arche.Lessons.Coverings

/-! ### Step 2 -/

/-- `g` is the map to the space of orbits of `G`, and `G` moves small sets off themselves. -/
lemma orbits : IsQuotientCoveringMap gB G :=
  FalseNoFixedPoints.finite_free free
    (gB_local.isOpenMap.isQuotientMap gB_local.continuous gB_surj) gB_eq

/-- The map `Ê/H → B` that `g` induces. -/
abbrev below (H : Subgroup G) : Orb Ehat H → B := down orbits H

instance (H : Subgroup G) : PathConnectedSpace (Orb Ehat H) :=
  Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'

/-- The sheets belong to the cosets `Hφ`. -/
lemma below_card (H : Subgroup G) (b : B) : (below H ⁻¹' {b}).ncard = H.index := by
  obtain ⟨u, rfl⟩ := gB_surj b
  let F : Quotient (QuotientGroup.rightRel H) → Orb Ehat H :=
    Quotient.lift (fun a : G => ⟦a • u⟧) (by
      intro a a' h
      refine (mk_eq H _ _).2 ⟨a * a'⁻¹, ?_, by rw [← mul_smul, inv_mul_cancel_right]⟩
      have := H.inv_mem (QuotientGroup.rightRel_apply.1 h)
      rwa [mul_inv_rev, inv_inv] at this)
  have inj : Function.Injective F := by
    rintro ⟨a⟩ ⟨a'⟩ h
    obtain ⟨k, hk, e⟩ := (mk_eq H _ _).1 h
    rw [← mul_smul] at e
    have e := smul_inj e
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    rw [← e, mul_inv_rev, mul_inv_cancel_left]
    exact H.inv_mem hk
  have img : below H ⁻¹' {gB u} = range F := by
    ext x
    constructor
    · obtain ⟨v⟩ := x
      intro h
      obtain ⟨a, rfl⟩ := gB_eq.1 h
      exact ⟨⟦a⟧, rfl⟩
    · rintro ⟨⟨a⟩, rfl⟩
      exact gB_smul a u
  rw [img, ← image_univ, ncard_image_of_injective _ inj, ncard_univ]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)

/-! ### Step 3 -/

/-- An open continuous map of `Ê` onto `M` that is constant exactly on the orbits of `H` gives a
homeomorphism of `Ê/H` with `M`. -/
lemma induced {M : Type*} [TopologicalSpace M] {H : Subgroup G} {s : Ehat → M} (cs : Continuous s)
    (os : IsOpenMap s) (sur : Function.Surjective s)
    (eq : ∀ u v, s u = s v ↔ ∃ a ∈ H, a • v = u) :
    ∃ F : Orb Ehat H ≃ₜ M, ∀ u, F ⟦u⟧ = s u := by
  let F : Orb Ehat H → M := Quotient.lift s fun u v h =>
    (eq u v).2 ((mk_eq H u v).1 (Quotient.sound h))
  have cF : Continuous F := cs.quotient_lift _
  have oF : IsOpenMap F := by
    intro S o
    have : F '' S = s '' (Quotient.mk _ ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨⟨a⟩, m, rfl⟩; exact ⟨a, m, rfl⟩
      · rintro ⟨a, m, rfl⟩; exact ⟨_, m, rfl⟩
    rw [this]
    exact os _ (o.preimage continuous_quotient_mk')
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨u⟩ ⟨v⟩ h
      exact (mk_eq H u v).2 ((eq u v).1 h)
    · intro x
      obtain ⟨u, rfl⟩ := sur x
      exact ⟨⟦u⟧, rfl⟩
  exact ⟨(Equiv.ofBijective F bij).toHomeomorphOfContinuousOpen cF oF, fun _ => rfl⟩

/-- For two elements: the map `u ↦ r(ω^k u)`. -/
lemma two (k : ZMod 3) : ∃ F : Orb Ehat (refl k) ≃ₜ E, fE ∘ F = below (refl k) ∧
    ∀ u, (F ⟦u⟧ : ℂ) = Cubic.r (ω ^ k.val * u) := by
  let t : G := .r k
  have os : IsOpenMap fun u : Ehat => rE (t • u) :=
    rE_local.isOpenMap.comp (Homeomorph.smul t).isOpenMap
  obtain ⟨F, hF⟩ := induced (H := refl k) (rE_local.continuous.comp (continuous_const_smul t)) os
    (rE_surj.comp (MulAction.surjective t)) (fun u v => by
      have hv := v.2.1
      have := w_ne k
      have cube := w_cube k
      have flip : ((DihedralGroup.sr (-k) : G) • v).1 = w k / v := by
        rw [sr_smul, ← zero_sub, w_sub, w_zero]; field_simp
      refine Subtype.ext_iff.trans ((r_eq (t • u).2.1 (t • v).2.1).trans ?_)
      have e : (∃ a ∈ refl k, a • v = u) ↔ v = u ∨ (DihedralGroup.sr (-k) : G) • v = u := by
        constructor
        · rintro ⟨a, rfl | rfl, h⟩
          · exact .inl (by rwa [one_smul] at h)
          · exact .inr h
        · rintro (h | h)
          · exact ⟨1, .inl rfl, by rwa [one_smul]⟩
          · exact ⟨_, .inr rfl, h⟩
      rw [e, Subtype.ext_iff, Subtype.ext_iff, flip]
      change w k * u.1 = w k * v ∨ w k * u.1 = 1 / (w k * v) ↔ _
      refine or_congr ⟨fun h => (mul_left_cancel₀ this h).symm, fun h => by rw [h]⟩ ?_
      have e2 : 1 / (w k * v.1) = w k * (w k / v) := by
        field_simp; linear_combination -cube
      rw [e2]
      exact ⟨fun h => (mul_left_cancel₀ this h).symm, fun h => by rw [h]⟩)
  refine ⟨F, funext ?_, fun u => congrArg Subtype.val (hF u)⟩
  rintro ⟨u⟩
  exact (congrArg fE (hF u)).trans ((congrFun fE_rE (t • u)).trans (gB_smul t u))

/-- The plane without `0`, `1` and `-1`. -/
abbrev V : Set ℂ := {0, 1, -1}ᶜ

lemma cube_mem {u : ℂ} : u ^ 3 ∈ V ↔ u ∈ Ehat := by
  have : u ^ 6 - 1 = (u ^ 3 - 1) * (u ^ 3 + 1) := by ring
  change _ ↔ u ≠ 0 ∧ u ^ 6 ≠ 1
  rw [← sub_ne_zero (a := u ^ 6), this]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, not_or]

/-- The covering `v ↦ v + 1/v`. -/
def kB (v : V) : B := ⟨Cubic.r v, by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v.1 (n := 3) (by norm_num)
  have h : u ∈ Ehat := cube_mem.1 (hu ▸ v.2)
  rw [← hu]
  exact (g_mem h.1).2 h.2⟩

/-- The map `u ↦ u³`. -/
def cube (u : Ehat) : V := ⟨u.1 ^ 3, cube_mem.2 u.2⟩

lemma cube_local : IsLocalHomeomorph cube :=
  SharedA.restrict_local (f := fun u : ℂ => u ^ 3) ehat_open (toFinite _).isClosed.isOpen_compl
    (local_homeo (fun u _ => hasStrictDerivAt_pow 3 u) fun _ hu =>
      mul_ne_zero (by norm_num) (pow_ne_zero _ hu.1)) cube fun _ => rfl

lemma three : ∃ F : Orb Ehat rot ≃ₜ V, kB ∘ F = below rot ∧ ∀ u, (F ⟦u⟧ : ℂ) = u.1 ^ 3 := by
  obtain ⟨F, hF⟩ := induced (H := rot) cube_local.continuous cube_local.isOpenMap
    (fun v => by
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq v.1 (n := 3) (by norm_num)
      exact ⟨⟨u, cube_mem.1 (hu ▸ v.2)⟩, Subtype.ext hu⟩)
    (fun u v => by
      constructor
      · intro h
        obtain ⟨k, hk⟩ := cube_roots v.2.1 (congrArg Subtype.val h)
        exact ⟨.r k, ⟨k, rfl⟩, Subtype.ext hk.symm⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        apply Subtype.ext
        change (w k * v.1) ^ 3 = v.1 ^ 3
        rw [mul_pow, w_cube, one_mul])
  refine ⟨F, funext ?_, fun u => congrArg Subtype.val (hF u)⟩
  rintro ⟨u⟩
  exact (congrArg kB (hF u)).trans (Subtype.ext (g_eq u.1).symm)

/-! ### Step 4 -/

section
variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {q : M → B}
  (cov : IsCoveringMap q) {s : Ehat → M} (cs : Continuous s) (hs : q ∘ s = gB)

include cov cs hs in
omit [PathConnectedSpace M] in
/-- Two lifts of `g` that agree at one point are equal. -/
lemma agree {a : G} {u : Ehat} (h : s (a • u) = s u) (v : Ehat) : s (a • v) = s v :=
  congrFun (UniqueLift.uniqueLift cov (cs.comp (continuous_const_smul a)) cs
    (by rw [← Function.comp_assoc, hs]; exact funext (gB_smul a)) u h) v

/-- The maps that do not change `s`. -/
def keeps : Subgroup G where
  carrier := {a | ∀ u, s (a • u) = s u}
  one_mem' u := by rw [one_smul]
  mul_mem' ha hb u := by rw [mul_smul, ha, hb]
  inv_mem' {a} ha u := by rw [← ha (a⁻¹ • u), smul_inv_smul]

include cov cs hs in
lemma onto : Function.Surjective s := by
  intro m
  obtain ⟨u⟩ : Nonempty Ehat := inferInstance
  let β := PathConnectedSpace.somePath (s u) m
  obtain ⟨b, ⟨hb, b0⟩, -⟩ := HomotopyLifting.path gB_covering
    ((⟨q, cov.continuous⟩ : C(M, B)).comp β.toContinuousMap) u
    ((congrFun hs u).symm.trans (congrArg q β.source.symm))
  have := UniqueLift.uniqueLift cov (cs.comp b.continuous) β.continuous
    (by rw [← Function.comp_assoc, hs]; exact hb) 0
    ((congrArg s b0).trans β.source.symm)
  exact ⟨b 1, (congrFun this 1).trans β.target⟩

include cov cs hs in
theorem partC : ∃! H : Subgroup G, ∃! F : Orb Ehat H ≃ₜ M, q ∘ F = below H ∧ ∀ u, F ⟦u⟧ = s u := by
  have loc : IsLocalHomeomorph s :=
    IsLocalHomeomorph.of_comp (g := q) (hs ▸ gB_local) cov.isLocalHomeomorph cs
  have uniq (H : Subgroup G) (F : Orb Ehat H ≃ₜ M) (hF : ∀ u, F ⟦u⟧ = s u) :
      ∃! F : Orb Ehat H ≃ₜ M, q ∘ F = below H ∧ ∀ u, F ⟦u⟧ = s u := by
    refine ⟨F, ⟨funext ?_, hF⟩, fun F' h => Homeomorph.ext ?_⟩
    · rintro ⟨u⟩; exact (congrArg q (hF u)).trans (congrFun hs u)
    · rintro ⟨u⟩; exact (h.2 u).trans (hF u).symm
  refine ⟨keeps (s := s), ?_, ?_⟩
  · obtain ⟨F, hF⟩ := induced (H := keeps (s := s)) cs loc.isOpenMap (onto cov cs hs) (fun u v => by
      constructor
      · intro h
        have hg : gB u = gB v := by
          rw [← hs]; exact congrArg q h
        obtain ⟨a, rfl⟩ := gB_eq.1 hg
        exact ⟨a, agree cov cs hs h, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha v)
    exact uniq _ F hF
  · rintro H ⟨F, ⟨-, hF⟩, -⟩
    -- `H` is determined by the orbit of one point
    obtain ⟨u⟩ : Nonempty Ehat := inferInstance
    ext a
    have : s (a • u) = s u ↔ a ∈ H := by
      rw [← hF, ← hF, F.injective.eq_iff, mk_eq]
      exact ⟨fun ⟨b, hb, e⟩ => smul_inj e ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    rw [← this]
    exact ⟨fun h => agree cov cs hs h, fun h => h u⟩
end

/-- `top.sheets.six-fields.proof`. The element `r i` of `G` is the map `u ↦ ωⁱu`, and `sr i` is the map
`u ↦ 1/(ωⁱu)`. The group acts on `Ê` by these maps and on `L = ℂ(u)` by `F ↦ F ∘ a⁻¹`, which is `ρ a`.
`fixed H` is the field `L^H`, and `below H` is the map `Ê/H → B`. -/
theorem sixFields :
    -- the group
    ((∀ i (u : Ehat), ((DihedralGroup.r i : G) • u : Ehat).1 = ω ^ i.val * u ∧
        ((DihedralGroup.sr i : G) • u : Ehat).1 = (ω ^ i.val * u)⁻¹) ∧
      (∀ i, ρ (.r i) X = c (ω ^ (-i).val) * X ∧ ρ (.sr i) X = (c (ω ^ i.val) * X)⁻¹) ∧
      (∀ k (a : G), a ∈ refl k ↔ a = 1 ∨ a = .sr (-k)) ∧
      (∀ a : G, a ∈ rot ↔ ∃ i, .r i = a) ∧ K = ℂ⟮(X ^ 3 + 1 / X ^ 3 : L)⟯) ∧
    -- (a)
    (IsGalois K L ∧ Module.finrank K L = 6 ∧ Function.Bijective ρ ∧
      Nonempty (Gal(L/K) ≃* Equiv.Perm (Fin 3)) ∧
      Nat.card (Subgroup G) = 6 ∧ Nat.card (IntermediateField K L) = 6 ∧
      (∀ H x, x ∈ fixed H ↔ ∀ a ∈ H, ρ a x = x) ∧ Function.Bijective fixed ∧
      (∀ H, H = ⊥ ∨ (∃ k, H = refl k) ∨ H = rot ∨ H = ⊤) ∧
      ((fixed ⊥).restrictScalars ℂ = ℂ⟮X⟯ ∧ Module.finrank K (fixed ⊥) = 6) ∧
      (∀ k, (fixed (refl k)).restrictScalars ℂ =
          ℂ⟮c (ω ^ k.val) * X + 1 / (c (ω ^ k.val) * X)⟯ ∧
        Module.finrank K (fixed (refl k)) = 3) ∧
      ((fixed rot).restrictScalars ℂ = ℂ⟮X ^ 3⟯ ∧ Module.finrank K (fixed rot) = 2) ∧
      (fixed ⊤).restrictScalars ℂ = K ∧ Module.finrank K (fixed ⊤) = 1) ∧
    -- (b)
    ((∀ H, IsCoveringMap (below H) ∧ PathConnectedSpace (Orb Ehat H) ∧ (∀ u, below H ⟦u⟧ = gB u) ∧
        ∀ b, (below H ⁻¹' {b}).ncard = Module.finrank K (fixed H)) ∧
      (∀ k, ∃ F : Orb Ehat (refl k) ≃ₜ E, fE ∘ F = below (refl k)) ∧
      ∃ F : Orb Ehat rot ≃ₜ V, kB ∘ F = below rot) ∧
    -- (c)
    ∀ (M : Type*) [TopologicalSpace M] [PathConnectedSpace M] (q : M → B), IsCoveringMap q →
      ∀ s : Ehat → M, Continuous s → q ∘ s = gB →
        ∃! H : Subgroup G, ∃! F : Orb Ehat H ≃ₜ M, q ∘ F = below H ∧ ∀ u, F ⟦u⟧ = s u := by
  have index (H : Subgroup G) {m n : ℕ} (h : Nat.card H = m) (hm : n * m = 6) (h0 : 0 < m) :
      Module.finrank K (fixed H) = n := by
    rw [fixed_degree]
    have := H.index_mul_card
    rw [card_G, h, ← hm] at this
    exact Nat.eq_of_mul_eq_mul_right h0 this
  refine ⟨⟨fun i u => ⟨rfl, rfl⟩, fun i => ⟨sub_X _, sub_X _⟩, fun _ _ => mem_refl, fun _ => mem_rot,
      rfl⟩,
    ⟨galois, degree_six.1, ρIso.bijective,
      ⟨ρIso.symm.trans (MulEquiv.ofBijective perm perm_bij)⟩, card_subgroups,
      (Nat.card_congr (Equiv.ofBijective _ fixed_bij)).symm.trans card_subgroups,
      fun H x => mem_fixed, fixed_bij, subgroups,
      ⟨field_bot, index _ Subgroup.card_bot (by norm_num) (by norm_num)⟩,
      fun k => ⟨field_refl k, index _ (card_refl k) (by norm_num) (by norm_num)⟩,
      ⟨field_rot, index _ card_rot (by norm_num) (by norm_num)⟩, ?_,
      index _ (Subgroup.card_top.trans card_G) (by norm_num) (by norm_num)⟩,
    ⟨fun H => ⟨SharedC.cover orbits H, inferInstance, fun _ => rfl,
      fun b => (below_card H b).trans (fixed_degree H).symm⟩,
      fun k => (two k).imp fun _ h => h.1, three.imp fun _ h => h.1⟩,
    fun M _ _ q cov s cs hs => partC cov cs hs⟩
  rw [field_top]
  ext x
  rw [mem_restrictScalars, mem_bot]
  exact ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

end Arche.Lessons.Next.N4Sheets.SixFields
