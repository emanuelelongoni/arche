import Arche.Lessons.Homological.BaerSum
import Arche.Lessons.Next.N9Extensions.Move
import Mathlib.LinearAlgebra.FreeModule.PID

/-! `mod.glue.towers.proof`: when a module with three given layers exists. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Towers

open Function Move
open Arche.Lessons.Homological SharedA Lifting Long BaerSum
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u v w

section Tower

variable {R : Type u} [CommRing R]
variable {A B C : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- Let `S` be the extension `0 → A → X → B → 0` and `Y` an extension of `C` by `B`. An extension
`T` of `C` by `X`, with the middle module `E`, is a tower for them if `0 → X/A → E/A → C → 0` is
equivalent to `Y`: there is an isomorphism of `E/A` with the middle of `Y` that maps the class of
`x ∈ X` to the image of `x` in `B` and commutes with the maps to `C`. -/
def IsTower (S : Extension R A B) (Y : Extension R B C) (T : Extension R S.E C) : Prop :=
  ∃ h : (T.E ⧸ (T.i ∘ₗ S.i).range) ≃ₗ[R] Y.E,
    (∀ x : S.E, h ((T.i ∘ₗ S.i).range.mkQ (T.i x)) = Y.i (S.p x)) ∧
      ∀ e : T.E, Y.p (h ((T.i ∘ₗ S.i).range.mkQ e)) = T.p e

/-- The extension `hE` of `mod.glue.move`. -/
def push (S : Extension R A C) (h : A →ₗ[R] B) : Extension R B C where
  E := Push S.i h
  i := pushI S.i h
  p := pushP S.i h S.p S.exact
  inj := (push_extension S.inj S.exact S.surj h).1
  exact := (push_extension S.inj S.exact S.surj h).2.1
  surj := (push_extension S.inj S.exact S.surj h).2.2

variable (S : Extension R A B) (Y : Extension R B C) (T : Extension R S.E C)

/-! ### Step 1: dividing by `A` -/

/-- The map `E → qE`, `e ↦ [(0, e)]`. -/
def toPush : T.E →ₗ[R] Push T.i S.p := (relations T.i S.p).mkQ ∘ₗ LinearMap.inr R B T.E

/-- It is surjective, because `[(b, e)] = [(0, x + e)]` for `q x = b`. -/
theorem toPush_surjective : Surjective (toPush S T) := by
  intro z
  obtain ⟨b, e, rfl⟩ := exists_mk T.i S.p z
  obtain ⟨x, rfl⟩ := S.surj b
  exact ⟨T.i x + e, (mk_eq_iff T.i S.p).mpr ⟨-x, by simp⟩⟩

/-- Its kernel is `A`. -/
theorem ker_toPush : (toPush S T).ker = (T.i ∘ₗ S.i).range := by
  ext e
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro he
    obtain ⟨x, h₁, h₂⟩ := (mk_eq_iff T.i S.p (a := 0) (b := 0) (e := e) (f := 0)).mp
      (he.trans (map_zero (relations T.i S.p).mkQ).symm)
    rw [sub_zero] at h₁ h₂
    obtain ⟨a, ha⟩ := (S.exact (-x)).mp (by rw [map_neg, h₁, neg_zero])
    exact ⟨a, by rw [LinearMap.comp_apply, ha, map_neg, h₂]⟩
  · rintro ⟨a, rfl⟩
    change mk T.i S.p 0 (T.i (S.i a)) = 0
    rw [mk_bottom, S.exact.apply_apply_eq_zero]
    exact map_zero (relations T.i S.p).mkQ

/-- `E/A ≅ qE`. -/
def quotientEquiv : (T.E ⧸ (T.i ∘ₗ S.i).range) ≃ₗ[R] (push T S.p).E :=
  (Submodule.quotEquivOfEq _ _ (ker_toPush S T).symm).trans
    ((toPush S T).quotKerEquivOfSurjective (toPush_surjective S T))

/-- `E/A ≅ qE` commutes with the maps from `B` and to `C`, so `E` is a tower if and only if `qE` is
equivalent to `Y`. -/
theorem isTower_iff : IsTower S Y T ↔ push T S.p ≈ Y := by
  have l (x : S.E) : quotientEquiv S T ((T.i ∘ₗ S.i).range.mkQ (T.i x)) = (push T S.p).i (S.p x) :=
    mk_bottom T.i S.p x
  have r (e : T.E) : (push T S.p).p (quotientEquiv S T ((T.i ∘ₗ S.i).range.mkQ e)) = T.p e := rfl
  constructor
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨(quotientEquiv S T).symm.trans h, fun b => ?_, fun z => ?_⟩
    · obtain ⟨x, rfl⟩ := S.surj b
      rw [← l, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h₁]
    · obtain ⟨y, rfl⟩ := (quotientEquiv S T).surjective z
      obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h₂, r]
  · rintro ⟨h, h₁, h₂⟩
    exact ⟨(quotientEquiv S T).trans h, fun x => by rw [LinearEquiv.trans_apply, l, h₁],
      fun e => by rw [LinearEquiv.trans_apply, h₂, r]⟩

/-- A map `E → Y` that commutes with the maps from `X` and to `C` shows that `E` is a tower. -/
theorem isTower_of_map (f : T.E →ₗ[R] Y.E) (h₁ : ∀ x, f (T.i x) = Y.i (S.p x))
    (h₂ : ∀ e, Y.p (f e) = T.p e) : IsTower S Y T := by
  have sur : Surjective f := fun y => by
    obtain ⟨e, he⟩ := T.surj (Y.p y)
    obtain ⟨b, hb⟩ := (Y.exact (y - f e)).mp (by rw [map_sub, h₂, he, sub_self])
    obtain ⟨x, rfl⟩ := S.surj b
    exact ⟨T.i x + e, by rw [map_add, h₁, hb, sub_add_cancel]⟩
  have ker : f.ker = (T.i ∘ₗ S.i).range := by
    ext e
    constructor
    · intro he
      obtain ⟨x, rfl⟩ := (T.exact e).mp (by rw [← h₂, show f e = 0 from he, map_zero])
      obtain ⟨a, rfl⟩ := (S.exact x).mp (Y.inj (by rw [← h₁, map_zero]; exact he))
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      change f (T.i (S.i a)) = 0
      rw [h₁, S.exact.apply_apply_eq_zero, map_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ ker.symm).trans (f.quotKerEquivOfSurjective sur), h₁, h₂⟩

end Tower

/-! ### The class of an extension in `Ext^1` -/

section Classes

variable {R : Type u} [CommRing R]
variable {A B C : Type (max u v)} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (Q : Resolution.{u, max u v, max u v} R C)

/-- `u : Q₁ → A` is a cocycle: it vanishes on the image of `Q₂`. -/
abbrev Cocycle (Q : Resolution.{u, max u v, max u v} R C) (φ : Q.X 1 →ₗ[R] A) : Prop :=
  LinearMap.lcomp R A (Q.d 1) φ = 0

/-- The class of a cocycle in `Ext^1(C, A)`. -/
abbrev cocycleClass (φ : Q.X 1 →ₗ[R] A) (h : Cocycle Q φ) : Ext A Q 1 :=
  cls (LinearMap.lcomp R A (Q.low 1)) (LinearMap.lcomp R A (Q.d 1)) φ h

/-- `Q₁` maps onto the kernel `K` of `Q₀ → C`. -/
def ontoKernel : Q.X 1 →ₗ[R] Q.ε.ker :=
  (Q.d 0).codRestrict _ fun x => Q.exact₀.apply_apply_eq_zero x

theorem ontoKernel_surjective : Surjective (ontoKernel Q) := fun ⟨x, hx⟩ =>
  ((Q.exact₀ x).mp hx).imp fun _ hy => Subtype.ext hy

/-- A cocycle is the same as a map `K → A`. -/
theorem cocycle_descends (φ : Q.X 1 →ₗ[R] A) (h : Cocycle Q φ) :
    ∃ f : Q.ε.ker →ₗ[R] A, ∀ x, f (ontoKernel Q x) = φ x := by
  have le : (ontoKernel Q).ker ≤ φ.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := (Q.exact 0 x).mp (congrArg Subtype.val hx)
    exact LinearMap.congr_fun h y
  exact ⟨LinearMap.liftOfSurjective (ontoKernel_surjective Q) ⟨φ, le⟩,
    fun _ => LinearMap.equivOfSurjective_apply (ontoKernel_surjective Q) le⟩

/-- `f : K → A` represents an extension if and only if `Q₁ → K → A` does. -/
theorem represents_descends (S : Extension R A C) {φ : Q.X 1 →ₗ[R] A} {f : Q.ε.ker →ₗ[R] A}
    (hf : ∀ x, f (ontoKernel Q x) = φ x) :
    represents Q.ε.ker.subtype Q.ε S.i S.p f ↔ represents (Q.d 0) Q.ε S.i S.p φ := by
  refine exists_congr fun w => and_congr_right fun _ => ⟨fun h x => ?_, fun h z => ?_⟩
  · rw [← hf]; exact h (ontoKernel Q x)
  · obtain ⟨x, rfl⟩ := ontoKernel_surjective Q z
    rw [hf]; exact h x

/-- A map that represents an extension is a cocycle. -/
theorem represents_cocycle (S : Extension R A C) {φ : Q.X 1 →ₗ[R] A}
    (h : represents (Q.d 0) Q.ε S.i S.p φ) : Cocycle Q φ := by
  obtain ⟨w, -, hw⟩ := h
  refine LinearMap.ext fun x => S.inj ?_
  change S.i (φ (Q.d 1 x)) = S.i 0
  rw [← hw, (Q.exact 0).apply_apply_eq_zero, map_zero, map_zero]

theorem class_eq_iff {φ ψ : Q.X 1 →ₗ[R] A} (hφ : Cocycle Q φ) (hψ : Cocycle Q ψ)
    {f g : Q.ε.ker →ₗ[R] A} (hf : ∀ x, f (ontoKernel Q x) = φ x)
    (hg : ∀ x, g (ontoKernel Q x) = ψ x) :
    (restrictions Q.ε.ker.subtype A).mkQ f = (restrictions Q.ε.ker.subtype A).mkQ g ↔
      cocycleClass Q φ hφ = cocycleClass Q ψ hψ := by
  refine (Submodule.Quotient.eq _).trans (Iff.trans ?_ (cls_eq _ _).symm)
  refine exists_congr fun t => ⟨fun h => LinearMap.ext fun x => ?_, fun h => LinearMap.ext fun z => ?_⟩
  · change t (Q.d 0 x) = φ x - ψ x
    rw [← hf, ← hg]
    exact LinearMap.congr_fun h (ontoKernel Q x)
  · obtain ⟨x, rfl⟩ := ontoKernel_surjective Q z
    change t (Q.d 0 x) = f _ - g _
    rw [hf, hg]
    exact LinearMap.congr_fun h x

/-- The bijection between the classes of extensions of `C` by `A` and `Ext^1(C, A)`: lift `Q₀ → C`
to the middle module and restrict to `Q₁`. -/
theorem exists_extClass (A : Type (max u v)) [AddCommGroup A] [Module R A] :
    ∃ c : Quotient (Extension.setoid (R := R) (A := A) (C := C)) ≃ Ext A Q 1,
      ∀ (S : Extension R A C) (φ : Q.X 1 →ₗ[R] A) (hφ : Cocycle Q φ),
        represents (Q.d 0) Q.ε S.i S.p φ → c ⟦S⟧ = cocycleClass Q φ hφ := by
  have ej : Exact Q.ε.ker.subtype Q.ε := LinearMap.exact_subtype_ker_map Q.ε
  have cocycle (f : Q.ε.ker →ₗ[R] A) : Cocycle Q (f ∘ₗ ontoKernel Q) := LinearMap.ext fun x => by
    change f (ontoKernel Q (Q.d 1 x)) = 0
    rw [show ontoKernel Q (Q.d 1 x) = 0 from
      Subtype.ext ((Q.exact 0).apply_apply_eq_zero x), map_zero]
  obtain ⟨c, hc⟩ := exists_classes (A := A) Q.ε.ker.subtype Q.ε (Submodule.subtype_injective _) ej
    Q.surj
  let F : ExtGroup Q.ε.ker.subtype A → Ext A Q 1 := Quotient.lift
    (fun f => cocycleClass Q (f ∘ₗ ontoKernel Q) (cocycle f)) fun f g h =>
      (class_eq_iff Q (cocycle f) (cocycle g) (fun _ => rfl) fun _ => rfl).mp (Quotient.sound h)
  have hF (f : Q.ε.ker →ₗ[R] A) : F ((restrictions Q.ε.ker.subtype A).mkQ f) =
    cocycleClass Q (f ∘ₗ ontoKernel Q) (cocycle f) := rfl
  have bij : Bijective F := by
    constructor
    · intro y z h
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ z
      exact (class_eq_iff Q (cocycle f) (cocycle g) (fun _ => rfl) fun _ => rfl).mpr h
    · intro z
      obtain ⟨φ, hφ, rfl⟩ := exists_cls _ _ z
      obtain ⟨f, hf⟩ := cocycle_descends Q φ hφ
      refine ⟨(restrictions _ A).mkQ f, ?_⟩
      rw [hF]
      congr 1
      exact LinearMap.ext hf
  refine ⟨c.trans (Equiv.ofBijective F bij), fun S φ hφ h => ?_⟩
  obtain ⟨f, hf⟩ := cocycle_descends Q φ hφ
  change F (c ⟦S⟧) = _
  rw [hc S f ((represents_descends Q S hf).mpr h), hF]
  congr 1
  exact LinearMap.ext hf

/-- The class of an extension in `Ext^1(C, A)`. -/
def extClass : Quotient (Extension.setoid (R := R) (A := A) (C := C)) ≃ Ext A Q 1 :=
  (exists_extClass Q A).choose

theorem extClass_eq (S : Extension R A C) (φ : Q.X 1 →ₗ[R] A) (hφ : Cocycle Q φ)
    (h : represents (Q.d 0) Q.ε S.i S.p φ) : extClass Q ⟦S⟧ = cocycleClass Q φ hφ :=
  (exists_extClass Q A).choose_spec S φ hφ h

theorem exists_represents (S : Extension R A C) :
    ∃ φ : Q.X 1 →ₗ[R] A, represents (Q.d 0) Q.ε S.i S.p φ := by
  obtain ⟨f, hf⟩ := ExactSequences.Extensions.lift Q.ε.ker.subtype Q.ε
    (LinearMap.exact_subtype_ker_map Q.ε) S.i S.p S.inj S.exact S.surj
  exact ⟨f ∘ₗ ontoKernel Q, (represents_descends Q S fun _ => rfl).mp hf⟩

/-- `E ↦ hE` is on classes the map `Ext^1(C, A) → Ext^1(C, B)` that `h` induces. -/
theorem extClass_push (S : Extension R A C) (h : A →ₗ[R] B) :
    extClass Q ⟦push S h⟧ = extCoeff h Q 1 (extClass Q ⟦S⟧) := by
  obtain ⟨φ, hφ⟩ := exists_represents Q S
  have hp := push_represents S.exact h hφ
  rw [extClass_eq Q S φ (represents_cocycle Q S hφ) hφ,
    extClass_eq Q (push S h) (h ∘ₗ φ) (represents_cocycle Q (push S h) hp) hp]
  rfl

/-! ### Step 2: the obstruction -/

/-- The rule of the connecting map `Ext^1(C, B) → Ext^2(C, A)` of `0 → A → X → B → 0`: lift a cocycle
`φ : Q₁ → B` to `ψ : Q₁ → X`; then `Q₂ → Q₁ → X` has its values in `A`. -/
def IsConnecting (S : Extension R A B) (δ : Ext B Q 1 →ₗ[R] Ext A Q 2) : Prop :=
  ∀ (φ : Q.X 1 →ₗ[R] B) (hφ : Cocycle Q φ) (ψ : Q.X 1 →ₗ[R] S.E) (χ : Q.X 2 →ₗ[R] A)
    (hχ : LinearMap.lcomp R A (Q.d 2) χ = 0), S.p ∘ₗ ψ = φ → S.i ∘ₗ χ = ψ ∘ₗ Q.d 1 →
      δ (cocycleClass Q φ hφ) =
        cls (LinearMap.lcomp R A (Q.low 2)) (LinearMap.lcomp R A (Q.d 2)) χ hχ

/-- The long sequence (`mod.homological.long`) with the rule for its connecting map. -/
theorem exists_connecting (S : Extension R A B) : ∃ δ : Ext B Q 1 →ₗ[R] Ext A Q 2,
    IsConnecting Q S δ ∧ Exact (extCoeff S.p Q 1) δ := by
  have row (n) := hom_row S.inj S.exact S.surj (Q.X n)
  obtain ⟨F₁, G₁, δ, F₂, G₂, -, hG, rule, -, -, -, ex, -, -⟩ :=
    ExactSequences.LongExact.certificate _ _ _ _ _ _ _ _
      (LinearMap.lcomp R A (Q.low 1)) (LinearMap.lcomp R S.E (Q.low 1))
      (LinearMap.lcomp R B (Q.low 1)) (LinearMap.lcomp R A (Q.d 1)) (LinearMap.lcomp R S.E (Q.d 1))
      (LinearMap.lcomp R B (Q.d 1)) (LinearMap.lcomp R A (Q.d 2)) (LinearMap.lcomp R S.E (Q.d 2))
      (LinearMap.lcomp R B (Q.d 2)) (row 0).2.1 (row 0).2.2 (row 1).1 (row 1).2.1 (row 1).2.2
      (row 2).1 (row 2).2.1 (row 2).2.2 (row 3).1 (row 3).2.1
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (LinearMap.congr_fun (hom_zero A (Q.low_comp_d 1)))
      (LinearMap.congr_fun (hom_zero S.E (Q.low_comp_d 1)))
      (LinearMap.congr_fun (hom_zero B (Q.low_comp_d 1)))
      (LinearMap.congr_fun (hom_zero A (Q.d_comp_d 1)))
      (LinearMap.congr_fun (hom_zero S.E (Q.d_comp_d 1)))
      (LinearMap.congr_fun (hom_zero B (Q.d_comp_d 1)))
  have eq : G₁ = extCoeff S.p Q 1 :=
    homology_hom_ext fun x hx => hG ⟨x, hx⟩ ⟨S.p ∘ₗ x, by
      change (S.p ∘ₗ x) ∘ₗ Q.d 1 = 0
      rw [LinearMap.comp_assoc, show x ∘ₗ Q.d 1 = 0 from hx, LinearMap.comp_zero]⟩ rfl
  exact ⟨δ, fun φ hφ ψ χ hχ h₁ h₂ => rule ⟨φ, hφ⟩ ψ ⟨χ, hχ⟩ h₁ h₂, eq ▸ ex⟩

/-- The rule determines the connecting map. -/
theorem connecting_unique (S : Extension R A B) {δ δ' : Ext B Q 1 →ₗ[R] Ext A Q 2}
    (h : IsConnecting Q S δ) (h' : IsConnecting Q S δ') : δ = δ' := by
  refine homology_hom_ext fun φ hφ => ?_
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property S.p φ S.surj
  obtain ⟨χ, hχ⟩ := lift_exact S.exact (ψ ∘ₗ Q.d 1) (by
    rw [← LinearMap.comp_assoc, hψ]; exact hφ)
  have cocycle : LinearMap.lcomp R A (Q.d 2) χ = 0 := LinearMap.ext fun x => S.inj (by
    refine (LinearMap.congr_fun hχ (Q.d 2 x)).trans ?_
    change ψ (Q.d 1 (Q.d 2 x)) = S.i 0
    rw [(Q.exact 1).apply_apply_eq_zero, map_zero, map_zero])
  exact (h φ hφ ψ χ cocycle hψ hχ).trans (h' φ hφ ψ χ cocycle hψ hχ).symm

/-- Part (a). -/
theorem tower_iff (S : Extension R A B) (Y : Extension R B C) (δ : Ext B Q 1 →ₗ[R] Ext A Q 2)
    (hδ : IsConnecting Q S δ) : (∃ T, IsTower S Y T) ↔ δ (extClass Q ⟦Y⟧) = 0 := by
  obtain ⟨δ', h', ex⟩ := exists_connecting Q S
  obtain rfl := connecting_unique Q S hδ h'
  rw [ex]
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨extClass Q ⟦T⟧, by
      rw [← extClass_push, Quotient.sound ((isTower_iff S Y T).mp hT)]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨⟨T⟩, rfl⟩ := (extClass Q).surjective z
    refine ⟨T, (isTower_iff S Y T).mpr (Quotient.exact ((extClass Q).injective ?_))⟩
    exact (extClass_push Q T S.p).trans hz

/-! ### Step 3: projective relations -/

/-- Part (b): if `K` is projective, every map `K → B` lifts to `X`, so every class of extensions of
`C` by `B` comes from one of extensions of `C` by `X`. -/
theorem tower_of_projective {K P : Type (max u v)} [AddCommGroup K] [Module R K] [AddCommGroup P]
    [Module R P] [Module.Projective R K] [Module.Projective R P] {k : K →ₗ[R] P} {π : P →ₗ[R] C}
    (ik : Injective k) (ep : Exact k π) (sp : Surjective π) (S : Extension R A B)
    (Y : Extension R B C) : ∃ T, IsTower S Y T := by
  obtain ⟨u, hu⟩ := ExactSequences.Extensions.lift k π ep Y.i Y.p Y.inj Y.exact Y.surj
  obtain ⟨t, rfl⟩ := Module.projective_lifting_property S.p u S.surj
  obtain ⟨i, q, hi, ex, sq, ht, -⟩ := ExactSequences.Extensions.realize k π ik ep sp t
  let T : Extension R S.E C := ⟨_, i, q, hi, ex, sq⟩
  refine ⟨T, (isTower_iff S Y T).mpr ?_⟩
  exact (ExactSequences.Extensions.classify k π ik ep sp _ _ _ _ (push T S.p).inj
    (push T S.p).exact Y.inj Y.exact (push_represents ex S.p ht) hu).mpr rfl

/-- `mod.glue.towers.proof`. Let `S` be the extension `0 → A → X → B → 0` and `Y` an extension of
`C` by `B`. The class of an extension in `Ext^1(C, ·)`, computed with a projective resolution
`Q` of `C`, is that of the restriction to `Q₁` of a lift of `Q₀ → C`; this is a bijection.
(a) There is exactly one connecting map `δ : Ext^1(C, B) → Ext^2(C, A)`, given by its rule, and a
tower exists if and only if `δ` sends the class of `Y` to `0`.
(b) A tower exists if there is an exact sequence `0 → K → P → C → 0` with projective `K` and `P`,
and this holds for every finitely generated `C` over a principal ideal domain. -/
theorem towers :
    (∀ {R : Type u} [CommRing R] {A B C : Type (max u v)} [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      (S : Extension R A B) (Y : Extension R B C),
      (∀ Q : Resolution.{u, max u v, max u v} R C,
        (∀ (φ : Q.X 1 →ₗ[R] B) (hφ : Cocycle Q φ), represents (Q.d 0) Q.ε Y.i Y.p φ →
          extClass Q ⟦Y⟧ = cocycleClass Q φ hφ) ∧
        (∃! δ, IsConnecting Q S δ) ∧
        ∀ δ, IsConnecting Q S δ → ((∃ T, IsTower S Y T) ↔ δ (extClass Q ⟦Y⟧) = 0)) ∧
      ((∃ (K P : Type (max u v)) (_ : AddCommGroup K) (_ : Module R K) (_ : AddCommGroup P)
        (_ : Module R P) (k : K →ₗ[R] P) (π : P →ₗ[R] C), Module.Projective R K ∧
          Module.Projective R P ∧ Injective k ∧ Exact k π ∧ Surjective π) →
        ∃ T, IsTower S Y T)) ∧
    ∀ {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (C : Type (max u v))
      [AddCommGroup C] [Module R C] [Module.Finite R C],
      ∃ (K P : Type (max u v)) (_ : AddCommGroup K) (_ : Module R K) (_ : AddCommGroup P)
        (_ : Module R P) (k : K →ₗ[R] P) (π : P →ₗ[R] C), Module.Projective R K ∧
          Module.Projective R P ∧ Injective k ∧ Exact k π ∧ Surjective π := by
  refine ⟨fun {R _ A B C} _ _ _ _ _ _ S Y => ⟨fun Q => ⟨extClass_eq Q Y, ?_, tower_iff Q S Y⟩, ?_⟩,
    fun {R} _ _ _ C _ _ _ => ?_⟩
  · obtain ⟨δ, h, -⟩ := exists_connecting Q S
    exact ⟨δ, h, fun _ h' => connecting_unique Q S h' h⟩
  · rintro ⟨K, P, _, _, _, _, k, π, _, _, ik, ep, sp⟩
    exact tower_of_projective ik ep sp S Y
  · -- `P = R^n`, and the submodule `K` has a basis
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R C
    let e : (ULift.{v} (Fin n) → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.funCongrLeft R R Equiv.ulift.symm
    let π : (ULift.{v} (Fin n) → R) →ₗ[R] C := f ∘ₗ e.toLinearMap
    obtain ⟨_, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R (ULift.{v} (Fin n))) π.ker
    have : Module.Free R π.ker := Module.Free.of_basis b
    exact ⟨π.ker, ULift.{v} (Fin n) → R, inferInstance, inferInstance, inferInstance, inferInstance,
      π.ker.subtype, π, inferInstance, inferInstance, Submodule.subtype_injective _,
      LinearMap.exact_subtype_ker_map π, hf.comp e.surjective⟩

end Classes

end Arche.Lessons.Next.N9Extensions.Towers
