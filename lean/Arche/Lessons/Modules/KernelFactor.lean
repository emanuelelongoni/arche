import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Modules.KernelFactor

noncomputable section

universe u v w

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P : Type w} [AddCommGroup P] [Module R P]

/-- mod.kernel.quotient.proof step 3, the four laws on a fixed additive group. -/
structure IsLeftAction {Q : Type v} [AddCommGroup Q] (act : R → Q → Q) : Prop where
  smul_add : ∀ r x y, act r (x + y) = act r x + act r y
  add_smul : ∀ r s x, act (r + s) x = act r x + act s x
  mul_smul : ∀ r s x, act (r * s) x = act r (act s x)
  one_smul : ∀ x, act 1 x = x

section
variable (N : Submodule R M)
local notation "A" => M ⧸ N.toAddSubgroup

/-- mod.kernel.quotient.proof step 1, every class has a representative. -/
theorem forced (act act' : R → A → A)
    (h : ∀ r (m : M), act r ↑m = ↑(r • m))
    (h' : ∀ r (m : M), act' r ↑m = ↑(r • m)) : act = act' := by
  funext r x
  obtain ⟨m, rfl⟩ := Quotient.exists_rep x
  exact (h r m).trans (h' r m).symm

/-- mod.kernel.quotient.proof step 2, the difference remains in N. -/
theorem well_defined (r : R) {m m' : M} (h : (m : A) = ↑m') :
    ((r • m : M) : A) = ↑(r • m') := by
  have hd : -m + m' ∈ N := QuotientAddGroup.eq.mp h
  apply QuotientAddGroup.eq.mpr
  change -(r • m) + r • m' ∈ N
  rw [← smul_neg, ← smul_add]
  exact N.smul_mem r hd

/-- mod.kernel.quotient.proof step 2, descend scalar multiplication. -/
def action (r : R) : A → A :=
  Quotient.lift (fun m : M => ((r • m : M) : A))
    (fun _ _ h => well_defined N r (Quotient.sound h))

/-- mod.kernel.quotient.proof step 2, computation on representatives. -/
theorem action_mk (r : R) (m : M) : action N r ↑m = ↑(r • m) := rfl

/-- mod.kernel.quotient.proof step 3, reduce each law to M. -/
theorem action_laws : IsLeftAction (action N) := by
  constructor
  · intro r x y
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    obtain ⟨n, rfl⟩ := Quotient.exists_rep y
    exact congrArg (fun z : M => (z : A)) (smul_add r m n)
  · intro r s x
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    exact congrArg (fun z : M => (z : A)) (add_smul r s m)
  · intro r s x
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    exact congrArg (fun z : M => (z : A)) (mul_smul r s m)
  · intro x
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    exact congrArg (fun z : M => (z : A)) (one_smul R m)

/-- mod.kernel.quotient.proof steps 1–5, unique module action and extremes. -/
theorem quotient_module :
    (∃! act : R → A → A, IsLeftAction act ∧ ∀ r (m : M), act r ↑m = ↑(r • m)) ∧
    (∀ m n : M, ((m + n : M) : A) = ↑m + ↑n) ∧
    (N = ⊥ → Function.Bijective (fun m : M => (m : A))) ∧
    (N = ⊤ → Subsingleton A) := by
  have step1 := forced N
  have step2 := action_mk N
  have step3 := action_laws N
  have step4 : ∀ m n : M, ((m + n : M) : A) = ↑m + ↑n := fun _ _ => rfl
  have step5 : (N = ⊥ → Function.Bijective (fun m : M => (m : A))) ∧
      (N = ⊤ → Subsingleton A) := by
    constructor
    · intro h
      constructor
      · intro m n e
        have hd : -m + n ∈ N := QuotientAddGroup.eq.mp e
        rw [h, Submodule.mem_bot] at hd
        exact neg_add_eq_zero.mp hd
      · intro x
        exact Quotient.exists_rep x
    · intro h
      constructor
      intro x y
      obtain ⟨m, rfl⟩ := Quotient.exists_rep x
      obtain ⟨n, rfl⟩ := Quotient.exists_rep y
      apply QuotientAddGroup.eq.mpr
      change -m + n ∈ N
      rw [h]
      exact Submodule.mem_top
  exact ⟨⟨action N, ⟨step3, step2⟩, fun a ha => step1 a _ ha.2 step2⟩, step4, step5⟩

/-- mod.kernel.quotient.proof step 4, comparison on the same carrier. -/
theorem mathlib_action (r : R) (x : M ⧸ N) : r • x = action N r x := by
  obtain ⟨m, rfl⟩ := Quotient.exists_rep x
  rfl

end

open LinearMap (ker range)
open Submodule.Quotient (mk)

variable (f : M →ₗ[R] P)

/-- mod.kernel.image.proof step 1, identify fibres with kernel classes. -/
theorem equal_values (m m' : M) :
    f m = f m' ↔ (mk m : M ⧸ ker f) = mk m' := by
  calc
    _ ↔ f (m' - m) = 0 := by rw [map_sub, sub_eq_zero, eq_comm]
    _ ↔ m' - m ∈ ker f := Iff.rfl
    _ ↔ (mk m : M ⧸ ker f) = mk m' := by
      rw [Submodule.Quotient.eq' (ker f), sub_eq_add_neg, add_comm]

/-- mod.kernel.image.proof steps 2–3, descend into the image and check linearity. -/
def induced : M ⧸ ker f →ₗ[R] range f where
  toFun := Quotient.lift (fun m : M => (⟨f m, m, rfl⟩ : range f))
    (fun m n h => Subtype.ext ((equal_values f m n).mpr (Quotient.sound h)))
  map_add' x y := by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    obtain ⟨n, rfl⟩ := Quotient.exists_rep y
    exact Subtype.ext (map_add f m n)
  map_smul' r x := by
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    exact Subtype.ext (map_smul f r m)

/-- mod.kernel.image.proof step 2, the induced value. -/
theorem induced_mk (m : M) : induced f (mk m) = ⟨f m, m, rfl⟩ := rfl

/-- mod.kernel.image.proof step 2, uniqueness among all functions. -/
theorem induced_unique (h : M ⧸ ker f → range f) (hh : ∀ m, (h (mk m) : P) = f m) :
    h = induced f := by
  funext x
  obtain ⟨m, rfl⟩ := Quotient.exists_rep x
  exact Subtype.ext (hh m)

/-- mod.kernel.image.proof step 4, reverse the fibre test and take a preimage. -/
theorem induced_bijective : Function.Bijective (induced f) := by
  constructor
  · intro x y h
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    obtain ⟨n, rfl⟩ := Quotient.exists_rep y
    exact (equal_values f m n).mp (congrArg Subtype.val h)
  · rintro ⟨_, m, rfl⟩
    exact ⟨mk m, induced_mk f m⟩

/-- mod.kernel.image.proof step 5, take the class of a chosen preimage. -/
def preimageClass (y : range f) : M ⧸ ker f := mk (Classical.choose y.property)

/-- mod.kernel.image.proof step 5, every choice yields the same class. -/
theorem preimageClass_mk (m : M) : preimageClass f ⟨f m, m, rfl⟩ = mk m :=
  (equal_values f _ m).mp (Classical.choose_spec (show f m ∈ range f from ⟨m, rfl⟩))

/-- mod.kernel.image.proof step 5, compute sums and multiples using preimages. -/
def inverse : range f →ₗ[R] M ⧸ ker f where
  toFun := preimageClass f
  map_add' := by
    rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩
    change preimageClass f (f.rangeRestrict m + f.rangeRestrict n) =
      preimageClass f (f.rangeRestrict m) + preimageClass f (f.rangeRestrict n)
    rw [← map_add]
    exact (preimageClass_mk f (m + n)).trans
      (congrArg₂ (· + ·) (preimageClass_mk f m) (preimageClass_mk f n)).symm
  map_smul' := by
    rintro r ⟨_, m, rfl⟩
    change preimageClass f (r • f.rangeRestrict m) = r • preimageClass f (f.rangeRestrict m)
    rw [← map_smul]
    exact (preimageClass_mk f (r • m)).trans
      (congrArg (r • ·) (preimageClass_mk f m)).symm

/-- mod.kernel.image.proof step 5, the inverse formula for the bundled map. -/
theorem inverse_mk (m : M) : inverse f ⟨f m, m, rfl⟩ = mk m := preimageClass_mk f m

/-- mod.kernel.image.proof step 5, recover each class. -/
theorem inverse_induced : inverse f ∘ₗ induced f = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Quotient.exists_rep x
  exact inverse_mk f m

/-- mod.kernel.image.proof step 5, recover each image element. -/
theorem induced_inverse : induced f ∘ₗ inverse f = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨_, m, rfl⟩
  rw [LinearMap.comp_apply, inverse_mk, induced_mk]
  rfl

/-- mod.kernel.image.proof steps 1–7, factorisation through the kernel and image. -/
theorem kernel_image :
    (∃! h : M ⧸ ker f → range f, ∀ m, (range f).subtype (h ((ker f).mkQ m)) = f m) ∧
    (∃ (e : M ⧸ ker f →ₗ[R] range f) (g : range f →ₗ[R] M ⧸ ker f),
      (∀ m, (e (mk m) : P) = f m) ∧ Function.Bijective e ∧
      (∀ m, g ⟨f m, m, rfl⟩ = mk m) ∧
      g ∘ₗ e = LinearMap.id ∧ e ∘ₗ g = LinearMap.id ∧
      f = (range f).subtype ∘ₗ e ∘ₗ (ker f).mkQ ∧
      Function.Surjective (ker f).mkQ ∧ Function.Injective (range f).subtype) ∧
    (f = 0 → Subsingleton (M ⧸ ker f) ∧ Subsingleton (range f)) := by
  have step1 := equal_values f
  have step2 : ∃! h : M ⧸ ker f → range f,
      ∀ m, (range f).subtype (h ((ker f).mkQ m)) = f m :=
    ⟨induced f, fun _ => rfl, induced_unique f⟩
  have step3 : ∀ m, (induced f (mk m) : P) = f m :=
    fun m => congrArg Subtype.val (induced_mk f m)
  have step4 : Function.Bijective (induced f) := by
    refine ⟨?_, (induced_bijective f).2⟩
    intro x y h
    obtain ⟨m, rfl⟩ := Quotient.exists_rep x
    obtain ⟨n, rfl⟩ := Quotient.exists_rep y
    exact (step1 m n).mp (congrArg Subtype.val h)
  have step5 : (∀ m, inverse f ⟨f m, m, rfl⟩ = mk m) ∧
      inverse f ∘ₗ induced f = LinearMap.id ∧ induced f ∘ₗ inverse f = LinearMap.id :=
    ⟨inverse_mk f, inverse_induced f, induced_inverse f⟩
  have step6 : f = (range f).subtype ∘ₗ induced f ∘ₗ (ker f).mkQ ∧
      Function.Surjective (ker f).mkQ ∧ Function.Injective (range f).subtype :=
    ⟨LinearMap.ext fun m => (step3 m).symm, fun x => Quotient.exists_rep x,
      fun _ _ h => Subtype.ext h⟩
  have step7 : f = 0 → Subsingleton (M ⧸ ker f) ∧ Subsingleton (range f) := by
    intro hz
    have top : ker f = ⊤ := by
      rw [hz, LinearMap.ker_zero]
    refine ⟨(quotient_module (ker f)).2.2.2 top, ⟨?_⟩⟩
    rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩
    apply Subtype.ext
    change f m = f n
    rw [hz]
    rfl
  exact ⟨step2, ⟨induced f, inverse f, step3, step4, step5.1, step5.2.1, step5.2.2, step6⟩,
    step7⟩

/-- mod.kernel.image.proof steps 5–6, assemble the two explicit linear maps. -/
def imageEquiv : (M ⧸ ker f) ≃ₗ[R] range f where
  toLinearMap := induced f
  invFun := inverse f
  left_inv x := DFunLike.congr_fun (inverse_induced f) x
  right_inv y := DFunLike.congr_fun (induced_inverse f) y

end

end Arche.Lessons.Modules.KernelFactor
