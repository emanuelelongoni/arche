import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

set_option autoImplicit false

namespace Arche.Lessons.Category.ResolutionStart

open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C}

/-- mod.resolution.start-abelian, data for step 1, kernel by unique factorisation. -/
def Kernel (k : Z ⟶ X) (f : X ⟶ Y) : Prop :=
  k ≫ f = 0 ∧ ∀ T (t : T ⟶ X), t ≫ f = 0 → ∃! t' : T ⟶ Z, t' ≫ k = t

/-- mod.resolution.start-abelian, data for step 2, cokernel by unique descent. -/
def Cokernel (p : Y ⟶ Z) (f : X ⟶ Y) : Prop :=
  f ≫ p = 0 ∧ ∀ T (t : Y ⟶ T), f ≫ t = 0 → ∃! t' : Z ⟶ T, p ≫ t' = t

/-- mod.resolution.start-abelian, step 3 lifting condition. -/
def ProjectiveObject (P : C) : Prop :=
  ∀ {U V : C} (e : U ⟶ V) (f : P ⟶ V), Epi e → ∃ g : P ⟶ U, g ≫ e = f

/-- mod.resolution.start-abelian, step 1 data from the chosen kernel. -/
theorem kernel_spec (f : X ⟶ Y) : Kernel (kernel.ι f) f := by
  refine ⟨kernel.condition f, fun T t ht => ⟨kernel.lift f t ht, kernel.lift_ι _ _ _, ?_⟩⟩
  intro g hg
  apply Fork.IsLimit.hom_ext (kernelIsKernel f)
  rw [Fork.ι_ofι]
  rw [hg, kernel.lift_ι]

/-- mod.resolution.start-abelian, step 2 data from the chosen cokernel. -/
theorem cokernel_spec (f : X ⟶ Y) : Cokernel (cokernel.π f) f := by
  refine ⟨cokernel.condition f, fun T t ht => ⟨cokernel.desc f t ht, cokernel.π_desc _ _ _, ?_⟩⟩
  intro g hg
  apply Cofork.IsColimit.hom_ext (cokernelIsCokernel f)
  rw [Cofork.π_ofπ]
  rw [hg, cokernel.π_desc]

omit [Abelian C] in
/-- mod.resolution.start-abelian, step 3 condition in Mathlib's argument order. -/
theorem projective_iff (P : C) : ProjectiveObject P ↔ Projective P := by
  constructor
  · intro h
    exact ⟨fun f e he => h e f he⟩
  · intro h U V e f he
    exact h.factors f e

variable {L P B K M N ZP ZM HP HM A I : C}

/-- mod.resolution.start-abelian.proof step 1, uniqueness into the zero object. -/
theorem source_zero (dP₀ : P ⟶ B) (zeroB : IsZero B) : dP₀ = 0 :=
  zeroB.eq_of_tgt _ _

/-- mod.resolution.start-abelian.proof step 1, factor the identity. -/
theorem section_exists {dP₀ : P ⟶ B} {kP : ZP ⟶ P} (kp : Kernel kP dP₀)
    (zeroB : IsZero B) : ∃! s : P ⟶ ZP, s ≫ kP = 𝟙 P :=
  kp.2 P (𝟙 P) (by rw [Category.id_comp, source_zero dP₀ zeroB])

/-- mod.resolution.start-abelian.proof step 2, cancel by unique descent then the inverse. -/
theorem augmentation_epi {m : I ⟶ ZM} {pM : ZM ⟶ HM} (cp : Cokernel pM m)
    (θ : HM ≅ A) : Epi (pM ≫ θ.hom) := by
  constructor
  intro Y g h eq
  let t := (pM ≫ θ.hom) ≫ g
  have ht : m ≫ t = 0 := by
    unfold t
    rw [← Category.assoc, ← Category.assoc, cp.1, zero_comp, zero_comp]
  have same : θ.hom ≫ g = θ.hom ≫ h :=
    (cp.2 Y t ht).unique (Category.assoc _ _ _).symm
      ((Category.assoc _ _ _).symm.trans eq.symm)
  have cancel := congrArg (fun q : HM ⟶ Y => θ.inv ≫ q) same
  simpa only [Iso.inv_hom_id_assoc] using cancel

/-- mod.resolution.start-abelian.proof steps 2–5, with arbitrary incoming m and projection pP. -/
theorem start_core (dP₀ : P ⟶ B) (dM₀ : M ⟶ N) {kM : ZM ⟶ M}
    (km : Kernel kM dM₀) (proj : ProjectiveObject P) (zeroB : IsZero B)
    (s : P ⟶ ZP) (pP : ZP ⟶ HP) {m : I ⟶ ZM} {pM : ZM ⟶ HM}
    (cp : Cokernel pM m) (θ : HM ≅ A) (φ : HP ⟶ A) :
    let μ := pM ≫ θ.hom
    let π := s ≫ pP
    Epi μ ∧ (∃ α : P ⟶ ZM, α ≫ μ = π ≫ φ ∧ (α ≫ kM) ≫ dM₀ = 0 ∧
      (α ≫ kM) ≫ dM₀ = dP₀ ≫ (0 : B ⟶ N)) ∧
    (IsZero P → (∀ α : P ⟶ ZM, α ≫ μ = π ≫ φ → α = 0) ∧ (0 : P ⟶ ZM) ≫ μ = π ≫ φ) ∧
    (IsZero A → ∀ α : P ⟶ ZM, α ≫ μ = π ≫ φ) := by
  intro μ π
  -- Steps 2 and 3. Lift the composite to cycles.
  have epic : Epi μ := augmentation_epi cp θ
  obtain ⟨α, lift⟩ := proj μ (π ≫ φ) epic
  -- Step 4. Include the cycles and compare with the zero composite.
  have killed : (α ≫ kM) ≫ dM₀ = 0 := by rw [Category.assoc, km.1, comp_zero]
  have square : (α ≫ kM) ≫ dM₀ = dP₀ ≫ (0 : B ⟶ N) := by
    rw [killed, source_zero dP₀ zeroB, zero_comp]
  refine ⟨epic, ⟨α, lift, killed, square⟩, ?_, ?_⟩
  -- Step 5. The lift just constructed must be zero when P is zero.
  · intro z
    rw [z.eq_of_src α 0] at lift
    exact ⟨fun q _ => z.eq_of_src q 0, lift⟩
  · intro z q
    exact z.eq_of_tgt _ _

/-- mod.resolution.start-abelian.proof, printed argument, steps 2–5 for an image
factorisation. Only the cokernel property of the projection is needed. -/
theorem start_image (dP₀ : P ⟶ B) (dM₀ : M ⟶ N) {kM : ZM ⟶ M}
    (km : Kernel kM dM₀) (proj : ProjectiveObject P) (zeroB : IsZero B)
    (s : P ⟶ ZP) (pP : ZP ⟶ HP) (dM₁ : K ⟶ M) (e : K ⟶ I) (m : I ⟶ ZM)
    [Epi e] [Mono m] (_factor : dM₁ = e ≫ m ≫ kM) {pM : ZM ⟶ HM}
    (cp : Cokernel pM m) (θ : HM ≅ A) (φ : HP ⟶ A) :
    let μ := pM ≫ θ.hom
    let π := s ≫ pP
    Epi μ ∧ (∃ α : P ⟶ ZM, α ≫ μ = π ≫ φ ∧ (α ≫ kM) ≫ dM₀ = 0 ∧
      (α ≫ kM) ≫ dM₀ = dP₀ ≫ (0 : B ⟶ N)) ∧
    (IsZero P → (∀ α : P ⟶ ZM, α ≫ μ = π ≫ φ → α = 0) ∧ (0 : P ⟶ ZM) ≫ μ = π ≫ φ) ∧
    (IsZero A → ∀ α : P ⟶ ZM, α ≫ μ = π ≫ φ) := by
  exact start_core dP₀ dM₀ km proj zeroB s pP cp θ φ

/-- mod.resolution.start-abelian and mod.resolution.start-abelian.proof steps 1–5,
including the unique factorisations in the statement and both extreme cases. -/
theorem start_abelian (dP₁ : L ⟶ P) (dP₀ : P ⟶ B) (dM₁ : K ⟶ M) (dM₀ : M ⟶ N)
    (eP : dP₁ ≫ dP₀ = 0) (eM : dM₁ ≫ dM₀ = 0)
    (kP : ZP ⟶ P) (kM : ZM ⟶ M) (kp : Kernel kP dP₀) (km : Kernel kM dM₀)
    (proj : ProjectiveObject P) (zeroB : IsZero B) :
    (∃! bP : L ⟶ ZP, bP ≫ kP = dP₁) ∧ (∃! bM : K ⟶ ZM, bM ≫ kM = dM₁) ∧
    (∃! s : P ⟶ ZP, s ≫ kP = 𝟙 P) ∧
    ∀ (bP : L ⟶ ZP) (bM : K ⟶ ZM) (s : P ⟶ ZP),
    bP ≫ kP = dP₁ → bM ≫ kM = dM₁ → s ≫ kP = 𝟙 P →
    ∀ (HP HM A : C) (pP : ZP ⟶ HP) (pM : ZM ⟶ HM),
    Cokernel pP bP → Cokernel pM bM → ∀ (θ : HM ≅ A) (φ : HP ⟶ A),
    let μ := pM ≫ θ.hom
    let π := s ≫ pP
    Epi μ ∧ (∃ α : P ⟶ ZM, α ≫ μ = π ≫ φ ∧ (α ≫ kM) ≫ dM₀ = 0 ∧
      (α ≫ kM) ≫ dM₀ = dP₀ ≫ (0 : B ⟶ N)) ∧
    (IsZero P → (∀ α : P ⟶ ZM, α ≫ μ = π ≫ φ → α = 0) ∧ (0 : P ⟶ ZM) ≫ μ = π ≫ φ) ∧
    (IsZero A → ∀ α : P ⟶ ZM, α ≫ μ = π ≫ φ) := by
  -- Row data and step 1. Both incoming maps land in the respective kernels.
  refine ⟨kp.2 L dP₁ eP, km.2 K dM₁ eM, section_exists kp zeroB, ?_⟩
  intro bP bM s _ _ _ HP HM A pP pM _ cp θ φ
  -- Steps 2–5 do not use the universal property of pP.
  exact start_core dP₀ dM₀ km proj zeroB s pP cp θ φ

end Arche.Lessons.Category.ResolutionStart
