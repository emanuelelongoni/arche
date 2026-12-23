import Arche.Lessons.FiniteLinear.Steinberg
import Arche.Lessons.FiniteLinear.Cuspidal

/-!
# Not everything comes from the triangular matrices (`grp.finite-linear.false-one-dimensional`)
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.FalseOneDimensional
open Representation hiding ind
open Matrix Module _root_.Arche.Lessons.Induction.Support SupportB Setting
open scoped Classical

/-- The representation `ρ` occurs in `σ`: some homomorphism `ρ → σ` is not `0`. For irreducible `ρ`
it is injective. -/
def OccursIn {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) : Prop :=
  ∃ f : ρ.IntertwiningMap σ, f ≠ 0

/-- The claim for one field: every irreducible representation occurs in some `I(α, β)`. -/
def Claim (F : Type) [Field F] : Prop :=
  ∀ (n : ℕ) (ρ : Representation ℂ (GL (Fin 2) F) (Fin n → ℂ)), IsIrreducible ρ →
    ∃ α β : Fˣ →* ℂˣ, OccursIn ρ (I α β)

/-! ### The field with two elements -/

/-- The field with two elements. -/
abbrev F₂ := ZMod 2

/-- The three nonzero vectors. -/
abbrev Vec := {v : Fin 2 → F₂ // v ≠ 0}

/-- The permutation of the nonzero vectors that belongs to a matrix. -/
def perm : GL (Fin 2) F₂ →* Equiv.Perm Vec where
  toFun g :=
    { toFun := fun v => ⟨g.val *ᵥ v.1, fun h => v.2 (by
        have := congrArg (g⁻¹.val *ᵥ ·) h
        rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
          mulVec_zero] at this)⟩
      invFun := fun v => ⟨g⁻¹.val *ᵥ v.1, fun h => v.2 (by
        have := congrArg (g.val *ᵥ ·) h
        rwa [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec,
          mulVec_zero] at this)⟩
      left_inv := fun v => Subtype.ext (by
        change g⁻¹.val *ᵥ (g.val *ᵥ v.1) = v.1
        rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec])
      right_inv := fun v => Subtype.ext (by
        change g.val *ᵥ (g⁻¹.val *ᵥ v.1) = v.1
        rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]) }
  map_one' := by ext v : 2; change (1 : GL (Fin 2) F₂).val *ᵥ v.1 = v.1; simp
  map_mul' g h := by
    ext v : 2
    change (g * h).val *ᵥ v.1 = g.val *ᵥ (h.val *ᵥ v.1)
    rw [mulVec_mulVec, Units.val_mul]

/-- The vector `e₁`. -/
def e₁ : Vec := ⟨![1, 0], by decide⟩
/-- The vector `e₂`. -/
def e₂ : Vec := ⟨![0, 1], by decide⟩
/-- The vector `e₁ + e₂`. -/
def e₁₂ : Vec := ⟨![1, 1], by decide⟩

lemma vectors (v : Vec) : v = e₁ ∨ v = e₂ ∨ v = e₁₂ := by
  revert v; unfold e₁ e₂ e₁₂; decide

/-- The matrix `u(1)` fixes `e₁` and exchanges `e₂` and `e₁ + e₂`. -/
lemma perm_u : perm (uni 1) e₁ = e₁ ∧ perm (uni 1) e₂ = e₁₂ ∧ perm (uni 1) e₁₂ = e₂ := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change !![(1 : F₂), 1; 0, 1] *ᵥ ![1, 0] = ![1, 0]; decide
  · change !![(1 : F₂), 1; 0, 1] *ᵥ ![0, 1] = ![1, 1]; decide
  · change !![(1 : F₂), 1; 0, 1] *ᵥ ![1, 1] = ![0, 1]; decide

lemma perm_swap : perm (uni 1) = Equiv.swap e₂ e₁₂ := by
  obtain ⟨h1, h2, h3⟩ := perm_u
  have n1 : e₁ ≠ e₂ := by unfold e₁ e₂; decide
  have n2 : e₁ ≠ e₁₂ := by unfold e₁ e₁₂; decide
  ext v : 1
  rcases vectors v with rfl | rfl | rfl
  · rw [h1, Equiv.swap_apply_of_ne_of_ne n1 n2]
  · rw [h2, Equiv.swap_apply_left]
  · rw [h3, Equiv.swap_apply_right]

/-- The sign of the permutation, a homomorphism to `ℂ ∖ {0}`. -/
def σ : GL (Fin 2) F₂ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Equiv.Perm.sign.comp perm)

lemma σ_u : (σ (uni 1) : ℂ) = -1 := by
  have n : e₂ ≠ e₁₂ := by unfold e₂ e₁₂; decide
  simp [σ, perm_swap, Equiv.Perm.sign_swap n]

/-- `F ∖ {0}` has one element. -/
lemma units_one (a : F₂ˣ) : a = 1 := by revert a; decide

/-- So there is only one character of `F ∖ {0}`, and only `I(1, 1)` in the principal series. -/
lemma only_one (α : F₂ˣ →* ℂˣ) : α = 1 := by
  ext a; rw [units_one a]; simp

/-- `B = {1, u(1)}`. -/
lemma B_two (g : GL (Fin 2) F₂) (h : g ∈ B F₂) : g = 1 ∨ g = uni 1 := by
  have d := det_B h
  have h := mem_B.mp h
  have key : ∀ a c x : F₂, a * c ≠ 0 → a = 1 ∧ c = 1 ∧ (x = 0 ∨ x = 1) := by decide
  obtain ⟨h1, h2, h3⟩ := key _ _ (g.val 0 1) d
  rcases h3 with h3 | h3
  · left
    apply gl_ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, h1, h2, h3]
  · right
    apply gl_ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, h1, h2, h3]

/-- `I(1, 1)` is induced from the trivial character of `B`. -/
lemma chB_one : chB (1 : F₂ˣ →* ℂˣ) 1 = 1 := by ext g; simp [chB_apply]

attribute [local instance 2000] Fintype.ofFinite

/-- `σ` does not occur in the principal series. -/
theorem not_occurs (α β : F₂ˣ →* ℂˣ) : ¬ OccursIn (lin σ) (I α β) := by
  rintro ⟨f, hf⟩
  obtain rfl := only_one α
  obtain rfl := only_one β
  have p := (pr_ne_iff (lin σ) (I 1 1)).mpr ⟨f, hf⟩
  have r1 : (I (1 : F₂ˣ →* ℂˣ) 1).character = ind (B F₂).subtype (lin (chB 1 1)).character :=
    coind_character _ _
  have r2 := reciprocity (B F₂).subtype (lin (chB (1 : F₂ˣ →* ℂˣ) 1)).character (lin σ).character
    (fun g x => char_conj _ x g)
  -- the restriction of `σ` to `B` is not the trivial character
  have i1 := Steinberg.lin_irr (chB (1 : F₂ˣ →* ℂˣ) 1)
  have i2 := Steinberg.lin_irr (σ.comp (B F₂).subtype)
  have e : (fun h => (lin σ).character ((B F₂).subtype h)) =
      (lin (σ.comp (B F₂).subtype)).character := by ext h; simp
  rw [r1, r2, e, pr_irr_irr (irr_mem _) (irr_mem _)] at p
  have q : (lin (chB (1 : F₂ˣ →* ℂˣ) 1)).character = (lin (σ.comp (B F₂).subtype)).character := by
    by_contra q
    exact p (ite_eq_right q)
  have hB : uni (1 : F₂) ∈ B F₂ := by simp [mem_B]
  have := congrFun q ⟨uni 1, hB⟩
  rw [lin_char, lin_char, chB_one] at this
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, σ_u] at this
  norm_num at this

/-! ### What is true -/

/-- Every finite field `F` has an extension `E` of degree two. -/
lemma exists_E (F : Type*) [Field F] [Finite F] : ∃ (E : Type) (_ : Field E) (_ : Algebra F E),
    Nonempty (Basis (Fin 2) F E) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact ⟨FiniteField.Extension F p 2, inferInstance, inferInstance,
    ⟨finBasisOfFinrankEq _ _ (FiniteField.finrank_extension F p 2)⟩⟩

/-- Over every finite field the representations `π_θ` are irreducible, do not occur in the principal
series, and exist. -/
theorem every_field (F : Type*) [Field F] [Finite F] :
    ∃ ρ : Representation ℂ (GL (Fin 2) F) (Fin (Nat.card F - 1) → ℂ), IsIrreducible ρ ∧
      ∀ α β : Fˣ →* ℂˣ, ¬ OccursIn ρ (I α β) := by
  obtain ⟨E, _, _, ⟨b⟩⟩ := exists_E F
  have := Classes.fin_E b
  obtain ⟨π, ha, -, n, -, hc⟩ := Cuspidal.cuspidal b
  -- there are such `θ`, because `q (q - 1) / 2 > 0`
  have h2 := card_two (F := F)
  have pos : 0 < Nat.card F * (Nat.card F - 1) / 2 :=
    Nat.div_pos (Nat.mul_le_mul h2 (by omega : 1 ≤ Nat.card F - 1)) two_pos
  rw [← n] at pos
  obtain ⟨_, θ, rfl⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  exact ⟨π θ, (ha θ).1, fun α β ⟨f, hf⟩ => hf (hc θ α β f)⟩

section Frobenius
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- By Frobenius reciprocity an irreducible representation of a finite group occurs in the
representation induced from `W`, for every irreducible part `W` of its restriction to a subgroup. -/
theorem occurs_induced (H : Subgroup G) (ρ : Representation ℂ G V) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W)
    (h : OccursIn τ (ρ.comp H.subtype)) : OccursIn ρ (coind H.subtype τ) := by
  apply (pr_ne_iff ρ (coind H.subtype τ)).mp
  rw [coind_character, reciprocity _ _ _ fun g x => char_conj ρ x g, pr_symm]
  exact (pr_ne_iff τ (ρ.comp H.subtype)).mpr h

/-- There is such a part `W`. So with arbitrary representations of the subgroup everything occurs. -/
theorem everything (H : Subgroup G) (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    ∃ (n : ℕ) (τ : Representation ℂ H (Fin n → ℂ)), IsIrreducible τ ∧
      OccursIn τ (ρ.comp H.subtype) ∧ OccursIn ρ (coind H.subtype τ) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have d : Representation.character (ρ.comp H.subtype) 1 ≠ 0 := by
    rw [char_one]; exact_mod_cast finrank_pos.ne'
  obtain ⟨_, ⟨n, τ, hτ, rfl⟩, p⟩ := exists_occurs (char_mem (ρ.comp H.subtype)) d
  have o := (pr_ne_iff τ (ρ.comp H.subtype)).mp p
  exact ⟨n, τ, hτ, o, occurs_induced H ρ τ o⟩

end Frobenius

/-- `grp.finite-linear.false-one-dimensional.witness`. The claim is false. For the field with two
elements the sign `σ` of the permutation of the three nonzero vectors is an irreducible
representation of degree one that occurs in no `I(α, β)`; its value at `u(1)` is `-1`, and `I(1, 1)`
is the only member of the principal series. What is true: over every finite field some irreducible
representation (one of the `π_θ`) does not occur in the principal series, while every irreducible
representation of a finite group occurs in the one induced from any irreducible part of its
restriction to a subgroup, and there is such a part. -/
theorem witness :
    (¬ ∀ (F : Type) [Field F] [Finite F], Claim F) ∧
    (IsIrreducible (lin σ) ∧ (σ (uni 1) : ℂ) = -1 ∧ (∀ α : F₂ˣ →* ℂˣ, α = 1) ∧
      ∀ α β : F₂ˣ →* ℂˣ, ¬ OccursIn (lin σ) (I α β)) ∧
    (∀ (F : Type) [Field F] [Finite F],
      ∃ ρ : Representation ℂ (GL (Fin 2) F) (Fin (Nat.card F - 1) → ℂ), IsIrreducible ρ ∧
        ∀ α β : Fˣ →* ℂˣ, ¬ OccursIn ρ (I α β)) ∧
    ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (m : ℕ)
      (ρ : Representation ℂ G (Fin m → ℂ)), IsIrreducible ρ →
      (∀ (n : ℕ) (τ : Representation ℂ H (Fin n → ℂ)), IsIrreducible τ →
        OccursIn τ (ρ.comp H.subtype) → OccursIn ρ (coind H.subtype τ)) ∧
      ∃ (n : ℕ) (τ : Representation ℂ H (Fin n → ℂ)), IsIrreducible τ ∧
        OccursIn τ (ρ.comp H.subtype) ∧ OccursIn ρ (coind H.subtype τ) := by
  have irr := Steinberg.lin_irr σ
  refine ⟨fun h => ?_, ⟨irr, σ_u, only_one, not_occurs⟩, fun F _ _ => every_field F,
    fun G _ _ H m ρ _ => ⟨fun n τ _ => occurs_induced H ρ τ, everything H ρ⟩⟩
  -- the model of `σ` on `ℂ¹` refutes the claim
  obtain ⟨n, ρ, hρ, e⟩ := irr_mem (lin σ)
  obtain ⟨α, β, o⟩ := h F₂ n ρ hρ
  have p := (pr_ne_iff ρ (I α β)).mpr o
  rw [e] at p
  exact not_occurs α β ((pr_ne_iff (lin σ) (I α β)).mp p)

end Arche.Lessons.FiniteLinear.FalseOneDimensional
