import Arche.Lessons.GroupProofs.ProductsSemidirect1.RegularCentraliser

/-!
The holomorph of `G` as the normaliser of the left translations in `Sym(G)`.
`holLeftTranslation G g` is `λ(g) : x ↦ g x`, `holRightTranslation G g` is `ρ(g) : x ↦ x g⁻¹`,
`HolomorphGroup G` is `G ⋊ Aut(G)`, `holAffineRepresentation G` is `Θ(g, a) : x ↦ g a(x)`, and
`HolAutomorphisms G` is `Aut(G)` as a group of permutations of `G`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.HolomorphNormaliser

open Arche.Lessons.Products.Holomorph
open scoped Pointwise

variable (G : Type*) [Group G]

local notation "lam" => holLeftTranslation G
local notation "rho" => holRightTranslation G
local notation "L" => HolLeftTranslations G
local notation "R" => HolRightTranslations G
local notation "Aut'" => HolAutomorphisms G
local notation "perm" => MulAut.toPerm G
local notation "Θ" => holAffineRepresentation G

/-- `N_{Sym(X)}(S)`. -/
abbrev normaliser {X : Type*} (S : Subgroup (Equiv.Perm X)) : Subgroup (Equiv.Perm X) :=
  Subgroup.normalizer (S : Set (Equiv.Perm X))

/-- `S` is a normal subgroup of `P`, `S A = P` and `S ∩ A = 1`: the group `P` is the internal
semidirect product of `S` by `A`. -/
structure IsSemidirect {X : Type*} [Group X] (P S A : Subgroup X) : Prop where
  left_le : S ≤ P
  right_le : A ≤ P
  normal : (S.subgroupOf P).Normal
  mul_eq : (S : Set X) * (A : Set X) = P
  inf_eq : S ⊓ A = ⊥

theorem theta_eq (u : HolomorphGroup G) : Θ u = lam u.left * perm u.right := rfl

/-- `S ≤ N(S)`, and each automorphism `a` satisfies `a S a⁻¹ ⊆ S`, as does `a⁻¹`. -/
theorem perm_mem_normaliser (a : MulAut G) : perm a ∈ normaliser L := by
  have sub (a : MulAut G) (σ : Equiv.Perm G) (h : σ ∈ L) : perm a * σ * (perm a)⁻¹ ∈ L := by
    obtain ⟨g, rfl⟩ := h
    exact ⟨a g, (holAutConjugatesLeft G a g).symm⟩
  refine Subgroup.mem_normalizer_iff.2 fun σ => ⟨sub a σ, fun h => ?_⟩
  have back := sub a⁻¹ _ h
  rw [map_inv, inv_inv] at back
  convert back using 1
  group

/-- A normalising permutation that fixes `e` respects products. -/
theorem fixing_is_automorphism (τ : Equiv.Perm G) (hτ : τ ∈ normaliser L) (fix : τ 1 = 1) :
    ∃ a : MulAut G, perm a = τ := by
  have mul (g h : G) : τ (g * h) = τ g * τ h := by
    obtain ⟨g', e⟩ := (Subgroup.mem_normalizer_iff.1 hτ (lam g)).1 ⟨g, rfl⟩
    have eq : lam g' * τ = τ * lam g := by rw [e, inv_mul_cancel_right]
    have at_one : g' * τ 1 = τ (g * 1) := Equiv.congr_fun eq 1
    rw [fix, mul_one, mul_one] at at_one
    have at_h : g' * τ h = τ (g * h) := Equiv.congr_fun eq h
    rw [← at_h, at_one]
  exact ⟨{ τ with map_mul' := mul }, Equiv.ext fun _ => rfl⟩

/-- Move `e` back by a translation, then read off an automorphism. -/
theorem range_theta : (Θ).range = normaliser L := by
  refine le_antisymm ?_ fun σ hσ => ?_
  · rintro _ ⟨u, rfl⟩
    exact mul_mem (Subgroup.le_normalizer ⟨u.left, rfl⟩) (perm_mem_normaliser G u.right)
  · let g₀ := σ 1
    have hτ : (lam g₀)⁻¹ * σ ∈ normaliser L :=
      mul_mem (inv_mem (Subgroup.le_normalizer ⟨g₀, rfl⟩)) hσ
    have fix : ((lam g₀)⁻¹ * σ) 1 = 1 := by
      rw [← map_inv]; exact inv_mul_cancel (σ 1)
    obtain ⟨a, ha⟩ := fixing_is_automorphism G _ hτ fix
    refine ⟨⟨g₀, a⟩, ?_⟩
    rw [theta_eq, ha, mul_inv_cancel_left]

/-- The normaliser is the set `L Aut(G)`. -/
theorem left_mul_aut : (L : Set (Equiv.Perm G)) * (Aut' : Set (Equiv.Perm G)) = normaliser L := by
  rw [← range_theta]
  ext σ
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨g, a⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, ⟨u.left, rfl⟩, _, ⟨u.right, rfl⟩, rfl⟩

theorem aut_le : Aut' ≤ normaliser L := by
  rintro _ ⟨a, rfl⟩; exact perm_mem_normaliser G a

theorem left_inf_aut : L ⊓ Aut' = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨⟨g, rfl⟩, ⟨a, e⟩⟩
  have value : a 1 = g * 1 := Equiv.congr_fun e 1
  rw [map_one, mul_one] at value
  rw [← value, map_one]; exact one_mem _

theorem right_inf_aut : R ⊓ Aut' = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨⟨g, rfl⟩, ⟨a, e⟩⟩
  have value : a 1 = 1 * g⁻¹ := Equiv.congr_fun e 1
  rw [map_one, one_mul] at value
  rw [inv_eq_one.1 value.symm, map_one]; exact one_mem _

/-- `N(R) = ι N(L) ι⁻¹ = (ι L ι⁻¹)(ι Aut(G) ι⁻¹) = R Aut(G)` with `ι : x ↦ x⁻¹`. -/
theorem right_mul_aut : (R : Set (Equiv.Perm G)) * (Aut' : Set (Equiv.Perm G)) = normaliser R := by
  let c := MulAut.conj (Equiv.inv G)
  have hR : (L).map c.toMonoidHom = R := holInversionCarriesLeftSubgroupToRight G
  have hA : (Aut').map c.toMonoidHom = Aut' := by
    ext σ
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (holInversionCommutesWithAutomorphisms G a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, holInversionCommutesWithAutomorphisms G a⟩
  have hN : (normaliser L).map c.toMonoidHom = normaliser R := by
    rw [← hR]; exact holMapNormalizer c L
  rw [← hN, Subgroup.coe_map, ← left_mul_aut, Set.image_mul]
  exact congrArg₂ (· * ·) (congrArg SetLike.coe hR.symm) (congrArg SetLike.coe hA.symm)

/-- `ρ(g) = λ(g⁻¹) c_g` and `λ(g) = ρ(g⁻¹) c_g` give `R Aut(G) = L Aut(G)`. -/
theorem right_mul_aut_eq : (R : Set (Equiv.Perm G)) * (Aut' : Set (Equiv.Perm G)) =
    (L : Set (Equiv.Perm G)) * (Aut' : Set (Equiv.Perm G)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    refine ⟨_, ⟨g⁻¹, rfl⟩, _, ⟨MulAut.conj g * a, rfl⟩, ?_⟩
    change lam g⁻¹ * perm (MulAut.conj g * a) = rho g * perm a
    rw [holRightAsLeftInner, map_mul, ← mul_assoc]; rfl
  · rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    refine ⟨_, ⟨g⁻¹, rfl⟩, _, ⟨MulAut.conj g * a, rfl⟩, ?_⟩
    change rho g⁻¹ * perm (MulAut.conj g * a) = lam g * perm a
    rw [holLeftAsRightInner, map_mul, ← mul_assoc]; rfl

theorem normaliser_eq : normaliser R = normaliser L :=
  SetLike.coe_injective (by rw [← right_mul_aut, right_mul_aut_eq, left_mul_aut])

/-- The four parts of `grp.products.holomorph-as-normaliser`. -/
structure Statement : Prop where
  /-- Part 1, for `L`. -/
  conj_left : ∀ (a : MulAut G) (g : G), perm a * lam g * (perm a)⁻¹ = lam (a g)
  /-- Part 1, for `R`. -/
  conj_right : ∀ (a : MulAut G) (g : G), perm a * rho g * (perm a)⁻¹ = rho (a g)
  /-- Part 2: `Θ(g, a) = λ(g) a`, that is `x ↦ g a(x)`. The map `Θ` is a homomorphism by its type. -/
  theta_eq : ∀ u : HolomorphGroup G, Θ u = lam u.left * perm u.right
  theta_apply : ∀ (u : HolomorphGroup G) (x : G), Θ u x = u.left * u.right x
  theta_injective : Function.Injective Θ
  transitive : ∀ x y : G, ∃ u : HolomorphGroup G, Θ u x = y
  stabiliser : ∀ u : HolomorphGroup G,
    Θ u 1 = 1 ↔ u ∈ (SemidirectProduct.inr : MulAut G →* HolomorphGroup G).range
  /-- Part 3. -/
  range_theta : (Θ).range = normaliser L
  left_semidirect : IsSemidirect (normaliser L) L Aut'
  fixing : ∀ σ : Equiv.Perm G, σ ∈ normaliser L ∧ σ 1 = 1 ↔ σ ∈ Aut'
  /-- Part 4. -/
  normaliser_eq : normaliser R = normaliser L
  right_semidirect : IsSemidirect (normaliser L) R Aut'

/-- Certifies `grp.products.holomorph-as-normaliser.proof-fix-the-identity-then-read-off`. -/
theorem fixTheIdentityThenReadOff : Statement G where
  conj_left := holAutConjugatesLeft G
  conj_right := holAutConjugatesRight G
  theta_eq := theta_eq G
  theta_apply _ _ := rfl
  theta_injective := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine eq_bot_iff.2 fun u hu => ?_
    have hu : Θ u = 1 := hu
    have left : u.left * u.right 1 = 1 := Equiv.congr_fun hu 1
    rw [map_one, mul_one] at left
    refine Subgroup.mem_bot.2 (SemidirectProduct.ext left (MulEquiv.ext fun x => ?_))
    have value : u.left * u.right x = x := Equiv.congr_fun hu x
    rwa [left, one_mul] at value
  transitive x y := by
    refine ⟨SemidirectProduct.inl y * SemidirectProduct.inl x⁻¹, ?_⟩
    rw [← map_mul]
    exact inv_mul_cancel_right y x
  stabiliser u := by
    have value : Θ u 1 = u.left := by
      change u.left * u.right 1 = u.left
      rw [map_one, mul_one]
    rw [value]
    constructor
    · intro h
      exact ⟨u.right, SemidirectProduct.ext h.symm rfl⟩
    · rintro ⟨a, rfl⟩; rfl
  range_theta := range_theta G
  left_semidirect := ⟨Subgroup.le_normalizer, aut_le G, inferInstance, left_mul_aut G,
    left_inf_aut G⟩
  fixing σ := by
    constructor
    · rintro ⟨h, fix⟩
      obtain ⟨a, ha⟩ := fixing_is_automorphism G σ h fix
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨perm_mem_normaliser G a, map_one a⟩
  normaliser_eq := normaliser_eq G
  right_semidirect := by
    rw [← normaliser_eq]
    exact ⟨Subgroup.le_normalizer, by rw [normaliser_eq]; exact aut_le G, inferInstance,
      right_mul_aut G, right_inf_aut G⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect2.HolomorphNormaliser
