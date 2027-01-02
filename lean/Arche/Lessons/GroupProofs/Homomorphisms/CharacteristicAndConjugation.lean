import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic

/-!
# Conjugations and characteristic subgroups

`Char H` is the definition of the library: `f(H) ⊆ H` for every automorphism `f`. A subgroup `H` of
a subgroup `K` is read inside `K` as `H.subgroupOf K`.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.CharacteristicAndConjugation

variable {G : Type*} [Group G]

/-- `H` is characteristic in `G`: `f(H) ⊆ H` for every automorphism `f` of `G`. -/
def Char (H : Subgroup G) : Prop := ∀ f : MulAut G, f '' (H : Set G) ⊆ H

/-! ## Conjugations -/

/-- Conjugation by `g`, as a map. -/
def conj (g x : G) : G := g * x * g⁻¹

/-- `c_g c_h = c_{gh}`. -/
theorem conj_conj (g h x : G) : conj g (conj h x) = conj (g * h) x := by
  simp only [conj, mul_inv_rev, mul_assoc]

theorem conj_one (x : G) : conj 1 x = x := by simp [conj]

/-- `c_g(x) c_g(y) = c_g(xy)`: insert `g⁻¹ g`. -/
theorem conj_mul (g x y : G) : conj g (x * y) = conj g x * conj g y := by
  simp only [conj, mul_assoc, inv_mul_cancel_left]

/-- `c_g` as an automorphism, with inverse `c_{g⁻¹}`. -/
def conjAut (g : G) : MulAut G where
  toFun := conj g
  invFun := conj g⁻¹
  left_inv x := by rw [conj_conj, inv_mul_cancel, conj_one]
  right_inv x := by rw [conj_conj, mul_inv_cancel, conj_one]
  map_mul' := conj_mul g

/-- The homomorphism `c : G → Aut(G)`. -/
def conjHom : G →* MulAut G where
  toFun := conjAut
  map_one' := MulEquiv.ext conj_one
  map_mul' g h := MulEquiv.ext fun x => (conj_conj g h x).symm

/-- `c_g` is the identity exactly when `g` commutes with everything. -/
theorem conjHom_eq_one_iff (g : G) : conjHom g = 1 ↔ ∀ x, g * x = x * g := by
  constructor
  · intro h x
    have hx : g * x * g⁻¹ = x := DFunLike.congr_fun h x
    exact mul_inv_eq_iff_eq_mul.mp hx
  · intro h
    exact MulEquiv.ext fun x => mul_inv_eq_iff_eq_mul.mpr (h x)

theorem mem_ker_conjHom (z : G) : z ∈ (conjHom : G →* MulAut G).ker ↔ z ∈ Subgroup.center G := by
  rw [MonoidHom.mem_ker, conjHom_eq_one_iff, Subgroup.mem_center_iff]
  exact forall_congr' fun x => eq_comm

/-- `grp.homs.conjugation-automorphism.proof-compute`. Part 2 is computed first and gives the
inverse in part 1; part 3 multiplies `g x g⁻¹ = x` by `g`. -/
theorem conjugation_automorphism :
    (∀ g : G, ∃ φ : MulAut G, (∀ x, φ x = g * x * g⁻¹) ∧ ∀ x, φ⁻¹ x = g⁻¹ * x * g⁻¹⁻¹) ∧
    (∀ g h x : G, g * (h * x * h⁻¹) * g⁻¹ = g * h * x * (g * h)⁻¹) ∧
    (∀ x : G, 1 * x * 1⁻¹ = x) ∧
    ∃ c : G →* MulAut G, (∀ g x, c g x = g * x * g⁻¹) ∧
      (∀ g, (c g)⁻¹ = c g⁻¹) ∧
      (∀ g h, c g * c h = c (g * h)) ∧ c 1 = 1 ∧
      (∀ g, c g = 1 ↔ ∀ x, g * x = x * g) ∧ c.ker = Subgroup.center G :=
  ⟨fun g => ⟨conjAut g, fun _ => rfl, fun _ => rfl⟩, conj_conj, conj_one,
    conjHom, fun _ _ => rfl, fun g => (map_inv conjHom g).symm, fun g h => (map_mul conjHom g h).symm,
    map_one conjHom, conjHom_eq_one_iff, Subgroup.ext mem_ker_conjHom⟩

/-! ## The three forms of the definition -/

/-- (a) implies (b): apply (a) to `f⁻¹` as well. -/
theorem Char.image_eq {H : Subgroup G} (hH : Char H) (f : MulAut G) : f '' (H : Set G) = H := by
  apply Set.Subset.antisymm (hH f)
  intro h hh
  exact ⟨f⁻¹ h, hH f⁻¹ ⟨h, hh, rfl⟩, MulAut.apply_inv_self G f h⟩

/-- An automorphism `f` with `f(H) = H` restricts to an automorphism of `H`. -/
theorem exists_restriction {H : Subgroup G} (f : MulAut G) (hf : f '' (H : Set G) = H) :
    ∃ φ : MulAut H, ∀ h : H, (φ h : G) = f h := by
  have maps : ∀ h : H, f (h : G) ∈ H := fun h => by
    have : f (h : G) ∈ f '' (H : Set G) := ⟨h, h.2, rfl⟩
    rwa [hf] at this
  let φ : H →* H :=
    { toFun := fun h => ⟨f (h : G), maps h⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f (a : G) (b : G)) }
  refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b hab
    exact Subtype.ext (f.injective (congrArg Subtype.val hab))
  · intro b
    have hb : (b : G) ∈ f '' (H : Set G) := by rw [hf]; exact b.2
    obtain ⟨a, ha, e⟩ := hb
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩

/-- `grp.homs.characteristic-equivalent-forms.proof-apply-to-the-inverse`. The cycle (a) ⇒ (b) ⇒
(c) ⇒ (a). In (c) the automorphism `φ` of `H` has the values `f h`, which therefore lie in `H`. -/
theorem characteristic_forms (H : Subgroup G) : List.TFAE
    [∀ f : MulAut G, f '' (H : Set G) ⊆ H,
     ∀ f : MulAut G, f '' (H : Set G) = H,
     ∀ f : MulAut G, ∃ φ : MulAut H, ∀ h : H, (φ h : G) = f h] := by
  tfae_have 1 → 2 := fun h f => Char.image_eq h f
  tfae_have 2 → 3 := fun h f => exists_restriction f (h f)
  tfae_have 3 → 1 := by
    rintro h f _ ⟨x, hx, rfl⟩
    obtain ⟨φ, hφ⟩ := h f
    rw [← hφ ⟨x, hx⟩]
    exact (φ ⟨x, hx⟩).2
  tfae_finish

/-- The definition used here agrees with Mathlib's. -/
theorem char_iff (H : Subgroup G) : Char H ↔ H.Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  exact Iff.rfl

/-! ## Characteristic and normal -/

/-- `grp.homs.characteristic-implies-normal.proof-conjugations-are-automorphisms`. The conjugation
`c_g` is an automorphism, so `g H g⁻¹ = H`. -/
theorem characteristic_implies_normal (H : Subgroup G) (hH : Char H) :
    H.Normal ∧ ∀ g : G, (fun x => g * x * g⁻¹) '' (H : Set G) = H := by
  have h : ∀ g : G, (fun x => g * x * g⁻¹) '' (H : Set G) = H := fun g => hH.image_eq (conjAut g)
  exact ⟨⟨fun x hx g => (h g).subset ⟨x, hx, rfl⟩⟩, h⟩

/-- `grp.homs.characteristic-in-normal.proof-restrict-a-conjugation`. The conjugation `c_g` carries
`K` onto itself, so it restricts to an automorphism of `K`, which fixes `H`. -/
theorem characteristic_in_normal (H K : Subgroup G) (hHK : H ≤ K) (hH : Char (H.subgroupOf K))
    (hK : K.Normal) : H.Normal := by
  refine ⟨fun x hx g => ?_⟩
  have onto : conjAut g '' (K : Set G) = K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨k, hk, rfl⟩
      exact hK.conj_mem k hk g
    · intro k hk
      exact ⟨conj g⁻¹ k, hK.conj_mem k hk g⁻¹, (conjAut g).right_inv k⟩
  obtain ⟨φ, hφ⟩ := exists_restriction (conjAut g) onto
  have h : φ ⟨x, hHK hx⟩ ∈ H.subgroupOf K :=
    (hH.image_eq φ).subset ⟨⟨x, hHK hx⟩, hx, rfl⟩
  have h' : (φ ⟨x, hHK hx⟩ : G) ∈ H := h
  rwa [hφ] at h'

/-- `grp.homs.characteristic-transitive.proof-restrict-to-the-middle`. An automorphism of `G`
restricts to one of `K`, by form (c), and that one carries `H` onto itself. -/
theorem characteristic_transitive (H K : Subgroup G) (hHK : H ≤ K) (hH : Char (H.subgroupOf K))
    (hK : Char K) : Char H := by
  rintro f _ ⟨x, hx, rfl⟩
  have forms : Char K ↔ ∀ f : MulAut G, ∃ φ : MulAut K, ∀ k : K, (φ k : G) = f k :=
    (characteristic_forms K).out 1 3
  obtain ⟨φ, hφ⟩ := forms.mp hK f
  have h : φ ⟨x, hHK hx⟩ ∈ H.subgroupOf K :=
    (hH.image_eq φ).subset ⟨⟨x, hHK hx⟩, hx, rfl⟩
  have h' : (φ ⟨x, hHK hx⟩ : G) ∈ H := h
  rwa [hφ] at h'

/-! ## The centre, and other subgroups described without choices -/

/-- `c_{f(z)} = f c_z f⁻¹` in `Aut(G)`. -/
theorem conjHom_apply (f : MulAut G) (z : G) : conjHom (f z) = f * conjHom z * f⁻¹ := by
  refine MulEquiv.ext fun x => ?_
  change f z * x * (f z)⁻¹ = f (z * f⁻¹ x * z⁻¹)
  rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self]

/-- `grp.homs.centre-characteristic.proof-kernel-of-conjugation`. The centre is the kernel of
`g ↦ c_g`, and `c_{f(z)} = f c_z f⁻¹` is the identity when `c_z` is. -/
theorem centre_characteristic_by_kernel (f : MulAut G) :
    f '' (Subgroup.center G : Set G) = Subgroup.center G := by
  refine Char.image_eq (H := Subgroup.center G) ?_ f
  rintro f _ ⟨z, hz, rfl⟩
  have hz' : conjHom z = 1 := (mem_ker_conjHom z).mpr hz
  refine (mem_ker_conjHom (f z)).mp ?_
  rw [MonoidHom.mem_ker, conjHom_apply, hz', mul_one, mul_inv_cancel]

/-- `grp.homs.centre-characteristic.proof-push-the-property`. Each description is carried through
`f`. In part 2 "of the same order" means that a bijection exists, so infinite subgroups are
included. -/
theorem described_without_choices :
    Char (Subgroup.center G) ∧
    (∀ H : Subgroup G, (∀ K : Subgroup G, Nonempty (K ≃* H) → K = H) → Char H) ∧
    (∀ H : Subgroup G, (∀ K : Subgroup G, Nonempty (K ≃ H) → K = H) → Char H) ∧
    (∀ (m : ℤ) (T : Subgroup G), (T : Set G) = {x | x ^ m = 1} → Char T) ∧
    ({x : DihedralGroup 4 | x ^ 2 = 1}.ncard = 6 ∧
      ¬ ∃ T : Subgroup (DihedralGroup 4), (T : Set (DihedralGroup 4)) = {x | x ^ 2 = 1}) ∧
    ((∀ x y : G, x * y = y * x) → ∀ m : ℤ, ∃ T : Subgroup G, (T : Set G) = {x | x ^ m = 1}) := by
  have two : ∀ H : Subgroup G, (∀ K : Subgroup G, Nonempty (K ≃* H) → K = H) → Char H := by
    intro H only f
    have h : H.map f.toMonoidHom = H :=
      only _ ⟨(H.equivMapOfInjective f.toMonoidHom f.injective).symm⟩
    exact (congrArg (fun K : Subgroup G => (K : Set G)) h).subset
  have six : {x : DihedralGroup 4 | x ^ 2 = 1}.ncard = 6 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  refine ⟨?_, two, ?_, ?_, ⟨six, ?_⟩, ?_⟩
  · rintro f _ ⟨z, hz, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← map_mul, Subgroup.mem_center_iff.mp hz x, map_mul]
  · exact fun H only => two H fun K ⟨e⟩ => only K ⟨e.toEquiv⟩
  · rintro m T hT f _ ⟨x, hx, rfl⟩
    rw [hT] at hx ⊢
    change f x ^ m = 1
    rw [← map_zpow, show x ^ m = 1 from hx, map_one]
  · rintro ⟨T, hT⟩
    have h := T.card_subgroup_dvd_card
    have h6 : Nat.card T = 6 := by rw [← six, ← hT]; rfl
    rw [h6, DihedralGroup.nat_card] at h
    omega
  · intro comm m
    refine ⟨{ carrier := {x | x ^ m = 1}, one_mem' := one_zpow m, mul_mem' := ?_,
              inv_mem' := ?_ }, rfl⟩
    · intro a b ha hb
      change (a * b) ^ m = 1
      rw [Commute.mul_zpow (comm a b), show a ^ m = 1 from ha, show b ^ m = 1 from hb, one_mul]
    · intro a ha
      change a⁻¹ ^ m = 1
      rw [inv_zpow, show a ^ m = 1 from ha, inv_one]

end Arche.Lessons.GroupProofs.Homomorphisms.CharacteristicAndConjugation
