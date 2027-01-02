import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.End

set_option autoImplicit false

/-!
# Internal direct products of two subgroups, indecomposable groups, factorwise automorphisms
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.Shared

variable {G H : Type*} [Group G] [Group H]

/-- `G` is the internal direct product of `A` and `K`: both are normal, they generate `G`
(for normal subgroups this says `AK = G`, see `Internal.exists_mul`) and they meet in `1`. -/
structure Internal (A K : Subgroup G) : Prop where
  left : A.Normal
  right : K.Normal
  full : A ⊔ K = ⊤
  meet : A ⊓ K = ⊥

theorem Internal.exists_mul {A K : Subgroup G} (h : Internal A K) (g : G) :
    ∃ a ∈ A, ∃ k ∈ K, a * k = g := by
  have := h.right
  exact Subgroup.mem_sup_of_normal_right.mp (h.full ▸ Subgroup.mem_top g)

theorem Internal.commute {A K : Subgroup G} (h : Internal A K) {a k : G} (ha : a ∈ A)
    (hk : k ∈ K) : a * k = k * a :=
  Subgroup.commute_of_normal_of_disjoint A K h.left h.right (disjoint_iff.mpr h.meet) a k ha hk

/-- The multiplication map `A × K → G` of an internal direct product is an isomorphism. -/
noncomputable def Internal.iso {A K : Subgroup G} (h : Internal A K) : A × K ≃* G :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun x : A × K => (x.1 : G) * x.2) fun x y => by
      have c := h.commute y.1.2 x.2.2
      simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
      rw [mul_assoc, ← mul_assoc (y.1 : G), c]
      simp only [mul_assoc])
    ⟨by
      rw [injective_iff_map_eq_one]
      rintro ⟨⟨a, ha⟩, ⟨k, hk⟩⟩ one
      have one : a * k = 1 := one
      have eq : a = k⁻¹ := eq_inv_of_mul_eq_one_left one
      have ka : a ∈ A ⊓ K := ⟨ha, eq ▸ K.inv_mem hk⟩
      rw [h.meet, Subgroup.mem_bot] at ka
      subst ka
      have : k = 1 := by simpa using one
      subst this
      rfl,
     fun g => by
      obtain ⟨a, ha, k, hk, e⟩ := h.exists_mul g
      exact ⟨(⟨a, ha⟩, ⟨k, hk⟩), e⟩⟩

/-- The two axes of an external product, carried over by an isomorphism `θ`, are an internal
decomposition of the target. -/
theorem internal_of_iso {W : Type*} [Group W] (θ : G × H ≃* W) :
    Internal ((Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map θ.toMonoidHom)
      ((Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map θ.toMonoidHom) where
  left := (inferInstance : (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).Normal).map _ θ.surjective
  right := (inferInstance : (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).Normal).map _ θ.surjective
  full := by
    rw [← Subgroup.map_sup, eq_top_iff]
    intro w _
    obtain ⟨⟨g, h⟩, rfl⟩ := θ.surjective w
    refine ⟨(g, h), ?_, rfl⟩
    have e : (g, h) = (g, 1) * ((1, h) : G × H) := by simp
    rw [e]
    exact Subgroup.mul_mem_sup (by simp [Subgroup.mem_prod]) (by simp [Subgroup.mem_prod])
  meet := by
    rw [← Subgroup.map_inf _ _ _ θ.injective, Subgroup.map_eq_bot_iff_of_injective _ θ.injective,
      eq_bot_iff]
    rintro ⟨g, h⟩ ⟨⟨_, h1⟩, ⟨g1, _⟩⟩
    exact Subgroup.mem_bot.mpr (Prod.ext g1 h1)

/-- The first axis carried over by an isomorphism is a copy of the first factor. -/
noncomputable def firstAxisIso {W : Type*} [Group W] (θ : G × H ≃* W) :
    (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map θ.toMonoidHom ≃* G :=
  ((Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).equivMapOfInjective _ θ.injective).symm.trans
    { toFun := fun x => x.1.1
      invFun := fun g => ⟨(g, 1), by simp [Subgroup.mem_prod]⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp h.2).symm)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- The second axis carried over by an isomorphism is a copy of the second factor. -/
noncomputable def secondAxisIso {W : Type*} [Group W] (θ : G × H ≃* W) :
    (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map θ.toMonoidHom ≃* H :=
  ((Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).equivMapOfInjective _ θ.injective).symm.trans
    { toFun := fun x => x.1.2
      invFun := fun h => ⟨(1, h), by simp [Subgroup.mem_prod]⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext (Subgroup.mem_bot.mp h.1).symm rfl)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- `G` is not the internal direct product of two non-trivial normal subgroups. -/
def NoSplitting (G : Type*) [Group G] : Prop :=
  ∀ A K : Subgroup G, Internal A K → A = ⊥ ∨ K = ⊥

/-- An indecomposable group: not trivial, and not the internal direct product of two non-trivial
normal subgroups. -/
def Indecomposable (G : Type*) [Group G] : Prop := Nontrivial G ∧ NoSplitting G

/-- The external form: in a product `A × B` that is a copy of an unsplittable group one factor is
trivial. -/
theorem NoSplitting.of_iso {A B : Type*} [Group A] [Group B] (hG : NoSplitting G)
    (θ : A × B ≃* G) : Subsingleton A ∨ Subsingleton B := by
  rcases hG _ _ (internal_of_iso θ) with h | h
  · left
    have : Subsingleton ((Subgroup.prod ⊤ ⊥ : Subgroup (A × B)).map θ.toMonoidHom) := by
      rw [h]; infer_instance
    exact (firstAxisIso θ).symm.toEquiv.subsingleton
  · right
    have : Subsingleton ((Subgroup.prod ⊥ ⊤ : Subgroup (A × B)).map θ.toMonoidHom) := by
      rw [h]; infer_instance
    exact (secondAxisIso θ).symm.toEquiv.subsingleton

/-- `(α, β) ↦ α × β`, where `(α × β)(g, h) = (α g, β h)`, as a homomorphism
`Aut G × Aut H → Aut (G × H)`; the inverse of `α × β` is `α⁻¹ × β⁻¹`. -/
def factorwise : MulAut G × MulAut H →* MulAut (G × H) where
  toFun p :=
    { toFun := fun x => (p.1 x.1, p.2 x.2)
      invFun := fun x => (p.1⁻¹ x.1, p.2⁻¹ x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem factorwise_apply (α : MulAut G) (β : MulAut H) (g : G) (h : H) :
    factorwise (α, β) (g, h) = (α g, β h) := rfl

end Arche.Lessons.GroupProofs.ProductsDirect1.Shared
