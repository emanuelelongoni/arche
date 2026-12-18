import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Permutations.Cayley

variable {G : Type*} [Group G]

/-- grp.permutations.cayley.proof-left-multiplication, permutation.
Left multiplication is undone on both sides by multiplication by the inverse. -/
def leftTranslation (g : G) : Equiv.Perm G where
  toFun x := g * x
  invFun x := g⁻¹ * x
  left_inv x := by simp only [← mul_assoc, inv_mul_cancel, one_mul]
  right_inv x := by simp only [← mul_assoc, mul_inv_cancel, one_mul]

/-- grp.permutations.cayley.proof-left-multiplication, permutation.
Identify the inverse permutation and both products. -/
theorem translation_inverse (g : G) :
    (leftTranslation g)⁻¹ = leftTranslation g⁻¹ ∧
    leftTranslation g⁻¹ * leftTranslation g = 1 ∧
    leftTranslation g * leftTranslation g⁻¹ = 1 := by
  have h : (leftTranslation g)⁻¹ = leftTranslation g⁻¹ := Equiv.ext fun _ => rfl
  exact ⟨h, h ▸ inv_mul_cancel (leftTranslation g), h ▸ mul_inv_cancel (leftTranslation g)⟩

/-- grp.permutations.cayley.proof-left-multiplication, homomorphism.
The right factor acts first. -/
theorem translation_mul (g h : G) :
    leftTranslation (g * h) = leftTranslation g * leftTranslation h :=
  Equiv.ext fun x => mul_assoc g h x

/-- grp.permutations.cayley.proof-left-multiplication, homomorphism.
Bundle the product rule with the identity translation. -/
def regular (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun := leftTranslation
  map_one' := Equiv.ext fun x => one_mul x
  map_mul' := translation_mul

/-- grp.permutations.cayley.proof-left-multiplication, faithful.
Recover the multiplier at the identity. -/
theorem at_one (g : G) : leftTranslation g 1 = g := mul_one g

/-- grp.permutations.cayley.proof-left-multiplication, faithful.
Equal permutations have equal values at the identity. -/
theorem regular_injective (G : Type*) [Group G] : Function.Injective (regular G) := by
  intro g h e
  exact (at_one g).symm.trans ((congrArg (fun σ : Equiv.Perm G => σ 1) e).trans (at_one h))

/-- grp.permutations.cayley.proof-left-multiplication, image.
Evaluation at one inverts the map onto its range. -/
def ontoImage (G : Type*) [Group G] : G ≃* (regular G).range where
  toFun g := ⟨regular G g, g, rfl⟩
  invFun σ := (σ : Equiv.Perm G) 1
  left_inv g := at_one g
  right_inv := by
    rintro ⟨σ, g, rfl⟩
    exact Subtype.ext (congrArg (regular G) (at_one g))
  map_mul' g h := Subtype.ext (translation_mul g h)

variable {n : ℕ}

/-- grp.permutations.cayley.proof-left-multiplication, finite.
Conjugate by the labelling and undo it by conjugating back. -/
def relabel (β : G ≃ Fin n) : Equiv.Perm G ≃* Equiv.Perm (Fin n) where
  toFun σ := (β.symm.trans σ).trans β
  invFun τ := (β.trans τ).trans β.symm
  left_inv σ := by
    apply Equiv.ext
    intro x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  right_inv τ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  map_mul' σ τ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

/-- grp.permutations.cayley.proof-left-multiplication, finite.
Restrict the labelling isomorphism to the regular image and its mapped subgroup. -/
def relabelImage (β : G ≃ Fin n) :
    (regular G).range ≃* (regular G).range.map (relabel β).toMonoidHom where
  toFun σ := ⟨relabel β σ.val, σ.val, σ.property, rfl⟩
  invFun τ := ⟨(relabel β).symm τ.val, by
    obtain ⟨σ, hσ, e⟩ := τ.property
    change relabel β σ = τ.val at e
    rw [← e, MulEquiv.symm_apply_apply]
    exact hσ⟩
  left_inv σ := Subtype.ext ((relabel β).symm_apply_apply σ.val)
  right_inv τ := Subtype.ext ((relabel β).apply_symm_apply τ.val)
  map_mul' σ τ := Subtype.ext (map_mul (relabel β) σ.val τ.val)

/-- grp.permutations.cayley.proof-left-multiplication, finite.
Send g to the relabelling of its left translation. -/
def finiteImage (β : G ≃ Fin n) : G ≃* (regular G).range.map (relabel β).toMonoidHom :=
  (ontoImage G).trans (relabelImage β)

/-- grp.permutations.cayley.proof-left-multiplication, steps permutation,
homomorphism, faithful, image and finite. Cayley's theorem by left multiplication. -/
theorem left_multiplication (G : Type*) [Group G] :
    (∀ g x : G, regular G g x = g * x) ∧ Function.Injective (regular G) ∧
    (∃ φ : G ≃* (regular G).range, (∀ g, (φ g : Equiv.Perm G) = regular G g) ∧
      ∀ σ, φ.symm σ = (σ : Equiv.Perm G) 1) ∧
    (∀ n : ℕ, Finite G → Nat.card G = n →
      ∃ H : Subgroup (Equiv.Perm (Fin n)), Nonempty (G ≃* H)) := by
  have permutation : ∀ g : G, (leftTranslation g)⁻¹ = leftTranslation g⁻¹ ∧
      leftTranslation g⁻¹ * leftTranslation g = 1 ∧
      leftTranslation g * leftTranslation g⁻¹ = 1 := translation_inverse
  have homomorphism : (∀ g x : G, regular G g x = g * x) ∧
      ∀ g h : G, regular G (g * h) = regular G g * regular G h :=
    ⟨fun _ _ => rfl, translation_mul⟩
  have faithful := regular_injective G
  have image : ∃ φ : G ≃* (regular G).range, (∀ g, (φ g : Equiv.Perm G) = regular G g) ∧
      ∀ σ, φ.symm σ = (σ : Equiv.Perm G) 1 := ⟨ontoImage G, fun _ => rfl, fun _ => rfl⟩
  have finite : ∀ n : ℕ, Finite G → Nat.card G = n →
      ∃ H : Subgroup (Equiv.Perm (Fin n)), Nonempty (G ≃* H) := by
    intro n hfin hn
    let β : G ≃ Fin n := Finite.equivFinOfCardEq hn
    exact ⟨(regular G).range.map (relabel β).toMonoidHom, ⟨finiteImage β⟩⟩
  exact ⟨homomorphism.1, faithful, image, finite⟩

end Arche.Lessons.Permutations.Cayley
