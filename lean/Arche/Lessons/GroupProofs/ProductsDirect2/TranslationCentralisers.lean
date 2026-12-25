import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Units.Equiv

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.TranslationCentralisers

open Equiv

/-- A permutation that commutes with every element of a transitive group of permutations and fixes
one point is the identity. -/
theorem eq_one_of_fixes_point {X : Type*} (T : Subgroup (Perm X))
    (transitive : ∀ x y : X, ∃ t ∈ T, t x = y) (σ : Perm X) (comm : ∀ t ∈ T, σ * t = t * σ)
    (x : X) (fixed : σ x = x) : σ = 1 := by
  ext y
  obtain ⟨t, ht, rfl⟩ := transitive x y
  calc σ (t x) = t (σ x) := congrArg (fun τ : Perm X => τ x) (comm t ht)
    _ = t x := by rw [fixed]

variable (G : Type*) [Group G]

/-- The left regular representation, `lam g x = g x`. -/
def lam : G →* Perm G where
  toFun g := Equiv.mulLeft g
  map_one' := by ext x; simp
  map_mul' g h := Equiv.ext fun x => mul_assoc g h x

/-- The right regular representation, `rho g x = x g⁻¹`. -/
def rho : G →* Perm G where
  toFun g := Equiv.mulRight g⁻¹
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [mul_assoc]

variable {G}

theorem lam_apply (g x : G) : lam G g x = g * x := rfl

theorem rho_apply (g x : G) : rho G g x = x * g⁻¹ := rfl

theorem lam_comm_rho (g h : G) : lam G g * rho G h = rho G h * lam G g := by
  ext x
  exact (mul_assoc g x h⁻¹).symm

theorem left_transitive (g h : G) : ∃ t ∈ (lam G).range, t g = h :=
  ⟨lam G (h * g⁻¹), ⟨_, rfl⟩, by rw [lam_apply, inv_mul_cancel_right]⟩

theorem right_transitive (g h : G) : ∃ t ∈ (rho G).range, t g = h :=
  ⟨rho G (h⁻¹ * g), ⟨_, rfl⟩, by rw [rho_apply, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩

/-- If `T` is transitive, and `τ` and `σ` commute with `T` and agree at one point, they are equal. -/
theorem eq_of_agree {X : Type*} (T : Subgroup (Perm X))
    (transitive : ∀ x y : X, ∃ t ∈ T, t x = y) {σ τ : Perm X}
    (hσ : σ ∈ Subgroup.centralizer (T : Set (Perm X)))
    (hτ : τ ∈ Subgroup.centralizer (T : Set (Perm X))) (x : X) (agree : σ x = τ x) : σ = τ := by
  have inside := Subgroup.mul_mem _ (Subgroup.inv_mem _ hτ) hσ
  have trivial : τ⁻¹ * σ = 1 := eq_one_of_fixes_point T transitive _
    (fun t ht => (Subgroup.mem_centralizer_iff.mp inside t ht).symm) x
    (by rw [Perm.mul_apply, agree]; exact τ.symm_apply_apply x)
  exact (inv_mul_eq_one.mp trivial).symm

/-- `grp.products.centraliser-of-regular-representation.proof-centraliser-of-transitive-is-semiregular`:
in `Sym(G)` the centraliser of the left translations is the group of right translations, and the
centraliser of the right translations is the group of left translations. -/
theorem translation_centralisers :
    Subgroup.centralizer ((lam G).range : Set (Perm G)) = (rho G).range ∧
    Subgroup.centralizer ((rho G).range : Set (Perm G)) = (lam G).range := by
  have right_le : (rho G).range ≤ Subgroup.centralizer ((lam G).range : Set (Perm G)) := by
    rintro _ ⟨h, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    exact lam_comm_rho g h
  have left_le : (lam G).range ≤ Subgroup.centralizer ((rho G).range : Set (Perm G)) := by
    rintro _ ⟨g, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨h, rfl⟩
    exact (lam_comm_rho g h).symm
  constructor
  · refine le_antisymm (fun σ hσ => ?_) right_le
    refine ⟨(σ 1)⁻¹, (eq_of_agree _ left_transitive hσ (right_le ⟨_, rfl⟩) 1 ?_).symm⟩
    rw [rho_apply, inv_inv, one_mul]
  · refine le_antisymm (fun σ hσ => ?_) left_le
    refine ⟨σ 1, (eq_of_agree _ right_transitive hσ (left_le ⟨_, rfl⟩) 1 ?_).symm⟩
    rw [lam_apply, mul_one]

end Arche.Lessons.GroupProofs.ProductsDirect2.TranslationCentralisers
