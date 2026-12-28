import Mathlib

namespace Arche.Lessons.CertFour.PermCycles.Regular

open Equiv

variable (G : Type*) [Group G]

/-- The left regular representation `λ(g)(x) = g x`. -/
def lam : G →* Perm G where
  toFun g := ⟨(g * ·), (g⁻¹ * ·), fun x => inv_mul_cancel_left g x, fun x => mul_inv_cancel_left g x⟩
  map_one' := Equiv.ext one_mul
  map_mul' g h := Equiv.ext (mul_assoc g h)

/-- The right regular representation `ρ(g)(x) = x g⁻¹`. -/
def rho : G →* Perm G where
  toFun g := ⟨(· * g⁻¹), (· * g), fun x => inv_mul_cancel_right x g, fun x => mul_inv_cancel_right x g⟩
  map_one' := Equiv.ext fun x => by change x * (1 : G)⁻¹ = x; simp
  map_mul' g h := Equiv.ext fun x => by change x * (g * h)⁻¹ = x * h⁻¹ * g⁻¹; simp [mul_assoc]

/-- The inversion map `ι(x) = x⁻¹`. -/
def iota : Perm G := ⟨(·⁻¹), (·⁻¹), inv_inv, inv_inv⟩

variable {G}
@[simp] theorem lam_apply (g x : G) : lam G g x = g * x := rfl
@[simp] theorem rho_apply (g x : G) : rho G g x = x * g⁻¹ := rfl
@[simp] theorem iota_apply (x : G) : iota G x = x⁻¹ := rfl
theorem iota_inv : (iota G)⁻¹ = iota G := rfl

theorem conj_lam (g : G) : iota G * lam G g * (iota G)⁻¹ = rho G g := by
  ext x
  rw [iota_inv]
  simp

variable (G)

/-- Source: grp.permutations.regular-representations-centralise.proof-a-map-commuting-with-left-translations-is-a-right-translation. -/
theorem commutingMapIsATranslation :
    (∀ g h : G, lam G g * rho G h = rho G h * lam G g) ∧
    Subgroup.centralizer ((lam G).range : Set (Perm G)) = (rho G).range ∧
    Subgroup.centralizer ((rho G).range : Set (Perm G)) = (lam G).range ∧
    (∀ g : G, iota G * lam G g * (iota G)⁻¹ = rho G g) ∧
    (lam G).range.map (MulAut.conj (iota G)).toMonoidHom = (rho G).range := by
  have part1 (g h : G) : lam G g * rho G h = rho G h * lam G g := by
    ext x
    simp [mul_assoc]
  refine ⟨part1, le_antisymm ?_ ?_, le_antisymm ?_ ?_, conj_lam, ?_⟩
  · intro f hf
    have comm (g x : G) : f (g * x) = g * f x :=
      (DFunLike.congr_fun (Subgroup.mem_centralizer_iff.mp hf _ ⟨g, rfl⟩) x).symm
    let c := f 1
    have value (g : G) : f g = g * c := by simpa using comm g 1
    exact ⟨c⁻¹, Equiv.ext fun g => by rw [rho_apply, inv_inv, value]⟩
  · rintro _ ⟨h, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    exact part1 g h
  · intro f hf
    have comm (h x : G) : f (x * h⁻¹) = f x * h⁻¹ :=
      (DFunLike.congr_fun (Subgroup.mem_centralizer_iff.mp hf _ ⟨h, rfl⟩) x).symm
    let c := f 1
    have value (y : G) : f y = c * y := by simpa using comm y⁻¹ 1
    exact ⟨c, by ext y; simp [value]⟩
  · rintro _ ⟨g, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨h, rfl⟩
    exact (part1 g h).symm
  · ext f
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (conj_lam g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, conj_lam g⟩

/-- Source: grp.permutations.regular-representations-centralise.proof-conjugate-by-inversion.
The hypothesis is the one of the claim. -/
theorem conjugateByInversion
    (h : Subgroup.centralizer ((lam G).range : Set (Perm G)) = (rho G).range) :
    Subgroup.centralizer ((rho G).range : Set (Perm G)) = (lam G).range := by
  have conj_rho (g : G) : iota G * rho G g * (iota G)⁻¹ = lam G g := by
    rw [← conj_lam g, iota_inv]
    ext x
    simp
  -- an automorphism carries the centraliser of a set to the centraliser of its image
  have carry (S : Set (Perm G)) (f : Perm G) :
      f ∈ Subgroup.centralizer S ↔
        MulAut.conj (iota G) f ∈ Subgroup.centralizer (MulAut.conj (iota G) '' S) := by
    simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_image, ← map_mul,
      (MulAut.conj (iota G)).injective.eq_iff]
  have imL : MulAut.conj (iota G) '' ((lam G).range : Set (Perm G)) = (rho G).range := by
    ext f
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (conj_lam g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, conj_lam g⟩
  have imR : MulAut.conj (iota G) '' ((rho G).range : Set (Perm G)) = (lam G).range := by
    ext f
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (conj_rho g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, conj_rho g⟩
  ext f
  obtain ⟨f, rfl⟩ := (MulAut.conj (iota G)).surjective f
  have right : MulAut.conj (iota G) f ∈ (lam G).range ↔ f ∈ (rho G).range := by
    rw [← SetLike.mem_coe, ← imR, (MulAut.conj (iota G)).injective.mem_set_image, SetLike.mem_coe]
  rw [right, ← imL, ← h]
  exact (carry _ f).symm

end Arche.Lessons.CertFour.PermCycles.Regular
