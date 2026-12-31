import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Poles
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Cyclic

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Station
open Matrix hiding vec
open Arche.Lessons.Linear SU2CoversSO3 PolesOfRotationGroup Poles
open scoped Quaternion
noncomputable section

def rot (q : Q) : W ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective (psi q.val).mulVecLin
    ⟨Matrix.mulVec_injective_of_det_ne_zero (by rw [psi_det,norm_one]; simp),onto_vec q⟩

/-- A point of the signed blow-up is fixed exactly when its direction and its
vector modulo sign are fixed. -/
def Fixed (q : Q) (v : W) (x : Axis) :=
  image q x = x ∧ (rot q v = v ∨ rot q v = -v)

lemma free (q : Q) (v : W) (hv : v ≠ 0) :
    (rot q v = v ∨ rot q v = -v) ↔ q = 1 ∨ q = -1 := by
  constructor
  · rintro (h|h)
    · exact Or.inl (Subtype.ext (faithful hv (h.trans (by change v = psi 1 *ᵥ v; simp [psi_one]))))
    · exact Or.inr (Subtype.ext (faithful hv (h.trans (by change -v = psi (-1) *ᵥ v; rw [map_neg,psi_one,neg_mulVec,one_mulVec]))))
  · rintro (rfl|rfl)
    · left; change psi 1 *ᵥ v = v; simp [psi_one]
    · right; change psi (-1) *ᵥ v = -v; rw [map_neg,psi_one,neg_mulVec,one_mulVec]

lemma fixed_iff (G : Subgroup Q) [Finite G] (v : W) (x : Axis) :
    (∃ q ∈ G, q ≠ 1 ∧ q ≠ -1 ∧ Fixed q v x) ↔ v = 0 ∧ x.val ∈ poles (R G) := by
  rw [pole_equiv]
  constructor
  · rintro ⟨q,hq,h₁,h₂,hx,hv⟩
    exact ⟨by by_contra ne; exact (free q v ne |>.mp hv).elim h₁ h₂, q,hq,h₁,h₂,hx⟩
  · rintro ⟨rfl,q,hq,h₁,h₂,hx⟩
    exact ⟨q,hq,h₁,h₂,hx,Or.inl (map_zero _)⟩

def frame (u : Q) (a b : ℂ) : W := rot u ![a,b]

lemma components (u : Q) (a b : ℂ) :
    frame u a b = a • frame u 1 0 + b • frame u 0 1 := by
  unfold frame
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  funext j
  fin_cases j <;> simp

lemma first (u : Q) : frame u 1 0 ∈ eig (image u north) :=
  (moves u north _).mpr ((north_iff _).mpr rfl)

lemma second (u : Q) : frame u 0 1 ∈ eig (opposite (image u north)) := by
  have eq : opposite (image u north) = image u (opposite north) := by
    apply Subtype.ext; simp [opposite,image,act,mulVec_neg]
  change psi u.val *ᵥ ![0,1] ∈ _
  rw [eq,moves,in_eig]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [mulVec,dotProduct,psi,vec,opposite,north,Fin.sum_univ_succ]

variable (G : Subgroup Q) [Finite G]
set_option linter.unusedSectionVars false

lemma powers (x : Axis) (u : Q) (hu : image u north = x) (m : ℕ) (a b : ℂ) :
    rot (gen G x ^ m) (frame u a b) =
      frame u (root (n G x)^m*a) ((root (n G x)^m)⁻¹*b) := by
  have h₁ := first u
  have h₂ := second u
  rw [hu] at h₁ h₂
  have l := Poles.split x (Real.pi / n G x) _ h₁
  have r := Poles.split (opposite x) (-(Real.pi / n G x)) _ h₂
  rw [negative_angle,Complex.ofReal_neg,neg_mul,Complex.exp_neg] at r
  change psi (gen G x ^ m : Q).val *ᵥ frame u a b = _
  rw [components, mulVec_add, mulVec_smul, mulVec_smul,
    eigenpower (gen G x) _ (root (n G x)) l,
    eigenpower (gen G x) _ (root (n G x))⁻¹ r, inv_pow, smul_smul, smul_smul,
    mul_comm a, mul_comm b,← components]

def atBasis (u q : Q) : W ≃ₗ[ℂ] W :=
  ((rot u).trans (rot q)).trans (rot u).symm

lemma root_square (d : ℕ) : root d ^ 2 = Cyclic.eta d := by
  rw [root,Cyclic.eta,pow_two,← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The nonvanishing denominator also certifies that the chart is preserved. -/
def Acts (e : W ≃ₗ[ℂ] W) (d i : ℕ) : Prop :=
  ∀ w t : ℂ, e ![1,t] 0 ≠ 0 ∧
    (w*(e ![1,t] 0)^2,e ![1,t] 1 / e ![1,t] 0) =
      (Cyclic.eta d ^ i * w,(Cyclic.eta d ^ i)⁻¹ * t)

lemma onChart (x : Axis) (h : 2 ≤ n G x) (u : Q) (hu : image u north = x)
    (m : ℕ) : Acts (atBasis u (gen G x ^ m)) (n G x) (m % n G x) := by
  intro w t
  have act : atBasis u (gen G x ^ m) ![1,t] =
      ![root (n G x)^m*1, (root (n G x)^m)⁻¹*t] :=
    (rot u).symm_apply_eq.mpr (powers G x u hu m 1 t)
  have reduce : Cyclic.eta (n G x) ^ (m % n G x) = Cyclic.eta (n G x)^m := by
    conv_lhs => arg 2; arg 2; rw [(Cyclic.roots _ h).eq_orderOf]
    exact pow_mod_orderOf _ _
  rw [act,reduce,← root_square,pow_right_comm]
  have nz := pow_ne_zero m ((primitive _ h).ne_zero (by omega))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,mul_one]
  exact ⟨nz,Prod.ext (mul_comm _ _) (by field_simp)⟩

lemma all_powers (minus : (-1 : Q) ∈ G) (x : Axis) (h : 2 ≤ n G x) (u : Q)
    (hu : image u north = x) :
    (∀ q ∈ station G x, ∃ i < n G x, Acts (atBasis u q) (n G x) i) ∧
    (∀ i < n G x, ∃ q ∈ station G x, Acts (atBasis u q) (n G x) i) := by
  constructor
  · intro q hq
    obtain ⟨m,_,rfl⟩ := enumerate G minus x h hq
    exact ⟨_,Nat.mod_lt _ (by omega),onChart G x h u hu m⟩
  · intro i hi
    refine ⟨gen G x ^ i,?_,?_⟩
    · rw [generate G minus x h]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · simpa only [Nat.mod_eq_of_lt hi] using onChart G x h u hu i

def Diag (e : W ≃ₗ[ℂ] W) (d i : ℕ) :=
  ∀ a b : ℂ, e ![a,b] = ![root d^i*a,(root d^i)⁻¹*b]

def Statement (G : Subgroup Q) [Finite G] : Prop :=
  (∀ v x, (∃ q ∈ G, q ≠ 1 ∧ q ≠ -1 ∧ Fixed q v x) ↔
    v = 0 ∧ x.val ∈ poles (R G)) ∧
  ∀ x : Axis, 2 ≤ n G x → ∃ u : Q, image u north = x ∧ frame u 1 0 ∈ eig x ∧
    (∀ q ∈ station G x, ∃ i < 2*n G x, Diag (atBasis u q) (n G x) i) ∧
    (∀ i : ℕ, gen G x ^ i ∈ station G x ∧ Diag (atBasis u (gen G x ^ i)) (n G x) i) ∧
    (∀ q ∈ station G x, ∃ i < n G x, Acts (atBasis u q) (n G x) i) ∧
    (∀ i < n G x, ∃ q ∈ station G x, Acts (atBasis u q) (n G x) i)

theorem certificate (minus : (-1 : Q) ∈ G) : Statement G := by
  refine ⟨fixed_iff G,?_⟩
  intro x h
  obtain ⟨u,hu⟩ := all_axes x
  have diag (i) : Diag (atBasis u (gen G x ^ i)) (n G x) i :=
    fun a b => (rot u).symm_apply_eq.mpr (powers G x u hu i a b)
  refine ⟨u,hu,hu ▸ first u,?_,fun i => ⟨?_,diag i⟩,all_powers G minus x h u hu⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := enumerate G minus x h hq
    exact ⟨i,hi,diag i⟩
  rw [generate G minus x h]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Station
