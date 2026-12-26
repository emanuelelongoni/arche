import Arche.Lessons.Linear.SylowOfSL2
import Arche.Lessons.CertFour.LinIwasawa.Line
namespace Arche.Lessons.Astra.LinearTransvections1.Conjugate
open Matrix Module Arche.Lessons.CertFour.LinIwasawa.Line
open scoped MatrixGroups
variable {F : Type*} [Field F]

def T (c : Fˣ) : SL(2,F) := ⟨!![1,c;0,1],by simp⟩

private lemma intertwine (c d : Fˣ) (g : SL(2,F)) :
    g * T c = T d * g ↔ g 1 0 = 0 ∧ g 0 0 * c = d * g 1 1 := by
  constructor
  · intro h
    have h₁ := congrArg (fun x : SL(2,F) => x 1 1) h
    have h₂ := congrArg (fun x : SL(2,F) => x 0 1) h
    change (g.val * (T c).val) 1 1 = ((T d).val * g.val) 1 1 at h₁
    change (g.val * (T c).val) 0 1 = ((T d).val * g.val) 0 1 at h₂
    simp [T,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
    exact ⟨h₁, add_right_cancel (h₂.trans (add_comm _ _))⟩
  · rintro ⟨h₁,h₂⟩
    ext i j
    change (g.val * (T c).val) i j = ((T d).val * g.val) i j
    fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂,add_comm]

theorem criterion (c d : Fˣ) : IsConj (T c) (T d) ↔ d/c ∈ squares F := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨h₁,h₂⟩ := (intertwine c d g).mp (mul_inv_eq_iff_eq_mul.mp hg)
    have h := g.det_coe
    rw [det_fin_two,h₁,mul_zero,sub_zero] at h
    refine ⟨Units.mk0 (g 0 0) (left_ne_zero_of_mul (h.trans_ne one_ne_zero)), ?_⟩
    change (_ : Fˣ)^2 = _
    apply (mul_right_injective c)
    rw [div_mul_cancel]
    apply Units.ext
    change g 0 0 ^ 2 * c = (d : F)
    calc
      _ = g 0 0 * (g 0 0*c) := by ring
      _ = d * (g 0 0 * g 1 1) := by rw [h₂]; ring
      _ = _ := by rw [h, mul_one]
  · rintro ⟨a,ha⟩
    change a^2 = d / c at ha
    let g : SL(2,F) := ⟨!![(a:F),0;0,↑a⁻¹],by simp⟩
    refine ⟨g,mul_inv_eq_iff_eq_mul.mpr ((intertwine c d g).mpr ⟨rfl,?_⟩)⟩
    change (a:F)*c = d*(↑a⁻¹ : F)
    rw [← (show a^2 * c = d by rw [ha,div_mul_cancel])]
    simp [pow_two,mul_assoc,mul_left_comm,mul_comm]

private theorem transport {V : Type*} [AddCommGroup V] [Module F V]
    (g : V ≃ₗ[F] V) (f : V →ₗ[F] F) (u : V) (hf : f ≠ 0) (hu : u ≠ 0) (h : f u = 0) :
    let l := f.comp g.symm.toLinearMap
    g u ≠ 0 ∧ l ≠ 0 ∧ l (g u) = 0 ∧
    (∀ x, g (LinearMap.transvection f u (g.symm x)) =
      LinearMap.transvection l (g u) x) ∧
    (∀ x, LinearMap.transvection l (g u) x = x ↔ x ∈ (LinearMap.ker f).map g.toLinearMap) := by
  have hu' : g u ≠ 0 := by simpa using hu
  refine ⟨hu',?_,by simp [h],?_,?_⟩
  · intro he
    apply hf
    ext x
    simpa using LinearMap.congr_fun he (g x)
  · intro x
    simp [LinearMap.transvection.apply]
  · intro x
    simp only [LinearMap.transvection.apply, add_eq_left, smul_eq_zero, hu', or_false,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
    exact ⟨fun h' => ⟨g.symm x,h',g.apply_symm_apply _⟩, by
      rintro ⟨y,hy,rfl⟩; simpa using (show f y = 0 from hy)⟩

theorem carry :
    (∀ {V : Type*} [AddCommGroup V] [Module F V]
      (g : V ≃ₗ[F] V) (f : V →ₗ[F] F) (u : V), f ≠ 0 → u ≠ 0 → f u = 0 →
      let l := f.comp g.symm.toLinearMap
      g u ≠ 0 ∧ l ≠ 0 ∧ l (g u) = 0 ∧
      (∀ x, g (LinearMap.transvection f u (g.symm x)) = LinearMap.transvection l (g u) x) ∧
      (∀ x, LinearMap.transvection l (g u) x = x ↔ x ∈ (LinearMap.ker f).map g.toLinearMap)) ∧
    (∀ c d : Fˣ, IsConj (T c) (T d) ↔ d/c ∈ squares F) :=
  ⟨fun g f u => transport g f u, criterion⟩

variable {n : ℕ}

def IsTrans (A : SL(n,F)) := ∃ (u : Fin n → F) (f : (Fin n → F) →ₗ[F] F),
  f ≠ 0 ∧ u ≠ 0 ∧ f u = 0 ∧ ∀ x, A.val *ᵥ x = x + f x • u

private lemma adapted (A : SL(n,F)) (h : IsTrans A) (i j : Fin n) (hij : i ≠ j) :
    ∃ P : Matrix (Fin n) (Fin n) F, P.det ≠ 0 ∧
      A.val * P = P * Matrix.transvection i j 1 := by
  classical
  obtain ⟨u,f,hf,hu,h,ha⟩ := h
  obtain ⟨s,b,x,y,hxy,hx,hy⟩ := exists_basis_of_pairing_eq_zero h hf hu
  letI := FiniteDimensional.fintypeBasisIndex b
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis b]; simp)
  let d := e.trans (Equiv.swap (e i) x)
  have hi : d i = x := by simp [d]
  let r := d.trans (Equiv.swap (d j) y)
  have ri : r i = x := by
    exact (Equiv.swap_apply_of_ne_of_ne (d.injective.ne hij) (hi.trans_ne hxy)).trans hi
  have rj : r j = y := by simp [r]
  let B := b.reindex r.symm
  let P := (Pi.basisFun F (Fin n)).toMatrix B
  have hp (a k) : P a k = b (r k) a := by simp [P, Basis.toMatrix_apply, B]
  letI := (Pi.basisFun F (Fin n)).invertibleToMatrix B
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P |>.mp (isUnit_of_invertible P)).ne_zero, ?_⟩
  ext a k
  have eq : (A.val * P) a k = (A.val *ᵥ b (r k)) a := by simp [Matrix.mul_apply,hp,mulVec,dotProduct]
  rw [eq,ha,hx,hy]
  by_cases hk : k = j
  · subst k
    rw [mul_transvection_apply_same,hp,hp,ri,rj]
    simp
  · have hn : y ≠ r k := rj.symm.trans_ne (r.injective.ne hk.symm)
    rw [mul_transvection_apply_of_ne i j a k hk,hp]
    simp [Basis.coord_apply, Finsupp.single_eq_of_ne hn]
