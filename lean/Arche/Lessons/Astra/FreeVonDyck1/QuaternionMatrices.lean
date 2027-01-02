import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices

noncomputable section
namespace Arche.Lessons.Astra.FreeVonDyck1.QuaternionMatrices

open Arche.Lessons.GroupProofs
open FreePresentations2.Shared FreePresentations1.Shared FreePresentations1.Dicyclic
open Matrix Complex
namespace DM
export FreePresentations1.DicyclicMatrices (M pair recognised ζ)
end DM

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Q8 := DM.M 2
def A : Q8 := DM.pair 2 0
def B : Q8 := (DM.pair 2 1)⁻¹
def mat (g : Q8) : Mat := (g.val).val

lemma root : DM.ζ 2 = I := by
  rw [DM.ζ]
  conv_rhs => rw [← exp_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

lemma standard : mat A = !![I,0;0,-I] ∧ mat B = !![0,1;-1,0] ∧
    mat (A*B) = !![0,I;I,0] := by
  have a : mat A = !![I,0;0,-I] := by
    change !![DM.ζ 2,0;0,(DM.ζ 2)⁻¹] = _
    rw [root,inv_I]
  have b : mat B = !![0,1;-1,0] := rfl
  refine ⟨a,b,?_⟩
  change mat A * mat B = _
  rw [a,b]
  simp

/-- DicyclicMatrices uses the negative of the second generator of the
lesson. Conjugation by the first generator corrects this convention. -/
theorem first : OrderAndForms 2 ∧
    ∃ e : Pres (dic 2) ≃* Q8, e (gen _ 0) = A ∧ e (gen _ 1) = B := by
  obtain ⟨o,e,ha,hb⟩ := DM.recognised (n := 2) (by decide)
  have ea : e (gen _ 0) = A := Subtype.ext ha
  have eb : e (gen _ 1) = DM.pair 2 1 := Subtype.ext hb
  refine ⟨o,e.trans (MulAut.conj A),?_,?_⟩
  · simp [ea]
  · change A * e (gen _ 1) * A⁻¹ = B
    rw [eb]
    apply Subtype.ext
    apply Units.ext
    change !![DM.ζ 2,0;0,(DM.ζ 2)⁻¹] * !![0,-1;1,0] * !![(DM.ζ 2)⁻¹,0;0,DM.ζ 2] =
      !![0,1;-1,0]
    rw [root,inv_I]
    simp

/-- The second relator is b² (ab)⁻². -/
def R : Set (Word (Fin 2)) :=
  {pow 0 2 ++ pow 1 (-2),
    [(1,true),(1,true),(1,false),(0,false),(1,false),(0,false)]}

lemma equal_squares {G : Type} [Group G] (φ : Fin 2 → G) :
    (∀ r ∈ R, val φ r = 1) ↔ φ 1 ^ 2 = φ 0 ^ 2 ∧ φ 1 ^ 2 = (φ 0 * φ 1)^2 := by
  have h := val_square 2 φ
  norm_num at h
  simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, h]
  have e : val φ [(1,true),(1,true),(1,false),(0,false),(1,false),(0,false)] =
      φ 1 ^ 2 * ((φ 0 * φ 1)^2)⁻¹ := by simp [val,pow_two,mul_assoc]
  simp only [e,mul_inv_eq_one]

lemma equivalent {G : Type} [Group G] (φ : Fin 2 → G) :
    (∀ r ∈ R, val φ r = 1) ↔ ∀ r ∈ dic 2, val φ r = 1 := by
  rw [equal_squares,relators_dic]
  generalize φ 0 = a
  generalize φ 1 = b
  constructor
  · rintro ⟨sq,prod⟩
    have bab : b*a*b = a := by
      apply mul_left_cancel (a := a)
      simpa only [pow_two,mul_assoc] using (prod.symm.trans sq)
    have twist : b*a*b⁻¹ = a⁻¹ := by
      calc
        _ = (b*a*b) * (b^2)⁻¹ := by group
        _ = a⁻¹ := by rw [bab,sq]; group
    have eq : a^2 = (a^2)⁻¹ := by
      calc
        _ = b * a^2 * b⁻¹ := by rw [← sq]; group
        _ = (b*a*b⁻¹)^2 := by rw [pow_two,pow_two]; group
        _ = _ := by rw [twist,inv_pow]
    refine ⟨?_,sq,twist⟩
    rw [pow_mul,pow_two (a^2),← eq_inv_iff_mul_eq_one]
    exact eq
  · rintro ⟨_,sq,twist⟩
    refine ⟨sq,?_⟩
    calc
      b^2 = a * (b*a*b⁻¹) * b^2 := by rw [twist]; group
      _ = (a*b)^2 := by rw [pow_two,pow_two]; group

theorem second : ∃ e : Pres R ≃* Q8, e (gen _ 0) = A ∧ e (gen _ 1) = B := by
  let f : Pres R →* Pres (dic 2) := dyck (gen (dic 2))
    ((equivalent _).mpr (fun _ => bar_relator))
  let g : Pres (dic 2) →* Pres R := dyck (gen R)
    ((equivalent _).mp (fun _ => bar_relator))
  have left : g.comp f = MonoidHom.id _ := by
    apply FreePresentations2.Shared.hom_ext
    intro i
    simp [f,g]
  have right : f.comp g = MonoidHom.id _ := by
    apply FreePresentations2.Shared.hom_ext
    intro i
    simp [f,g]
  have bij : Function.Bijective f :=
    ⟨Function.LeftInverse.injective (g := g) (fun x => DFunLike.congr_fun left x),
      Function.RightInverse.surjective (g := g) (fun x => DFunLike.congr_fun right x)⟩
  obtain ⟨e,ha,hb⟩ := first.2
  exact ⟨(MulEquiv.ofBijective f bij).trans e,by simpa [f] using ha,by simpa [f] using hb⟩

theorem matrices :
    (mat A = !![I,0;0,-I] ∧ mat B = !![0,1;-1,0] ∧ mat (A*B) = !![0,I;I,0]) ∧
    OrderAndForms 2 ∧
    (∃ e : Pres (dic 2) ≃* Q8, e (gen _ 0) = A ∧ e (gen _ 1) = B) ∧
    (∃ e : Pres R ≃* Q8, e (gen _ 0) = A ∧ e (gen _ 1) = B) :=
  ⟨standard,first.1,first.2,second⟩

end Arche.Lessons.Astra.FreeVonDyck1.QuaternionMatrices
