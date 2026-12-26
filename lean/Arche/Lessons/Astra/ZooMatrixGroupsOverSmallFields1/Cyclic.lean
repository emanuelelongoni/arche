import Arche.Lessons.Linear.TwoByTwoNormalForm

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Cyclic
open Matrix Arche.Lessons.Linear.NonsplitTorus Arche.Lessons.Linear.TwoByTwoNormalForm
open scoped MatrixGroups
variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ

-- First-column coordinates in the basis of a cyclic vector and its image.
lemma column (g : M) (ns : ∀ a : F, g ≠ a • (1 : M)) :
    ∃ v : Fin 2 → F, ∃ P : G, (∀ i, P.val i 0 = v i) ∧
      (∀ i, P.val i 1 = (g *ᵥ v) i) ∧ g * P.val = P.val * !![0,-g.det;1,g.trace] := by
  obtain ⟨P,h⟩ := companion _ ns
  refine ⟨fun i ↦ P.val i 0,P,fun _ ↦ rfl,fun i ↦ ?_,h⟩
  simpa [Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct] using
    (congrArg (fun X : M ↦ X i 0) h).symm

lemma coords (g : M) (ns : ∀ a : F, g ≠ a • (1 : M)) (k : M) :
    k * g = g * k ↔ ∃! p, pair g p = k := by
  obtain ⟨P,hP⟩ := companion _ ns
  let C : M := !![0,-g.det;1,g.trace]
  let K := (P⁻¹).val * k * P.val
  have hP' : (P⁻¹).val * g = C * (P⁻¹).val := by
    have hp : (P⁻¹).val * P.val = 1 := P.inv_val
    have hq : P.val * (P⁻¹).val = 1 := P.val_inv
    calc
      _ = (P⁻¹).val * (g * P.val) * (P⁻¹).val := by rw [mul_assoc, mul_assoc, hq,mul_one]
      _ = C * (P⁻¹).val := by rw [hP,← mul_assoc,hp,one_mul]
  have hp : (P⁻¹).val * P.val = 1 := P.inv_val
  have hq : P.val * (P⁻¹).val = 1 := P.val_inv
  have back (p : F × F) : pair g p = k ↔ pair C p = K := by
    have hf (x : M) : P.val * ((P⁻¹).val * x * P.val) * (P⁻¹).val = x := by
      rw [← mul_assoc,← mul_assoc,hq,one_mul,mul_assoc,hq,mul_one]
    have he : (P⁻¹).val * pair g p * P.val = pair C p := by
      simp only [pair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, hP', mul_assoc, hp]
    rw [← he]
    constructor
    · rintro rfl; rfl
    · intro h
      exact (hf _).symm.trans ((congrArg (fun x ↦ P.val * x * (P⁻¹).val) h).trans (hf _))
  constructor
  · intro hk
    have hc : K * C = C * K := by
      change g * P.val = P.val * C at hP
      unfold K
      rw [mul_assoc, ← hP, ← mul_assoc, mul_assoc (P⁻¹).val k, hk, ← mul_assoc, hP',
        mul_assoc C, mul_assoc C]
    refine ⟨(K 0 0,K 1 0), (back _).mpr ?_, ?_⟩
    · ext i j
      have h0 := congrArg (fun X : M ↦ X 0 0) hc
      have h1 := congrArg (fun X : M ↦ X 1 0) hc
      simp [C,Matrix.mul_apply,Fin.sum_univ_two] at h0 h1
      fin_cases i <;> fin_cases j <;> simp [pair,C,h0,h1] <;> ring
    · rintro ⟨a,b⟩ hab
      have h := (back _).mp hab
      exact Prod.ext (by simpa [pair,C] using congrArg (fun X : M ↦ X 0 0) h)
        (by simpa [pair,C] using congrArg (fun X : M ↦ X 1 0) h)
  · rintro ⟨p,rfl,_⟩
    simp [pair,Matrix.add_mul,Matrix.mul_add]

lemma det_formula (g : M) (p : F × F) :
    (pair g p).det = p.1^2 + g.trace*p.1*p.2 + g.det*p.2^2 := by
  obtain ⟨a,b⟩ := p
  by_cases hb : b = 0
  · simp [pair,hb]
  have he : pair g (a,b) = b • (g + (a/b) • (1 : M)) := by
    simp [pair, smul_add, smul_smul, mul_div_cancel₀ _ hb, add_comm]
  have hd (x : F) : (g + x • (1 : M)).det = x^2 + g.trace*x + g.det := by
    simp [det_fin_two,trace_fin_two]
    ring
  rw [he,det_smul,hd,Fintype.card_fin]
  dsimp
  field_simp

theorem normal_form (g : M) (ns : ∀ a : F, g ≠ a • (1 : M)) :
    (∃ v : Fin 2 → F, ∃ P : G, (∀ i, P.val i 0 = v i) ∧
      (∀ i, P.val i 1 = (g *ᵥ v) i) ∧ g * P.val = P.val * !![0,-g.det;1,g.trace]) ∧
    (∀ A B : G, (∀ a : F, A.val ≠ a • (1 : M)) → (∀ a : F, B.val ≠ a • (1 : M)) →
       A.val.trace = B.val.trace → A.val.det = B.val.det → IsConj A B) ∧
    (∀ k : M, k * g = g * k ↔ ∃! p, pair g p = k) ∧ Function.Injective (pair g) ∧
    (∀ p : F × F, (pair g p).det = p.1^2 + g.trace*p.1*p.2 + g.det*p.2^2) ∧
    Nat.card {x : G // x.val * g = g * x.val} =
      Nat.card {p : F × F // p.1^2 + g.trace*p.1*p.2 + g.det*p.2^2 ≠ 0} ∧
    (g.det = 1 → Nat.card {x : SL(2,F) // x.val * g = g * x.val} =
      Nat.card {p : F × F // p.1^2 + g.trace*p.1*p.2 + p.2^2 = 1}) := by
  have comm (p : F × F) : pair g p * g = g * pair g p := by
    simp [pair,Matrix.mul_add,Matrix.add_mul]
  have inj : Function.Injective (pair g) := by
    intro p q he
    exact ((coords g ns _).mp (comm q)).unique he rfl
  refine ⟨column g ns, fun A B ha hb ht hd ↦ isConj_iff.mpr (conjugate A B ha hb ht hd),
    coords g ns, inj, det_formula g, ?_, ?_⟩
  · let f : {p : F × F // p.1^2 + g.trace*p.1*p.2 + g.det*p.2^2 ≠ 0} →
        {x : G // x.val * g = g * x.val} := fun p ↦
      ⟨GeneralLinearGroup.mkOfDetNeZero (pair g p.val)
        (by rw [det_formula]; exact p.property),comm _⟩
    symm
    apply Nat.card_congr (Equiv.ofBijective f ?_)
    constructor
    · intro p q he
      exact Subtype.ext (inj (congrArg (fun x : {x : G // x.val * g = g * x.val} ↦ x.val.val) he))
    · rintro ⟨k,hk⟩
      obtain ⟨p,hp,_⟩ := (coords g ns _).mp hk
      exact ⟨⟨p,by rw [← det_formula,hp]; exact GeneralLinearGroup.det_ne_zero k⟩,
        Subtype.ext (Units.ext hp)⟩
  · intro hd
    let f : {p : F × F // p.1^2 + g.trace*p.1*p.2 + p.2^2 = 1} →
        {x : SL(2,F) // x.val * g = g * x.val} := fun p ↦
      ⟨⟨pair g p.val,by rw [det_formula,hd,one_mul]; exact p.property⟩,comm _⟩
    symm
    apply Nat.card_congr (Equiv.ofBijective f ?_)
    constructor
    · intro p q he
      exact Subtype.ext (inj (congrArg (fun x : {x : SL(2,F) // x.val * g = g * x.val} ↦ x.val.val) he))
    · rintro ⟨k,hk⟩
      obtain ⟨p,hp,_⟩ := (coords g ns _).mp hk
      have h : (pair g p).det = 1 := hp.symm ▸ k.property
      rw [det_formula,hd,one_mul] at h
      exact ⟨⟨p,h⟩, Subtype.ext (Subtype.ext hp)⟩

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Cyclic
