import Arche.Lessons.Astra.LinearProjectiveSpace1.Shared
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Clear
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V

open Matrix.SpecialLinearGroup

lemma row {i j : Fin n} (h : i ≠ j) (a : F) (v : V) (k : Fin n) :
    (Matrix.SpecialLinearGroup.transvection h a • v) k =
      v k + if k = i then a * v j else 0 := by
  rw [Matrix.SpecialLinearGroup.smul_def,transvection_coe]
  change ((1 + single i j a) *ᵥ v) k = _
  rw [add_mulVec,one_mulVec,single_mulVec_eq]
  by_cases e : k = i <;> simp [e]

lemma eliminate (v z : V) (i : Fin n) (hz : z i = 0) (hv : v i ≠ 0)
    (s : Finset (Fin n)) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F,
      g • z = z ∧ (g • v) i = v i ∧ ∀ k ∈ s, k ≠ i → (g • v) k = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨g,hg,hi,hs⟩ := ih
    by_cases h : k = i
    · subst k
      exact ⟨g,hg,hi,fun l hl ne => hs l ((Finset.mem_insert.mp hl).resolve_left ne) ne⟩
    let t := Matrix.SpecialLinearGroup.transvection h (-((g • v) k) / v i)
    refine ⟨t*g,?_,?_,?_⟩
    · rw [mul_smul,hg]
      ext l
      simp [t,row,hz]
    · rw [mul_smul]
      simp [t,row,Ne.symm h,hi]
    · intro l hl ne
      rw [mul_smul]
      by_cases lk : l = k
      · subst l
        simp [t,row,hi,div_mul_cancel₀ _ hv]
      · simp [t,row,lk,hs l ((Finset.mem_insert.mp hl).resolve_left lk) ne]

lemma normalise (v z : V) (i j : Fin n) (hz : z i = 0) (hz' : z j = 0) (hv : v j ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • z = z ∧
      ∃ c : F, c • (Pi.single i (1 : F) : V) = g • v := by
  have start : ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • z = z ∧ (g • v) i ≠ 0 := by
    by_cases hi : v i = 0
    · have ne : i ≠ j := by rintro rfl; contradiction
      refine ⟨Matrix.SpecialLinearGroup.transvection ne (1 : F),?_,?_⟩
      · ext k
        simp [row,hz']
      · simp [row,hi,hv]
    · exact ⟨1,by simp [hi]⟩
  obtain ⟨g,hg,hi⟩ := start
  obtain ⟨u,hu,he,hs⟩ := eliminate (g • v) z i hz hi Finset.univ
  refine ⟨u*g,by rw [mul_smul,hg,hu],(g • v) i,?_⟩
  rw [mul_smul]
  ext k
  by_cases h : k = i
  · simp [h,he]
  · simp [h,hs k (Finset.mem_univ k) h]

noncomputable def axis (F : Type*) [Field F] (i : Fin n) : ℙ F (Fin n → F) :=
  Projectivization.mk F (Pi.single i 1) (by simp)

lemma first (p : P) (i : Fin n) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • p = axis F i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp p.rep_ne_zero
  obtain ⟨g,_,c,h⟩ := normalise p.rep 0 i j rfl rfl hj
  refine ⟨g,?_⟩
  rw [← mk_rep p,smul_mk,axis,mk_eq_mk_iff']
  exact ⟨c,h⟩

lemma second (p : P) (i j : Fin n) (ne : j ≠ i) (hp : p ≠ axis F i) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) F, g • axis F i = axis F i ∧ g • p = axis F j := by
  have ex : ∃ k : Fin n, k ≠ i ∧ p.rep k ≠ 0 := by
    by_contra! h
    apply hp
    rw [← mk_rep p,axis,mk_eq_mk_iff']
    refine ⟨p.rep i,?_⟩
    ext k
    by_cases e : k = i
    · simp [e]
    · simp [e,h k e]
  obtain ⟨k,hk,hv⟩ := ex
  obtain ⟨g,hg,c,h⟩ := normalise p.rep (Pi.single i 1) j k
    (by simp [ne]) (by simp [hk]) hv
  refine ⟨g,?_,?_⟩
  · rw [axis,smul_mk,mk_eq_mk_iff']
    exact ⟨1,by rw [one_smul,hg]⟩
  · rw [← mk_rep p,axis,smul_mk,mk_eq_mk_iff']
    exact ⟨c,h⟩

theorem stabiliserRoute (hn : 2 ≤ n) : Shared.Four F n := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have standard (a b : P) (h : a ≠ b) : ∃ g : Matrix.SpecialLinearGroup (Fin n) F,
      g • a = axis F i ∧ g • b = axis F j := by
    obtain ⟨g,hg⟩ := first a i
    obtain ⟨s,hs,he⟩ := second (g • b) i j (by simp [i,j]) (by
      rw [← hg]; exact (MulAction.injective g).ne h.symm)
    exact ⟨s*g,by rw [mul_smul,hg,hs],by rw [mul_smul,he]⟩
  apply Shared.four
  intro a b c d h k
  obtain ⟨g,hg,he⟩ := standard a b h
  obtain ⟨u,hu,hf⟩ := standard c d k
  exact ⟨u⁻¹*g,by rw [mul_smul,hg,← hu,inv_smul_smul],
    by rw [mul_smul,he,← hf,inv_smul_smul]⟩

end Arche.Lessons.Astra.LinearProjectiveSpace1.Clear
