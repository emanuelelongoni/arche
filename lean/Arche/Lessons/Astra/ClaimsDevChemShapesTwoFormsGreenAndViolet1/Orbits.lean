import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet1.Orbits
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := Fin 6
noncomputable section

def points (r s t : ℝ) : I → E := ![
  !₂[r,0,t], !₂[r/2,s,-t], !₂[-r/2,s,t],
  !₂[-r,0,-t], !₂[-r/2,-s,t], !₂[r/2,-s,-t]]
def P (r t : ℝ) := points r (Real.sqrt 3 * r / 2) t

def kind (regular : Bool) (i j : I) : I :=
  if i = j then 0 else if i+3 = j then 3 else
  if regular ∨ j = i+1 ∨ j = i-1 then 1 else 2

def sq (r t : ℝ) (k : I) :=
  if k = 0 then 0 else if k = 1 then r^2 + 4*t^2 else
  if k = 2 then 3*r^2 else 4*(r^2 + t^2)

set_option maxHeartbeats 1500000 in
lemma table (r t : ℝ) (i j : I) :
    dist (P r t i) (P r t j) ^ 2 = sq r t (kind false i j) := by
  unfold P
  generalize hs : Real.sqrt 3 * r / 2 = s
  have e : 4*s^2 = 3*r^2 := by rw [← hs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
  rw [dist_eq_norm_sub,EuclideanSpace.norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [points,Fin.sum_univ_succ,sq] <;> linarith

lemma norm (r t : ℝ) (i : I) : ‖P r t i‖^2 = r^2+t^2 := by
  unfold P
  generalize hs : Real.sqrt 3 * r / 2 = s
  have e : 4*s^2 = 3*r^2 := by rw [← hs,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]; ring
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [points,Fin.sum_univ_succ] <;> linarith

lemma table' (r t : ℝ) {reg : Bool} (h : reg = true ↔ 2*t^2 = r^2) (i j : I) :
    dist (P r t i) (P r t j) ^ 2 = sq r t (kind reg i j) := by
  rw [table]
  cases reg
  · rfl
  have eq := h.mp rfl
  simp only [kind,Bool.false_eq_true,false_or,true_or,ite_true]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  norm_num [sq]
  linarith

lemma lift_perm {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {reg : Bool} (h : reg = true ↔ 2*t^2 = r^2) (σ : Equiv.Perm I)
    (pres : ∀ i j, kind reg (σ i) (σ j) = kind reg i j) :
    ∃ F : E ≃ᵢ E, ∀ i, F (P r t i) = P r t (σ i) := by
  have gram (i j) : ⟪P r t (σ i),P r t (σ j)⟫ = ⟪P r t i,P r t j⟫ := by
    have z := table' r t h (σ i) (σ j)
    rw [pres,← table' r t h i j,dist_eq_norm_sub,dist_eq_norm_sub,norm_sub_sq_real,norm_sub_sq_real,
      norm,norm,norm,norm] at z
    linarith
  let a : Fin 3 → I := ![0,1,2]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => P r t (a i) j
  have hd : M.det ≠ 0 := by
    have d : M.det = 3*r*(Real.sqrt 3 * r / 2)*t := by
      simp [M,a,P,points,Matrix.det_fin_three]
      ring
    rw [d]; positivity
  have li : LinearIndependent ℝ (fun i => P r t (a i)) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero hd
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [E])
  have hb (i) : b i = P r t (a i) := by
    rw [show ⇑b = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
  let L := b.constr ℝ (fun i => P r t (σ (a i)))
  have hl (i) : L (b i) = P r t (σ (a i)) := b.constr_basis _ _ i
  have ge (i j) : ⟪L (b i), L (b j)⟫ = ⟪b i, b j⟫ := by rw [hl,hl,hb,hb,gram]
  have isom (x y : E) : ⟪L x,L y⟫ = ⟪x,y⟫ := by
    rw [← b.sum_repr x,← b.sum_repr y]
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,ge]
  let T := L.isometryOfInner isom
  refine ⟨(LinearIsometryEquiv.ofSurjective T
    (LinearMap.surjective_of_injective T.injective)).toIsometryEquiv,fun i => ?_⟩
  change L (P r t i) = P r t (σ i)
  have e (x : E) : ⟪L x,P r t (σ i)⟫ = ⟪x,P r t i⟫ := by
    rw [← b.sum_repr x]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left,hl,gram]
    simp only [hb]
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left,inner_sub_right,inner_sub_right,
    isom,e,real_inner_comm (L (P r t i)) (P r t (σ i)),e,gram]
  ring

def reps (reg : Bool) : Finset I := if reg then {1,3} else {1,2,3}

def normal (reg : Bool) (i j : I) : Equiv.Perm I :=
  let d := j-i
  let a := Equiv.subRight i
  let b := if d = 4 ∨ d = 5 then a.trans (Equiv.neg I) else a
  if reg ∧ (d = 2 ∨ d = 4) then b.trans ((Equiv.swap 1 2).trans (Equiv.swap 4 5)) else b

set_option maxHeartbeats 1000000 in
lemma normal_ok : ∀ reg i j, i ≠ j →
    kind reg i j ∈ reps reg ∧ normal reg i j i = 0 ∧ normal reg i j j = kind reg i j ∧
    ∀ a b, kind reg (normal reg i j a) (normal reg i j b) = kind reg a b := by
  decide +kernel

/-- A spatial symmetry taking one unordered pair onto the other. -/
def Same (r t : ℝ) (i j k l : I) :=
  ∃ (F : E ≃ᵢ E) (σ : Equiv.Perm I), (∀ a, F (P r t a) = P r t (σ a)) ∧
    ((σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k))

lemma size_sep {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {reg : Bool}
    (h : reg = true ↔ 2*t^2 = r^2) {i j : I} (hi : i ∈ reps reg) (hj : j ∈ reps reg)
    (e : sq r t i = sq r t j) : i = j := by
  have a := sq_pos_of_pos hr
  have b := sq_pos_of_pos ht
  cases reg
  · have ne : 2*t^2 ≠ r^2 := fun p => Bool.false_ne_true (h.mpr p)
    simp [reps] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | rfl | (norm_num [sq] at e; first | linarith | (exfalso; apply ne; linarith))
  · simp [reps] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | rfl | (norm_num [sq] at e; linarith)

lemma match_iff {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {reg : Bool}
    (h : reg = true ↔ 2*t^2 = r^2) {i j k l : I} (a : i ≠ j) (b : k ≠ l) :
    Same r t i j k l ↔ kind reg i j = kind reg k l := by
  obtain ⟨u,x,y,s⟩ := normal_ok reg i j a
  obtain ⟨v,z,w,q⟩ := normal_ok reg k l b
  constructor
  · rintro ⟨F,σ,e,g⟩
    apply size_sep hr ht h u v
    rw [← table' r t h,← table' r t h,← F.dist_eq (P r t i) (P r t j),e,e]
    rcases g with ⟨g₁,g₂⟩|⟨g₁,g₂⟩ <;> rw [g₁,g₂]
    exact congrArg (· ^ 2) (dist_comm _ _)
  · intro eq
    let σ := (normal reg i j).trans (normal reg k l).symm
    have p (c d : I) : kind reg (σ c) (σ d) = kind reg c d := by
      rw [← q]
      simpa [σ] using s c d
    obtain ⟨F,hF⟩ := lift_perm hr ht h σ p
    exact ⟨F,σ,hF,Or.inl ⟨(Equiv.symm_apply_eq _).mpr (x.trans z.symm),
      (Equiv.symm_apply_eq _).mpr (y.trans (eq.trans w.symm))⟩⟩


/-- Every pair is represented exactly once modulo spatial symmetry by an
unordered pair {0,d}, with d taken from a set of the indicated cardinality. -/
def Exactly (r t : ℝ) (n : ℕ) := ∃ D : Finset I, D.card = n ∧ 0 ∉ D ∧
  ∀ i j : I, i ≠ j → ∃! d : I, d ∈ D ∧ Same r t i j 0 d

lemma counts {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {reg : Bool}
    (h : reg = true ↔ 2*t^2 = r^2) : Exactly r t (if reg then 2 else 3) := by
  have z : 0 ∉ reps reg := by cases reg <;> decide
  have d : ∀ b, ∀ k ∈ reps b, kind b 0 k = k := by decide
  refine ⟨reps reg,by cases reg <;> decide,z,fun i j ne => ?_⟩
  have m := (normal_ok reg i j ne).1
  have notzero : ∀ k ∈ reps reg, 0 ≠ k := by rintro _ hk rfl; exact z hk
  refine ⟨_,⟨m,(match_iff hr ht h ne (notzero _ m)).mpr (d reg _ m).symm⟩,?_⟩
  intro k hk
  exact (d reg _ hk.1).symm.trans ((match_iff hr ht h ne (notzero _ hk.1)).mp hk.2).symm

theorem certificate (r t : ℝ) (hr : 0 < r) (ht : 0 < t) :
    Function.Injective (P r t) ∧
    (2*t^2 ≠ r^2 → Exactly r t 3) ∧ (2*t^2 = r^2 → Exactly r t 2) := by
  refine ⟨?_,fun h => counts hr ht (reg := false) (by simp [h]),
    fun h => counts hr ht (reg := true) (by simp [h])⟩
  intro i j e
  by_contra ne
  have h := (normal_ok false i j ne).1
  have d := table r t i j
  rw [e,dist_self] at d
  simp [reps] at h
  rcases h with h|h|h <;> rw [h] at d <;> norm_num [sq] at d <;>
    nlinarith [sq_pos_of_pos hr,sq_pos_of_pos ht]

end
end Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet1.Orbits
