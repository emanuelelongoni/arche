import Mathlib
import Arche.Lessons.Singular.CellDegree

/-! The cells of the complex projective space and its homology: top.cells.homology.proof, Step 5. -/
noncomputable section
namespace Arche.Lessons.Singular.CellProjective
open Pairs Chains CellPairs CellChains Function Set Topology
open Arche.Lessons.Cells.Complex (CW D D_le)
open Arche.Lessons.Singular.Excision (Eu)
open scoped LinearAlgebra.Projectivization

/-- The space of the lines in `ℂ^(n+1)`, with the quotient topology. -/
abbrev CP (n : ℕ) := ℙ ℂ (Fin (n+1) → ℂ)

/-- The square of the length of a vector. -/
def sq {n : ℕ} (v : Fin (n+1) → ℂ) : ℝ := ∑ i, Complex.normSq (v i)
lemma sq_pos {n : ℕ} {v : Fin (n+1) → ℂ} (h : v ≠ 0) : 0 < sq v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
lemma sq_smul {n : ℕ} (c : ℂ) (v : Fin (n+1) → ℂ) : sq (c • v) = Complex.normSq c * sq v := by
  simp [sq,Finset.mul_sum]
lemma continuous_sq {n : ℕ} : Continuous (sq (n := n)) := by
  unfold sq; exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

/-! ### The space is Hausdorff -/
/-- The matrix of the projection to a line. -/
def pro {n : ℕ} (v : Fin (n+1) → ℂ) (i j : Fin (n+1)) : ℂ :=
  v i * (starRingEnd ℂ) (v j) / (sq v : ℂ)
lemma pro_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (v : Fin (n+1) → ℂ) : pro (c • v) = pro v := by
  funext i j
  have h : (Complex.normSq c : ℂ) ≠ 0 := by simpa using hc
  simp only [pro,sq_smul,Pi.smul_apply,smul_eq_mul,map_mul,Complex.ofReal_mul]
  rw [show c * v i * ((starRingEnd ℂ) c * (starRingEnd ℂ) (v j)) =
    (c * (starRingEnd ℂ) c) * (v i * (starRingEnd ℂ) (v j)) by ring,Complex.mul_conj]
  exact mul_div_mul_left _ _ h
def Pro {n : ℕ} : CP n → Fin (n+1) → Fin (n+1) → ℂ :=
  Projectivization.lift (fun v => pro v.1) (by
    rintro v w c h
    have hc : c ≠ 0 := by rintro rfl; exact v.2 (by rw [h,zero_smul])
    change pro v.1 = pro w.1
    rw [h,pro_smul hc])
lemma continuous_Pro {n : ℕ} : Continuous (Pro (n := n)) := by
  rw [Projectivization.continuous_iff]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun v : {v : Fin (n+1) → ℂ // v ≠ 0} => pro v.1 i j
  unfold pro
  refine Continuous.div₀ (((continuous_apply i).comp continuous_subtypeVal).mul
    (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtypeVal)))
    (Complex.continuous_ofReal.comp (continuous_sq.comp continuous_subtypeVal)) fun v => ?_
  exact_mod_cast (sq_pos v.2).ne'
lemma Pro_injective {n : ℕ} : Injective (Pro (n := n)) := by
  intro p q
  induction p using Projectivization.ind with | h v hv =>
  induction q using Projectivization.ind with | h w hw =>
  intro e
  change pro v = pro w at e
  have hN : (sq v : ℂ) ≠ 0 := by exact_mod_cast (sq_pos hv).ne'
  have hM : (sq w : ℂ) ≠ 0 := by exact_mod_cast (sq_pos hw).ne'
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : (starRingEnd ℂ) (v j) ≠ 0 := by simpa using hj
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨sq v / sq w * (starRingEnd ℂ) (w j) / (starRingEnd ℂ) (v j),?_⟩
  funext i
  have := congrFun (congrFun e i) j
  simp only [pro] at this
  rw [div_eq_div_iff hN hM] at this
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp
  linear_combination -this
instance (n : ℕ) : T2Space (CP n) := .of_injective_continuous Pro_injective continuous_Pro

/-! ### The characteristic maps -/
/-- The coordinates of a point, continued by zero. -/
def co {m : ℕ} (z : Eu m) (k : ℕ) : ℝ := if h : k < m then z.ofLp ⟨k,h⟩ else 0
/-- The complex coordinates `z_{2i} + √-1 z_{2i+1}`. -/
def cx {m : ℕ} (z : Eu m) (i : ℕ) : ℂ := ⟨co z (2*i),co z (2*i+1)⟩
@[fun_prop] lemma continuous_co {m : ℕ} (k : ℕ) : Continuous fun z : Eu m => co z k := by
  unfold co; split_ifs <;> fun_prop
@[fun_prop] lemma continuous_cx {m : ℕ} (i : ℕ) : Continuous fun z : Eu m => cx z i := by
  have : (fun z : Eu m => cx z i) = fun z => (co z (2*i) : ℂ) + (co z (2*i+1) : ℂ) * Complex.I := by
    funext z; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]; fun_prop
lemma norm_cx {j : ℕ} (z : Eu (2*j)) : ‖z‖^2 = ∑ i ∈ Finset.range j, Complex.normSq (cx z i) := by
  have two (f : ℕ → ℝ) (j : ℕ) : ∑ k ∈ Finset.range (2*j), f k =
      ∑ i ∈ Finset.range j, (f (2*i) + f (2*i+1)) := by
    induction j with
    | zero => simp
    | succ j ih => rw [show 2*(j+1) = 2*j+1+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,ih]; ring
  rw [EuclideanSpace.real_norm_sq_eq,
    show ∑ i, z.ofLp i^2 = ∑ i : Fin (2*j), (fun k => co z k^2) i by simp [co],
    Fin.sum_univ_eq_sum_range (fun k => co z k^2),two]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cx,Complex.normSq_apply]; ring

/-- The vector `(z,√(1-|z|²),0,…,0)`. -/
def vec (n j : ℕ) {m : ℕ} (z : Eu m) (i : Fin (n+1)) : ℂ :=
  if i.1 < j then cx z i else if i.1 = j then (√(1-‖z‖^2) : ℝ) else 0
lemma vec_at {n m : ℕ} (j : Fin (n+1)) (z : Eu m) : vec n j z j = (√(1-‖z‖^2) : ℝ) := by simp [vec]
lemma vec_above {n m : ℕ} {j i : Fin (n+1)} (z : Eu m) (h : j.1 < i.1) : vec n j z i = 0 := by
  simp [vec,h.not_gt,h.ne']
lemma continuous_vec (n j m : ℕ) : Continuous fun z : Eu m => vec n j z := by
  refine continuous_pi fun i => ?_
  unfold vec; split_ifs <;> fun_prop
/-- The length of a vector whose last coordinate that is not zero has the number `j`. -/
lemma sq_last {n : ℕ} (j : Fin (n+1)) (v : Fin (n+1) → ℂ) (h : ∀ i, j.1 < i.1 → v i = 0)
    (u : ℕ → ℂ) (hu : ∀ i : Fin (n+1), i.1 < j.1 → v i = u i) :
    sq v = ∑ i ∈ Finset.range j.1, Complex.normSq (u i) + Complex.normSq (v j) := by
  let g : ℕ → ℝ := fun i => if h : i < n+1 then Complex.normSq (v ⟨i,h⟩) else 0
  have : sq v = ∑ i ∈ Finset.range (n+1), g i := by
    rw [← Fin.sum_univ_eq_sum_range]; 
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]; rw [dite_eq_left i.2]
  rw [this,← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2)),Finset.sum_range_succ]
  · congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      simp only [g]
      rw [dite_eq_left (hi.trans j.2),hu ⟨i,_⟩ hi]
    · simp only [g]; rw [dite_eq_left j.2]
  · intro i hi hj
    have hi := Finset.mem_range.mp hi
    simp only [g]
    rw [dite_eq_left hi,h ⟨i,hi⟩ (by simpa using hj),map_zero]
lemma sq_vec {n : ℕ} (j : Fin (n+1)) (z : D (2*j.1)) : sq (vec n j z.1) = 1 := by
  rw [sq_last j _ (fun i => vec_above z.1) (cx z.1) (fun i hi => by simp [vec,hi]),← norm_cx,vec_at,
    Complex.normSq_ofReal,Real.mul_self_sqrt (by nlinarith [D_le z,norm_nonneg z.1])]
  ring
lemma vec_ne {n m : ℕ} (j : Fin (n+1)) (h : 2*j.1 = m) (z : D m) : vec n j z.1 ≠ 0 := by
  subst h
  intro h
  have := sq_vec j z
  rw [h] at this; simp [sq] at this

/-- One cell in each of the dimensions `0,2,…,2n`. -/
def Cell (n m : ℕ) : Type := {j : Fin (n+1) // 2*j.1 = m}
def Φ {n m : ℕ} (e : Cell n m) : C(D m,CP n) where
  toFun z := Projectivization.mk ℂ (vec n e.1 z.1) (vec_ne e.1 e.2 z)
  continuous_toFun := Projectivization.continuous_mk
    ((continuous_vec n e.1 m).comp continuous_subtypeVal) _
instance (n : ℕ) : Finite (Σ m, Cell n m) :=
  .of_injective (fun c => c.2.1) (by
    rintro ⟨m,j,rfl⟩ ⟨m',j',rfl⟩ (rfl : j = j'); rfl)

/-- Every line lies in the cell of its last coordinate that is not zero. -/
lemma find {n : ℕ} (v : Fin (n+1) → ℂ) (hv : v ≠ 0) : ∃ j, v j ≠ 0 ∧ ∃ z : D (2*j.1), ‖z.1‖ < 1 ∧
    Φ (⟨j,rfl⟩ : Cell n (2*j.1)) z = Projectivization.mk ℂ v hv := by
  classical
  obtain ⟨j,hj,top⟩ := (Finset.univ.filter fun i => v i ≠ 0).exists_max_image id (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,by simpa using hi⟩)
  have hj : v j ≠ 0 := by simpa using hj
  have above (i : Fin (n+1)) (h : j.1 < i.1) : v i = 0 := by
    by_contra q
    exact absurd (top i (by simpa using q)) (not_le.mpr h)
  refine ⟨j,hj,?_⟩
  have N := sq_pos hv
  let c : ℂ := (starRingEnd ℂ) (v j) / ((‖v j‖ * √(sq v) : ℝ) : ℂ)
  have hr : 0 < ‖v j‖ * √(sq v) := mul_pos (norm_pos_iff.mpr hj) (Real.sqrt_pos.mpr N)
  have hc : c ≠ 0 := div_ne_zero (by simpa using hj) (by exact_mod_cast hr.ne')
  let t : ℝ := ‖v j‖ / √(sq v)
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hj) (Real.sqrt_pos.mpr N)
  have at_j : c * v j = (t : ℂ) := by
    have h1 : ((starRingEnd ℂ) (v j)) * v j = ((‖v j‖*‖v j‖ : ℝ) : ℂ) := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,_root_.sq]
    rw [show c * v j = ((starRingEnd ℂ) (v j) * v j) / ((‖v j‖ * √(sq v) : ℝ) : ℂ) by
      simp only [c]; ring,h1,← Complex.ofReal_div]
    congr 1
    exact mul_div_mul_left _ _ (norm_pos_iff.mpr hj).ne'
  let u : ℕ → ℂ := fun i => if h : i < n+1 then c * v ⟨i,h⟩ else 0
  let z : Eu (2*j.1) := WithLp.toLp 2 fun k =>
    if k.1 % 2 = 0 then (u (k.1/2)).re else (u (k.1/2)).im
  have ui (i : Fin (n+1)) (_ : i.1 < j.1) : (c • v) i = u i := by
    simp only [u]; rw [dite_eq_left i.2]; rfl
  have hz (i : ℕ) (hi : i < j.1) : cx z i = u i := by
    refine Complex.ext ?_ ?_
    · change co z (2*i) = _
      rw [co,dite_eq_left (by omega)]
      simp [z]
    · change co z (2*i+1) = _
      rw [co,dite_eq_left (by omega)]
      simp [z,show (2*i+1)/2 = i by omega]
  have len : sq (c • v) = 1 := by
    rw [sq_smul]
    simp only [c]
    rw [map_div₀,Complex.normSq_conj,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq]
    have := Real.mul_self_sqrt N.le
    have a := (norm_pos_iff.mpr hj).ne'
    have b := (Real.sqrt_pos.mpr N).ne'
    field_simp
    nlinarith
  have all : ‖z‖^2 + t*t = 1 := by
    rw [← len,sq_last j (c • v) (fun i hi => by simp [above i hi]) u ui,
      norm_cx]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [hz i (Finset.mem_range.mp hi)]
    · rw [Pi.smul_apply,smul_eq_mul,at_j,Complex.normSq_ofReal]
  have small : ‖z‖ < 1 := by nlinarith [norm_nonneg z,mul_pos ht ht]
  refine ⟨⟨z,mem_closedBall_zero_iff.mpr small.le⟩,small,?_⟩
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · rw [show vec n j z i = cx z i by simp [vec,h],hz _ h]; exact ui i h
  · obtain rfl : i = j := Fin.ext h
    rw [vec_at,at_j,show 1-‖z‖^2 = t*t by linarith,Real.sqrt_mul_self ht.le]
  · rw [vec_above z h,above i h,mul_zero]

/-- The complex projective space as a CW complex. -/
def cells (n : ℕ) : CW.{0,0} (CP n) := CellDegree.finiteCW (CP n) (Cell n) Φ
  (fun p => by
    induction p using Projectivization.ind with | h v hv =>
    obtain ⟨j,_,z,hz,e⟩ := find v hv
    exact ⟨⟨_,⟨j,rfl⟩⟩,z,hz,e⟩)
  (by
    rintro ⟨m,j,rfl⟩ ⟨m',j',rfl⟩ z z' hz hz' e
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e
    have pos {m : ℕ} (z : D m) (h : ‖z.1‖ < 1) : 0 < √(1-‖z.1‖^2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z.1])
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact vec_ne j rfl z hc.symm
    obtain rfl : j = j' := by
      rcases lt_trichotomy j.1 j'.1 with h | h | h
      · have := congrFun hc j'
        rw [vec_above z.1 h,Pi.smul_apply,vec_at,smul_eq_zero] at this
        exact absurd (this.resolve_left hc0) (by exact_mod_cast (pos z' hz').ne')
      · exact Fin.ext h
      · have := congrFun hc j
        rw [Pi.smul_apply,vec_above z'.1 h,vec_at,smul_zero] at this
        exact absurd this.symm (by exact_mod_cast (pos z hz).ne')
    have len : Complex.normSq c = 1 := by
      have := congrArg sq hc
      rwa [sq_smul,sq_vec,sq_vec,mul_one] at this
    have real := congrFun hc j
    rw [Pi.smul_apply,vec_at,vec_at,smul_eq_mul] at real
    have c1 : c = 1 := by
      have a := pos z hz
      have b := pos z' hz'
      have q : c = ((√(1-‖z.1‖^2) / √(1-‖z'.1‖^2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div,← real]
        exact (mul_div_cancel_right₀ _ (by exact_mod_cast b.ne')).symm
      rw [q,Complex.normSq_ofReal] at len
      rw [q]
      have := div_pos a b
      exact_mod_cast (by nlinarith : √(1-‖z.1‖^2) / √(1-‖z'.1‖^2) = 1)
    rw [c1,one_smul] at hc
    have : z = z' := by
      refine Subtype.ext (PiLp.ext fun k => ?_)
      have hk : k.1 < 2*j.1 := k.2
      have h : k.1/2 < j.1 := by omega
      have := congrFun hc ⟨k.1/2,by omega⟩
      simp only [vec,h,ite_true] at this
      have co1 (z : Eu (2*j.1)) : z.ofLp k = co z k.1 := by simp [co]
      rw [co1,co1]
      rcases Nat.mod_two_eq_zero_or_one k.1 with q | q
      · have := congrArg Complex.re this
        change co z'.1 (2*(k.1/2)) = co z.1 (2*(k.1/2)) at this
        rw [show 2*(k.1/2) = k.1 by omega] at this
        exact this.symm
      · have := congrArg Complex.im this
        change co z'.1 (2*(k.1/2)+1) = co z.1 (2*(k.1/2)+1) at this
        rw [show 2*(k.1/2)+1 = k.1 by omega] at this
        exact this.symm
    rw [this])
  (by
    rintro m ⟨j,rfl⟩ z hz
    obtain ⟨i,hi,w,hw,e⟩ := find (vec n j z.1) (vec_ne j rfl z)
    refine ⟨⟨_,⟨i,rfl⟩⟩,?_,w,hw,e⟩
    by_contra h
    have h : j.1 ≤ i.1 := by change ¬ 2*i.1 < 2*j.1 at h; omega
    rcases h.lt_or_eq with h | h
    · exact hi (vec_above z.1 h)
    · obtain rfl : j = i := Fin.ext h
      exact hi (by rw [vec_at,hz]; simp))

/-! ### The homology -/
variable {R : Type} [CommRing R]
/-- A cellular complex without neighbouring cells has the boundary zero. -/
lemma alone {X : Type} [TopologicalSpace X] (C : CW.{0,0} X)
    (h : ∀ k, IsEmpty (C.Cell (k+1)) ∨ IsEmpty (C.Cell k)) (k : ℕ) :
    dc R C k = 0 ∧ Nonempty (HAbs R X k ≃ₗ[R] (C.Cell k →₀ R)) := by
  have b (k : ℕ) := (cell_basis (R := R) C k (ball k).1.some.symm).choose
  have zero (k : ℕ) (h : IsEmpty (C.Cell k)) : Subsingleton (Cel R C k) :=
    (b k).repr.toEquiv.subsingleton
  have d (k : ℕ) : dc R C k = 0 := by
    refine LinearMap.ext fun x => ?_
    rcases h k with h | h
    · have := zero _ h
      rw [Subsingleton.elim x 0,map_zero,map_zero]
    · have := zero _ h
      exact Subsingleton.elim _ _
  refine ⟨d k,?_⟩
  obtain ⟨e⟩ := homology (R := R) C k
  have top : Zc R C k = ⊤ := by
    cases k with
    | zero => rfl
    | succ k => change LinearMap.ker (dc R C k) = ⊤; rw [d k,LinearMap.ker_zero]
  have bot : (LinearMap.range (dc R C k)).comap (Zc R C k).subtype = ⊥ := by
    rw [d k,LinearMap.range_zero]; exact (Zc R C k).ker_subtype
  exact ⟨((e.symm.trans (Submodule.quotEquivOfEqBot _ bot)).trans
    (LinearEquiv.ofTop _ top)).trans (b k).repr⟩
/-- Part (e). -/
theorem partE (n k : ℕ) : ((Even k ∧ k ≤ 2*n) → Nonempty (HAbs R (CP n) k ≃ₗ[R] R)) ∧
    (¬ (Even k ∧ k ≤ 2*n) → Subsingleton (HAbs R (CP n) k)) := by
  obtain ⟨_,⟨e⟩⟩ := alone (R := R) (cells n) (fun k => by
    rcases Nat.even_or_odd k with h | h
    · exact .inl ⟨fun ⟨j,hj⟩ => by obtain ⟨r,hr⟩ := h; omega⟩
    · exact .inr ⟨fun ⟨j,hj⟩ => by obtain ⟨r,hr⟩ := h; omega⟩) k
  constructor
  · rintro ⟨⟨r,hr⟩,h⟩
    let : Unique ((cells n).Cell k) :=
      ⟨⟨⟨⟨r,by omega⟩,by change 2*r = k; omega⟩⟩,fun ⟨j,hj⟩ =>
        Subtype.ext (Fin.ext (by change j.1 = r; omega))⟩
    exact ⟨e.trans (Finsupp.uniqueLinearEquiv R R default)⟩
  · intro h
    have : IsEmpty ((cells n).Cell k) := ⟨fun ⟨j,hj⟩ => h ⟨⟨j.1,by omega⟩,by omega⟩⟩
    exact e.toEquiv.subsingleton
end Arche.Lessons.Singular.CellProjective
