import Mathlib

namespace Arche.MatrixIdeals
open Matrix
variable {R S : Type*} [Ring R] [Ring S]

def first (K : TwoSidedIdeal (R × S)) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | ∃ s, (r,s) ∈ K} ⟨0,K.zero_mem⟩
    (by rintro _ _ ⟨s,h⟩ ⟨t,k⟩; exact ⟨s+t,K.add_mem h k⟩)
    (by rintro _ ⟨s,h⟩; exact ⟨-s,K.neg_mem h⟩)
    (by rintro r y ⟨s,h⟩; exact ⟨_,K.mul_mem_left (r,0) (y,s) h⟩)
    (by rintro x r ⟨s,h⟩; exact ⟨_,K.mul_mem_right (x,s) (r,0) h⟩)

def second (K : TwoSidedIdeal (R × S)) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {s | ∃ r, (r,s) ∈ K} ⟨0,K.zero_mem⟩
    (by rintro _ _ ⟨s,h⟩ ⟨t,k⟩; exact ⟨s+t,K.add_mem h k⟩)
    (by rintro _ ⟨s,h⟩; exact ⟨-s,K.neg_mem h⟩)
    (by rintro r y ⟨s,h⟩; exact ⟨_,K.mul_mem_left (0,r) (s,y) h⟩)
    (by rintro x r ⟨s,h⟩; exact ⟨_,K.mul_mem_right (s,x) (0,r) h⟩)

theorem product (T : Set (R × S)) :
    (∃ K : TwoSidedIdeal (R × S), (K : Set (R × S)) = T) ↔
    ∃ I : TwoSidedIdeal R, ∃ J : TwoSidedIdeal S, T = (I : Set R) ×ˢ (J : Set S) := by
  constructor
  · rintro ⟨K,rfl⟩
    refine ⟨first K,second K,?_⟩
    ext ⟨x,y⟩
    change (x,y) ∈ K ↔ (x ∈ first K ∧ y ∈ second K)
    rw [first,second,TwoSidedIdeal.mem_mk',TwoSidedIdeal.mem_mk']
    constructor
    · exact fun h => ⟨⟨y,h⟩,⟨x,h⟩⟩
    rintro ⟨⟨s,h⟩,⟨r,k⟩⟩
    simpa using K.add_mem (K.mul_mem_left (1,0) (x,s) h) (K.mul_mem_left (0,1) (r,y) k)
  · rintro ⟨I,J,rfl⟩
    let K := TwoSidedIdeal.mk' ((I : Set R) ×ˢ (J : Set S)) ⟨I.zero_mem,J.zero_mem⟩
      (fun h k => ⟨I.add_mem h.1 k.1,J.add_mem h.2 k.2⟩)
      (fun h => ⟨I.neg_mem h.1,J.neg_mem h.2⟩)
      (fun h => ⟨I.mul_mem_left _ _ h.1,J.mul_mem_left _ _ h.2⟩)
      (fun h => ⟨I.mul_mem_right _ _ h.1,J.mul_mem_right _ _ h.2⟩)
    exact ⟨K,TwoSidedIdeal.coe_mk' ..⟩

theorem diagonal :
    ∃ D : AddSubgroup (ℤ × ℤ), (1,1) ∈ D ∧ (1,0) ∉ D ∧
      ∀ I J : Set ℤ, (D : Set (ℤ × ℤ)) ≠ I ×ˢ J := by
  let D : AddSubgroup (ℤ × ℤ) := {
    carrier := {p | p.1 = p.2}
    zero_mem' := rfl
    add_mem' := fun h k => congrArg₂ (· + ·) h k
    neg_mem' := fun h => congrArg Neg.neg h }
  have ne : ((1,0) : ℤ × ℤ) ∉ D := fun h => one_ne_zero (show (1 : ℤ) = 0 from h)
  refine ⟨D,rfl,ne,fun I J e => ?_⟩
  have a : ((1,1) : ℤ × ℤ) ∈ I ×ˢ J := by rw [← e]; exact rfl
  have b : ((0,0) : ℤ × ℤ) ∈ I ×ˢ J := by rw [← e]; exact rfl
  exact ne (show (1,0) ∈ (D : Set (ℤ × ℤ)) by rw [e]; exact ⟨a.1,b.2⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem extract (K : TwoSidedIdeal (Matrix ι ι R)) (i j k l : ι) (A : Matrix ι ι R)
    (h : A ∈ K) : single k l (A i j) ∈ K := by
  simpa using K.mul_mem_right _ (single j l 1) (K.mul_mem_left (single k i 1) _ h)

def corner (K : TwoSidedIdeal (Matrix ι ι R)) (i : ι) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {r | single i i r ∈ K}
    (by simp)
    (by intro a b ha hb; change single i i (a+b) ∈ K; rw [single_add]; exact K.add_mem ha hb)
    (by intro a ha; change single i i (-a) ∈ K; rw [← single_neg]; exact K.neg_mem ha)
    (by intro a b hb; simpa using K.mul_mem_left (single i i a) (single i i b) hb)
    (by intro a b ha; simpa using K.mul_mem_right (single i i a) (single i i b) ha)

theorem restore (K : TwoSidedIdeal (Matrix ι ι R)) (i : ι) :
    (corner K i).matrix ι = K := by
  apply TwoSidedIdeal.ext
  intro A
  rw [TwoSidedIdeal.mem_matrix]
  constructor
  · intro h
    rw [matrix_eq_sum_single A]
    refine K.finsetSum_mem _ _ fun j _ => K.finsetSum_mem _ _ fun k _ => ?_
    have ha := h j k
    rw [corner,TwoSidedIdeal.mem_mk'] at ha
    simpa using extract K i i j k (single i i (A j k)) ha
  · intro h j k
    rw [corner,TwoSidedIdeal.mem_mk']
    exact extract K j k i i A h

theorem classify (i : ι) :
    Function.Bijective (TwoSidedIdeal.matrix (R := R) ι) ∧
    ∀ I J : TwoSidedIdeal R, I.matrix ι ≤ J.matrix ι ↔ I ≤ J := by
  have reflect (I J : TwoSidedIdeal R) : I.matrix ι ≤ J.matrix ι ↔ I ≤ J := by
    refine ⟨?_,fun h => TwoSidedIdeal.matrix_monotone ι h⟩
    intro h a ha
    have m : single i i a ∈ I.matrix ι := by
      rw [TwoSidedIdeal.mem_matrix]
      intro j k
      unfold Matrix.single; simp only [Matrix.of_apply]; split <;> first | exact ha | exact I.zero_mem
    have e := h m
    rw [TwoSidedIdeal.mem_matrix] at e
    simpa using e i i
  exact ⟨⟨fun I J e => le_antisymm ((reflect I J).mp e.le) ((reflect J I).mp e.ge),
     fun K => ⟨_,restore K i⟩⟩,reflect⟩

theorem quotient (I : TwoSidedIdeal R) :
    ∃ e : (I.matrix ι).ringCon.Quotient ≃+* Matrix ι ι I.ringCon.Quotient,
      ∀ (A : Matrix ι ι R) i j, e ((I.matrix ι).ringCon.mk' A) i j = I.ringCon.mk' (A i j) := by
  let c := (I.matrix ι).ringCon
  let p : Matrix ι ι R →+* Matrix ι ι I.ringCon.Quotient := I.ringCon.mk'.mapMatrix
  have good : c ≤ RingCon.ker p := by
    intro A B h
    change p A = p B
    ext i j
    exact I.ringCon.eq.mpr (show I.ringCon (A i j) (B i j) from h i j)
  let q := c.lift p good
  have sur : Function.Surjective q := by
    intro B
    choose a ha using fun i j => I.ringCon.mk'_surjective (B i j)
    refine ⟨c.mk' (Matrix.of a),?_⟩
    ext i j
    exact ha i j
  have inj : Function.Injective q := by
    intro x y he
    obtain ⟨A,rfl⟩ := c.mk'_surjective x
    obtain ⟨B,rfl⟩ := c.mk'_surjective y
    apply c.eq.mpr
    change ∀ i j, I.ringCon (A i j) (B i j)
    exact fun i j => I.ringCon.eq.mp (congrArg (fun M => M i j) he)
  exact ⟨RingEquiv.ofBijective q ⟨inj,sur⟩,fun _ _ _ => rfl⟩

theorem simple {D : Type*} [DivisionRing D] (i : ι) (K : TwoSidedIdeal (Matrix ι ι D)) :
    K = ⊥ ∨ K = ⊤ := by
  obtain ⟨I,rfl⟩ := (classify (R := D) i).1.2 K
  by_cases h : ∃ a ∈ I, a ≠ (0 : D)
  · obtain ⟨a,ha,ne⟩ := h
    have e : I = ⊤ := I.one_mem_iff.mp (by simpa [ne] using I.mul_mem_left a⁻¹ a ha)
    right
    rw [e,TwoSidedIdeal.matrix_top]
  · have e : I = ⊥ := by
      apply TwoSidedIdeal.ext
      intro a
      rw [TwoSidedIdeal.mem_bot]
      exact ⟨fun ha => by_contra fun ne => h ⟨a,ha,ne⟩,fun he => he.symm ▸ I.zero_mem⟩
    left
    rw [e,TwoSidedIdeal.matrix_bot]

theorem noncomm {D : Type*} [DivisionRing D] (i j : ι) (h : i ≠ j) :
    ∃ A B : Matrix ι ι D, A*B ≠ B*A := by
  refine ⟨single i j 1,single j i 1,?_⟩
  rw [single_mul_single_same,single_mul_single_same]
  intro eq
  have e := congrArg (fun M => M i i) eq
  simp [single,h.symm] at e

theorem simpleCase {D : Type*} [DivisionRing D] (i : ι) :
    (∀ K : TwoSidedIdeal (Matrix ι ι D), K = ⊥ ∨ K = ⊤) ∧
    (⊥ : TwoSidedIdeal (Matrix ι ι D)) ≠ ⊤ ∧
    (∀ j, i ≠ j → ∃ A B : Matrix ι ι D, A*B ≠ B*A) :=
  (by
    refine ⟨simple i, ?_, fun j h => noncomm i j h⟩
    intro e
    have h : single i i (1 : D) ∈ (⊥ : TwoSidedIdeal (Matrix ι ι D)) := by
      rw [e]
      exact trivial
    rw [TwoSidedIdeal.mem_bot] at h
    have := congrArg (fun A : Matrix ι ι D => A i i) h
    simp at this)

theorem productCase (T : Set (R × S)) :
    ((∃ K : TwoSidedIdeal (R × S), (K : Set (R × S)) = T) ↔
      ∃ I : TwoSidedIdeal R, ∃ J : TwoSidedIdeal S, T = (I : Set R) ×ˢ (J : Set S)) ∧
    ∃ D : AddSubgroup (ℤ × ℤ), (1,1) ∈ D ∧ (1,0) ∉ D ∧
      ∀ I J : Set ℤ, (D : Set (ℤ × ℤ)) ≠ I ×ˢ J :=
  ⟨product T,diagonal⟩

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def U : Mat := !![1,1;0,1]

theorem generated :
    (!![1,2;3,4] : Mat)*U*!![1,1;1,1] + !![4,3;1,2]*U*!![4,5;1,1] = !![27,31;17,18] ∧
    TwoSidedIdeal.span {U} = ⊤ ∧
    ∀ B : Mat, B ∈ TwoSidedIdeal.span {U} ↔
      ∃ (n : ℕ) (P Q : Fin n → Mat), 0 < n ∧ B = ∑ i, P i * U * Q i := by
  let V : Mat := !![1,-1;0,1]
  have hv : V*U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V,U,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hu : U ∈ TwoSidedIdeal.span {U} := TwoSidedIdeal.subset_span (by simp)
  have top : TwoSidedIdeal.span {U} = ⊤ :=
    (TwoSidedIdeal.span {U}).one_mem_iff.mp (hv ▸ (TwoSidedIdeal.span {U}).mul_mem_left V U hu)
  refine ⟨?_,top,fun B => ⟨fun _ => ?_,?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.mul_apply,Fin.sum_univ_two]
  · exact ⟨1,fun _ => B*V,fun _ => 1,by decide,by simp [mul_assoc,hv]⟩
  · rintro ⟨n,P,Q,_,rfl⟩
    exact (TwoSidedIdeal.span {U}).finsetSum_mem _ _ fun i _ =>
      (TwoSidedIdeal.span {U}).mul_mem_right _ _ ((TwoSidedIdeal.span {U}).mul_mem_left _ _ hu)
end Arche.MatrixIdeals
