import Mathlib
open Module Real Quaternion Matrix
open scoped RealInnerProductSpace
namespace Arche.Lessons.Quaternions.Composition
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Formula (n : ℕ) := ∃ z : E n →ₗ[ℝ] End ℝ (E n), ∀ x y, ‖z x y‖ = ‖x‖ * ‖y‖

lemma transfer {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (d : finrank ℝ V = n)
    (z : V →ₗ[ℝ] End ℝ V) (h : ∀ x y, ‖z x y‖ = ‖x‖*‖y‖) : Formula n := by
  subst n
  let e := (stdOrthonormalBasis ℝ V).repr
  refine ⟨LinearMap.mk₂ ℝ (fun x y => e (z (e.symm x) (e.symm y))) ?_ ?_ ?_ ?_,?_⟩
  all_goals intros; simp [h]

abbrev O := WithLp 2 (ℍ × ℍ)
def oct (x y : O) : O :=
  WithLp.toLp 2 (x.fst*y.fst-star y.snd*x.snd,y.snd*x.fst+x.snd*star y.fst)

lemma cancel (a b c d : ℍ) :
    normSq (a*c-star d*b) + normSq (d*a+b*star c) =
    (normSq a+normSq b)*(normSq c+normSq d) := by
  have cyc (p q : ℍ) : (p*q).re = (q*p).re := by simp only [re_mul]; ring
  rw [sub_eq_add_neg,normSq_add,normSq_add,normSq_neg,star_neg,mul_neg,
    re_neg,star_mul,star_mul,star_star,star_star,← mul_assoc (a*c),cyc _ d]
  simp only [map_mul,normSq_star,mul_assoc]
  ring

lemma octExt {x y : O} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  (WithLp.linearEquiv 2 ℝ (ℍ × ℍ)).injective (Prod.ext h k)

lemma eight : Formula 8 := by
  have dim : finrank ℝ O = 8 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℍ × ℍ)).finrank_eq,finrank_prod,
      Quaternion.finrank_eq_four]
  refine transfer dim (LinearMap.mk₂ ℝ oct ?_ ?_ ?_ ?_) ?_
  · intros; apply octExt <;> simp [oct,add_mul,mul_add] <;> abel
  · intros; apply octExt <;> simp [oct,smul_sub,smul_add]
  · intros; apply octExt <;> simp [oct,add_mul,mul_add] <;> abel
  · intros; apply octExt <;> simp [oct,smul_sub,smul_add]
  · intro x y
    change ‖oct x y‖ = _
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simpa [oct,normSq_eq_norm_mul_self,← sq] using cancel x.fst x.snd y.fst y.snd

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

lemma matrices (h : Formula n) (hn : 2 ≤ n) :
    Even n ∧ ∃ B : Fin (n-1) → M n, (∀ i, B i * B i = -1) ∧
      ∀ i j, i ≠ j → B i * B j = -(B j * B i) := by
  obtain ⟨z,hz⟩ := h
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let T := LinearMap.toMatrixAlgEquiv e.toBasis
  let A (x : E n) := T (z x)
  have gram (x : E n) : (A x)ᵀ * A x = ‖x‖^2 • (1 : M n) := by
    have le : LinearMap.adjoint (z x) * z x = ‖x‖^2 • (1 : End ℝ (E n)) := by
      apply LinearMap.ext
      intro y
      apply ext_inner_right ℝ
      intro w
      rw [mul_apply_eq_comp,LinearMap.adjoint_inner_left,LinearMap.smul_apply,one_apply_eq_self,
        real_inner_smul_left]
      have u := norm_add_sq_real (z x y) (z x w)
      rw [← map_add,hz,hz,hz,mul_pow,norm_add_sq_real] at u
      nlinarith
    have tr : T (LinearMap.adjoint (z x)) = (A x)ᵀ := by
      simpa [T,A,LinearMap.toMatrixAlgEquiv] using LinearMap.toMatrix_adjoint e e (z x)
    unfold A
    rw [← show T (LinearMap.adjoint (z x)) = (T (z x))ᵀ from tr,
      ← map_mul,le,map_smul,map_one]
  have ort (i : Fin n) : (A (e i))ᵀ * A (e i) = 1 := by
    simp [gram,e.orthonormal.norm_eq_one]
  have cross (i j : Fin n) (ne : i ≠ j) :
      (A (e i))ᵀ * A (e j) = -((A (e j))ᵀ * A (e i)) := by
    have u := gram (e i+e j)
    rw [show A (e i+e j) = A (e i)+A (e j) by simp [A],transpose_add,
      add_mul,mul_add,mul_add,ort,ort,norm_add_sq_real,e.orthonormal.inner_eq_zero ne,
      e.orthonormal.norm_eq_one,e.orthonormal.norm_eq_one] at u
    norm_num [two_smul] at u
    exact eq_neg_of_add_eq_zero_left (by abel_nf at u; norm_num [two_smul] at u; exact u)
  let k : Fin n := ⟨n-1,by omega⟩
  let j (i : Fin (n-1)) : Fin n := ⟨i,by omega⟩
  let B (i : Fin (n-1)) := (A (e k))ᵀ * A (e (j i))
  have skew (i) : (B i)ᵀ = -B i := by
    unfold B
    rw [transpose_mul,transpose_transpose,cross _ k (by exact Fin.ne_of_val_ne i.isLt.ne)]
  have pair (i l) : -(B i * B l) = (A (e (j i)))ᵀ * A (e (j l)) := by
    rw [← neg_mul,← skew]
    unfold B
    rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc (A (e k)),
      mul_eq_one_comm.mp (ort k),one_mul]
  have square (i) : B i * B i = -1 := neg_eq_iff_eq_neg.mp ((pair i i).trans (ort _))
  refine ⟨?_,B,square,?_⟩
  · let i : Fin (n-1) := ⟨0,by omega⟩
    have ne : (B i).det ≠ 0 := by
      have u := congrArg Matrix.det (square i)
      rw [det_mul,det_neg,det_one] at u
      exact fun he => by simp [he] at u; exact (pow_ne_zero n (by norm_num : (-1:ℝ) ≠ 0)) u.symm
    have u := det_transpose (B i)
    rw [skew,det_neg,Fintype.card_fin] at u
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp
      (mul_right_cancel₀ ne (u.trans (one_mul _).symm))
  · intro i l ne
    apply neg_injective
    rw [pair,pair,cross _ _ (fun he => ne (Fin.ext (congrArg (fun x : Fin n => x.val) he)))]


section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "D" => End ℂ V

-- Split the common eigenspace U for the pairs already processed.
lemma halve (U : Submodule ℂ V) (C Y : D)
    (cu : ∀ x ∈ U, C x ∈ U) (yu : ∀ x ∈ U, Y x ∈ U)
    (cc : C*C = 1) (yy : Y*Y = -1) (cy : C*Y = -(Y*C)) :
    finrank ℂ U = 2 * finrank ℂ (U ⊓ C.eigenspace 1 : Submodule ℂ V) := by
  let P := U ⊓ C.eigenspace 1
  let N := U ⊓ C.eigenspace (-1)
  have plus (x : V) : x ∈ P ↔ x ∈ U ∧ C x = x := by simp [P]
  have minus (x : V) : x ∈ N ↔ x ∈ U ∧ C x = -x := by simp [N]
  have invol (x : V) : C (C x) = x := by rw [← mul_apply_eq_comp,cc,one_apply_eq_self]
  have sup : P ⊔ N = U := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
    intro x hx
    have p : x + C x ∈ P := (plus _).mpr ⟨U.add_mem hx (cu _ hx),by rw [map_add,invol,add_comm]⟩
    have m : x - C x ∈ N := (minus _).mpr ⟨U.sub_mem hx (cu _ hx),by rw [map_sub,invol,neg_sub]⟩
    have t : x+x ∈ P ⊔ N := Submodule.mem_sup.mpr ⟨_,p,_,m,by abel⟩
    rw [← two_smul ℂ x] at t
    simpa using (P ⊔ N).smul_mem (2:ℂ)⁻¹ t
  have inf : P ⊓ N = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have e := ((plus x).mp hx.1).2.symm.trans ((minus x).mp hx.2).2
    have t : (2:ℂ) • x = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg]; exact e
    exact (smul_eq_zero.mp t).resolve_left (by norm_num)
  have flip (x : V) : C (Y x) = -Y (C x) := by
    rw [← mul_apply_eq_comp,cy,LinearMap.neg_apply,mul_apply_eq_comp]
  have inj : Function.Injective Y := by
    intro x y he
    have t := congrArg Y he
    simpa only [← mul_apply_eq_comp Y Y,yy,LinearMap.neg_apply,one_apply_eq_self,neg_inj] using t
  have le (S T : Submodule ℂ V) (h : ∀ x ∈ S, Y x ∈ T) : finrank ℂ S ≤ finrank ℂ T := by
    let f := (Y.domRestrict S).codRestrict T (fun x => h x x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      (fun x y e => Subtype.ext (inj (congrArg Subtype.val e)))
  have eq : finrank ℂ P = finrank ℂ N := by
    apply le_antisymm
    · apply le
      intro x hx
      obtain ⟨u,v⟩ := (plus x).mp hx
      exact (minus _).mpr ⟨yu _ u,by rw [flip,v]⟩
    · apply le
      intro x hx
      obtain ⟨u,v⟩ := (minus x).mp hx
      exact (plus _).mpr ⟨yu _ u,by rw [flip,v,map_neg,neg_neg]⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [sup,inf,← eq] at d
  simpa [two_mul] using d

lemma power (r : ℕ) (B : Fin (2*r) → D) (sqB : ∀ i, B i * B i = -1)
    (anti : ∀ i j, i ≠ j → B i * B j = -(B j * B i))
    (U : Submodule ℂ V) (stable : ∀ i x, x ∈ U → B i x ∈ U) :
    2^r ∣ finrank ℂ U := by
  induction r generalizing U with
  | zero => simp
  | succ r ih =>
    let i : Fin (2*(r+1)) := ⟨0,by omega⟩
    let j : Fin (2*(r+1)) := ⟨1,by omega⟩
    let C : D := Complex.I • (B i * B j)
    have ji := anti j i (by simp [i,j])
    have cc : C*C = 1 := by
      unfold C
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,
        mul_assoc,← mul_assoc (B j),ji,neg_mul,mul_assoc (B i),sqB]
      simp [sqB]
    have cy : C * B j = -(B j * C) := by
      unfold C
      rw [smul_mul_assoc,mul_smul_comm,← mul_assoc (B j),ji,neg_mul,smul_neg,neg_neg]
    have cu (x) (hx : x ∈ U) : C x ∈ U :=
      U.smul_mem _ (stable i _ (stable j _ hx))
    rw [halve U C (B j) cu (stable j) cc (sqB j) cy,pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    let t (k : Fin (2*r)) : Fin (2*(r+1)) := ⟨k+2,by omega⟩
    apply ih (fun k => B (t k)) (fun k => sqB _) (fun k l h => anti _ _ (by
      simp [t,Fin.ext_iff] at h ⊢; exact h))
    intro k x hx
    have commute : C * B (t k) = B (t k) * C := by
      unfold C
      rw [smul_mul_assoc,mul_smul_comm,mul_assoc,anti j (t k) (by simp [j,t,Fin.ext_iff]),
        mul_neg,← mul_assoc,anti i (t k) (by simp [i,t,Fin.ext_iff]),neg_mul,neg_neg,mul_assoc]
    refine ⟨stable _ _ hx.1,End.mem_eigenspace_iff.mpr ?_⟩
    rw [← mul_apply_eq_comp,commute,mul_apply_eq_comp,End.mem_eigenspace_iff.mp hx.2,map_smul]
end

lemma bound (r : ℕ) (h : 4 ≤ r) : 2*r+2 < 2^r := by
  induction r,h using Nat.le_induction with
  | base => decide
  | succ r h ih => rw [pow_succ]; omega

/-- geo.quaternions.composition.proof. Bilinear multiplication of Euclidean lengths. -/
theorem composition (n : ℕ) (hn : 1 ≤ n) :
    Formula n ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  constructor
  · intro h
    by_cases small : n = 1
    · exact Or.inl small
    obtain ⟨ev,B,sqB,anti⟩ := matrices h (by omega)
    rw [Nat.even_iff] at ev
    let r := (n-2)/2
    have eq : n = 2*r+2 := by unfold r; omega
    let j (i : Fin (2*r)) : Fin (n-1) := ⟨i,by omega⟩
    let f : M n →+* End ℂ (Fin n → ℂ) :=
      Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (algebraMap ℝ ℂ).mapMatrix
    have div : 2^r ∣ n := by
      have u := power r (fun i => f (B (j i))) (fun i => by rw [← map_mul,sqB,map_neg,map_one])
        (fun i l ne => by
          rw [← map_mul,anti _ _ (fun e => ne (Fin.ext (congrArg (fun x : Fin (n-1) => x.val) e))),
            map_neg,map_mul]) ⊤ (by simp)
      simpa using u
    have lt : r < 4 := by
      by_contra! hr
      have := Nat.le_of_dvd hn div
      have := bound r hr
      omega
    clear j
    interval_cases r <;> norm_num at eq div <;> omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact transfer (Module.finrank_self ℝ) (LinearMap.mul ℝ ℝ) norm_mul
    · exact transfer Complex.finrank_real_complex (LinearMap.mul ℝ ℂ) norm_mul
    · exact transfer Quaternion.finrank_eq_four (LinearMap.mul ℝ ℍ) norm_mul
    · exact eight
end
end Arche.Lessons.Quaternions.Composition


