import Mathlib
namespace Arche.Lessons.Operator.SquareRoot
open Polynomial Module
noncomputable section

lemma liftRoot (n : ℕ) : ∃ q r : ℂ[X], constantCoeff q = 1 ∧
    q^2 = 1 + X + X^(n+1)*r := by
  induction n with
  | zero => exact ⟨1,-1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨q,r,h,e⟩ := ih
    let a := C (constantCoeff r / 2)
    have ha : a+a = C (constantCoeff r) := by
      unfold a
      rw [← map_add]
      congr 1
      ring
    change q.coeff 0 = 1 at h
    have d : X ∣ r - (a+a)*q := by
      rw [X_dvd_iff, ha]
      simp [h]
    obtain ⟨s,hs⟩ := d
    refine ⟨q-a*X^(n+1),s+a^2*X^n,by simp [h],?_⟩
    linear_combination e + X^(n+1)*hs

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma localRoot (T : End ℂ V) (z : ℂ) (hz : z ≠ 0)
    (h : IsNilpotent (T-z • 1)) : ∃ S : End ℂ V, S^2 = T := by
  obtain ⟨n,hn⟩ := h
  let M := z⁻¹ • T - 1
  have hm : M = z⁻¹ • (T-z • 1) := by simp [M, smul_sub, hz]
  have zero : M^(n+1) = 0 := by rw [pow_succ,hm,_root_.smul_pow,hn,smul_zero,zero_mul]
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  obtain ⟨q,r,_,e⟩ := liftRoot n
  refine ⟨u • aeval M q, ?_⟩
  rw [_root_.smul_pow,hu,← map_pow,e]
  simp [zero]
  simp [M,smul_sub,hz]

/-- lin.operator.square-root.proof -/
theorem squareRoot [FiniteDimensional ℂ V] (T : End ℂ V) (hin : Function.Bijective T) :
    ∃ S : End ℂ V, S^2 = T := by
  classical
  let W := T.maxGenEigenspace
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
  let R (z : ℂ) : End ℂ (W z) :=
    T.restrict (End.mapsTo_genEigenspace_of_comm (Commute.refl T) z ⊤)
  have roots (z : ℂ) : ∃ S : End ℂ (W z), S^2 = R z := by
    by_cases hz : z = 0
    · subst z
      have hz' (x : W 0) : (x : V) = 0 := by
        obtain ⟨n,h⟩ := (T.mem_maxGenEigenspace 0 x).mp x.property
        simp only [zero_smul,sub_zero] at h
        exact (show Function.Injective ⇑(T^n) by
          rw [FunLike.coe_pow_eq_iterate]
          exact hin.1.iterate n) (h.trans (map_zero _).symm)
      exact ⟨0, LinearMap.ext fun x => Subtype.ext ((hz' _).trans (hz' _).symm)⟩
    · apply localRoot _ z hz
      exact T.isNilpotent_restrict_genEigenspace_top z
  choose S hs using roots
  let b := fun z => Module.Free.chooseBasis ℂ (W z)
  let B := hd.collectedBasis b
  let F : End ℂ V := B.constr ℂ fun i => (S i.1 (b i.1 i.2) : V)
  have acts (z : ℂ) (x : W z) : F x = (S z x : V) := by
    suffices F.comp (W z).subtype = (W z).subtype.comp (S z) from
      DFunLike.congr_fun this x
    apply (b z).ext
    intro i
    have e := B.constr_basis ℂ (fun j => (S j.1 (b j.1 j.2) : V)) ⟨z,i⟩
    simpa [B,F] using e
  refine ⟨F,B.ext ?_⟩
  rintro ⟨z,i⟩
  simp only [B,DirectSum.IsInternal.collectedBasis_coe, pow_two, mul_apply_eq_comp]
  rw [acts,acts,← mul_apply_eq_comp,← pow_two,hs]
  rfl

/-- lin.operator.false-every-square-root.witness -/
theorem obstruction (S : Matrix (Fin 2) (Fin 2) ℂ) : S^2 ≠ !![0,1;0,0] := by
  intro h
  have nil : IsNilpotent S := by
    refine ⟨2*2,?_⟩
    rw [pow_mul,h,pow_two,Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hn := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent nil
  have hc := hn.eq_zero
  have e := S.aeval_self_charpoly
  rw [sub_eq_zero.mp hc] at e
  simp only [map_pow,aeval_X,Fintype.card_fin,h] at e
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) e)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ
def A : Mat := !![3,1;-1,1]
def D : Mat := !![1,1;-1,-1]

set_option maxHeartbeats 600000 in
/-- lin.operator.eg-powers-from-a-block -/
theorem block :
    A.trace = 4 ∧ A.det = 4 ∧ A.charpoly = (X-2)^2 ∧ A-2 • (1 : Mat) = D ∧
    D ≠ 0 ∧ D^2 = 0 ∧
    (∃ b : Basis (Fin 2) ℚ (Fin 2 → ℚ), b 0 = ![1,0] ∧
      b 1 = ![1,-1] ∧ D.mulVec (b 0) = b 1) ∧
    (¬ ∃ (b : Basis (Fin 2) ℚ (Fin 2 → ℚ)) (z : Fin 2 → ℚ),
      ∀ i, A.mulVec (b i) = z i • b i) ∧
    (∀ k : ℕ, 1 ≤ k → A^k = (2^k : ℚ) • (1 : Mat) +
      ((k : ℚ)*2^(k-1)) • D ∧
      A^k = (2^(k-1) : ℚ) • !![(k:ℚ)+2,k;-(k:ℚ),2-k]) ∧
    A^1 = A ∧ A^2 = !![8,4;-4,0] ∧ A^2 = A*A := by
  have tr : A.trace = 4 := by norm_num [A,Matrix.trace,Fin.sum_univ_two]
  have dt : A.det = 4 := by norm_num [A,Matrix.det_fin_two]
  have cp : A.charpoly = (X-2)^2 := by rw [Matrix.charpoly_fin_two,tr,dt,map_ofNat]; ring
  have de : A-(2:ℕ) • (1 : Mat) = D := by
    rw [two_smul]
    ext i j; simp only [Matrix.sub_apply,Matrix.add_apply]; fin_cases i <;> fin_cases j <;> norm_num [A,D,Matrix.one_apply]
  have nz : D ≠ 0 := by intro e; simpa [D] using congrArg (fun M : Mat => M 0 0) e
  have sq : D^2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨tr,dt,cp,de,nz,sq,?_,?_,?_,pow_one _,?_,pow_two _⟩
  · let v : Fin 2 → Fin 2 → ℚ := ![![1,0],![1,-1]]
    have li : LinearIndependent ℚ v := by
      apply Fintype.linearIndependent_iff.mpr
      intro c h i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [v,Fin.sum_univ_two] at h0 h1
      fin_cases i <;> simp_all only [Fin.zero_eta, Fin.mk_one, add_zero]
    let b := Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp)).ge
    refine ⟨b,by simp [b,v],by simp [b,v],?_⟩
    ext i; fin_cases i <;> norm_num [b,v,D,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rintro ⟨b,z,h⟩
    have kill (i) : D.mulVec (b i) = 0 := by
      have e : D.mulVec (b i) = (z i-2) • b i := by
        rw [← de,Matrix.sub_mulVec,h,sub_smul]
        simp [two_smul,Matrix.add_mulVec]
      have g := Matrix.mulVec_mulVec (b i) D D
      rw [← pow_two,sq,Matrix.zero_mulVec,e,Matrix.mulVec_smul,e,smul_smul] at g
      rcases smul_eq_zero.mp g with f|f
      · rw [e,mul_self_eq_zero.mp f,zero_smul]
      · exact (b.ne_zero i f).elim
    apply nz
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact b.ext kill
  · rintro (_|n) hk
    · omega
    have c : Commute D (2:Mat) := (Nat.cast_commute 2 D).symm
    have a : A = D+2 := by simpa using sub_eq_iff_eq_add.mp de
    have e := c.add_pow (n+1)
    rw [← a,← Finset.sum_subset (show ({0,1} : Finset ℕ) ⊆ Finset.range (n+1+1) by
      intro i hi; simp at hi ⊢; omega) (by
        intro i _ hi
        simp at hi
        rw [pow_eq_zero_of_le (show 2 ≤ i by omega) sq,zero_mul,zero_mul])] at e
    have eq : A^(n+1) = (2^(n+1) : ℚ) • (1 : Mat) +
        (((n+1:ℕ):ℚ)*2^(n+1-1)) • D := by
      rw [e,Finset.sum_insert (by simp : (0:ℕ) ∉ ({1}:Finset ℕ))]
      simp only [
        Finset.sum_singleton,pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,
        mul_one,pow_one,Nat.add_sub_cancel,Nat.choose_one_right,Algebra.smul_def,map_mul,
        map_pow,map_natCast,map_ofNat]
      rw [(Nat.cast_commute (n+1) (D * (2:Mat)^n)).symm.eq,(c.pow_right n).eq,mul_assoc]
    refine ⟨eq,?_⟩
    rw [eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.one_apply,pow_succ] <;> ring
  · norm_num [A,pow_two,Matrix.mul_fin_two]
/-- lin.operator.false-every-square-root.witness, zero is a singular square. -/
theorem zeroSquare : (0 : Matrix (Fin 2) (Fin 2) ℂ)^2 = 0 ∧
    ¬ IsUnit (0 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
end
end Arche.Lessons.Operator.SquareRoot
