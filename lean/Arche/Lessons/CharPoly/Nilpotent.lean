import Mathlib
import Arche.Lessons.CharPoly.Minimal
open Polynomial Module LinearMap
namespace Arche.Lessons.CharPoly.Nilpotent
variable {K : Type*} [Field K] {n : ℕ}

/-- lin.charpoly.nilpotent.proof -/
theorem criterion (A : Matrix (Fin n) (Fin n) K) :
    ((∃ k : ℕ, 1 ≤ k ∧ A ^ k = 0) ↔ A.charpoly = X ^ n) ∧
    (A.charpoly = X ^ n ↔ A ^ n = 0) := by
  have ab : (∃ k : ℕ, 1 ≤ k ∧ A ^ k = 0) → A.charpoly = X ^ n := by
    rintro ⟨k,_,hk⟩
    have hm : minpoly K A ∣ X ^ k := minpoly.dvd K A (by rw [map_pow, aeval_X, hk])
    have hc := (Minimal.minimal A).2.1.trans (pow_dvd_pow_of_dvd hm n)
    rw [← pow_mul] at hc
    obtain ⟨i,_,hi⟩ := (dvd_prime_pow prime_X _).mp hc
    have e := eq_of_monic_of_associated A.charpoly_monic (monic_X_pow i) hi
    have d : n = i := by simpa using congrArg natDegree e
    exact e.trans (by rw [d])
  have bc : A.charpoly = X ^ n → A ^ n = 0 := by
    intro h
    simpa [h] using A.aeval_self_charpoly
  have ca : A ^ n = 0 → ∃ k : ℕ, 1 ≤ k ∧ A ^ k = 0 := by
    intro h
    cases n with
    | zero => exact ⟨1,le_rfl,Subsingleton.elim _ _⟩
    | succ m => exact ⟨m+1,Nat.succ_pos _,h⟩
  exact ⟨⟨ab,ca ∘ bc⟩,⟨bc,ab ∘ ca⟩⟩

private lemma nilTrace (A : Matrix (Fin n) (Fin n) K) (h : IsNilpotent A) :
    A.trace = 0 := by
  obtain ⟨k,hk⟩ := h
  have cp := (criterion A).1.mp ⟨k+1,Nat.succ_pos _,by rw [pow_succ,hk,zero_mul]⟩
  cases n with
  | zero => simp [Matrix.trace]
  | succ m => rw [Matrix.trace_eq_neg_charpoly_coeff, cp]; simp [coeff_X_pow]

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma nilPowers (f : End K V) (hf : IsNilpotent f) (k : ℕ) (hk : 0 < k) :
    trace K V (f ^ k) = 0 := by
  let b := Module.finBasis K V
  rw [trace_eq_matrix_trace K b]
  apply nilTrace
  change IsNilpotent (toMatrixAlgEquiv b (f ^ k))
  obtain ⟨j,hj⟩ := hf
  exact ⟨j,by rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hj, zero_pow hk.ne', map_zero]⟩

private lemma splitting (f : End K V) :
    IsCompl (ker (f ^ finrank K V)) (range (f ^ finrank K V)) := by
  let m := finrank K V
  have dis : Disjoint (ker (f^m)) (range (f^m)) := by
    apply Submodule.disjoint_def.mpr
    rintro x hx ⟨y,rfl⟩
    have hy : y ∈ ker (f^(m+m)) := by
      rw [pow_add]
      exact hx
    exact End.ker_pow_le_ker_pow_finrank f _ hy
  refine ⟨dis, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have dims := Submodule.finrank_sup_add_finrank_inf_eq (ker (f^m)) (range (f^m))
  rw [dis.eq_bot, finrank_bot, add_zero, add_comm, finrank_range_add_finrank_ker] at dims
  exact dims

private lemma obstruction (f : End K V) (hinj : Function.Injective f)
    (ht : ∀ i : ℕ, 0 < i → i ≤ finrank K V → trace K V (f^i) = 0) :
    (finrank K V : K) = 0 := by
  let b := Module.finBasis K V
  have hc : f.charpoly.coeff 0 ≠ 0 := by
    intro h
    have hd : f.det = 0 := by
      rw [← det_toMatrix b, Matrix.det_eq_sign_charpoly_coeff, charpoly_toMatrix, h, mul_zero]
    exact (det_eq_zero_iff_ker_ne_bot.mp hd) (ker_eq_bot.mpr hinj)
  have ch := congrArg (trace K V) f.aeval_self_charpoly
  rw [aeval_eq_sum_range, map_sum, map_zero, charpoly_natDegree,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))] at ch
  · rw [map_smul, pow_zero, trace_one, smul_eq_mul] at ch
    exact (mul_eq_zero.mp ch).resolve_left hc
  · intro i hi hne
    rw [map_smul, ht i (Nat.pos_of_ne_zero hne) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      smul_zero]

private lemma converse (f : End K V)
    (hc : ∀ i : ℕ, 0 < i → i ≤ finrank K V → (i : K) ≠ 0)
    (ht : ∀ i : ℕ, 0 < i → i ≤ finrank K V → trace K V (f^i) = 0) :
    IsNilpotent f := by
  let m := finrank K V
  let U := ker (f^m)
  let W := range (f^m)
  have comm (x : V) : (f^m) (f x) = f ((f^m) x) :=
    LinearMap.congr_fun (Commute.self_pow f m).eq.symm x
  have hu : ∀ x ∈ U, f x ∈ U := by
    intro x hx
    change (f^m) x = 0 at hx
    change (f^m) (f x) = 0
    rw [comm, hx, map_zero]
  have hw : ∀ x ∈ W, f x ∈ W := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,comm x⟩
  let g := f.restrict hu
  let a := f.restrict hw
  have comp : IsCompl U W := splitting f
  have nil : IsNilpotent g := by
    refine ⟨m,?_⟩
    unfold g
    rw [End.pow_restrict]
    exact LinearMap.ext fun x => Subtype.ext x.property
  have inj : Function.Injective a := by
    apply ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : x.val ∈ ker (f^1) := by
      rw [pow_one]
      exact congrArg Subtype.val hx
    exact Subtype.ext (Submodule.disjoint_def.mp comp.disjoint _
      (End.ker_pow_le_ker_pow_finrank f 1 hz) x.property)
  let e := U.prodEquivOfIsCompl W comp
  have decomp (k : ℕ) : trace K V (f^k) = trace K U (g^k) + trace K W (a^k) := by
    have eq : e.conj ((g^k).prodMap (a^k)) = f^k := by
      apply LinearMap.ext
      intro v
      obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective v
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply]
      unfold g a
      rw [End.pow_restrict, End.pow_restrict]
      exact (map_add (f^k) u.val w.val).symm
    rw [← eq, trace_conj', trace_prodMap']
  have bound : finrank K W ≤ finrank K V := W.finrank_le
  have hz : finrank K W = 0 := by
    by_contra! h
    apply hc _ (Nat.pos_of_ne_zero h) bound
    apply obstruction a inj
    intro i hi le
    have t := ht i hi (le.trans bound)
    rw [decomp, nilPowers g nil i hi, zero_add] at t
    exact t
  exact ⟨m, range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)⟩

/-- lin.charpoly.nilpotent-traces.proof including the characteristic bound. -/
theorem bounded (A : Matrix (Fin n) (Fin n) K)
    (hc : ∀ i : ℕ, 0 < i → i ≤ n → (i : K) ≠ 0) :
    IsNilpotent A ↔ ∀ i : ℕ, 0 < i → i ≤ n → (A^i).trace = 0 := by
  constructor
  · intro h i hi _
    apply nilTrace
    obtain ⟨j,hj⟩ := h
    exact ⟨j,by rw [← pow_mul, mul_comm, pow_mul, hj, zero_pow hi.ne']⟩
  · intro h
    have hz : IsNilpotent A.toLin' := by
      apply converse
      · simpa using hc
      · intro i hi le
        rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]
        exact h i hi (by simpa using le)
    obtain ⟨j,hj⟩ := hz
    exact ⟨j,Matrix.toLin'.injective (by rw [Matrix.toLin'_pow,hj,map_zero])⟩

/-- lin.charpoly.nilpotent-traces.proof in characteristic zero. -/
theorem traces [CharZero K] (A : Matrix (Fin n) (Fin n) K) :
    IsNilpotent A ↔ ∀ i : ℕ, 0 < i → i ≤ n → (A^i).trace = 0 :=
  bounded A fun _ hi _ => Nat.cast_ne_zero.mpr hi.ne'

/-- lin.charpoly.false-traces-every-field.witness -/
theorem identityWitness (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) :
    let A : Matrix (Fin p) (Fin p) K := 1
    (∀ k : ℕ, A^k = 1 ∧ (A^k).trace = 0 ∧ A^k ≠ 0) ∧ ¬ IsNilpotent A ∧
    ∀ i : ℕ, 0 < i → i < p → (i : K) ≠ 0 := by
  let : NeZero p := ⟨hp.ne'⟩
  refine ⟨fun k => by simp, ?_, ?_⟩
  · rintro ⟨k,h⟩
    exact one_ne_zero ((one_pow k).symm.trans h)
  · intro i hi lt h
    exact (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p i).mp h)).not_gt lt
end Arche.Lessons.CharPoly.Nilpotent
