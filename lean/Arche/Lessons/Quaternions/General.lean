import Mathlib
open Module QuaternionAlgebra
open scoped Quaternion
namespace Arche.Lessons.Quaternions.General
noncomputable section
variable {K : Type*} [Field K] {a b : K}
local notation "Q" => ℍ[K,a,b]

def N (q : Q) := q.re^2 - a*q.imI^2 - b*q.imJ^2 + a*b*q.imK^2

lemma normProduct (q : Q) : q * star q = ↑(N q) ∧ star q * q = ↑(N q) := by
  constructor <;> ext <;> simp [N, pow_two] <;> ring

lemma invert (q : Q) (h : N q ≠ 0) : IsUnit q := by
  refine ⟨⟨q, (N q)⁻¹ • star q, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, (normProduct q).1, smul_coe, inv_mul_cancel₀ h, coe_one]
  · rw [smul_mul_assoc, (normProduct q).2, smul_coe, inv_mul_cancel₀ h, coe_one]

-- Step 1, applied to the two-sided kernel of any representation.
set_option maxHeartbeats 600000 in
lemma faithful (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    {R : Type*} [Ring R] [Algebra K R] [Nontrivial R] (f : Q →ₐ[K] R) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  let i : Q := ⟨0,1,0,0⟩
  let j : Q := ⟨0,0,1,0⟩
  have splitI : f (⟨q.re,q.imI,0,0⟩ : Q) = 0 := by
    have e : (2*a) • (⟨q.re,q.imI,0,0⟩ : Q) = a • q + i*q*i := by
      ext <;> simp [i] <;> ring
    exact (smul_eq_zero.mp (show (2*a) • f (⟨q.re,q.imI,0,0⟩ : Q) = 0 by
      rw [← map_smul, e]; simp [hq])).resolve_left (mul_ne_zero h ha)
  have rest : f (⟨0,0,q.imJ,q.imK⟩ : Q) = 0 := by
    rw [show (⟨0,0,q.imJ,q.imK⟩ : Q) = q - ⟨q.re,q.imI,0,0⟩ by ext <;> simp,
      map_sub,hq,splitI,sub_zero]
  have splitJ (x y z w : K) (e : f (⟨x,y,z,w⟩ : Q) = 0) :
      f (⟨x,0,z,0⟩ : Q) = 0 ∧ f (⟨0,y,0,w⟩ : Q) = 0 := by
    let t : Q := ⟨x,y,z,w⟩
    have u : (2*b) • (⟨x,0,z,0⟩ : Q) = b • t + j*t*j := by
      ext <;> simp [j,t] <;> ring
    have v : (2*b) • (⟨0,y,0,w⟩ : Q) = b • t - j*t*j := by
      ext <;> simp [j,t] <;> ring
    constructor
    · exact (smul_eq_zero.mp (show (2*b) • f (⟨x,0,z,0⟩ : Q) = 0 by
        rw [← map_smul,u]; rw [map_add, map_smul, map_mul, map_mul]; simp [t,e])).resolve_left (mul_ne_zero h hb)
    · exact (smul_eq_zero.mp (show (2*b) • f (⟨0,y,0,w⟩ : Q) = 0 by
        rw [← map_smul,v]; rw [map_sub, map_smul, map_mul, map_mul]; simp [t,e])).resolve_left (mul_ne_zero h hb)
  have vanish (t : Q) (e : f t = 0) : N t = 0 := by
    by_contra hn
    exact ((invert t hn).map f).ne_zero e
  obtain ⟨u,v⟩ := splitJ _ _ _ _ splitI
  obtain ⟨s,t⟩ := splitJ _ _ _ _ rest
  ext
  · simpa [N,ha,hb] using vanish _ u
  · simpa [N,ha,hb] using vanish _ v
  · simpa [N,ha,hb] using vanish _ s
  · simpa [N,ha,hb] using vanish _ t

lemma split (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (q : Q) (hq : q ≠ 0) (hn : N q = 0) :
    Nonempty (Q ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  let L : Ideal Q := Ideal.span {q}
  have proper : (1:Q) ∉ L := by
    intro e
    obtain ⟨p,hp⟩ := Ideal.mem_span_singleton'.mp e
    have u := congrArg (fun x => x * star q) hp
    simp [mul_assoc,(normProduct q).1,hn] at u
    exact hq (by simpa using congrArg star u.symm)
  let _ : Nontrivial L := ⟨⟨⟨q,Ideal.subset_span (by simp)⟩,0,fun e => hq (congrArg Subtype.val e)⟩⟩
  let _ : Nontrivial (Q ⧸ L) := ⟨⟨Submodule.Quotient.mk (1:Q),0,
    fun e => proper (Submodule.Quotient.mk_eq_zero L |>.mp e)⟩⟩
  let f : Q →ₐ[K] End K L := Algebra.lsmul K K L
  let g : Q →ₐ[K] End K (Q ⧸ L) := Algebra.lsmul K K _
  have dim (V : Type _) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [Nontrivial V] (r : Q →ₐ[K] End K V) : 2 ≤ finrank K V := by
    have d := LinearMap.finrank_le_finrank_of_injective (f := r.toLinearMap) (faithful h ha hb r)
    change finrank K Q ≤ finrank K (V →ₗ[K] V) at d
    rw [finrank_eq_four, finrank_linearMap] at d
    nlinarith
  have dl := dim L f
  have dg := dim (Q ⧸ L) g
  have total := (L.restrictScalars K).finrank_quotient_add_finrank
  rw [finrank_eq_four] at total
  change finrank K (Q ⧸ L) + finrank K L = 4 at total
  have two : finrank K L = 2 := by omega
  have eqd : finrank K Q = finrank K (L →ₗ[K] L) := by
    rw [finrank_eq_four, finrank_linearMap,two]
  have inj := faithful h ha hb f
  exact ⟨(AlgEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) eqd).mp inj⟩).trans
    (LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq K L two))⟩

lemma associative (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (x y z : Q) :
    x*y*z = x*(y*z) := by
  let E := AlgebraicClosure K
  let c := algebraMap K E
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (c a) (n := 2) (by decide)
  have rn : r ≠ 0 := fun e => by
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact ha ((algebraMap K E).injective (hr.symm.trans (map_zero c).symm))
  let m (q : Q) : Matrix (Fin 2) (Fin 2) E :=
    !![c q.re+r*c q.imI, c b*(c q.imJ+r*c q.imK);
       c q.imJ-r*c q.imK, c q.re-r*c q.imI]
  have mm (u v : Q) : m (u*v) = m u * m v := by
    unfold m
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hr] <;> ring
  have inj : Function.Injective m := by
    intro u v e
    have d := congrFun (congrFun e 0) 0
    have t := congrFun (congrFun e 1) 1
    have s := congrFun (congrFun e 0) 1
    have l := congrFun (congrFun e 1) 0
    simp [m] at d t s l
    replace s := s.resolve_right hb
    have hn : (2:E) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero_iff c (algebraMap K E).injective).mpr h
    ext <;> apply (algebraMap K E).injective
    · apply mul_left_cancel₀ hn; linear_combination d + t
    · apply mul_left_cancel₀ (mul_ne_zero hn rn); linear_combination d - t
    · apply mul_left_cancel₀ hn; linear_combination s + l
    · apply mul_left_cancel₀ (mul_ne_zero hn rn); linear_combination s - l
  apply inj
  simp only [mm,mul_assoc]

/-- geo.quaternions.general.proof. Division means every nonzero element is a unit. -/
theorem general (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ x y z : Q, x*y*z = x*(y*z)) ∧
    ((¬ ∀ q : Q, q ≠ 0 → IsUnit q) ↔ ∃ q : Q, q ≠ 0 ∧ N q = 0) ∧
    ((∃ q : Q, q ≠ 0 ∧ N q = 0) ↔ Nonempty (Q ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)) := by
  have forward : (¬ ∀ q : Q, q ≠ 0 → IsUnit q) → ∃ q : Q, q ≠ 0 ∧ N q = 0 := by
    intro e
    push Not at e
    obtain ⟨q,hq,u⟩ := e
    exact ⟨q,hq,Classical.byContradiction fun hn => u (invert q hn)⟩
  refine ⟨associative h ha hb, ⟨forward, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q,hq,hn⟩ all
    have e := (normProduct q).1
    rw [hn,coe_zero] at e
    exact hq (by simpa using congrArg star ((all q hq).mul_right_eq_zero.mp e))
  · rintro ⟨q,hq,hn⟩
    exact split h ha hb q hq hn
  · rintro ⟨e⟩
    apply forward
    intro all
    let m : Matrix (Fin 2) (Fin 2) K := !![0,1;0,0]
    have mn : m ≠ 0 := fun u => one_ne_zero (α := K) (congrFun (congrFun u 0) 1)
    have mm : m*m = 0 := by unfold m; rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have u := (all (e.symm m) (by simpa using mn)).map e
    rw [e.apply_symm_apply] at u
    exact mn (u.mul_right_eq_zero.mp mm)
end
end Arche.Lessons.Quaternions.General

