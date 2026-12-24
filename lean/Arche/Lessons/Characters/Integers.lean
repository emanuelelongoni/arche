import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.Integers
open Representation Finset Module
open scoped Classical

lemma integralEigen {I : Type*} [Fintype I] (M : Matrix I I ℤ) (v : I → ℂ)
    (a : ℂ) (hv : v ≠ 0) (h : ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i) :
    IsIntegral ℤ a := by
  let L := (M.map (algebraMap ℤ ℂ)).toLin'
  have he : End.HasEigenvector L a v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, hv⟩
    ext i : 1
    simpa [L, Matrix.mulVec, dotProduct] using h i
  have hr := (End.hasEigenvalue_iff_isRoot_charpoly L a).mp (End.hasEigenvalue_of_hasEigenvector he)
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map,
    ← Matrix.charpoly_toLin']
  exact hr


open Polynomial

def IntegerEigen (a : ℂ) : Prop :=
  ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℂ),
    v ≠ 0 ∧ ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i

lemma companion (a : ℂ) (ha : IsIntegral ℤ a) : IntegerEigen a := by
  obtain ⟨p,hp,he⟩ := ha
  have hn : 0 < p.natDegree := by
    by_contra! h
    have := hp.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [this] at he
  rw [eval₂_eq_sum_range, sum_range_succ, show p.coeff p.natDegree = 1 from hp,
    map_one, one_mul] at he
  let v (i : Fin p.natDegree) := a ^ i.val
  let M : Matrix (Fin p.natDegree) (Fin p.natDegree) ℤ := Matrix.of fun i j =>
    if i.val + 1 < p.natDegree then (if j.val = i.val + 1 then 1 else 0)
    else -p.coeff j.val
  refine ⟨_,M,v,fun h => ?_,fun i => ?_⟩
  · simpa [v] using congrFun h ⟨0,hn⟩
  by_cases h : i.val + 1 < p.natDegree
  · let k : Fin p.natDegree := ⟨_,h⟩
    rw [sum_eq_single k]
    · simp [M,v,k,h,pow_succ']
    · intro j _ hj
      have hne : j.val ≠ i.val + 1 := fun e => hj (Fin.ext e)
      simp [M,h,hne]
    · simp
  · have hi : p.natDegree = i.val + 1 := by omega
    simp only [M, Matrix.of_apply, ite_eq_right h, Int.cast_neg, neg_mul, sum_neg_distrib,v]
    rw [← Fin.sum_univ_eq_sum_range (fun j => algebraMap ℤ ℂ (p.coeff j) * a^j)] at he
    rw [← pow_succ', ← hi]
    simpa using (neg_eq_of_add_eq_zero_right he)

lemma closure {a b : ℂ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) :
    IsIntegral ℤ (a*b) ∧ IsIntegral ℤ (a+b) := by
  obtain ⟨n,M,v,hv,hM⟩ := companion a ha
  obtain ⟨m,N,w,hw,hN⟩ := companion b hb
  let u (p : Fin n × Fin m) := v p.1 * w p.2
  have hu : u ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    exact fun h => mul_ne_zero hi hj (congrFun h (i,j))
  constructor
  · refine integralEigen (Matrix.of fun p q => M p.1 q.1 * N p.2 q.2) u _ hu ?_
    rintro ⟨i,j⟩
    simp only [Fintype.sum_prod_type, Matrix.of_apply, Int.cast_mul,u]
    rw [show a*b*(v i*w j) = a*v i*(b*w j) by ring, ← hM, ← hN, sum_mul]
    exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  · refine integralEigen (Matrix.of fun p q =>
      (if p.2 = q.2 then M p.1 q.1 else 0) +
      (if p.1 = q.1 then N p.2 q.2 else 0)) u _ hu ?_
    rintro ⟨i,j⟩
    simp only [Fintype.sum_prod_type, Matrix.of_apply, Int.cast_add, u, add_mul, sum_add_distrib]
    rw [show a*(v i*w j) = a*v i*w j by ring, show b*(v i*w j) = v i*(b*w j) by ring,
      ← hM, ← hN, sum_mul, mul_sum]
    congr 1
    · simp [ite_mul, mul_assoc]
    · rw [sum_eq_single i]
      · simp; exact sum_congr rfl fun l _ => by ring
      · intro k _ hk; simp [Ne.symm hk]
      · simp

lemma rational (r : ℚ) (hr : IsIntegral ℤ (r : ℂ)) : ∃ m : ℤ, (m : ℚ) = r := by
  have hi : IsIntegral ℤ r := (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa using hr)
  obtain ⟨p,hp,he⟩ := hi
  have hd := den_dvd_of_is_root (p := p) (r := r) he
  rw [hp.leadingCoeff] at hd
  exact IsFractionRing.isInteger_of_isUnit_den (isUnit_of_dvd_one hd)

/-- grp.chars.integers.proof. Integer spectra, tensor constructions and denominators. -/
theorem integers :
    (∀ a, IsIntegral ℤ a ↔ IntegerEigen a) ∧
    (∀ a b : ℂ, IsIntegral ℤ a → IsIntegral ℤ b → IsIntegral ℤ (a*b) ∧ IsIntegral ℤ (a+b)) ∧
    (∀ r : ℚ, IsIntegral ℤ (r : ℂ) → ∃ m : ℤ, (m : ℚ) = r) := by
  refine ⟨fun a => ⟨companion a, ?_⟩,fun _ _ => closure,rational⟩
  rintro ⟨_,M,v,hv,h⟩
  exact integralEigen M v a hv h
