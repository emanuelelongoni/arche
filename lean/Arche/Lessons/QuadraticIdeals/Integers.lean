import Mathlib
noncomputable section
namespace Arche.Lessons.QuadraticIdeals.Integers
open Polynomial QuadraticAlgebra
abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d:ℚ) 0
def criterion (d : ℤ) (x y : ℚ) :=
  ∃ u n : ℤ, 2*x = u ∧ x^2-d*y^2 = n

lemma traceNorm (d : ℤ) (x y : ℚ) :
    IsIntegral ℤ (⟨x,y⟩ : K d) ↔ criterion d x y := by
  let z : K d := ⟨x,y⟩
  let f := algebraMap ℚ (K d)
  have tr : f (2*x) = z + star z := by
    apply QuadraticAlgebra.ext <;> simp [f,z]; ring
  have nm : f (x^2-d*y^2) = z * star z := by
    apply QuadraticAlgebra.ext <;> simp [f,z,sq] <;> ring
  constructor
  · intro h
    have hc : IsIntegral ℤ (star z) := IsIntegral.map (A := ℚ) starAlgEquiv h
    have aux (q : ℚ) (a : IsIntegral ℤ (f q)) : ∃ t : ℤ, q = t := by
      obtain ⟨t,e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
        (isIntegral_algebraMap_iff.mp a)
      exact ⟨t,by simpa using e.symm⟩
    obtain ⟨u,hu⟩ := aux (2*x) (tr.symm ▸ h.add hc)
    obtain ⟨n,hn⟩ := aux (x^2-d*y^2) (nm.symm ▸ h.mul hc)
    exact ⟨u,n,hu,hn⟩
  · rintro ⟨u,n,hu,hn⟩
    rw [hu,map_intCast] at tr
    rw [hn,map_intCast] at nm
    refine ⟨X^2-(C u*X-C n),monic_X_pow_sub ((degree_sub_le _ _).trans_lt
      (max_lt (degree_C_mul_X_le _ |>.trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))),?_⟩
    change aeval z _ = _
    simp only [map_sub,map_pow,aeval_X,map_mul,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,tr,nm]
    ring

lemma denominator (d : ℤ) (hd : d ≠ 0) (sf : Squarefree d) (v : ℚ)
    (k : ℤ) (e : d*v^2 = (k:ℚ)) : ∃ t : ℤ, v = t := by
  have eq : Rat.divInt k d = v^2 := by
    rw [Rat.divInt_eq_div,div_eq_iff (by exact_mod_cast hd),mul_comm,e]
  have dvd := Rat.den_dvd k d
  rw [eq,Rat.den_pow,Nat.cast_pow,sq] at dvd
  have unit := Int.isUnit_iff.mp (sf _ dvd)
  exact ⟨v.num,((Rat.den_eq_one_iff v).mp (by omega)).symm⟩

lemma parity (d u v n : ℤ) (sf : Squarefree d) (e : u^2-d*v^2 = 4*n) :
    if d%4 = 1 then (u-v)%2 = 0 else u%2 = 0 ∧ v%2 = 0 := by
  have nz : d%4 ≠ 0 := by
    intro h
    have := Int.isUnit_iff.mp (sf 2 (Int.dvd_of_emod_eq_zero h))
    omega
  have h : u^2%4 = (d*v^2)%4 := by omega
  have aux (a : ℤ) : a^2%4 = a%2 := by
    rw [sq,Int.mul_emod]
    have cases : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
    rcases cases with r|r|r|r <;> rw [r] <;> norm_num <;> omega
  rw [aux,Int.mul_emod,aux] at h
  have cases : d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 := by omega
  rcases cases with r|r|r <;> rw [r] at h <;> split <;> omega

def basis (d : ℤ) (x y : ℚ) :=
  if d%4 = 1 then ∃ a b : ℤ, x = a + (b:ℚ)/2 ∧ y = (b:ℚ)/2
  else ∃ a b : ℤ, x = a ∧ y = b

-- The coordinates of (D + √D)/2 in the basis 1, √d.
def omegaBasis (d : ℤ) (x y : ℚ) :=
  let D := if d%4 = 1 then d else 4*d
  let k : ℚ := if d%4 = 1 then 1 else 2
  ∃ a b : ℤ, x = a+(b:ℚ)*D/2 ∧ y = b*k/2

lemma shift (d : ℤ) (x y : ℚ) : basis d x y ↔ omegaBasis d x y := by
  unfold basis omegaBasis
  by_cases h : d%4 = 1
  · simp only [h,↓reduceIte,mul_one]
    have e : (d:ℚ) = 2*↑(d/2)+1 := by exact_mod_cast (show d = 2*(d/2)+1 by omega)
    constructor
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨a-b*(d/2),b,by push_cast; rw [e]; ring,rfl⟩
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨a+b*(d/2),b,by push_cast; rw [e]; ring,rfl⟩
  · simp only [h,↓reduceIte]
    constructor
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨a-2*b*d,b,by push_cast; ring,by ring⟩
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨a+2*b*d,b,by push_cast; ring,by ring⟩

/-- nt.ideals.integers.proof, in the alternative bases of the statement. -/
theorem integers (d : ℤ) (hd : d ≠ 0) (sf : Squarefree d) (x y : ℚ) :
    (IsIntegral ℤ (⟨x,y⟩ : K d) ↔ criterion d x y) ∧ (criterion d x y ↔ basis d x y) ∧ (basis d x y ↔ omegaBasis d x y) := by
  refine ⟨traceNorm d x y,?_,shift d x y⟩
  unfold basis
  constructor
  · rintro ⟨u,n,hx,hn⟩
    obtain ⟨v,hy⟩ := denominator d hd sf (2*y) (u^2-4*n) (by
      push_cast; rw [← hx,← hn]; ring)
    have e : u^2-d*v^2 = 4*n := by
      apply_fun (Int.cast : ℤ → ℚ) using Int.cast_injective
      push_cast; rw [← hx,← hy,← hn]; ring
    have p := parity d u v n sf e
    split at p <;> rename_i h
    · rw [ite_eq_left h]
      have q : (u:ℚ)-v = 2*↑((u-v)/2) := by exact_mod_cast (show u-v = 2*((u-v)/2) by omega)
      exact ⟨(u-v)/2,v,by linarith,by linarith⟩
    · rw [ite_eq_right h]
      have q : (u:ℚ) = 2*↑(u/2) := by exact_mod_cast (show u = 2*(u/2) by omega)
      have r : (v:ℚ) = 2*↑(v/2) := by exact_mod_cast (show v = 2*(v/2) by omega)
      exact ⟨u/2,v/2,by linarith,by linarith⟩
  · split
    · rename_i h
      rintro ⟨a,b,rfl,rfl⟩
      have q : (d:ℚ) = 4*↑(d/4)+1 := by exact_mod_cast (show d = 4*(d/4)+1 by omega)
      refine ⟨2*a+b,a^2+a*b-(d/4)*b^2,?_,?_⟩ <;> push_cast <;> first | ring1 | rw [q]; ring
    · rintro ⟨a,b,rfl,rfl⟩
      exact ⟨2*a,a^2-d*b^2,by push_cast; rfl,by push_cast; rfl⟩
end Arche.Lessons.QuadraticIdeals.Integers
