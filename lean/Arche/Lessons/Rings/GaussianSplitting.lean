import Mathlib
import Arche.Lessons.Rings.QuadraticNorm
namespace Arche.Gauss
open Zsqrtd
abbrev G := GaussianInt
def N (z : G) := z.norm.natAbs
def Squares (p : ℕ) := ∃ x y : ℕ, x^2 + y^2 = p

theorem normFormula (z : G) : N z = z.re.natAbs^2 + z.im.natAbs^2 := by
  simpa [N,sq] using GaussianInt.natAbs_norm_eq z

theorem normMul (x y : G) : N (x*y) = N x * N y := by simp [N,norm_mul,Int.natAbs_mul]
theorem unit {z : G} : N z = 1 ↔ IsUnit z := norm_eq_one_iff
theorem normCast (p : ℕ) : N (p:G) = p^2 := by simp [N,norm_natCast,sq,Int.natAbs_mul]
theorem conjugate (z : G) : (N z : G) = z * star z := by
  rw [← norm_eq_mul_conj]
  exact GaussianInt.natCast_natAbs_norm z

theorem normPrime {z : G} (h : (N z).Prime) : Prime z := by
  let _ : UniqueFactorizationMonoid G := Arche.QuadraticNorm.unique
  apply Irreducible.prime
  refine ⟨fun u => h.ne_one (unit.mpr u),?_⟩
  intro a b e
  rw [e,normMul] at h
  exact (Nat.prime_iff.mp h).irreducible.isUnit_or_isUnit rfl |>.imp
    (fun u => unit.mp (Nat.isUnit_iff.mp u)) (fun u => unit.mp (Nat.isUnit_iff.mp u))

theorem split {p : ℕ} (hp : p.Prime) : Prime (p:G) ↔ ¬ Squares p := by
  constructor
  · rintro h ⟨x,y,e⟩
    let z : G := ⟨x,y⟩
    have hz : N z = p := by simpa [normFormula,z] using e
    have eq := conjugate z
    rw [hz] at eq
    have hs : N (star z) = p := by simpa [normFormula,z] using e
    exact (h.irreducible.isUnit_or_isUnit eq).elim (fun u => hp.ne_one (hz.symm.trans (unit.mpr u)))
      (fun u => hp.ne_one (hs.symm.trans (unit.mpr u)))
  · intro hn
    by_contra n
    have nu : ¬ IsUnit (p:G) := fun u => hp.ne_one
      (Nat.eq_one_of_mul_eq_one_left (by simpa [normCast,sq] using unit.mpr u : p*p=1))
    let _ : UniqueFactorizationMonoid G := Arche.QuadraticNorm.unique
    have bad : ¬ Irreducible (p:G) := mt Irreducible.prime n
    obtain ⟨a,b,e,ua,ub⟩ : ∃ a b : G, (p:G) = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      simpa [irreducible_iff,nu,not_forall,not_or] using bad
    have eq : N a * N b = p^2 := by rw [← normMul,← e,normCast]
    have ha := ((hp.mul_eq_prime_sq_iff (mt unit.mp ua) (mt unit.mp ub)).mp eq).1
    exact hn ⟨_,_,(normFormula a).symm.trans ha⟩

theorem squareMod (x : ℕ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> decide

theorem half {p : ℕ} (hp : p.Prime) (e : p%4=1) :
    let m := ((p-1)/2).factorial
    p ∣ m^2+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have parity : Even ((p-1)/2) := Nat.even_iff.mpr (by omega)
  have pair := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq odd
  rw [parity.neg_one_pow,one_mul] at pair
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,← pair,ZMod.wilsons_lemma,neg_add_cancel]

theorem rootSplit {p m : ℕ} (hp : p.Prime) (h : p ∣ m^2+1) : ¬ Prime (p:G) := by
  let z : G := ⟨m,1⟩
  have hz : N z = m^2+1 := by simp [normFormula,z]
  have d : (p:G) ∣ z * star z := by rw [← conjugate,hz]; exact map_dvd (Nat.castRingHom G) h
  intro prime
  have no (x : G) (hx : x.im.natAbs = 1) (dvd : (p:G) ∣ x) : False := by
    obtain ⟨w,rfl⟩ := dvd
    have hm : p ∣ ( (p:G) * w).im.natAbs := by
      simp [Zsqrtd.im_mul,Int.natAbs_mul]
    rw [hx] at hm
    exact hp.not_dvd_one hm
  exact (prime.dvd_or_dvd d).elim (no z rfl) (no (star z) rfl)

theorem oddSquares {p : ℕ} (hp : p.Prime) (ho : p%2=1) : Squares p ↔ p%4=1 := by
  constructor
  · rintro ⟨a,b,rfl⟩
    have ha := squareMod a
    have hb := squareMod b
    omega
  · intro h
    exact by_contra fun n => rootSplit hp (half hp h) ((split hp).mpr n)

theorem integer {p : ℕ} (hp : p.Prime) : Prime (p:G) ↔ p%4=3 := by
  rw [split hp]
  rcases hp.eq_two_or_odd with rfl|o
  · have s : Squares 2 := ⟨1,1,rfl⟩
    simp [s]
  rw [oddSquares hp o]
  omega

theorem alternatives {p : ℕ} (hp : p.Prime) :
    Prime (p:G) ∨ ∃ z : G, Prime z ∧ N z = p ∧ (p:G) = z * star z := by
  by_cases h : Prime (p:G)
  · exact Or.inl h
  have nz : (p:G) ≠ 0 := by exact_mod_cast hp.ne_zero
  have nu : ¬ IsUnit (p:G) := fun u => hp.ne_one
    (Nat.eq_one_of_mul_eq_one_left (by simpa [normCast,sq] using unit.mpr u : p*p=1))
  let _ : UniqueFactorizationMonoid G := Arche.QuadraticNorm.unique
  obtain ⟨z,irr,b,e⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
  have nb : ¬ IsUnit b := by
    intro u
    apply h
    rw [e]
    exact (associated_mul_unit_right z b u).prime irr.prime
  have eq : N z * N b = p^2 := by rw [← normMul,← e,normCast]
  have hz := ((hp.mul_eq_prime_sq_iff (mt unit.mp irr.not_isUnit) (mt unit.mp nb)).mp eq).1
  exact Or.inr ⟨z,irr.prime,hz,by rw [← conjugate,hz]⟩

end Arche.Gauss
