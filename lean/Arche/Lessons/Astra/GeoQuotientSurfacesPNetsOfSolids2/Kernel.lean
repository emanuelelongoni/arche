import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Kernel

abbrev Form := MvPolynomial (Fin 2) ℂ
def sub (b c : Form) : Form →ₐ[ℂ] Form := MvPolynomial.aeval ![b,c]

/-- Three indeterminates, with A as the outer polynomial variable and
B,C as the two variables in the coefficients. -/
def eval (a b c : Form) : Polynomial Form →+* Form :=
  Polynomial.eval₂RingHom (sub b c).toRingHom a

def relation (T : Form) : Polynomial Form := Polynomial.X^2 + Polynomial.C T

open MvPolynomial

def tD (n : ℕ) : Form := X 0 ^ 2 * X 1 + X 1 ^ (n+1)
def tE6 : Form := X 0 ^ 3 + X 1 ^ 4
def tE7 : Form := X 0 ^ 3 + X 0 * X 1 ^ 3
def tE8 : Form := X 0 ^ 3 + X 1 ^ 5

def Obstruction (T : Form) : Prop := ∀ p q : Form, q ≠ 0 → p^2 ≠ -(T * q^2)

/-- Odd B-degree rules out a rational square. -/
lemma cubic {T : Form} (h : T.degreeOf 0 = 3) : Obstruction T := by
  intro p q hq e
  have hT : T ≠ 0 := fun hz => by simp [hz] at h
  have hp : p ≠ 0 := by
    intro hz
    simp [hz,hT,hq] at e
  have eq := congrArg (degreeOf 0) e
  rw [degreeOf_pow_eq _ _ _ hp,degreeOf_neg,degreeOf_mul_eq hT (pow_ne_zero _ hq),
    degreeOf_pow_eq _ _ _ hq,h] at eq
  omega

/-- In the dihedral case the order at C is exactly one. -/
lemma dihedral (n : ℕ) (hn : 2 ≤ n) : Obstruction (tD n) := by
  let z : Form := X 1
  let w : Form := X 0 ^ 2 + X 1 ^ n
  have hz : Prime z := prime_X
  have hw : ¬ z ∣ w := by
    intro h
    have h1 : z ∣ (X 1 : Form) ^ n := dvd_pow_self _ (by omega)
    have h2 : z ∣ (X 0 : Form) ^ 2 := (dvd_add_left h1).mp h
    have h3 : (X 1 : Form) ∣ X 0 := hz.dvd_of_dvd_pow h2
    exact (by decide : (1 : Fin 2) ≠ 0) (X_dvd_X.mp h3)
  have nw : w ≠ 0 := fun e => hw (e ▸ dvd_zero _)
  have nt : z*w ≠ 0 := mul_ne_zero hz.ne_zero nw
  have ht : tD n = z*w := by unfold tD z w; ring
  intro p q hq e
  rw [ht] at e
  have eq := congrArg (multiplicity z) e
  rw [multiplicity_pow hz, multiplicity_neg,
    multiplicity_mul hz (hz.finiteMultiplicity_iff_ne_zero.mpr (mul_ne_zero nt (pow_ne_zero _ hq))),
    multiplicity_mul hz (hz.finiteMultiplicity_iff_ne_zero.mpr nt),
    hz.irreducible.multiplicity_self,multiplicity_eq_zero_of_not_dvd hw,
    multiplicity_pow hz] at eq
  omega

variable {a b c T : Form}

@[simp] lemma eval_C (a b c p : Form) : eval a b c (Polynomial.C p) = sub b c p :=
  Polynomial.eval₂_C _ _

@[simp] lemma eval_X (a b c : Form) : eval a b c Polynomial.X = a :=
  Polynomial.eval₂_X _ _

open Polynomial in
lemma quadratic (hi : Function.Injective (sub b c)) (he : a^2 + sub b c T = 0)
    (ho : Obstruction T) (P : Polynomial Form) :
    Kernel.eval a b c P = 0 ↔ relation T ∣ P := by
  have hr : Kernel.eval a b c (relation T) = 0 := by simp [relation,he]
  constructor
  · intro h
    have hm : (relation T).Monic := monic_X_pow_add_C T (by decide)
    have hd : (relation T).natDegree = 2 := natDegree_X_pow_add_C
    have hn : relation T ≠ 1 := fun e => by simp [e] at hd
    have hdeg := natDegree_modByMonic_lt P hm hn
    rw [hd] at hdeg
    obtain ⟨q,p,hrem⟩ := exists_eq_X_add_C_of_natDegree_le_one (show (P %ₘ relation T).natDegree ≤ 1 by omega)
    have h0 := congrArg (Kernel.eval a b c) (modByMonic_add_div P (relation T))
    rw [hrem,map_add,map_mul,hr,zero_mul,add_zero,h,map_add,map_mul,Kernel.eval_C,
      Kernel.eval_X,Kernel.eval_C] at h0
    have hq : q = 0 := by
      by_contra nq
      apply ho p q nq
      apply hi
      rw [map_pow,map_neg,map_mul,map_pow,eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0 :
        sub b c p + sub b c q * a = 0)]
      linear_combination (sub b c q)^2 * he
    rw [hq,map_zero,zero_mul,zero_add] at h0
    have hp := hi (h0.trans (map_zero _).symm)
    rw [← modByMonic_eq_zero_iff_dvd hm,hrem,hq,hp]
    simp
  · rintro ⟨q,rfl⟩
    rw [map_mul,hr,zero_mul]


theorem d (n : ℕ) (hn : 2 ≤ n) (hi : Function.Injective (sub b c))
    (he : a^2 + b^2*c + c^(n+1) = 0) (P : Polynomial Form) :
    eval a b c P = 0 ↔ relation (tD n) ∣ P := by
  apply quadratic hi _ (dihedral n hn)
  simpa [sub,tD,add_assoc] using he

theorem e6 (hi : Function.Injective (sub b c))
    (he : a^2 + b^3 + c^4 = 0) (P : Polynomial Form) :
    eval a b c P = 0 ↔ relation tE6 ∣ P := by
  apply quadratic hi _ (cubic _)
  · simpa [sub,tE6,add_assoc] using he
  · unfold tE6
    rw [degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
    rw [degreeOf_X_pow_of_ne _ (by decide : (0:Fin 2) ≠ 1), degreeOf_X_self_pow]
    decide

theorem e7 (hi : Function.Injective (sub b c))
    (he : a^2 + b^3 + b*c^3 = 0) (P : Polynomial Form) :
    eval a b c P = 0 ↔ relation tE7 ∣ P := by
  apply quadratic hi _ (cubic _)
  · simpa [sub,tE7,add_assoc] using he
  · unfold tE7
    rw [degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
    rw [degreeOf_mul_eq (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _)),
      degreeOf_X_self,degreeOf_X_pow_of_ne _ (by decide : (0:Fin 2) ≠ 1), degreeOf_X_self_pow]
    decide

theorem e8 (hi : Function.Injective (sub b c))
    (he : a^2 + b^3 + c^5 = 0) (P : Polynomial Form) :
    eval a b c P = 0 ↔ relation tE8 ∣ P := by
  apply quadratic hi _ (cubic _)
  · simpa [sub,tE8,add_assoc] using he
  · unfold tE8
    rw [degreeOf_add_eq_of_degreeOf_lt,degreeOf_X_self_pow]
    rw [degreeOf_X_pow_of_ne _ (by decide : (0:Fin 2) ≠ 1), degreeOf_X_self_pow]
    decide

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Kernel

