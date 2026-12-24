import Arche.Lessons.Rings.GaussianSplitting
import Arche.Lessons.Rings.PrincipalTests
import Arche.Lessons.Rings.MaximalIdeals
namespace Arche.Gauss
open Polynomial
noncomputable section

def i : G := ⟨0,1⟩
def ev := eval₂RingHom (Int.castRingHom G) i
def quad (A : Type*) [CommRing A] : A[X] := X^2+1
theorem deg (A : Type*) [CommRing A] [Nontrivial A] : (quad A).natDegree = 2 := by
  simp [quad]
theorem quadTest {K : Type*} [Field K] (f : K[X]) (h : f.natDegree = 2) :
    Irreducible f ↔ ∀ x, f.eval x ≠ 0 := by
  have n : f ≠ 0 := fun t => by simp [t] at h
  have unitDegree (g : K[X]) (ng : g ≠ 0) : IsUnit g ↔ g.natDegree = 0 := by
    simp [Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree ng]
  constructor
  · intro irr x root
    obtain ⟨g,eg⟩ := dvd_iff_isRoot.mpr (show IsRoot f x from root)
    have ng : g ≠ 0 := by rintro rfl; simp [eg] at n
    have dg : g.natDegree = 1 := by
      rw [eg,natDegree_mul (X_sub_C_ne_zero x) ng,natDegree_X_sub_C] at h
      omega
    have ug := (irr.isUnit_or_isUnit eg).resolve_left (not_isUnit_X_sub_C x)
    exact (by omega : g.natDegree ≠ 0) ((unitDegree g ng).mp ug)
  · intro noRoot
    refine ⟨fun u => by have := (unitDegree f n).mp u; omega,?_⟩
    intro g k prod
    by_contra bad
    have ng : g ≠ 0 := by rintro rfl; simp [prod] at n
    have nk : k ≠ 0 := by rintro rfl; simp [prod] at n
    have pg := mt (unitDegree g ng).mpr (not_or.mp bad).1
    have pk := mt (unitDegree k nk).mpr (not_or.mp bad).2
    have sum := h
    rw [prod,natDegree_mul ng nk] at sum
    have linear : g.natDegree = 1 ∧ k.natDegree = 1 := by omega
    have repr : g = C (g.coeff 0) + C (g.coeff 1) * X := by
      simpa [Finset.sum_range_succ] using
        g.as_sum_range_C_mul_X_pow' (show g.natDegree < 2 by omega)
    have lead : g.coeff 1 ≠ 0 := by rw [← linear.1]; exact mt leadingCoeff_eq_zero.mp ng
    let x := -(g.coeff 0) / g.coeff 1
    have root : g.eval x = 0 := by
      calc
        _ = g.coeff 0 + g.coeff 1 * x := by
          exact (congrArg (eval x) repr).trans (by simp)
        _ = 0 := by rw [show x = -(g.coeff 0) / g.coeff 1 from rfl, mul_div_cancel₀ _ lead, add_neg_cancel]
    apply noRoot x
    rw [prod,eval_mul,root,zero_mul]

theorem coords (a b : ℤ) : ev (C a+C b*X) = ⟨a,b⟩ := by
  simp only [ev,map_add,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X,Int.coe_castRingHom]
  ext <;> simp [i]
theorem onto : Function.Surjective ev := by
  rintro ⟨a,b⟩
  exact ⟨_,coords a b⟩

theorem kernel : RingHom.ker ev = Ideal.span {quad ℤ} := by
  have hq : ev (quad ℤ) = 0 := by
    simp only [ev,quad,map_add,map_pow,map_one,coe_eval₂RingHom,eval₂_X]
    rfl
  ext f
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro hf
    let r := f %ₘ quad ℤ
    have eq : r + quad ℤ * (f /ₘ quad ℤ) = f := modByMonic_add_div _ _
    have er := congrArg ev eq
    rw [map_add,map_mul,hq,zero_mul,add_zero,hf] at er
    have lt : r.natDegree < 2 := by
      by_cases n : r = 0
      · simp [n]
      have h : (quad ℤ).Monic := by simpa [quad] using (monic_X_pow_add_C (R:=ℤ) (1:ℤ) (by decide : (2:ℕ) ≠ 0))
      have l := degree_modByMonic_lt f h
      change r.degree < _ at l
      rw [degree_eq_natDegree n,degree_eq_natDegree h.ne_zero,deg] at l
      exact WithBot.coe_lt_coe.mp l
    have repr : r = C (r.coeff 0)+C (r.coeff 1)*X := by
      simpa [Finset.sum_range_succ] using r.as_sum_range_C_mul_X_pow' lt
    rw [repr,coords] at er
    have a : r.coeff 0 = 0 := congrArg Zsqrtd.re er
    have b : r.coeff 1 = 0 := congrArg Zsqrtd.im er
    have hr : r = 0 := by simpa [a,b] using repr
    rw [hr,zero_add] at eq
    exact ⟨_,eq.symm⟩
  · rintro ⟨g,rfl⟩
    rw [map_mul,hq,zero_mul]

def joint (p : ℕ) := Ideal.span ({quad ℤ} : Set ℤ[X]) ⊔ Ideal.span ({(p:ℤ[X])} : Set ℤ[X])
def principal {A : Type*} [CommRing A] (a : A) := Ideal.span ({a} : Set A)
def red (p : ℕ) := mapRingHom (Int.castRingHom (ZMod p))

theorem pull {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (a : A) :
    RingHom.ker ((Ideal.Quotient.mk (principal (f a))).comp f) =
      principal a ⊔ RingHom.ker f := by
  ext x
  rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,
    principal,Ideal.mem_span_singleton,Submodule.mem_sup]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨y,rfl⟩ := hf b
    refine ⟨a*y,Ideal.mem_span_singleton.mpr (dvd_mul_right a y),x-a*y,?_,by ring⟩
    rw [RingHom.mem_ker,map_sub,map_mul,hb,sub_self]
  · rintro ⟨z,hz,w,hw,rfl⟩
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_add,map_mul,RingHom.mem_ker.mp hw,add_zero]
    exact dvd_mul_right _ _

theorem quotients (p : ℕ) :
    RingHom.ker ((Ideal.Quotient.mk (principal (p:G))).comp ev) = joint p ∧
    RingHom.ker ((Ideal.Quotient.mk (principal (quad (ZMod p)))).comp (red p)) = joint p ∧
    Nonempty ((ℤ[X] ⧸ joint p) ≃+* (G ⧸ principal (p:G))) ∧
    Nonempty ((ℤ[X] ⧸ joint p) ≃+* ((ZMod p)[X] ⧸ principal (quad (ZMod p)))) := by
  have e := pull ev onto (p:ℤ[X])
  rw [map_natCast,kernel,sup_comm] at e
  have s : Function.Surjective (red p) := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  have h := pull (red p) s (quad ℤ)
  have k : RingHom.ker (red p) = principal (p:ℤ[X]) := by
    rw [red,ker_mapRingHom,ZMod.ker_intCastRingHom,Ideal.map_span,Set.image_singleton,map_natCast]
    rfl
  have w : red p (quad ℤ) = quad (ZMod p) := by simp [red,quad]
  rw [w,k] at h
  exact ⟨e,h,⟨(Ideal.quotEquivOfEq e.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp onto))⟩,
    ⟨(Ideal.quotEquivOfEq h.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp s))⟩⟩

theorem primeField {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    {a : A} (ha : a ≠ 0) : Prime a ↔ IsField (A ⧸ principal a) := by
  rw [Arche.Rings.MaximalIdeals.fieldCriterion]
  exact ⟨fun h => PrincipalIdealRing.isMaximal_of_irreducible h.irreducible,
    fun h => (Arche.PrincipalTests.primeTest a).mpr ⟨mt Ideal.span_singleton_eq_bot.mp ha,h.isPrime⟩⟩

theorem criterion {p : ℕ} (hp : p.Prime) :
    Prime (p:G) ↔ Irreducible (quad (ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let _ : IsPrincipalIdealRing G := Arche.QuadraticNorm.principal
  obtain ⟨_,_,⟨e⟩,⟨h⟩⟩ := quotients p
  let φ := e.symm.trans h
  have hn : quad (ZMod p) ≠ 0 := fun n => by have := deg (ZMod p);simp [n] at this
  rw [primeField (show (p:G) ≠ 0 by exact_mod_cast hp.ne_zero),
    ← Arche.PrincipalTests.pid, primeField hn]
  exact φ.toMulEquiv.isField_congr

theorem noRoot {p : ℕ} (hp : p.Prime) : Prime (p:G) ↔ ∀ a : ZMod p, a^2+1 ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [criterion hp,quadTest _ (deg _)]
  simp [quad]
end
end Arche.Gauss
