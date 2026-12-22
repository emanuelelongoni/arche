import Arche.Lessons.Rings.GaussianQuotients
import Arche.Lessons.Rings.FiniteDichotomy

namespace Arche.Gauss
open Zsqrtd
theorem unitPrime (u z : G) (hu : IsUnit u) : Prime (u*z) ↔ Prime z := by
  have forward : z ∣ u*z := dvd_mul_left _ _
  have reverse : u*z ∣ z := by
    obtain ⟨v,hv⟩ := (hu.dvd : u ∣ (1:G))
    exact ⟨v,by calc
      z = 1*z := (one_mul _).symm
      _ = u*z*v := by rw [hv]; ring⟩
  have test (x : G) : u*z ∣ x ↔ z ∣ x :=
    ⟨fun h => forward.trans h,fun h => reverse.trans h⟩
  constructor
  · intro h
    refine ⟨fun e => h.ne_zero (by rw [e,mul_zero]),
      fun hz => h.not_isUnit (hu.mul hz),?_⟩
    intro a b hab
    exact (h.dvd_or_dvd ((test _).mpr hab)).imp (test _).mp (test _).mp
  · intro h
    refine ⟨mul_ne_zero hu.ne_zero h.ne_zero,
      fun hz => h.not_isUnit (isUnit_of_dvd_one (forward.trans hz.dvd)),?_⟩
    intro a b hab
    exact (h.dvd_or_dvd ((test _).mp hab)).imp (test _).mpr (test _).mpr

theorem castUnit (p : ℕ) : IsUnit (p:G) ↔ p = 1 := by
  rw [← unit,normCast,sq,mul_eq_one]
  simp

theorem castPrime (p : ℕ) : Prime (p:G) ↔ p.Prime ∧ p%4 = 3 := by
  constructor
  · intro h
    have hn : p ≠ 0 := fun e => h.ne_zero (by simp [e])
    have h1 := mt (castUnit p).mpr h.not_isUnit
    have pr : p.Prime := by
      refine Nat.prime_def_lt.mpr ⟨by omega,?_⟩
      rintro m lt ⟨n,e⟩
      have prod : (p:G) = m*n := by rw [e,Nat.cast_mul]
      rcases h.irreducible.isUnit_or_isUnit prod with u|u
      · exact (castUnit m).mp u
      rw [(castUnit n).mp u,mul_one] at e
      omega
    exact ⟨pr,(integer pr).mp h⟩
  · rintro ⟨pr,h⟩
    exact (integer pr).mpr h

def Axis (z : G) := z.re = 0 ∨ z.im = 0
theorem onAxis (n : ℕ) (z : G) : Associated (n:G) z ↔
    z = ⟨n,0⟩ ∨ z = ⟨-(n:ℤ),0⟩ ∨ z = ⟨0,n⟩ ∨ z = ⟨0,-(n:ℤ)⟩ := by
  constructor
  · rintro ⟨u,rfl⟩
    rcases (Arche.FiniteDichotomy.gaussianUnits _).mp u.isUnit with e|e|e|e
    · left;rw [e,mul_one,natCast_val]
    · right;left;rw [e];ext <;> simp
    · right;right;left;rw [e];ext <;> simp
    · right;right;right;rw [e];ext <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · rw [← natCast_val]
    · convert associated_mul_unit_right (n:G) (-1) isUnit_one.neg using 1
      ext <;> simp
    · have h := associated_mul_unit_right (n:G) i ((Arche.FiniteDichotomy.gaussianUnits _).mpr (by simp [i]))
      convert h using 1
      ext <;> simp [i]
    · have h := associated_mul_unit_right (n:G) (⟨0,-1⟩:G) ((Arche.FiniteDichotomy.gaussianUnits _).mpr (by simp))
      convert h using 1
      ext <;> simp

theorem axes (z : G) (h : Axis z) : Prime z ↔ ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ Associated (p:G) z := by
  constructor
  · intro hz
    obtain ⟨a,b⟩ := z
    obtain ⟨p,hp⟩ : ∃ p : ℕ, Associated (p:G) (⟨a,b⟩:G) := by
      change a = 0 ∨ b = 0 at h
      rcases h with rfl|rfl
      · exact ⟨b.natAbs,(onAxis _ _).mpr (Or.inr (Or.inr ((Int.natAbs_eq b).imp
          (congrArg (fun x => (⟨0,x⟩:G))) (congrArg (fun x => (⟨0,x⟩:G))))))⟩
      · exact ⟨a.natAbs,(onAxis _ _).mpr (by rcases Int.natAbs_eq a with e|e <;> simp only [Zsqrtd.mk.injEq];all_goals tauto)⟩
    have g := (castPrime p).mp (hp.symm.prime hz)
    exact ⟨p,g.1,g.2,hp⟩
  · rintro ⟨p,pr,e,hp⟩
    exact hp.prime ((integer pr).mpr e)

theorem factorAxis {z : G} (h : Prime z) {m n : ℕ} (hn : n ≠ 1)
    (e : N z = m*n) (hd : z ∣ (m:G)) : Axis z := by
  obtain ⟨b,hb⟩ := hd
  have eq := conjugate z
  rw [e,Nat.cast_mul,hb,mul_assoc] at eq
  have hs : Prime (star z) := (MulEquiv.prime_iff (starRingAut : RingAut G)).mpr h
  have u := (hs.irreducible.isUnit_or_isUnit (mul_left_cancel₀ h.ne_zero eq.symm)).resolve_right
    (mt (castUnit n).mp hn)
  have assoc : Associated (m:G) z := (hb ▸ associated_mul_unit_right z b u).symm
  rcases (onAxis m z).mp assoc with rfl|rfl|rfl|rfl <;> simp [Axis]

theorem offAxis {z : G} (outside : ¬ Axis z) : Prime z ↔ (N z).Prime := by
  refine ⟨fun h => ?_,normPrime⟩
  have nz : N z ≠ 0 := by
    intro e
    exact h.ne_zero (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp e))
  have nu := mt unit.mp h.not_isUnit
  refine Nat.prime_def_lt'.mpr ⟨by omega,?_⟩
  rintro m hm lt ⟨n,e⟩
  have hn : n ≠ 1 := by intro eq; rw [eq,mul_one] at e;omega
  have dvd : z ∣ (m:G)*n := by rw [← Nat.cast_mul,← e,conjugate];exact dvd_mul_right _ _
  rcases h.dvd_or_dvd dvd with d|d
  · exact outside (factorAxis h hn e d)
  exact outside (factorAxis h (by omega) (e.trans (mul_comm _ _)) d)

theorem onePrime {z : G} (h : Prime z) : ∃! p : ℕ, p.Prime ∧ z ∣ (p:G) := by
  have ex : ∃ p : ℕ, p.Prime ∧ z ∣ (p:G) := by
    by_cases a : Axis z
    · obtain ⟨p,hp,_,u⟩ := (axes z a).mp h
      exact ⟨p,hp,u.symm.dvd⟩
    exact ⟨N z,(offAxis a).mp h,by rw [conjugate];exact dvd_mul_right _ _⟩
  obtain ⟨p,hp,d⟩ := ex
  refine ⟨p,⟨hp,d⟩,?_⟩
  rintro q ⟨hq,k⟩
  by_contra ne
  have c := ((Nat.coprime_primes hq hp).mpr ne).isCoprime.map (Int.castRingHom G)
  have com : IsCoprime (q:G) (p:G) := by simpa using c
  exact h.not_isUnit (com.isUnit_of_dvd' k d)

theorem diagonals (z : G) : Associated z (star z) ↔
    Axis z ∨ z.im = z.re ∨ z.im = -z.re := by
  obtain ⟨x,y⟩ := z
  constructor
  · rintro ⟨u,h⟩
    rcases (Arche.FiniteDichotomy.gaussianUnits _).mp u.isUnit with e|e|e|e <;>
      rw [e] at h <;> have a := congrArg Zsqrtd.re h <;> have b := congrArg Zsqrtd.im h <;>
      simp [Axis] at a b ⊢ <;> omega
  · intro h
    change (x=0 ∨ y=0) ∨ y=x ∨ y= -x at h
    have mul (w : G) (hw : IsUnit w) (e : (⟨x,y⟩:G)*w = star (⟨x,y⟩:G)) :
        Associated (⟨x,y⟩:G) (star (⟨x,y⟩:G)) :=
      ⟨hw.unit,by rw [hw.unit_spec,e]⟩
    rcases h with (h|h)|h|h
    · apply mul (-1) isUnit_one.neg;ext <;> simp [h]
    · apply mul 1 isUnit_one;ext <;> simp [h]
    · apply mul ⟨0,-1⟩ ((Arche.FiniteDichotomy.gaussianUnits _).mpr (by simp))
      ext <;> simp [h]
    · apply mul ⟨0,1⟩ ((Arche.FiniteDichotomy.gaussianUnits _).mpr (by simp))
      ext <;> simp [h]

theorem selfConjugate {z : G} (h : Prime z) : Associated z (star z) ↔
    (∃ p : ℕ, p.Prime ∧ p%4=3 ∧ Associated (p:G) z) ∨
    (z.re.natAbs = 1 ∧ z.im.natAbs = 1) := by
  rw [diagonals]
  constructor
  · intro d
    by_cases a : Axis z
    · exact Or.inl ((axes z a).mp h)
    have p := (offAxis a).mp h
    rw [normFormula] at p
    have e : z.im.natAbs = z.re.natAbs := by
      rcases d.resolve_left a with e|e <;> simp [e]
    rw [e,← two_mul] at p
    have b := (Nat.prime_iff.mp p).irreducible.isUnit_or_isUnit rfl
    simp [sq,mul_eq_one] at b
    exact Or.inr ⟨b,e.trans b⟩
  · rintro (⟨p,_,_,hp⟩|⟨a,b⟩)
    · left
      rcases (onAxis p z).mp hp with rfl|rfl|rfl|rfl <;> simp [Axis]
    right
    rw [Int.natAbs_eq_iff] at a b
    omega

theorem thirty :
    (30:G) = 3 * (1+i) * (1-i) * (2+i) * (2-i) ∧
    i*(1-i) = 1+i ∧
    (30:G) = -i * 3 * (1+i)^2 * (2+i) * (2-i) ∧
    IsUnit (-i) ∧ Prime (3:G) ∧ Prime (1+i) ∧ Prime (1-i) ∧ Prime (2+i) ∧ Prime (2-i) := by
  refine ⟨by rfl,by rfl,by rfl,unit.mp (by rfl),(integer (by decide : Nat.Prime 3)).mpr rfl,normPrime ?_,normPrime ?_,
    normPrime ?_,normPrime ?_⟩
  · exact (by decide : Nat.Prime 2)
  · exact (by decide : Nat.Prime 2)
  · exact (by decide : Nat.Prime 5)
  · exact (by decide : Nat.Prime 5)

theorem namedAxes (z : G) (hz : Axis z) : Prime z ↔ ∃ p : ℕ, p.Prime ∧ p%4=3 ∧
    (z = ⟨p,0⟩ ∨ z = ⟨-(p:ℤ),0⟩ ∨ z = ⟨0,p⟩ ∨ z = ⟨0,-(p:ℤ)⟩) := by
  simp only [axes z hz,onAxis]

theorem signed {p : ℕ} : Squares p ↔ ∃ x y : ℤ, x^2+y^2=(p:ℤ) := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,by exact_mod_cast h⟩
  · rintro ⟨x,y,h⟩
    refine ⟨x.natAbs,y.natAbs,?_⟩
    apply Int.ofNat_injective
    simpa [sq_abs] using h

theorem two : Squares 2 ∧ ¬ Prime (2:G) ∧ (2:ℕ)%4 ≠ 3 ∧
    ¬ Irreducible (quad (ZMod 2)) ∧ (1:ZMod 2)^2+1 = 0 := by
  have n : ¬ Prime ((2:ℕ):G) := mt (integer Nat.prime_two).mp (by decide)
  exact ⟨⟨1,1,rfl⟩,by simpa using n,by decide,mt (criterion Nat.prime_two).mpr n,by decide⟩

theorem signs : Prime (-3:G) ∧ ¬ Prime (-5:G) ∧ (-5:ℤ)%4=3 := by
  have a := (castPrime 3).mpr (by decide)
  have b := mt (castPrime 5).mp (by decide)
  simpa using (show Prime (-((3:ℕ):G)) ∧ ¬ Prime (-((5:ℕ):G)) ∧ (-5:ℤ)%4=3 from
    ⟨by simpa using (associated_mul_unit_right ((3:ℕ):G) (-1) isUnit_one.neg).prime a,
      fun h => b ((associated_mul_unit_right ((5:ℕ):G) (-1) isUnit_one.neg).symm.prime (by simpa using h)),by decide⟩)

theorem signedSplit {p : ℕ} (h : p.Prime) :
    Prime (p:G) ↔ ¬ ∃ x y : ℤ, x^2 + y^2 = (p:ℤ) := by
  rw [← signed,split h]

theorem fermat {p : ℕ} (hp : p.Prime) (ho : p%2 = 1) :
    ( (∃ x y : ℤ, x^2+y^2=(p:ℤ)) ↔ p%4 = 1) ∧
    (p%4=1 → p ∣ ((p-1)/2).factorial^2 + 1) := by
  rw [← signed]
  exact ⟨oddSquares hp ho,half hp⟩

theorem test {p : ℕ} (hp : p.Prime) :
    (Prime (p:G) ↔ Irreducible (quad (ZMod p))) ∧
    (Prime (p:G) ↔ ∀ a : ZMod p, a^2+1 ≠ 0) :=
  ⟨criterion hp,noRoot hp⟩

theorem kernelChain (p : ℕ) :
    Function.Surjective ev ∧ RingHom.ker ev = Ideal.span {quad ℤ} ∧
    Nonempty ((Polynomial ℤ ⧸ principal (quad ℤ)) ≃+* G) ∧
    RingHom.ker ((Ideal.Quotient.mk (principal (p:G))).comp ev) = joint p ∧
    RingHom.ker ((Ideal.Quotient.mk (principal (quad (ZMod p)))).comp (red p)) = joint p ∧
    Nonempty ((Polynomial ℤ ⧸ joint p) ≃+* (G ⧸ principal (p:G))) ∧
    Nonempty ((Polynomial ℤ ⧸ joint p) ≃+* (Polynomial (ZMod p) ⧸ principal (quad (ZMod p)))) :=
  ⟨onto,kernel,⟨(Ideal.quotEquivOfEq kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective onto)⟩,quotients p⟩
theorem reductionExercise {p : ℕ} (hp : p.Prime) :
    (Function.Surjective ev ∧ RingHom.ker ev = Ideal.span {quad ℤ} ∧
    Nonempty ((Polynomial ℤ ⧸ principal (quad ℤ)) ≃+* G) ∧
    RingHom.ker ((Ideal.Quotient.mk (principal (p:G))).comp ev) = joint p ∧
    RingHom.ker ((Ideal.Quotient.mk (principal (quad (ZMod p)))).comp (red p)) = joint p ∧
    Nonempty ((Polynomial ℤ ⧸ joint p) ≃+* (G ⧸ principal (p:G))) ∧
    Nonempty ((Polynomial ℤ ⧸ joint p) ≃+* (Polynomial (ZMod p) ⧸ principal (quad (ZMod p))))) ∧
    ((Prime (p:G) ↔ Irreducible (quad (ZMod p))) ∧
    (Prime (p:G) ↔ ∀ a : ZMod p, a^2+1 ≠ 0)) :=
  ⟨kernelChain p, test hp⟩

theorem signedExamples :
    (-3:ℤ).natAbs.Prime ∧ (-5:ℤ).natAbs.Prime ∧ (-3:ℤ)%4=1 ∧
    (-5:G) = (-2-i)*(2-i) ∧ N (-2-i) = 5 ∧ N (2-i) = 5 ∧
    Prime (-3:G) ∧ ¬ Prime (-5:G) ∧ (-5:ℤ)%4=3 :=
  ⟨by decide, by decide, by decide, by rfl, by rfl, by rfl, signs⟩
end Arche.Gauss
