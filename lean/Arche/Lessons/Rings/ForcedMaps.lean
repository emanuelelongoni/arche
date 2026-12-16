import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum

/-! Roman III §§3–4. Construct the functions on representatives before
putting ring structures on the maps. No appeal to a universal lift. -/

namespace Arche.ForcedMaps

/-- The three products on the clock, including the opening walk. -/
theorem marks : (2 : ZMod 3) + 2 = 1 ∧ (2 : ZMod 3)*0 = 0 ∧
    (2 : ZMod 3)*1 = 2 ∧ (2 : ZMod 3)*2 = 1 := by decide

/-- Two names for a half, then a different obstruction for a third. -/
theorem clock : (1:ℚ)/2 = 3/6 ∧ (2:ZMod 3)*2 = 1 ∧
    (∀ x : ZMod 3, 2*x = 1 ↔ x = 2) ∧
    (∀ x : ZMod 3, 6*x = 3) ∧
    (∀ x : ZMod 3, 3*x ≠ 1) ∧
    ¬ ∃ H : ℚ →+* ZMod 3, ∀ n : ℤ, H (n : ℚ) = (n : ZMod 3) := by
  have third : ∀ x : ZMod 3, 3*x ≠ 1 := by decide
  refine ⟨by norm_num, marks.2.2.2, by decide, by decide, third, ?_⟩
  rintro ⟨H, agrees⟩
  have three : H 3 = 3 := by simpa only [Int.cast_ofNat] using agrees 3
  apply third (H (1/3))
  rw [← three, ← map_mul, show (3:ℚ)*(1/3) = 1 by norm_num, map_one]

section Quotient

variable {R S : Type*} [Ring R] [Ring S] (I : Ideal R) [I.IsTwoSided] (f : R →+* S)

open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)

theorem lost (g : R ⧸ I →+* S) (h : g.comp (mk I) = f) : I ≤ RingHom.ker f := by
  intro t ht
  rw [RingHom.mem_ker, ← h, RingHom.comp_apply, eq_zero_iff_mem.mpr ht, map_zero]

theorem sameClass (h : I ≤ RingHom.ker f) {r s : R} (e : mk I r = mk I s) :
    f r = f s := by
  have vanish := RingHom.mem_ker.mp (h (Ideal.Quotient.eq.mp e))
  exact sub_eq_zero.mp ((map_sub f r s).symm.trans vanish)

theorem nameClass (h : I ≤ RingHom.ker f) :
    ∃ G : R ⧸ I → S, ∀ r, G (mk I r) = f r := by
  choose rep name using (mk_surjective (I := I))
  exact ⟨fun x => f (rep x), fun r => sameClass I f h (name (mk I r))⟩

theorem classLaws (G : R ⧸ I → S) (e : ∀ r, G (mk I r) = f r) :
    ∃ g : R ⧸ I →+* S, g.comp (mk I) = f := by
  let g : R ⧸ I →+* S :=
    { toFun := G
      map_add' := by
        intro x y
        obtain ⟨r,rfl⟩ := mk_surjective x
        obtain ⟨s,rfl⟩ := mk_surjective y
        rw [← map_add, e, e, e, map_add]
      map_mul' := by
        intro x y
        obtain ⟨r,rfl⟩ := mk_surjective x
        obtain ⟨s,rfl⟩ := mk_surjective y
        rw [← map_mul, e, e, e, map_mul]
      map_one' := by rw [← map_one (mk I), e, map_one]
      map_zero' := by rw [← map_zero (mk I), e, map_zero] }
  exact ⟨g, RingHom.ext e⟩

theorem everyClass (g k : R ⧸ I →+* S) (hg : g.comp (mk I) = f)
    (hk : k.comp (mk I) = f) : k = g := by
  apply RingHom.ext
  intro x
  obtain ⟨r,rfl⟩ := mk_surjective x
  exact RingHom.congr_fun (hk.trans hg.symm) r

theorem descent : (∃! g : R ⧸ I →+* S, g.comp (mk I) = f) ↔ I ≤ RingHom.ker f := by
  constructor
  · rintro ⟨g,hg,-⟩
    exact lost I f g hg
  · intro h
    obtain ⟨G,e⟩ := nameClass I f h
    obtain ⟨g,hg⟩ := classLaws I f G e
    exact ⟨g,hg,fun k => everyClass I f g k hg⟩

theorem byDifference (zero : ∀ x, f x = 0 → x = 0) : Function.Injective f := by
  intro x y h
  apply sub_eq_zero.mp
  apply zero
  rw [map_sub, h, sub_self]

theorem kernelCase : ∃ g : R ⧸ RingHom.ker f →+* S,
    g.comp (mk (RingHom.ker f)) = f ∧
    (∀ x, g x = 0 ↔ x = 0) ∧ Function.Injective g ∧ Set.range g = Set.range f := by
  obtain ⟨g,hg,-⟩ := (descent (RingHom.ker f) f).mpr le_rfl
  have formula (r) : g (mk (RingHom.ker f) r) = f r := RingHom.congr_fun hg r
  have zero (x) : g x = 0 ↔ x = 0 := by
    obtain ⟨r,rfl⟩ := mk_surjective x
    rw [formula, eq_zero_iff_mem, RingHom.mem_ker]
  refine ⟨g, hg, zero, byDifference g (fun x => (zero x).mp), Set.ext ?_⟩
  intro z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨r,rfl⟩ := mk_surjective x
    exact ⟨r, (formula r).symm⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_, formula r⟩

/-- The two tests printed at PDF 75 read the fibre at 1. -/
theorem printedFibre : ∃ g : ℤ ⧸ RingHom.ker (RingHom.id ℤ) →+* ℤ,
    g.comp (mk (RingHom.ker (RingHom.id ℤ))) = RingHom.id ℤ ∧
    g 1 = 1 ∧ g 1 ≠ 0 ∧ g 0 = 0 ∧ g 0 ≠ 1 := by
  obtain ⟨g,hg,-⟩ := kernelCase (RingHom.id ℤ)
  exact ⟨g,hg,map_one g,by rw [map_one]; decide,map_zero g,by rw [map_zero]; decide⟩
end Quotient

section Fractions

variable {D K F : Type*} [CommRing D] [Field K] [Field F]
  [Algebra D K] [IsFractionRing D K] (f : D →+* F)
local notation "j" => algebraMap D K

theorem denominators (H : K →+* F) (e : H.comp j = f) (b : D) (hb : b ≠ 0) : f b ≠ 0 := by
  have inv : f b * H (1 / j b) = 1 := by
    rw [← e, RingHom.comp_apply, ← map_mul,
      mul_div_cancel₀ _ (mt IsFractionRing.to_map_eq_zero_iff.mp hb), map_one]
  intro zero
  rw [zero, zero_mul] at inv
  exact zero_ne_one inv

theorem denominatorTest : (∀ b, b ≠ 0 → f b ≠ 0) ↔ Function.Injective f := by
  constructor
  · intro test
    exact byDifference f (fun b h => Classical.byContradiction fun ne => test b ne h)
  · intro inj b hb e
    exact hb (inj (e.trans (map_zero f).symm))

theorem forced (H : K →+* F) (e : H.comp j = f) (a b : D) (hb : b ≠ 0) :
    H (j a / j b) = f a / f b := by
  apply (eq_div_iff (denominators f H e b hb)).mpr
  rw [mul_comm, ← e, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
      mul_div_cancel₀ _ (mt IsFractionRing.to_map_eq_zero_iff.mp hb)]

/-- Only the two denominators in use need to survive. -/
theorem sameFraction {a b c d : D} (hb : b ≠ 0) (hd : d ≠ 0)
    (u : f b ≠ 0) (v : f d ≠ 0) (e : j a / j b = j c / j d) :
    f a / f b = f c / f d := by
  have cross : a * d = c * b := by
    apply IsFractionRing.injective D K
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (mt IsFractionRing.to_map_eq_zero_iff.mp hb)
      (mt IsFractionRing.to_map_eq_zero_iff.mp hd)).mp e
  apply (div_eq_div_iff u v).mpr
  rw [← map_mul, ← map_mul, cross]

theorem names (D : Type*) [CommRing D] [IsDomain D] [Algebra D K] [IsFractionRing D K]
    (x : K) : ∃ a b : D, b ≠ 0 ∧ algebraMap D K a / algebraMap D K b = x := by
  obtain ⟨a,b,h,e⟩ := IsFractionRing.div_surjective D x
  exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp h,e⟩

variable [IsDomain D]

theorem nameFraction (test : ∀ b, b ≠ 0 → f b ≠ 0) :
    ∃ G : K → F, ∀ a b : D, b ≠ 0 → G (j a / j b) = f a / f b := by
  choose a b hb e using (names D (K := K))
  refine ⟨fun x => f (a x) / f (b x), ?_⟩
  intro c d hd
  let x := j c / j d
  exact sameFraction f (hb x) hd (test _ (hb x)) (test _ hd) (e x)

theorem fractionLaws (test : ∀ b, b ≠ 0 → f b ≠ 0)
    (G : K → F) (formula : ∀ a b : D, b ≠ 0 → G (j a / j b) = f a / f b) :
    ∃ H : K →+* F, H.comp j = f := by
  have add (x y : K) : G (x + y) = G x + G y := by
    obtain ⟨a,b,hb,rfl⟩ := names D x
    obtain ⟨c,d,hd,rfl⟩ := names D y
    rw [formula a b hb, formula c d hd, div_add_div _ _
          (mt IsFractionRing.to_map_eq_zero_iff.mp hb) (mt IsFractionRing.to_map_eq_zero_iff.mp hd),
        ← map_mul, ← map_mul, ← map_add, ← map_mul, formula _ _ (mul_ne_zero hb hd),
        div_add_div _ _ (test b hb) (test d hd), map_add, map_mul, map_mul, map_mul]
  have mul (x y : K) : G (x * y) = G x * G y := by
    obtain ⟨a,b,hb,rfl⟩ := names D x
    obtain ⟨c,d,hd,rfl⟩ := names D y
    rw [formula a b hb, formula c d hd, div_mul_div_comm, ← map_mul, ← map_mul,
        formula _ _ (mul_ne_zero hb hd), div_mul_div_comm, map_mul, map_mul]
  have onDomain (a) : G (j a) = f a := by
    simpa only [map_one, div_one] using formula a 1 one_ne_zero
  let H : K →+* F :=
    { toFun := G
      map_add' := add
      map_mul' := mul
      map_zero' := by rw [← map_zero j, onDomain, map_zero]
      map_one' := by rw [← map_one j, onDomain, map_one] }
  exact ⟨H, RingHom.ext onDomain⟩

theorem everyFraction (H L : K →+* F) (e : H.comp j = f) (u : L.comp j = f) : L = H := by
  apply RingHom.ext
  intro x
  obtain ⟨a,b,hb,rfl⟩ := names D x
  rw [forced f L u a b hb, forced f H e a b hb]

variable (K) in
theorem extensionTest : (∃! H : K →+* F, H.comp j = f) ↔ ∀ b, b ≠ 0 → f b ≠ 0 := by
  constructor
  · rintro ⟨H,e,-⟩
    exact denominators f H e
  · intro test
    obtain ⟨G,formula⟩ := nameFraction (K := K) f test
    obtain ⟨H,e⟩ := fractionLaws f test G formula
    exact ⟨H,e,fun L => everyFraction f H L e⟩

theorem embedding (H : K →+* F) (e : H.comp j = f) :
    (∀ a b : D, b ≠ 0 → H (j a / j b) = f a / f b) ∧ Function.Injective H := by
  refine ⟨forced f H e, byDifference H ?_⟩
  intro x hx
  obtain ⟨a,b,hb,rfl⟩ := names D x
  rw [forced f H e a b hb] at hx
  have fa := (div_eq_zero_iff.mp hx).resolve_right (denominators f H e b hb)
  have inj := (denominatorTest f).mp (denominators f H e)
  rw [show a = 0 from inj (fa.trans (map_zero f).symm), map_zero, zero_div]

end Fractions

section Prime
variable (p : ℕ) [Fact p.Prime]

theorem reducePrime : Int.castRingHom (ZMod p) p = 0 := by
  rw [map_natCast, ZMod.natCast_self]

theorem twoQuotients :
    (∃! g : ℤ ⧸ Ideal.span ({2 * (p : ℤ)} : Set ℤ) →+* ZMod p,
      g.comp (Ideal.Quotient.mk _) = Int.castRingHom (ZMod p)) ∧
    ¬ ∃ g : ℤ ⧸ Ideal.span ({(p : ℤ) + 1} : Set ℤ) →+* ZMod p,
      g.comp (Ideal.Quotient.mk _) = Int.castRingHom (ZMod p) := by
  constructor
  · apply (descent _ _).mpr
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_mul, reducePrime, mul_zero]
  · rintro ⟨g,e⟩
    have h := lost _ _ g e
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_add, reducePrime, map_one,
      zero_add] at h
    exact one_ne_zero h

theorem lostPrime :
    Int.castRingHom (ZMod p) 1 = 1 ∧ (p : ℤ) ≠ 0 ∧
    Int.castRingHom (ZMod p) p = 0 ∧
    ¬ Function.Injective (Int.castRingHom (ZMod p)) ∧
    ¬ ∃ H : ℚ →+* ZMod p, H.comp (algebraMap ℤ ℚ) = Int.castRingHom (ZMod p) := by
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have fails : ¬ Function.Injective (Int.castRingHom (ZMod p)) := by
    intro inj
    exact hp (inj ((reducePrime p).trans (map_zero _).symm))
  refine ⟨map_one _, hp, reducePrime p, fails, ?_⟩
  rintro ⟨H,e⟩
  exact fails ((denominatorTest _).mp (denominators _ H e))

theorem goodNames :
    (∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 → (b : ZMod p) ≠ 0 → (d : ZMod p) ≠ 0 →
      (a : ℚ) / b = (c : ℚ) / d → (a : ZMod p) / b = (c : ZMod p) / d) ∧
    (∀ a b : ℤ, b ≠ 0 → (a : ℚ) / b = 1 / p → b = a * p ∧ (b : ZMod p) = 0) ∧
    (p : ℚ) / p = 1 / 1 ∧ (p : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0 ∧ (1 : ZMod p) / 1 = 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, by rw [div_self hp, div_one], ZMod.natCast_self p, one_ne_zero, div_one _⟩
  · intro a b c d hb hd u v e
    exact sameFraction (K := ℚ) (Int.castRingHom (ZMod p))
      (a := a) (c := c) hb hd u v e
  · intro a b hb e
    have cross := (div_eq_div_iff (Int.cast_ne_zero.mpr hb) hp).mp e
    have bEq : b = a * p := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_natCast, cross, one_mul]
    exact ⟨bEq, by rw [bEq, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]⟩
end Prime

end Arche.ForcedMaps
