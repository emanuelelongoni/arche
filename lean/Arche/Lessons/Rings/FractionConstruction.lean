import Arche.Lessons.Rings.FractionPairs

open Arche.Lessons.Rings.FractionPairs

noncomputable section
namespace Arche.Rings.FractionConstruction

variable {D : Type*} [CommRing D] [IsDomain D]

def rel (D : Type*) [CommRing D] [IsDomain D] : Setoid (Pair D) :=
  ⟨Cross, (fraction_pairs D).1⟩

def Q (D : Type*) [CommRing D] [IsDomain D] := Quotient (rel D)

def mk (a b : D) (hb : b ≠ 0) : Q D := Quotient.mk (rel D) ⟨(a,b),hb⟩

theorem eq {a b c d : D} {hb : b ≠ 0} {hd : d ≠ 0} :
    mk a b hb = mk c d hd ↔ a * d = b * c := Quotient.eq

theorem scale (a b r : D) (hb : b ≠ 0) (hr : r ≠ 0) :
    mk (r*a) (r*b) (mul_ne_zero hr hb) = mk a b hb := eq.mpr (by ring)

theorem reduced (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) (h : IsCoprime a b) :
    mk a b hb = mk c d hd ↔ ∃ r : ℤ, r ≠ 0 ∧ c = r*a ∧ d = r*b := by
  rw [eq]
  constructor
  · intro he
    obtain ⟨u,v,huv⟩ := h
    have hc : c = (u*c+v*d)*a := by linear_combination -c * huv - v * he
    have hf : d = (u*c+v*d)*b := by linear_combination -d * huv + u * he
    exact ⟨_, fun hz => hd (by rw [hf,hz,zero_mul]),hc,hf⟩
  · rintro ⟨r,_,rfl,rfl⟩
    ring

theorem numerator : ¬ ∃ g : Q ℤ → ℤ, ∀ a b (hb : b ≠ 0), g (mk a b hb) = a := by
  rintro ⟨g,hg⟩
  have e : mk (2 : ℤ) 3 (by decide) = mk 6 9 (by decide) := eq.mpr (by decide)
  have := congrArg g e
  rw [hg,hg] at this
  contradiction

def plus (p q : Pair D) : Pair D :=
  ⟨(p.val.1*q.val.2+p.val.2*q.val.1,p.val.2*q.val.2),mul_ne_zero p.property q.property⟩
def times (p q : Pair D) : Pair D :=
  ⟨(p.val.1*q.val.1,p.val.2*q.val.2),mul_ne_zero p.property q.property⟩

theorem compatible (p p' q q' : Pair D) (h : Cross p p') (k : Cross q q') :
    Cross (plus p q) (plus p' q') ∧ Cross (times p q) (times p' q') := by
  simp only [Cross, plus, times] at *
  constructor
  · linear_combination q.val.2 * q'.val.2 * h + p.val.2 * p'.val.2 * k
  · linear_combination q.val.1 * q'.val.2 * h + p.val.2 * p'.val.1 * k

instance : Add (Q D) := ⟨Quotient.map₂ (sa := rel D) (sb := rel D) (sc := rel D) plus
  (fun _ _ h _ _ k => (compatible _ _ _ _ h k).1)⟩
instance : Mul (Q D) := ⟨Quotient.map₂ (sa := rel D) (sb := rel D) (sc := rel D) times
  (fun _ _ h _ _ k => (compatible _ _ _ _ h k).2)⟩
instance : Zero (Q D) := ⟨mk 0 1 one_ne_zero⟩
instance : One (Q D) := ⟨mk 1 1 one_ne_zero⟩
instance : Neg (Q D) := ⟨Quotient.map (sa := rel D) (sb := rel D)
  (fun p => (⟨(-p.val.1,p.val.2),p.property⟩ : Pair D)) (by
    intro p q h
    change p.val.1 * q.val.2 = p.val.2 * q.val.1 at h
    change -p.val.1 * q.val.2 = p.val.2 * -q.val.1
    rw [neg_mul,mul_neg,h])⟩

open Classical in
def flip (p : Pair D) : Q D :=
  if h : p.val.1 = 0 then 0 else mk p.val.2 p.val.1 h

instance : Inv (Q D) := ⟨Quotient.lift (s := rel D) flip (by
  rintro ⟨⟨a,b⟩,hb⟩ ⟨⟨c,d⟩,hd⟩ h
  change a*d=b*c at h
  have ac : a = 0 ↔ c = 0 := by
    simpa [show b ≠ 0 from hb,show d ≠ 0 from hd] using
      (show a * d = 0 ↔ b * c = 0 by rw [h])
  simp only [flip]
  split_ifs with ha hc hc
  · rfl
  · exact (hc (ac.mp ha)).elim
  · exact (ha (ac.mpr hc)).elim
  · exact eq.mpr h.symm)⟩


theorem name (x : Q D) : ∃ a b : D, ∃ hb : b ≠ 0, x = mk a b hb := by
  obtain ⟨⟨⟨a,b⟩,hb⟩,rfl⟩ := Quotient.exists_rep (show Quotient (rel D) from x)
  exact ⟨a,b,hb,rfl⟩

theorem sum (a b c d : D) (hb : b ≠ 0) (hd : d ≠ 0) :
    mk a b hb + mk c d hd = mk (a*d+b*c) (b*d) (mul_ne_zero hb hd) := rfl
theorem prod (a b c d : D) (hb : b ≠ 0) (hd : d ≠ 0) :
    mk a b hb * mk c d hd = mk (a*c) (b*d) (mul_ne_zero hb hd) := rfl
theorem neg (a b : D) (hb : b ≠ 0) : -mk a b hb = mk (-a) b hb := rfl
theorem unit : (1 : Q D) = mk 1 1 one_ne_zero := rfl
theorem nought : (0 : Q D) = mk 0 1 one_ne_zero := rfl
theorem vanishes (a b : D) (hb : b ≠ 0) : mk a b hb = 0 ↔ a = 0 := by
  rw [nought,eq,mul_one,mul_zero]
theorem reciprocal (a b : D) (hb : b ≠ 0) (ha : a ≠ 0) :
    (mk a b hb)⁻¹ = mk b a ha := by
  change flip (⟨(a,b),hb⟩ : Pair D) = _
  simp [flip,ha]

theorem plusComm (x y : Q D) : x + y = y + x := by
  obtain ⟨a,b,hb,rfl⟩ := name x
  obtain ⟨c,d,hd,rfl⟩ := name y
  rw [sum,sum,eq]
  ring

abbrev field (D : Type*) [CommRing D] [IsDomain D] : Field (Q D) := by
  apply Field.ofMinimalAxioms
  · intro x y z
    obtain ⟨a,b,hb,rfl⟩ := name x
    obtain ⟨c,d,hd,rfl⟩ := name y
    obtain ⟨e,f,hf,rfl⟩ := name z
    simp only [sum,eq]
    ring
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := name x
    rw [nought,sum,eq]
    ring
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := name x
    rw [neg,sum,vanishes]
    ring
  · intro x y z
    obtain ⟨a,b,hb,rfl⟩ := name x
    obtain ⟨c,d,hd,rfl⟩ := name y
    obtain ⟨e,f,hf,rfl⟩ := name z
    simp only [prod,eq]
    ring
  · intro x y
    obtain ⟨a,b,hb,rfl⟩ := name x
    obtain ⟨c,d,hd,rfl⟩ := name y
    rw [prod,prod,eq]
    ring
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := name x
    rw [unit,prod,eq]
    ring
  · intro x
    obtain ⟨a,b,hb,rfl⟩ := name x
    intro hx
    rw [reciprocal _ _ _ (mt (vanishes _ _ hb).mpr hx),prod,unit,eq]
    ring
  · change flip (⟨(0,1),one_ne_zero⟩ : Pair D) = 0
    simp [flip]
  · intro x y z
    obtain ⟨a,b,hb,rfl⟩ := name x
    obtain ⟨c,d,hd,rfl⟩ := name y
    obtain ⟨e,f,hf,rfl⟩ := name z
    simp only [prod,sum,eq]
    ring
  · exact ⟨1,0,mt (vanishes 1 1 one_ne_zero).mp one_ne_zero⟩

attribute [local instance] field

def includeD : D →+* Q D where
  toFun a := mk a 1 one_ne_zero
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by rw [sum,eq]; ring
  map_mul' a b := by rw [prod,eq]; ring

theorem injection : Function.Injective (includeD (D := D)) ∧
    ∀ a b : D, includeD (a - b) = includeD a - includeD b := by
  refine ⟨?_,map_sub _⟩
  intro a b h
  change mk a 1 one_ne_zero = mk b 1 one_ne_zero at h
  simpa using eq.mp h

theorem inclusion : Function.Injective (includeD (D := D)) ∧
    (∀ a b : D, includeD (a - b) = includeD a - includeD b) ∧
    ∀ a b : D, ∀ hb : b ≠ 0, mk a b hb = includeD a / includeD b := by
  refine ⟨injection.1, injection.2, ?_⟩
  intro a b hb
  apply (eq_div_iff ((map_ne_zero_iff includeD injection.1).mpr hb)).mpr
  change mk a b hb * mk b 1 one_ne_zero = mk a 1 one_ne_zero
  rw [prod,eq]
  ring

theorem fractionModel :
    letI : Algebra D (Q D) := includeD.toAlgebra
    IsFractionRing D (Q D) := by
  let : Algebra D (Q D) := includeD.toAlgebra
  have : FaithfulSMul D (Q D) := (faithfulSMul_iff_algebraMap_injective D (Q D)).mpr (injection (D := D)).1
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,hb,rfl⟩ := name x
  exact ⟨a,b,inclusion.2.2 a b hb⟩

end Arche.Rings.FractionConstruction
