import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Atlas
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Cone

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Off
open Set Atlas Cone
noncomputable section

def Result : Prop := ∀ k : ℕ, 2 ≤ k →
    MapsTo Prod.fst (X k) (range (Q k)) ∧
    BijOn Prod.fst (X k ∩ {x | x.1 ≠ 0}) (range (Q k) \ {0}) ∧
    (∀ (b : Bool) (x t : ℂ), (chart k b (x^k,t)).1 =
      Q k (if b then (t*x,x) else (x,t*x))) ∧
    (∀ (b : Bool) (x y : ℂ), x ≠ 0 → (chart k b (x^k,y/x)).1 =
      Q k (if b then (y,x) else (x,y)))

variable {k : ℕ}

lemma project (hk : 2 ≤ k) (b : Bool) (x t : ℂ) :
    (chart k b (x^k,t)).1 = Q k (if b then (t*x,x) else (x,t*x)) := by
  have e : x^k = x^(k-1)*x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  cases b <;> simp [chart, rev, cone, Q, mul_pow, e] <;> repeat' first | apply And.intro | ring

lemma slope (hk : 2 ≤ k) (b : Bool) (x y : ℂ) (hx : x ≠ 0) :
    (chart k b (x^k,y/x)).1 = Q k (if b then (y,x) else (x,y)) := by
  rw [project hk, div_mul_cancel₀ _ hx]

lemma maps (hk : 2 ≤ k) : MapsTo Prod.fst (X k) (range (Q k)) := by
  rintro _ ⟨b,⟨w,t⟩,rfl⟩
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < k by omega)
  exact ⟨_,(project hk b x t).symm⟩

lemma uniq (hk : 2 ≤ k) (b c : Bool) (p q : Plane)
    (hn : (chart k b p).1 ≠ 0) (he : (chart k b p).1 = (chart k c q).1) :
    chart k b p = chart k c q := by
  have hp : p.1 ≠ 0 := by
    intro hz
    apply hn
    cases b <;> simp [chart, rev, cone, hz]
  have same (r : Plane) (hr : (chart k b p).1 = (chart k b r).1) :
      chart k b p = chart k b r := by
    have h := congrArg (rev b) hr
    simp only [chart, twice, cone, Prod.mk.injEq] at h
    have hmul := h.1.2
    rw [← h.1.1] at hmul
    rw [show p = r from Prod.ext h.1.1 (mul_left_cancel₀ hp hmul)]
  by_cases e : c = b
  · subst c
    exact same _ he
  have ec : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  have ht : q.2 ≠ 0 := by
    have h := congrArg (fun z => (rev b z).1.1) he
    simp only [chart, twice, other, cone] at h
    change p.1 = q.1*q.2^k at h
    intro hz
    exact hp (by rw [h, hz, zero_pow (by omega : k ≠ 0), mul_zero])
  rw [switch hk b q ht] at he ⊢
  exact same _ he

lemma bij (hk : 2 ≤ k) : BijOn Prod.fst (X k ∩ {x | x.1 ≠ 0}) (range (Q k) \ {0}) := by
  refine ⟨fun _ h => ⟨maps hk h.1,h.2⟩, ?_, ?_⟩
  · rintro _ ⟨⟨b,p,rfl⟩,hn⟩ _ ⟨⟨c,q,rfl⟩,_⟩ he
    exact uniq hk b c p q hn he
  · rintro _ ⟨⟨⟨x,y⟩,rfl⟩,hn⟩
    change Q k (x,y) ≠ 0 at hn
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hz
        apply hn
        simp [Q, hx, hz, zero_pow (by omega : k ≠ 0)]
      have h : (chart k true (y^k,x/y)).1 = Q k (x,y) := slope hk true y x hy
      exact ⟨_,⟨⟨true,_,rfl⟩,fun z => hn (h.symm.trans z)⟩,h⟩
    have h : (chart k false (x^k,y/x)).1 = Q k (x,y) := slope hk false x y hx
    exact ⟨_,⟨⟨false,_,rfl⟩,fun z => hn (h.symm.trans z)⟩,h⟩

theorem certificate : Result := fun _ hk => ⟨maps hk, bij hk, project hk, slope hk⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Off
