import Arche.Lessons.Linear.FiniteSubgroupsOfSO3
import Arche.Lessons.Astra.ClaimsRotations1.Third

namespace Arche.Lessons.Astra.ClaimsRotations1.Twelve

open Matrix Real MulAction Third
open Arche.Lessons.Linear Arche.Lessons.Linear.PolesOfRotationGroup
open Arche.Lessons.Linear.PoleCountingEquation Arche.Lessons.Linear.RotationGroupsOfSolids
open Arche.Lessons.Linear.FiniteSubgroupsOfSO3
attribute [local instance] RotationGroupsOfSolids.action PoleCountingEquation.poleAction
  PoleCountingEquation.finitePoles PoleCountingEquation.orbitEnum

lemma occurs (G : Subgroup S) [Finite G] (hn : 2 ≤ Nat.card G) {p : V} (hp : p ∈ poles G) :
    Nat.card (stab G p) ∈ sortedOrders G := by
  rw [atPole G hn ⟨p,hp⟩,sortedOrders,Multiset.mem_sort,Multiset.mem_map]
  exact ⟨_,by simp,rfl⟩

lemma act_mul (g k : S) (x : V) : act (g*k) x = act g (act k x) :=
  (mulVec_mulVec x g.val k.val).symm

lemma moved {p : V} (hp : p ⬝ᵥ p = 1) (g : S) : act g p ⬝ᵥ act g p = 1 :=
  (FiniteSubgroupsOfSO3.dot g p p).trans hp

lemma conjugate {p : V} (hp : p ⬝ᵥ p = 1) (g : S) (t : ℝ) :
    rho (act g p) (moved hp g) t = g * rho p hp t * g⁻¹ := by
  obtain ⟨P,hP,hc⟩ := EulerRotation.frame p hp
  let k : S := ⟨P,hP⟩
  have he : (g*k).val.col 0 = act g p := by
    change (g.val * P).col 0 = _
    rw [Matrix.col_mul_eq_mulVec_col,hc]
    rfl
  have frames := (polesOfRotationGroup ⊥).1
  rw [(frames _ _ _).2.1 (g*k) he,(frames _ _ _).2.1 k hc]
  group

lemma fifth (G : Subgroup S) [Finite G] (p : V) (hp : p ⬝ᵥ p = 1)
    (card : Nat.card (stab G p) = 5) : rho p hp (2*π/5) ∈ G := by
  have h := ((polesOfRotationGroup G).2.2.2.1 p hp).1
  rw [card] at h
  exact ((h _).mpr ⟨1,by decide,by norm_num⟩).1

lemma pairings (G : Subgroup S) [Finite G] (p : V) (hp : p ∈ poles G)
    (card : Nat.card (stab G p) = 5) (size : Nat.card (orbit G p) = 12)
    (x y : V) (hx : x ∈ orbit G p) (hy : y ∈ orbit G p) (h : x ≠ y) (hn : x ≠ -y) :
    x ⬝ᵥ y = (√5)⁻¹ ∨ x ⬝ᵥ y = -(√5)⁻¹ := by
  have cnt := countOrbit G p
  rw [card,size] at cnt
  have gs : Nat.card G = 60 := by omega
  have mem := occurs G (by omega) hp
  rw [card] at mem
  have row : sortedOrders G = [2,3,5] := by
    rcases (poleCountingEquation G (by omega)).2.2.2 with
      ⟨e,_⟩|⟨n,_,e,e',_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · simp [e,gs] at mem
    · simp [e] at mem; omega
    · simp [e] at mem
    · simp [e] at mem
    · exact e
  have ey : orbit G y = orbit G p := orbit_eq_iff.mpr hy
  have cy := countOrbit G y
  rw [ey,size,gs] at cy
  have py : y ∈ poles G := by
    obtain ⟨g,rfl⟩ := hy
    exact (polesOfRotationGroup G).2.2.1.1 _ g.property _ hp
  obtain ⟨q,_,hq,desc⟩ := heights G gs row py (by omega)
  rw [← ey,desc] at hx
  have dots (v : V) (hu : x ∈ orbit (stab G y) v) : x ⬝ᵥ y = v ⬝ᵥ y := by
    obtain ⟨g,he⟩ := hu
    change act g.val v = x at he
    have d := FiniteSubgroupsOfSO3.dot g.val v y
    rw [he,g.property.2] at d
    exact d
  rcases hx with (he|he)|he
  · simp [h,hn] at he
  · exact Or.inl ((dots q he).trans hq)
  · exact Or.inr (by rw [dots _ he,neg_dotProduct,hq])

/-- Every sphere orientation and every phase of the upper pentagon are
allowed by taking the rotated image of the standard two rings Y. -/
theorem invariant (P : S) (v : V) (hv : v ∈ act P '' Y) :
    ∃ h : v ⬝ᵥ v = 1, rho v h (2*π/5) ∈ Rot (act P '' Y) := by
  obtain ⟨_,_,sz,_,_,spec⟩ := catalogue
  have : Finite (Rot ico) := Nat.finite_of_card_ne_zero (by omega)
  have row := icoRow sz spec
  obtain ⟨pole,card,_⟩ := vertices (Rot ico) sz row rfl
  let u := scaleI • RotationGroupsOfSolids.u 0
  obtain ⟨Q,shape,_⟩ := coordinates (Rot ico) sz row pole card
  let A := P * Q⁻¹
  have eq : act P '' Y = act A '' orbit (Rot ico) u := by
    rw [shape,Set.image_image]
    simp only [← act_mul,A,inv_mul_cancel_right]
  rw [eq] at hv ⊢
  obtain ⟨x,hx,rfl⟩ := hv
  have unit : x ⬝ᵥ x = 1 := by
    obtain ⟨_,_,_,hu,_⟩ := pole
    obtain ⟨g,rfl⟩ := hx
    exact moved hu g.val
  have eqx : orbit (Rot ico) x = orbit (Rot ico) u := orbit_eq_iff.mpr hx
  have nc := countOrbit (Rot ico) u
  have nx := countOrbit (Rot ico) x
  rw [card,sz] at nc
  rw [eqx,show Nat.card (orbit (Rot ico) u) = 12 from by omega,sz] at nx
  have hm := fifth (Rot ico) x unit (by omega)
  refine ⟨moved unit A,?_⟩
  rw [conjugate]
  apply RotationGroupsOfSolids.onto ((Set.finite_range (fun g : Rot ico => g • u)).image _)
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨_,mem_orbit_of_mem_orbit (⟨_,hm⟩ : Rot ico) hy,?_⟩
  change act A (act _ y) = act _ (act A y)
  rw [← act_mul,← act_mul,inv_mul_cancel_right]

theorem certificate :
    (∃ h : ℝ, 5*h^2 = 1 ∧ ∀ (G : Subgroup S) [Finite G] (p : V), p ∈ poles G →
      Nat.card (stab G p) = 5 → Nat.card (orbit G p) = 12 →
      ∀ x ∈ orbit G p, ∀ y ∈ orbit G p, x ≠ y → x ≠ -y → x ⬝ᵥ y = h ∨ x ⬝ᵥ y = -h) ∧
    ∀ (P : S) (v : V), v ∈ act P '' Y → ∃ h : v ⬝ᵥ v = 1,
      rho v h (2*π/5) ∈ Rot (act P '' Y) := by
  refine ⟨⟨(√5)⁻¹,?_,fun G _ p hp h n x hx y hy => pairings G p hp h n x y hx hy⟩,invariant⟩
  rw [inv_pow,sq_sqrt (by norm_num)]
  norm_num

end Arche.Lessons.Astra.ClaimsRotations1.Twelve
