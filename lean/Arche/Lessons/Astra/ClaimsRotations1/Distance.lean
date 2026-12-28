import Arche.Lessons.Astra.ClaimsRotations1.Twelve

namespace Arche.Lessons.Astra.ClaimsRotations1.Distance

open Matrix Real Third
open Arche.Lessons.Linear Arche.Lessons.Linear.PolesOfRotationGroup
open Arche.Lessons.Linear.PoleCountingEquation Arche.Lessons.Linear.RotationGroupsOfSolids
open Arche.Lessons.Linear.FiniteSubgroupsOfSO3
open Arche.Lessons.Linear.SU2CoversSO3

noncomputable section

def third (a : V) (ha : a ⬝ᵥ a = 1) := rho a ha (2*π/3)

lemma fixes (a : V) (ha : a ⬝ᵥ a = 1) : act (third a ha) a = a :=
  (frames a ha _).1

lemma order (a : V) (ha : a ⬝ᵥ a = 1) : orderOf (third a ha) = 3 := by
  obtain ⟨P,hP,hc⟩ := EulerRotation.frame a ha
  let k : S := ⟨P,hP⟩
  have eq : third a ha = MulAut.conj k (r 3) := by
    unfold third
    rw [(frames _ _ _).2.1 k hc]
    simp [r,MulAut.conj_apply]
  rw [eq,MulEquiv.orderOf_eq,generatorOrder _ (by decide)]

lemma negative {a : V} (ha : a ⬝ᵥ a = 1) : (-a) ⬝ᵥ (-a) = 1 := by
  simp [ha]

lemma orderThree {G : Subgroup S} [Finite G] {g : S} {a : V}
    (ha : a ⬝ᵥ a = 1) (hg : g ∈ G) (hga : act g a = a) (ho : orderOf g = 3) :
    third a ha ∈ G := by
  let x : stab G a := ⟨g,hg,hga⟩
  have hd := orderOf_dvd_natCard x
  rw [← Subgroup.orderOf_coe,show x.val = g from rfl,ho] at hd
  obtain ⟨k,hk⟩ := hd
  have c := ((polesOfRotationGroup G).2.2.2.1 a ha).1
  rw [hk] at c
  have hpos : 0 < k := by
    have := Nat.card_pos (α := ↥(stab G a))
    omega
  apply (show stab G a ≤ G from fun _ h => h.1)
  apply (c _).mpr
  refine ⟨k,by omega,?_⟩
  unfold third
  congr 1
  push_cast
  field_simp

lemma cannotFlip {g : S} {p : V} (hp : p ⬝ᵥ p = 1) (ho : orderOf g = 3) :
    act g p ≠ -p := by
  intro he
  have h : g^3 = 1 := ho ▸ pow_orderOf_eq_one g
  have e : act (g^3) p = -p := by
    have hn : act g (-p) = -act g p := mulVec_neg _ _
    rw [pow_succ,sq,mul_assoc,Twelve.act_mul,Twelve.act_mul,he,hn,he,neg_neg,he]
  rw [h,show act 1 p = p from one_mulVec _] at e
  exact antipodes hp e

def Small (G : Subgroup S) := ∀ g ∈ G, ∃ n : ℕ, 2 ≤ n ∧ n ≤ 5 ∧ g ^ n = 1

lemma small {a b : V} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hne : a ≠ b) (hop : a ≠ -b)
    (G : Subgroup S) [Finite G] (u : third a ha ∈ G) (v : third b hb ∈ G) : Small G := by
  have ne (x : V) (hx : x ⬝ᵥ x = 1) : third x hx ≠ 1 :=
    fun h => by have h' := order x hx; simp [h] at h'
  have gn : G ≠ ⊥ := fun h => ne a ha (by simpa [h] using u)
  have hn : 2 ≤ Nat.card G := by
    have pos := Nat.card_pos (α := ↥G)
    have h := mt Subgroup.card_eq_one.mp gn
    omega
  have bad (p : V) (hp : p ⬝ᵥ p = 1)
      (h : ∀ g ∈ G, act g p = p ∨ act g p = -p) : False := by
    have step {x : V} {hx : x ⬝ᵥ x = 1} (hmem : third x hx ∈ G) : x = p ∨ x = -p :=
      ends hmem (ne x hx) ⟨hp,(h _ hmem).resolve_right (cannotFlip hp (order x hx))⟩
        ⟨hx,fixes x hx⟩
    rcases step u with rfl|e <;> rcases step v with e'|e' <;> simp_all
  have lo : ∀ n ∈ sortedOrders G, 2 ≤ n ∧ n ≤ 5 := by
    rcases (poleCountingEquation G hn).2.2.2 with
      ⟨e,_⟩|⟨n,_,e,e',_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · obtain ⟨p,hp,c⟩ := pick G (n := Nat.card G) (by simp [e])
      obtain ⟨_,_,_,unit,_⟩ := hp
      have eq := Subgroup.eq_of_le_of_card_ge (H := stab G p) (K := G) (fun _ hx => hx.1) c.ge
      exact (bad p unit (fun g hg => Or.inl (show g ∈ stab G p from eq.symm ▸ hg).2)).elim
    · obtain ⟨p,hp,c⟩ := pick G (n := n) (by simp [e])
      obtain ⟨_,_,_,unit,_⟩ := id hp
      apply (bad p unit ?_).elim
      intro g hg
      by_cases h : g ∈ stab G p
      · exact Or.inl h.2
      · exact Or.inr (pair G hp (by omega) g hg h)
    all_goals simp [e]; omega
  intro g hg
  obtain ⟨p,hp,div⟩ := (polesOfRotationGroup G).2.2.2.2.2.2 gn g hg
  have he := lo _ (Twelve.occurs G hn hp)
  exact ⟨_,he.1,he.2,orderOf_dvd_iff_pow_eq_one.mp div⟩

lemma sine {c : V} (hc : c ⬝ᵥ c = 1) (γ : ℝ) (n : ℕ)
    (h : rho c hc (2*γ) ^ n = 1) : sin (n * γ) = 0 := by
  have e := polar_pow c hc γ (n : ℤ)
  rw [zpow_natCast,Int.cast_natCast] at e
  rw [← pi_polar,← map_pow,e,pi_polar,(frames _ _ _).2.2] at h
  obtain ⟨k,hk⟩ := h
  exact Real.sin_eq_zero_iff.mpr ⟨k,by linarith⟩

def poly (x : ℝ) := x * (4*x^2-1) * (2*x^2-1) * (16*x^4-12*x^2+1)

lemma roots (γ : ℝ) (hs : sin γ ≠ 0) (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 5)
    (h : sin (n * γ) = 0) : poly (cos γ) = 0 := by
  have t : sin (3*γ) = sin γ * (4*cos γ^2-1) := by
    rw [sin_three_mul]
    linear_combination -4*sin γ * sin_sq_add_cos_sq γ
  have s : cos (2*γ) = 2*cos γ^2-1 := cos_two_mul γ
  unfold poly
  interval_cases n
  · norm_num [sin_two_mul,hs] at h
    simp [h]
  · norm_num [t,hs] at h
    simp [h]
  · have eq : sin (4*γ) = 4 * sin γ * cos γ * (2*cos γ^2-1) := by
      rw [show 4*γ = 2*(2*γ) by ring,sin_two_mul,sin_two_mul,s]
      ring
    norm_num [eq,hs] at h
    rcases h with h|h <;> simp [h]
  · have eq : sin (5*γ) = sin γ * (16*cos γ^4-12*cos γ^2+1) := by
      rw [show 5*γ = 3*γ+2*γ by ring,sin_add,t,cos_three_mul,sin_two_mul,s]
      ring
    norm_num [eq,hs] at h
    simp [h]

lemma common (x : ℝ) (h : poly x = 0) (k : poly (1/2-x) = 0) :
    x * (2*x-1) * (4*x^2-2*x-1) = 0 := by
  unfold poly at h k
  linear_combination
    8*(-32*x^4/105 + 104*x^3/105 - 19*x^2/21 - x/140 + 197/840)*h +
    8*(-32*x^4/105 - 8*x^3/21 + 13*x^2/105 + 9*x/28 + 23/210)*k
