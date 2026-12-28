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
  have : Finite (stab G a) :=
    Finite.of_injective (fun g : stab G a => (⟨g.val, g.property.1⟩ : G))
      (fun _ _ h => Subtype.ext (congrArg (fun x : G => x.val) h))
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
    all_goals simp [e] <;> omega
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

lemma productRoot {a b : V} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (G : Subgroup S) (hG : Small G) (u : third a ha ∈ G) (v : third b hb ∈ G)
    {d : ℝ} (hd : a ⬝ᵥ b = cos d) (lo : -1 < cos d) (hi : cos d < 1) :
    poly (1/4 - 3/4 * cos d) = 0 := by
  obtain ⟨c,hc,γ,r,he⟩ := Third.certificate a b ha hb (π/3) (π/3) d hd
  rw [← mul_div_assoc] at r
  change third b hb * third a ha = _ at r
  have eq : cos γ = 1/4 - 3/4 * cos d := by
    rw [he,cos_pi_div_three,sin_pi_div_three]
    linear_combination -cos d / 4 * (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  obtain ⟨n,h₂,h₅,en⟩ := hG _ (G.mul_mem v u)
  rw [r] at en
  have ne : sin γ ≠ 0 := by
    intro h
    rcases sin_eq_zero_iff_cos_eq.mp h with h|h <;> linarith
  rw [← eq]
  exact roots γ ne n h₂ h₅ (sine hc γ n en)

def Allowed (x : ℝ) := x = 1/3 ∨ x = -1/3 ∨ x = √5/3 ∨ x = -√5/3

def generated (a b : V) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :=
  Subgroup.closure ({third a ha,third b hb} : Set S)

theorem necessary {a b : V} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    {d : ℝ} (hd : a ⬝ᵥ b = cos d) (h₀ : 0 < d) (hπ : d < π)
    (hf : Finite (generated a b ha hb)) : Allowed (cos d) := by
  have lo : -1 < cos d := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi h₀.le le_rfl hπ
  have hi : cos d < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h₀
  let G := generated a b ha hb
  have u : third a ha ∈ G := Subgroup.subset_closure (by simp)
  have v : third b hb ∈ G := Subgroup.subset_closure (by simp)
  have w : third (-b) (negative hb) ∈ G :=
    orderThree (negative hb) v ((mulVec_neg _ _).trans (congrArg Neg.neg (fixes b hb))) (order b hb)
  have hne : a ≠ b := by intro e; rw [e,hb] at hd; linarith
  have hop : a ≠ -b := by intro e; rw [e,neg_dotProduct,hb] at hd; linarith
  have hg := small ha hb hne hop G u v
  have first := productRoot ha hb G hg u v hd lo hi
  have second := productRoot ha (negative hb) G hg u w
    (show a ⬝ᵥ (-b) = cos (π-d) by rw [dotProduct_neg,hd,cos_pi_sub])
    (by rw [cos_pi_sub]; linarith) (by rw [cos_pi_sub]; linarith)
  rw [cos_pi_sub,show 1/4 - 3/4 * -cos d = 1/2 - (1/4 - 3/4 * cos d) by ring] at second
  have h := common _ first second
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · have eq : (3*cos d)^2 = (√5)^2 := by rw [sq_sqrt (by norm_num)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with he|he
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

end
end Arche.Lessons.Astra.ClaimsRotations1.Distance
