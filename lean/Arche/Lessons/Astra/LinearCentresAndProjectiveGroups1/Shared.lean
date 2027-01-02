import Arche.Lessons.CertFour.LinBasics.Centre

namespace Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Shared
open Matrix Subgroup Arche.Lessons.CertFour.LinBasics.Centre
variable {F : Type*} [Field F] {n : ℕ}

abbrev Gen (F : Type*) [Field F] (n : ℕ) := GL (Fin n) F
abbrev Spec (F : Type*) [Field F] (n : ℕ) := SpecialLinearGroup (Fin n) F
abbrev Proj (G : Type*) [Group G] := G ⧸ center G

def Star (F : Type*) [Field F] (n : ℕ) :=
  ∀ g : Gen F n, (∀ s : Spec F n, ∃ c : Fˣ,
    (g * SpecialLinearGroup.toGL s * g⁻¹ * (SpecialLinearGroup.toGL s)⁻¹).val = c.val • 1) →
    ∃ c : Fˣ, g.val = c.val • 1

def Result (F : Type*) [Field F] (n : ℕ) :=
  Star F n ∧ center (Proj (Gen F n)) = ⊥ ∧ center (Proj (Spec F n)) = ⊥ ∧
  (n = 1 → Subsingleton (Proj (Gen F n)) ∧ Subsingleton (Proj (Spec F n)))

lemma reduce {G : Type*} [Group G]
    (step : ∀ g : G, (∀ h : G, g*h*g⁻¹*h⁻¹ ∈ center G) → g ∈ center G) :
    center (Proj G) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
  apply (QuotientGroup.eq_one_iff _).mpr
  apply step
  intro h
  apply (QuotientGroup.eq_one_iff _).mp
  let f := QuotientGroup.mk' (center G)
  change f (g*h*g⁻¹*h⁻¹) = 1
  have e : f h * f g = f g * f h := mem_center_iff.mp hx _
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,← e,mul_inv_cancel_right,mul_inv_cancel]

lemma trivialQuot {G : Type*} [Group G] (h : ∀ g : G, g ∈ center G) :
    Subsingleton (Proj G) := by
  have eq (x : Proj G) : x = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
    exact (QuotientGroup.eq_one_iff _).mpr (h g)
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

theorem finish (hn : 1 ≤ n) (key : 2 ≤ n → ∀ g : Gen F n,
    (∀ s : Spec F n, ∃ c : Fˣ, g.val * s.val = c.val • (s.val * g.val)) →
    ∃ c : Fˣ, g.val = c.val • 1) : Result F n := by
  have ctr := byTransvections F n hn
  have gl := ctr.1.1
  have sl := ctr.2.1.2
  have one (e : n = 1) (g : Gen F n) : g ∈ center (Gen F n) := by
    subst n
    apply mem_center_iff.mpr
    intro h
    apply Units.ext
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply,mul_comm]
  have star : Star F n := by
    intro g hg
    by_cases eq : n = 1
    · exact (gl g).mp (one eq g)
    apply key (by omega) g
    intro s
    obtain ⟨c,hc⟩ := hg s
    let a := SpecialLinearGroup.toGL s
    have e : (g*a*g⁻¹*a⁻¹)*(a*g) = g*a := by group
    have H := congrArg Units.val e
    rw [Units.val_mul,hc,Matrix.smul_mul,Matrix.one_mul] at H
    exact ⟨c,H.symm⟩
  refine ⟨star,reduce (fun g h => (gl g).mpr (star g (fun s => (gl _).mp (h _)))),?_,?_⟩
  · apply reduce
    intro s h
    refine (sl s).mpr ((gl _).mpr (star _ (fun t => (gl _).mp ?_)))
    have hh := (sl _).mp (h t)
    simpa only [map_mul,map_inv] using hh
  · exact fun e => ⟨trivialQuot (one e),trivialQuot (fun s => (sl s).mpr (one e _))⟩
end Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Shared
