import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Atlas
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Cone

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Surface

open Atlas Set Filter Topology
noncomputable section

/-- The projective line in the two usual slope coordinates. -/
def P : Set Four := {l | ∃ b t, rev b (line t) = l}
def incl (l : Four) : Space := (0,l)
def E (k : ℕ) : Set Space := X k ∩ {x | x.1 = 0}

lemma zero (k : ℕ) (b : Bool) (p : Plane) :
    (chart k b p).1 = 0 ↔ p.1 = 0 := by
  cases b <;> simp [chart, rev, cone, Prod.ext_iff] <;> grind

lemma param (k : ℕ) (b : Bool) (t : ℂ) :
    chart k b (0,t) = incl (rev b (line t)) := by
  exact Prod.ext ((zero k b (0,t)).mpr rfl) rfl

lemma fiber (k : ℕ) : incl '' P = E k := by
  ext x
  constructor
  · rintro ⟨_,⟨b,t,rfl⟩,rfl⟩
    exact ⟨⟨b,(0,t),param _ _ _⟩,rfl⟩
  · rintro ⟨⟨b,⟨w,t⟩,rfl⟩,h⟩
    have e : w = 0 := (zero k b (w,t)).mp h
    subst w
    exact ⟨_,⟨b,t,rfl⟩,(param _ _ _).symm⟩

def Smooth (k : ℕ) : Prop :=
  T2Space (X k) ∧ ContinuousOn (Prod.fst : Space → Four) (X k) ∧
  (∀ x ∈ X k, ∃ b, x ∈ dom b) ∧
  (∀ b, IsOpen (dom b) ∧ Continuous (chart k b) ∧ ContinuousOn (coord b) (dom b) ∧
    range (chart k b) = X k ∩ dom b ∧ Function.LeftInverse (coord b) (chart k b) ∧
    ∀ p, (chart k (!b) p ∈ dom b ↔ p.2 ≠ 0) ∧
      (p.2 ≠ 0 → coord b (chart k (!b) p) = trans k p ∧ DifferentiableAt ℂ (trans k) p)) ∧
  Function.Injective incl ∧ incl '' P = E k ∧
  (∀ b p, (chart k b p).1 = 0 ↔ p.1 = 0) ∧
  (∀ b t, incl (rev b (line t)) ∈ dom b ∧
    coord b (incl (rev b (line t))) = (0,t)) ∧
  (∀ t, HasDerivAt (fun z : ℂ => ((0 : ℂ),z)) ((0 : ℂ),1) t) ∧
  ((0 : ℂ),(1 : ℂ)) ≠ 0

lemma smooth (k : ℕ) (hk : 2 ≤ k) : Smooth k := by
  refine ⟨inferInstance, continuous_fst.continuousOn, ?_, fun b =>
    ⟨domain b, chart_cont k b, coord_cont b, Atlas.image hk b, recover k b,
      fun p => ⟨overlap k b p, analytic_change hk b p⟩⟩,
    fun _ _ h => congrArg Prod.snd h, fiber k, zero k, ?_, ?_, by simp [Prod.ext_iff]⟩
  · rintro _ ⟨b,p,rfl⟩
    exact ⟨b,inside _ _ _⟩
  · intro b t
    rw [← param k b t]
    exact ⟨inside _ _ _,recover _ _ _⟩
  · intro t
    exact (hasDerivAt_const t (0 : ℂ)).prodMk (hasDerivAt_id' t)

/-- In either ordering of the source axes, use the local orbit representative
as coordinates. The map to resolution coordinates has a local analytic inverse. -/
def Local (k : ℕ) : Prop :=
  IsQuotientMap (rangeFactorization (Cone.Q k)) ∧
  (∀ p q : Plane, Cone.Q k p = Cone.Q k q ↔ ∃ z : ℂ, z^k = 1 ∧ q = z • p) ∧
  ∀ p : Plane, p.1 ≠ 0 →
    DifferentiableAt ℂ (fun q : Plane => (q.1^k,q.2/q.1)) p ∧
    ∃ g : Plane → Plane, DifferentiableAt ℂ g (p.1^k,p.2/p.1) ∧
    (∀ᶠ q in 𝓝 p, g (q.1^k,q.2/q.1) = q) ∧
    (∀ᶠ w in 𝓝 (p.1^k,p.2/p.1), ((g w).1^k,(g w).2/(g w).1) = w)

theorem certificate (k : ℕ) (hk : 2 ≤ k) : Smooth k ∧ Local k :=
  ⟨smooth k hk, (Cone.quotient k hk).1, (Cone.quotient k hk).2,
    fun p hp => ⟨by fun_prop (disch := exact hp), Cone.local_chart k hk p hp⟩⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Surface
