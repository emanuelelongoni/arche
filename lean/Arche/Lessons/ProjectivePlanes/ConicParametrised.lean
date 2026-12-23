import Mathlib
namespace Arche.Lessons.ProjectivePlanes.ConicParametrised
variable {K : Type*} [Field K]
-- Put p last and take x to be the nonzero tangent form.
-- Q = xz + ax² + bxy + cy².
def q (a b c s t : K) := a*s^2+b*s*t+c*t^2
def phi (a b c s t : K) := (s*s,t*s,-q a b c s t)

lemma transverse (a b c : K)
    (irr : ¬ ∃ u v : K, ∀ x y z, x*z+q a b c x y = x*(z+u*x+v*y)) :
    c ≠ 0 := by
  rintro rfl
  exact irr ⟨a,b,by intros; unfold q; ring⟩

lemma onCurve (a b c s t : K) (hc : c ≠ 0) (h : s ≠ 0 ∨ t ≠ 0) :
    phi a b c s t ≠ (0,0,0) ∧
    (s*s)*(-q a b c s t)+q a b c (s*s) (t*s) = 0 := by
  constructor
  · rcases eq_or_ne s 0 with rfl|hs
    · simp [phi,q,hc,h.resolve_left (not_not.mpr rfl)]
    · simp [phi,hs]
  · unfold q; ring

inductive Point (K : Type*) where
  | chart (y z : K)
  | vertical (z : K)
  | pole

def equation (a b c : K) : Point K → K
  | .chart y z => z + q a b c 1 y
  | .vertical _ => c
  | .pole => 0

def param (a b c : K) : Option K → Point K
  | some t => .chart t (-q a b c 1 t)
  | none => .pole

def rep : Point K → K × K × K
  | .chart y z => (1,y,z)
  | .vertical z => (0,1,z)
  | .pole => (0,0,1)

open scoped Classical in
/-- geo.projective.conic-parametrised.proof. Quadratic coordinates and the induced bijection. -/
theorem parametrise (a b c : K)
    (irr : ¬ ∃ u v : K, ∀ x y z, x*z+q a b c x y = x*(z+u*x+v*y)) :
    (∀ s t : K, s ≠ 0 ∨ t ≠ 0 →
      ∃ k : K, k ≠ 0 ∧ phi a b c s t =
        k • rep (param a b c (if s = 0 then none else some (t/s)))) ∧
    Set.BijOn (param a b c) Set.univ {p | equation a b c p = 0} := by
  have hc := transverse a b c irr
  constructor
  · intro s t h
    have hn := (onCurve a b c s t hc h).1
    by_cases hs : s = 0
    · subst s
      refine ⟨-q a b c 0 t,?_,by simp [phi,param,rep]⟩
      simpa [phi] using hn
    · refine ⟨s*s,mul_ne_zero hs hs,?_⟩
      simp [phi,param,rep,hs,q]
      constructor <;> field_simp
  · have onto : Set.SurjOn (param a b c) Set.univ {p | equation a b c p = 0} := by
      intro p hp
      cases p with
      | pole => exact ⟨none,trivial,rfl⟩
      | vertical z => exact (hc hp).elim
      | chart y z =>
        have hz : z = -q a b c 1 y := eq_neg_of_add_eq_zero_left hp
        exact ⟨some y,trivial,by simp [param,hz]⟩
    refine ⟨?_,?_,onto⟩
    · rintro (_|t) _ <;> simp [param,equation]
    · rintro (_|t) _ (_|u) _ <;> simp [param]; tauto

open LinearMap
open Module Submodule QuadraticMap
abbrev Plane (K : Type*) := Fin 3 → K

lemma coordinates (Q : QuadraticForm K (Plane K)) (p : Plane K) (np : p ≠ 0)
    (hp : Q p = 0) (smooth : Q.polarBilin p ≠ 0) :
    ∃ (E : Plane K ≃ₗ[K] Plane K) (a b c : K), E ![0,0,1] = p ∧
      ∀ x : Plane K, Q (E x) = x 0*x 2 + q a b c (x 0) (x 1) := by
  let L := Q.polarBilin p
  have lp : L p = 0 := by change polar Q p p = 0; rw [Q.polar_self,hp,smul_zero]
  obtain ⟨w,hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact smooth (LinearMap.ext h)
  let u := (L w)⁻¹ • w
  have lu : L u = 1 := by simp [u,hw]
  have outside : ¬ LinearMap.ker L ≤ K ∙ p := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_span_singleton np] at d
    have r := L.finrank_range_add_finrank_ker
    have s := (LinearMap.range L).finrank_le
    simp at r s
    omega
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp outside
  have lv : L v = 0 := hv
  let F : Plane K →ₗ[K] Plane K :=
    { toFun := fun x => x 0 • u + x 1 • v + x 2 • p
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,mul_smul] }
  have inj : Function.Injective F := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro x hx
    have z : x 0 • u + x 1 • v + x 2 • p = 0 := hx
    have h0 := congrArg L z
    simp [lu,lv,lp] at h0
    rw [h0,zero_smul,zero_add] at z
    have h1 : x 1 = 0 := by
      by_contra n
      apply nv
      change v ∈ K ∙ p
      rw [mem_span_singleton]
      refine ⟨(x 1)⁻¹ * (-x 2),?_⟩
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left z,inv_smul_smul₀ n]
    rw [h1,zero_smul,zero_add] at z
    have h2 := (smul_eq_zero.mp z).resolve_right np
    change x = 0
    ext i; fin_cases i <;> simp [h0,h1,h2]
  refine ⟨LinearEquiv.ofInjectiveEndo F inj,Q u,polar Q u v,Q v,?_,?_⟩
  · change F ![0,0,1] = p
    simp [F]
  intro x
  change Q (x 0 • u + x 1 • v + x 2 • p) = _
  change polar Q p u = 1 at lu
  change polar Q p v = 0 at lv
  rw [add_comm,QuadraticMap.map_add Q,QuadraticMap.map_add Q (x 0 • u)]
  simp only [Q.map_smul,Q.polar_smul_left,Q.polar_add_right,Q.polar_smul_right,
    lu,lv,hp,smul_eq_mul,q]
  ring

def lift3 (x : K × K × K) : Plane K := ![x.1,x.2.1,x.2.2]

open scoped Classical in
/-- geo.projective.conic-parametrised.proof. The polar functional at p records the partials.
The frame E transports both the quadratic triple and the normalised point representatives. -/
theorem conic (Q : QuadraticForm K (Plane K)) (p : Plane K) (np : p ≠ 0)
    (hp : Q p = 0) (smooth : Q.polarBilin p ≠ 0)
    (irr : ¬ ∃ l m : Plane K →ₗ[K] K, ∀ x, Q x = l x*m x) :
    ∃ (E : Plane K ≃ₗ[K] Plane K) (a b c : K), E ![0,0,1] = p ∧
      (∀ s t : K, s ≠ 0 ∨ t ≠ 0 →
        ∃ k : K, k ≠ 0 ∧ E (lift3 (phi a b c s t)) =
          k • E (lift3 (rep (param a b c (if s = 0 then none else some (t/s)))))) ∧
      Set.BijOn (param a b c) Set.univ {w | Q (E (lift3 (rep w))) = 0} := by
  obtain ⟨E,a,b,c,ep,eq⟩ := coordinates Q p np hp smooth
  have n : ¬ ∃ u v : K, ∀ x y z, x*z+q a b c x y = x*(z+u*x+v*y) := by
    rintro ⟨u,v,h⟩
    let l (i : Fin 3) : Plane K →ₗ[K] K := (LinearMap.proj i).comp E.symm.toLinearMap
    apply irr
    refine ⟨l 0,l 2 + u • l 0 + v • l 1,?_⟩
    intro w
    obtain ⟨x,rfl⟩ := E.surjective w
    simp [eq,h,l]
  obtain ⟨triple,bijection⟩ := parametrise a b c n
  refine ⟨E,a,b,c,ep,?_,?_⟩
  · intro s t ht
    obtain ⟨k,hk,h⟩ := triple s t ht
    refine ⟨k,hk,?_⟩
    rw [h,← map_smul]
    congr 1
    ext i; fin_cases i <;> rfl
  · convert bijection using 1
    ext w
    cases w <;> simp [eq,lift3,rep,equation,q]

abbrev Vec := Fin 3 → ℂ
def circle (x : Vec) := x 0^2+x 1^2-3*x 2^2

lemma nonsplit : ¬ ∃ l m : Vec →ₗ[ℂ] ℂ, ∀ x, circle x = l x*m x := by
  rintro ⟨l,m,h⟩
  have hn : ker (l.prod m) ≠ ⊥ := ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have z : (l x,m x) = (0,0) := hx
  obtain ⟨a,b⟩ := Prod.mk.inj z
  have partials (y : Vec) : 2*x 0*y 0+2*x 1*y 1-6*x 2*y 2 = 0 := by
    have e : circle (x+y)-circle x-circle y = 0 := by simp [h,a,b]
    simp [circle] at e
    linear_combination e
  apply ne
  have u := partials ![1,0,0]
  have v := partials ![0,1,0]
  have w := partials ![0,0,1]
  norm_num at u v w
  ext i; fin_cases i <;> simp_all

lemma modThree (x y : ℤ) (h : 3 ∣ x^2+y^2) : 3 ∣ x ∧ 3 ∣ y := by
  have test : ∀ a b : ZMod 3, a^2+b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have e : ((x^2+y^2 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at e
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using test _ _ e

lemma integers (x y z : ℤ) (h : x^2+y^2 = 3*z^2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases hz : z = 0
  · subst z
    exact ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x],rfl⟩
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := modThree x y ⟨_,h⟩
  have nine : z^2 = 3*(a^2+b^2) := by linarith
  obtain ⟨c,rfl⟩ := (modThree z 0 (by simp [nine])).1
  obtain ⟨ha,hb,hc⟩ := integers a b c (by linarith)
  simp [ha,hb,hc]
termination_by z.natAbs
decreasing_by omega

/-- geo.projective.false-conic.witness. Clear denominators and remove common factors of three. -/
theorem witness : (¬ ∃ l m : Vec →ₗ[ℂ] ℂ, ∀ x, circle x = l x*m x) ∧
    (∀ x y z : ℚ, x^2+y^2 = 3*z^2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    Infinite (Option ℚ) := by
  refine ⟨nonsplit,?_,inferInstance⟩
  intro x y z h
  let D : ℚ := x.den*y.den*z.den
  have hd : D ≠ 0 := by unfold D; positivity
  let a : ℤ := x.num*y.den*z.den
  let b : ℤ := y.num*x.den*z.den
  let c : ℤ := z.num*x.den*y.den
  have ha : (a : ℚ) = x*D := by simp [a,D,← Rat.mul_den_eq_num]; ring
  have hb : (b : ℚ) = y*D := by simp [b,D,← Rat.mul_den_eq_num]; ring
  have hc : (c : ℚ) = z*D := by simp [c,D,← Rat.mul_den_eq_num]; ring
  have e : (a : ℚ)^2+b^2 = 3*c^2 := by rw [ha,hb,hc]; linear_combination D^2*h
  obtain ⟨u,v,w⟩ := integers a b c (by exact_mod_cast e)
  rw [u] at ha
  rw [v] at hb
  rw [w] at hc
  simp [hd,eq_comm (a:= (0:ℚ))] at ha hb hc
  exact ⟨ha,hb,hc⟩
end Arche.Lessons.ProjectivePlanes.ConicParametrised
