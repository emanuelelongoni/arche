import Arche.Lessons.GeoRiemannRoch.RiemannRoch

/-! `x.geo.riemann-roch.genus-two.solution`: the quotient of two holomorphic forms on a surface of
genus two, and its ramification points. -/

open Set Module Complex Filter Topology
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.GenusTwo
open Shared Lift Mero Arche.Lessons.GeoRiemannRoch.Finite Spaces Effective Canonical RiemannRoch

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The divisor of the poles of `f`, with positive coefficients. -/
def poles (f : Chart X → ℂ → ℂ) : X →₀ ℤ := (dv f).mapRange (fun n => max (-n) 0) (by simp)
/-- The divisor of the zeros of `f`. -/
def zeros (f : Chart X → ℂ → ℂ) : X →₀ ℤ := (dv f).mapRange (fun n => max n 0) (by simp)

/-- The degree of the map `f : X → ℂ ∪ {∞}`: the number of poles, counted with their orders. By
`degree_value` the map takes every value as often. -/
def degree (f : Chart X → ℂ → ℂ) : ℤ := deg (poles f)

open Classical in
/-- The ramification index `e_p`: the order of the pole at `p`, or the order of the zero of
`f - f(p)` at `p`. -/
def ram (f : Chart X → ℂ → ℂ) (p : X) : ℤ :=
  if dv f p < 0 then -dv f p else dv (minus f (f (ph p) (pt p))) p

lemma poles_nonneg (f : Chart X → ℂ → ℂ) : 0 ≤ poles f := fun x => by simp [poles]
lemma zeros_nonneg (f : Chart X → ℂ → ℂ) : 0 ≤ zeros f := fun x => by simp [zeros]
lemma split (f : Chart X → ℂ → ℂ) : dv f = zeros f - poles f := by
  ext x; simp only [_root_.sub_apply, zeros, poles, Finsupp.mapRange_apply]; omega

lemma point_le {D : X →₀ ℤ} (h : 0 ≤ D) (x : X) : D x ≤ deg D := by
  by_cases hx : x ∈ D.support
  · exact Finset.single_le_sum (f := fun x => D x) (fun y _ => h y) hx
  · rw [Finsupp.notMem_support_iff.1 hx]; exact Finset.sum_nonneg fun y _ => h y

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

lemma deg_mono {D E : X →₀ ℤ} (h : D ≤ E) : deg D ≤ deg E := by
  have : 0 ≤ deg (E - D) := Finset.sum_nonneg fun x _ => sub_nonneg.2 h x
  rw [deg_sub] at this; omega

/-- A function without poles is constant. -/
lemma degree_ne {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (nc : f ∉ Submodule.span ℂ {one}) :
    f ≠ 0 ∧ 0 < degree f := by
  have f0 : f ≠ 0 := by rintro rfl; exact nc (zero_mem _)
  refine ⟨f0, ?_⟩
  by_contra k
  refine nc ?_
  rw [← const_eq]
  refine ⟨hf, fun x => ?_⟩
  have h1 := point_le (poles_nonneg f) x
  have : 0 ≤ dv f x := by
    simp only [poles, Finsupp.mapRange_apply] at h1
    change ¬ 0 < deg (poles f) at k
    simp only [poles] at k; omega
  rw [dv_spec hf f0]; simpa using this

/-- A constant has no poles. -/
lemma degree_const {f : Chart X → ℂ → ℂ} (k : f ∈ Submodule.span ℂ {one}) : degree f = 0 := by
  rw [← const_eq] at k
  have : poles f = 0 := by
    ext x
    by_cases f0 : f = 0
    · have : dv f x = 0 := by
        by_cases l : {x : X | (ord f x).untop₀ ≠ 0}.Finite
        · rw [dv, dite_eq_left l]; change (ord f x).untop₀ = 0; rw [f0, ord_zero]; rfl
        · rw [dv, dite_eq_right l]; rfl
      simp [poles, this]
    · have o := k.2 x
      rw [dv_spec k.1 f0] at o
      have : 0 ≤ dv f x := by simpa using o
      simp [poles, this]
  rw [degree, this]; simp [deg]

/-- For a function `f` that is not constant, `f - b` is not `0` and has the poles of `f`. -/
lemma minus_poles {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (nc : f ∉ Submodule.span ℂ {one}) (b : ℂ) :
    minus f b ≠ 0 ∧ poles (minus f b) = poles f := by
  have f0 := (degree_ne hf nc).1
  have m := minus_mem hf b
  have m0 : minus f b ≠ 0 := by
    intro k
    refine nc (Submodule.mem_span_singleton.2 ⟨b, ?_⟩)
    have : f + (-b) • one = 0 := k
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this; exact this.symm
  refine ⟨m0, Finsupp.ext fun x => ?_⟩
  obtain ⟨h1, h2⟩ := minus_ord hf b x
  rw [dv_spec m m0, dv_spec hf f0] at h1 h2
  have h1 : dv f x < 0 → dv (minus f b) x = dv f x := fun h => by
    exact_mod_cast h1 (by exact_mod_cast h)
  have h2 : 0 ≤ dv f x → 0 ≤ dv (minus f b) x := fun h => by
    exact_mod_cast h2 (by exact_mod_cast h)
  simp only [poles, Finsupp.mapRange_apply]; omega

/-- Each value is taken as often as there are poles. -/
lemma degree_value {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (nc : f ∉ Submodule.span ℂ {one}) (b : ℂ) :
    deg (zeros (minus f b)) = degree f := by
  obtain ⟨m0, e⟩ := minus_poles hf nc b
  have := deg_principal (minus_mem hf b) m0
  rw [split, deg_sub, e] at this
  rw [degree]; omega

/-- **Step 1**: if there are holomorphic forms, no function has the degree `1`. -/
theorem no_degree_one (g : 1 ≤ finrank ℂ (Ω X)) {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) :
    degree f ≠ 1 := by
  classical
  intro h
  have f0 : f ≠ 0 := by rintro rfl; rw [degree_const (zero_mem _)] at h; omega
  -- there is only one pole, and it is simple
  obtain ⟨x, hx⟩ : ∃ x, 0 < poles f x := by
    by_contra k
    push Not at k
    have : deg (poles f) ≤ 0 := Finset.sum_nonpos fun x _ => k x
    rw [degree] at h; omega
  have sum : ∀ y, y ≠ x → poles f x + poles f y ≤ 1 := fun y hy =>
    (ge_two (Ne.symm hy) fun z _ => poles_nonneg f z).trans h.le
  have one' : poles f x ≤ 1 := (point_le (poles_nonneg f) x).trans h.le
  have ox : ord f x = (-1 : ℤ) := by
    rw [dv_spec hf f0]
    simp only [poles, Finsupp.mapRange_apply] at hx one'
    exact_mod_cast (by omega : dv f x = -1)
  have off : ∀ y, y ≠ x → 0 ≤ ord f y := fun y hy => by
    have h1 := sum y hy
    simp only [poles, Finsupp.mapRange_apply] at h1 hx
    rw [dv_spec hf f0]; exact_mod_cast (by omega : 0 ≤ dv f y)
  obtain ⟨d0, d⟩ := simple_pole hf ox off
  rw [canonical.2 _ (ddx_mem hf) d0] at d; omega

/-- `e_p - 1` is the order of `df` at `p`, plus twice the order of the pole there. -/
lemma ram_eq {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (nc : f ∉ Submodule.span ℂ {one}) :
    ddx f ≠ 0 ∧ ∀ p, 1 ≤ ram f p ∧ ram f p ≤ degree f ∧
      ram f p - 1 = dv (ddx f) p + 2 * poles f p := by
  have f0 := (degree_ne hf nc).1
  have key : ∀ p, 1 ≤ ram f p ∧ ram f p ≤ degree f ∧
      ord (ddx f) p = ((ram f p - 1 - 2 * poles f p : ℤ) : WithTop ℤ) := fun p => by
    by_cases h : dv f p < 0
    · have e : ram f p = -dv f p := ite_eq_left h
      have q : poles f p = -dv f p := by
        simp only [poles, Finsupp.mapRange_apply]; omega
      refine ⟨by omega, by rw [e, ← q]; exact point_le (poles_nonneg f) p, ?_⟩
      rw [ddx_ord hf h.ne (dv_spec hf f0 p), e, q]; congr 1; ring
    · have e : ram f p = dv (minus f (f (ph p) (pt p))) p := ite_eq_right h
      have q : poles f p = 0 := by simp only [poles, Finsupp.mapRange_apply]; omega
      have m := minus_mem hf (f (ph p) (pt p))
      obtain ⟨m0, -⟩ := minus_poles hf nc (f (ph p) (pt p))
      have z := minus_zero hf (y := p) (by
        rw [dv_spec hf f0]; exact_mod_cast (not_lt.1 h))
      rw [dv_spec m m0, ← e] at z
      have z : 1 ≤ ram f p := by exact_mod_cast z
      refine ⟨z, ?_, ?_⟩
      · rw [← degree_value hf nc (f (ph p) (pt p))]
        refine le_trans ?_ (point_le (zeros_nonneg _) p)
        rw [e]; simp only [zeros, Finsupp.mapRange_apply]; exact le_max_left _ _
      · rw [← minus_ddx hf (f (ph p) (pt p)), ddx_ord m (n := ram f p) (by omega)
          (by rw [e]; exact dv_spec m m0 p), q]; simp
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have d0 := ne_of_ord (key x).2.2
  refine ⟨d0, fun p => ⟨(key p).1, (key p).2.1, ?_⟩⟩
  have := (key p).2.2
  rw [dv_spec (ddx_mem hf) d0] at this
  have : dv (ddx f) p = ram f p - 1 - 2 * poles f p := by exact_mod_cast this
  omega

/-- **Step 2**: the quotient of two independent forms has the degree `2`. -/
theorem quotient (g : finrank ℂ (Ω X) = 2) {w₁ w₂ : Ω X} (li : LinearIndependent ℂ ![w₁, w₂]) :
    Mero.prod (inv w₁.1) w₂.1 ∈ Mer X 0 ∧ Mero.prod (inv w₁.1) w₂.1 ∉ Submodule.span ℂ {one} ∧
      degree (Mero.prod (inv w₁.1) w₂.1) = 2 := by
  have m1 : w₁.1 ∈ B 1 (0 : X →₀ ℤ) := by rw [omega_eq]; exact w₁.2
  have m2 : w₂.1 ∈ B 1 (0 : X →₀ ℤ) := by rw [omega_eq]; exact w₂.2
  have n1 : w₁.1 ≠ 0 := fun k => li.ne_zero 0 (Subtype.ext k)
  have n2 : w₂.1 ≠ 0 := fun k => li.ne_zero 1 (Subtype.ext k)
  obtain ⟨m, back⟩ := prod_inv (k := 0) m1.1 n1 (by simpa using m2.1)
  have nc : Mero.prod (inv w₁.1) w₂.1 ∉ Submodule.span ℂ {one} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have u : prod w₁.1 one = w₁.1 := by
      refine ext_near (by simpa using Mero.prod_mem m1.1 one_mem) m1.1 fun x => ?_
      filter_upwards [prod_near m1.1 one_mem (pt_mem x), one_near (pt_mem x)] with z h1 h2
      rw [h1, h2, mul_one]
    rw [← ha, prod_smul m1.1 one_mem, u] at back
    have := (LinearIndependent.pair_iff.1 li) a (-1) (Subtype.ext (by
      change a • w₁.1 + (-1:ℂ) • w₂.1 = 0
      rw [back]; simp))
    exact absurd this.2 (by norm_num)
  refine ⟨m, nc, ?_⟩
  have pos := (degree_ne m nc).2
  have ne1 := no_degree_one (by omega) m
  -- the poles are zeros of `ω₁`
  have d1 := canonical.2 _ m1.1 n1
  have dd := (dv_prod (inv_mem m1.1) m2.1 (dv_inv m1.1 n1).1 n2).2
  rw [(dv_inv m1.1 n1).2] at dd
  have le : poles (Mero.prod (inv w₁.1) w₂.1) ≤ dv w₁.1 := fun x => by
    have h1 := m1.2 x
    have h2 := m2.2 x
    rw [dv_spec m1.1 n1] at h1
    rw [dv_spec m2.1 n2] at h2
    have h1 : 0 ≤ dv w₁.1 x := by simpa using h1
    have h2 : 0 ≤ dv w₂.1 x := by simpa using h2
    simp only [poles, Finsupp.mapRange_apply, dd, _root_.add_apply, _root_.neg_apply]; omega
  have := deg_mono le
  rw [g] at d1
  rw [degree] at pos ne1 ⊢; push_cast at d1; omega

/-- **Step 3**: a function of degree `2` has six ramification points, all with the index `2`. -/
theorem six (g : finrank ℂ (Ω X) = 2) {f : Chart X → ℂ → ℂ} (hf : f ∈ Mer X 0) (h : degree f = 2)
    (nc : f ∉ Submodule.span ℂ {one}) :
    (∀ p, ram f p = 1 ∨ ram f p = 2) ∧ {p | ram f p = 2}.ncard = 6 := by
  classical
  obtain ⟨d0, r⟩ := ram_eq hf nc
  have two : ∀ p, ram f p = 1 ∨ ram f p = 2 := fun p => by have := r p; omega
  refine ⟨two, ?_⟩
  let E : X →₀ ℤ := dv (ddx f) + poles f + poles f
  have hE : ∀ p, E p = ram f p - 1 := fun p => by
    simp only [E, _root_.add_apply]; have := (r p).2.2; omega
  have dE : deg E = 6 := by
    rw [deg_add, deg_add, canonical.2 _ (ddx_mem hf) d0, g, show deg (poles f) = 2 from h]; norm_num
  have s : {p | ram f p = 2} = E.support := by
    ext p
    simp only [mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, hE]
    have := two p; omega
  have c : deg E = E.support.card := by
    rw [deg, Finsupp.sum, Finset.card_eq_sum_ones]; push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := Finsupp.mem_support_iff.1 hp
    rw [hE] at h1 ⊢; have := two p; omega
  rw [s, ncard_coe_finset]; omega

/-- `x.geo.riemann-roch.genus-two.solution`. Let `dim Ω(X) = 2`. (a) The quotient of two linearly
independent holomorphic forms is a meromorphic function of degree `2`. (b) A function of degree `2`
has exactly six ramification points, all with the index `2`. (c) If `dim Ω(X) ≥ 1`, no meromorphic
function has the degree `1`. -/
theorem genus_two (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    (finrank ℂ (Ω X) = 2 →
      (∀ w₁ w₂ : Ω X, LinearIndependent ℂ ![w₁, w₂] →
        Mero.prod (inv w₁.1) w₂.1 ∈ Mer X 0 ∧ degree (Mero.prod (inv w₁.1) w₂.1) = 2) ∧
      ∀ f ∈ Mer X 0, degree f = 2 →
        (∀ p, ram f p = 1 ∨ ram f p = 2) ∧ {p | ram f p = 2}.ncard = 6) ∧
    (1 ≤ finrank ℂ (Ω X) → ∀ f ∈ Mer X 0, degree f ≠ 1) := by
  refine ⟨fun g => ⟨fun w₁ w₂ li => ?_, fun f hf h => six g hf h fun k => ?_⟩, fun g f hf =>
    no_degree_one g hf⟩
  · obtain ⟨a, -, b⟩ := quotient g li; exact ⟨a, b⟩
  · rw [degree_const k] at h; omega

end Arche.Lessons.GeoRiemannRoch.GenusTwo
