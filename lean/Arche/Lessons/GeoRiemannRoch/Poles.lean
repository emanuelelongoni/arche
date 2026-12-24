import Arche.Lessons.GeoRiemannRoch.PrincipalParts

/-! `geo.riemann-roch.principal-parts.proof`: Step 4, the existence of functions and forms with
given poles, and the whole theorem. -/

open Set Topology Filter Complex Metric
open scoped ContDiff Manifold Real
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Poles
open Shared Forms Arche.Lessons.GeoRiemannRoch.Finite Dbar Residues Lift PrincipalParts

/-- `c₀ (z - p)⁻¹ + ⋯ + c_{n-1} (z - p)⁻ⁿ` -/
def polar {n : ℕ} (c : Fin n → ℂ) (p z : ℂ) : ℂ := ∑ k, c k * ((z - p)^(k.1 + 1))⁻¹

lemma pole_diff {p z : ℂ} (h : z ≠ p) (n : ℕ) : DifferentiableAt ℂ (fun z => ((z - p)^n)⁻¹) z :=
  ((differentiableAt_id.sub_const p).pow n).inv (pow_ne_zero _ (sub_ne_zero.2 h))

lemma polar_diff {n : ℕ} (c : Fin n → ℂ) (p : ℂ) :
    ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (polar c p) z := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact DifferentiableAt.fun_sum fun k _ => (pole_diff hz _).const_mul (c k)

lemma polar_mero {n : ℕ} (c : Fin n → ℂ) (p : ℂ) : MeromorphicAt (polar c p) p :=
  MeromorphicAt.fun_sum fun _ _ => (MeromorphicAt.const _ _).mul
    (((MeromorphicAt.id _).sub (MeromorphicAt.const _ _)).pow _).inv

/-- A combination that is not `0` has a pole. -/
lemma polar_order {n : ℕ} {c : Fin n → ℂ} (h : c ≠ 0) (p : ℂ) :
    meromorphicOrderAt (polar c p) p < 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  let T := Finset.univ.filter fun k => c k ≠ 0
  have hT : T.Nonempty := ⟨j, by simpa [T] using hj⟩
  let m := T.max' hT
  have hm : c m ≠ 0 := by simpa [T] using T.max'_mem hT
  have hi : ∀ k, m < k → c k = 0 := fun k hk => by
    by_contra h
    exact absurd (T.le_max' k (by simpa [T] using h)) (not_le.2 hk)
  let g : ℂ → ℂ := fun z => ∑ k, c k * (z - p)^(m.1 - k.1)
  have ag : AnalyticAt ℂ g p := Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  have g0 : g p = c m := by
    simp only [g, sub_self]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [zero_pow (by have : k.1 < m.1 := h; omega), mul_zero]
      · rw [hi k h, zero_mul]
    · simp
  have : meromorphicOrderAt (polar c p) p = ((-(m.1 + 1 : ℕ) : ℤ) : WithTop ℤ) := by
    refine (meromorphicOrderAt_eq_int_iff (polar_mero c p)).2 ⟨g, ag, by rwa [g0], ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : z - p ≠ 0 := sub_ne_zero.2 hz
    simp only [polar, g, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases le_or_gt k m with h | h
    · have h : k.1 ≤ m.1 := h
      have e : (z - p)^(m.1 + 1) = (z - p)^(m.1 - k.1) * (z - p)^(k.1 + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [zpow_neg, zpow_natCast, e]
      field_simp
    · rw [hi k h]; ring
  rw [this]; exact_mod_cast (by omega : (-(m.1 + 1 : ℕ) : ℤ) < 0)

lemma reg_order {a b : ℂ → ℂ} {p : ℂ} (hb : MeromorphicAt b p) (h : Reg (fun z => a z - b z) p) :
    MeromorphicAt a p ∧ (meromorphicOrderAt b p < 0 → meromorphicOrderAt a p < 0) := by
  obtain ⟨g, hg, e⟩ := h
  have e' : a =ᶠ[𝓝[≠] p] b + g := by
    filter_upwards [e] with z hz; simp only [Pi.add_apply]; rw [← hz]; ring
  refine ⟨(hb.add hg.meromorphicAt).congr e'.symm, fun h => ?_⟩
  rw [meromorphicOrderAt_congr e', meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt
    (h.trans_le hg.meromorphicOrderAt_nonneg)]
  exact h

lemma res_sum {ι : Type*} (T : Finset ι) {a : ι → ℂ → ℂ} {p : ℂ} (c : ι → ℂ)
    (h : ∀ i ∈ T, ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (a i) z) :
    res (fun z => ∑ i ∈ T, c i * a i z) p = ∑ i ∈ T, c i * res (a i) p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact res_analytic analyticAt_const
  | insert i T hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (fun z => ∑ i ∈ T, c i * a i z) z := by
      filter_upwards [(Filter.eventually_all_finset T).2 h2] with z hz
      exact DifferentiableAt.fun_sum fun j hj => (hz j hj).const_mul _
    have := res_lin h1 h3 (c i) 1
    simp only [Finset.sum_insert hi, ← ih h2]
    simpa using this

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The linear function `ω ↦ Res_x (b ω)`. -/
def resL (b : ℂ → ℂ) (x : X) (hb : ∀ᶠ z in 𝓝[≠] (pt x), DifferentiableAt ℂ b z) : Ω X →ₗ[ℂ] ℂ where
  toFun w := res (fun z => b z * w.1 (ph x) z) (pt x)
  map_add' u v := by
    have h := fun w : Ω X => punct_an (((w.2.1 (ph x)).analyticOnNhd (ph x).1.open_target) _ (pt_mem x))
    have := res_lin (hb.and (h u) |>.mono fun z h => h.1.mul h.2)
      (hb.and (h v) |>.mono fun z h => h.1.mul h.2) 1 1
    simp only [one_mul] at this
    refine Eq.trans ?_ this; congr 1; ext z
    change b z * (u.1 (ph x) z + v.1 (ph x) z) = b z * u.1 (ph x) z + b z * v.1 (ph x) z; ring
  map_smul' k u := by
    have h := fun w : Ω X => punct_an (((w.2.1 (ph x)).analyticOnNhd (ph x).1.open_target) _ (pt_mem x))
    have := res_lin (hb.and (h u) |>.mono fun z h => h.1.mul h.2)
      (hb.and (h u) |>.mono fun z h => h.1.mul h.2) k 0
    simp only [zero_mul, add_zero] at this
    refine Eq.trans ?_ this; congr 1; ext z
    change b z * (k * u.1 (ph x) z) = k * (b z * u.1 (ph x) z); ring

lemma resL_polar {n : ℕ} (c : Fin n → ℂ) (x : X) :
    resL (polar c (pt x)) x (polar_diff c _) =
      ∑ k, c k • resL (fun z => ((z - pt x)^(k.1 + 1))⁻¹) x (by
        filter_upwards [self_mem_nhdsWithin] with z hz using pole_diff hz _) := by
  ext w
  have h := punct_an (((w.2.1 (ph x)).analyticOnNhd (ph x).1.open_target) _ (pt_mem x))
  have := res_sum Finset.univ (a := fun (k : Fin n) z => ((z - pt x)^(k.1 + 1))⁻¹ * w.1 (ph x) z)
    (p := pt x) c fun k _ => by
      filter_upwards [self_mem_nhdsWithin, h] with z hz h using (pole_diff hz _).mul h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ this
  change res _ _ = _
  congr 1; ext z; simp only [polar, Finset.sum_mul, mul_assoc]

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- **Step 4**: `g + 1` coefficients and `g` conditions. -/
theorem exists_pole (x : X) : ∃ f : X → ℂ, HoloOff {x} f ∧
    MeromorphicAt (f ∘ (ph x).1.symm) (pt x) ∧ meromorphicOrderAt (f ∘ (ph x).1.symm) (pt x) < 0 := by
  have fin := finite_dim (X := X)
  let n := Module.finrank ℂ (Ω X) + 1
  let T : (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Ω X) := Fintype.linearCombination ℂ fun k : Fin n =>
    resL (fun z => ((z - pt x)^(k.1 + 1))⁻¹) x (by
      filter_upwards [self_mem_nhdsWithin] with z hz using pole_diff hz _)
  have ker := LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by
    rw [Subspace.dual_finrank_eq]; simp [n])
  obtain ⟨c, hc, c0⟩ := (Submodule.ne_bot_iff _).1 ker
  have hT : resL (polar c (pt x)) x (polar_diff c _) = 0 := by
    rw [resL_polar]; simpa [T, Fintype.linearCombination_apply] using hc
  obtain ⟨f, hf, reg⟩ := parts_suff (S := {x}) (b := fun _ => polar c (pt x)) (fun y hy => by
    rw [Finset.mem_singleton.1 hy]; exact polar_diff c _) fun w => by
      rw [Finset.sum_singleton]; exact LinearMap.congr_fun hT w
  obtain ⟨m, o⟩ := reg_order (polar_mero c _) (reg x (Finset.mem_singleton_self x))
  exact ⟨f, hf, m, o (polar_order c0 _)⟩

/-- `geo.riemann-roch.principal-parts.proof`. Let `S` be a finite set of points of a compact Riemann
surface, and for `x ∈ S` let `r x` and `s x` be meromorphic at the coordinate of `x` (the latter is
the coefficient of `dz`). (a) There is a meromorphic function `f`, holomorphic outside `S`, such that
`f - r x` is holomorphic at each `x ∈ S`, if and only if `∑ Res_x (r_x ω) = 0` for all holomorphic
forms `ω`. (b) There is a meromorphic form `s`, holomorphic outside `S`, such that `s - s_x` is
holomorphic at each `x ∈ S`, if and only if `∑ Res_x s_x = 0`. For each point there is a function
whose only pole is there, and for `x ≠ y` a form whose only poles are `dz/z` at `x` and `-dw/w` at `y`,
up to holomorphic forms. -/
theorem principal_parts (X : Type*) [DecidableEq X] [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    (∀ (S : Finset X) (r : X → ℂ → ℂ), (∀ x ∈ S, MeromorphicAt (r x) (pt x)) →
      ((∃ f : X → ℂ, HoloOff S f ∧ ∀ x ∈ S, MeromorphicAt (f ∘ (ph x).1.symm) (pt x) ∧
          Reg (fun z => f ((ph x).1.symm z) - r x z) (pt x)) ↔
        ∀ w : Ω X, ∑ x ∈ S, res (fun z => r x z * w.1 (ph x) z) (pt x) = 0)) ∧
    (∀ (S : Finset X) (a : X → ℂ → ℂ), (∀ x ∈ S, MeromorphicAt (a x) (pt x)) →
      ((∃ s, FormOff S s ∧ ∀ x ∈ S, MeromorphicAt (s (ph x)) (pt x) ∧
          Reg (fun z => s (ph x) z - a x z) (pt x)) ↔
        ∑ x ∈ S, res (a x) (pt x) = 0)) ∧
    (∀ x : X, ∃ f : X → ℂ, HoloOff {x} f ∧ MeromorphicAt (f ∘ (ph x).1.symm) (pt x) ∧
      meromorphicOrderAt (f ∘ (ph x).1.symm) (pt x) < 0) ∧
    ∀ x y : X, x ≠ y → ∃ s, FormOff {x, y} s ∧
      Reg (fun z => s (ph x) z - (z - pt x)⁻¹) (pt x) ∧
      Reg (fun z => s (ph y) z - -(z - pt y)⁻¹) (pt y) := by
  have pd : ∀ {b : ℂ → ℂ} {p : ℂ}, MeromorphicAt b p → ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ b z :=
    fun h => h.eventually_analyticAt.mono fun _ h => h.differentiableAt
  refine ⟨fun S r hr => ⟨?_, fun h => ?_⟩, fun S a ha => ⟨?_, fun h => ?_⟩, exists_pole,
    fun x y ne => ?_⟩
  · rintro ⟨f, hf, reg⟩ w
    exact parts_nec (fun x hx => pd (hr x hx)) hf (fun x hx => (reg x hx).2) w
  · obtain ⟨f, hf, reg⟩ := parts_suff (fun x hx => pd (hr x hx)) h
    exact ⟨f, hf, fun x hx => ⟨(reg_order (hr x hx) (reg x hx)).1, reg x hx⟩⟩
  · rintro ⟨s, hs, reg⟩
    rw [← residue_sum hs]
    exact Finset.sum_congr rfl fun x hx => (res_reg (pd (ha x hx)) (reg x hx).2).symm
  · obtain ⟨s, hs, reg⟩ := forms_suff (fun x hx => pd (ha x hx)) h
    exact ⟨s, hs, fun x hx => ⟨(reg_order (ha x hx) (reg x hx)).1, reg x hx⟩⟩
  · let a : X → ℂ → ℂ := fun t z => (if t = x then 1 else -1) * (z - pt t)⁻¹
    obtain ⟨s, hs, reg⟩ := forms_suff (S := {x, y}) (a := a) (fun t _ => by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have := (pole_diff hz 1).const_mul (if t = x then (1:ℂ) else -1)
        simp only [pow_one] at this; exact this) (by
        rw [Finset.sum_pair ne]; simp only [a, res_inv]; simp [ne.symm])
    refine ⟨s, hs, ?_, ?_⟩
    · simpa [a] using reg x (by simp)
    · simpa [a, ne.symm] using reg y (by simp)

end Arche.Lessons.GeoRiemannRoch.Poles
