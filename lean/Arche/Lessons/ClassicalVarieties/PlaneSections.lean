import Arche.Lessons.ClassicalVarieties.CubicForms
import Arche.Lessons.ClassicalVarieties.Frames

/-!
# Plane sections of a smooth cubic surface

geo.classical-varieties.plane-sections.proof. The restriction of `F` to a plane `E` is the
function `x ↦ F(x)` on `E`, and linear forms on `E` are elements of `Dual K E`.
-/

namespace Arche.Lessons.ClassicalVarieties.PlaneSections

open MvPolynomial (eval pderiv)
open Module Submodule Shared CubicForms Frames

variable {K : Type*} [Field K]

section Abstract

variable {V : Type*} [AddCommGroup V] [Module K V] {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K}

/-- Step 1: if the cubic is 0 on a subspace, the derivative at a point of it is 0 there. -/
theorem flat [CharZero K] (H : Sym T) {L : Submodule K V} (h : ∀ x ∈ L, T x x x = 0) {p x : V}
    (hp : p ∈ L) (hx : x ∈ L) : T p p x = 0 :=
  (H.zero2 p x fun a b => h _ (L.add_mem (L.smul_mem a hp) (L.smul_mem b hx))).2.1

/-- Step 2: along a double line of a plane section all derivatives in the plane are 0. -/
theorem along [CharZero K] (H : Sym T) {E : Submodule K V} {l m : E →ₗ[K] K}
    (h : ∀ x : E, T x x x = l x ^ 2 * m x) {p : E} (hp : l p = 0) (v : E) : T p p v = 0 := by
  have e : ∀ s : K, T p p p + 3 * s * T p p v + 3 * s ^ 2 * T p v v + s ^ 3 * T v v v =
      (s * l v) ^ 2 * (m p + s * m v) := by
    intro s
    have h1 := h ((1 : K) • p + s • v)
    rw [coe_add, coe_smul, coe_smul, H.cube2] at h1
    simp only [map_add, map_smul, smul_eq_mul, hp] at h1
    linear_combination h1
  have e0 := e 0
  have e1 := e 1
  have e2 := e (-1)
  have e3 := e 2
  have : 18 * T p p v = 0 := by linear_combination 6 * e1 - 2 * e2 - e3 - 3 * e0
  simpa using this

/-- Step 2: a plane section of a smooth cubic surface is not divisible by a square. -/
theorem no_square [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] (hV : finrank K V = 4)
    (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {E : Submodule K V}
    (hE : finrank K E = 3) {l m : E →ₗ[K] K} (hl : l ≠ 0)
    (h : ∀ x : E, T x x x = l x ^ 2 * m x) : False := by
  have hk : finrank K (LinearMap.ker l) = 2 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    omega
  obtain ⟨x, y, li, hxy⟩ := pair hk
  have hx : l x = 0 := by
    have : x ∈ LinearMap.ker l := hxy ▸ subset_span (by simp)
    exact this
  have hy : l y = 0 := by
    have : y ∈ LinearMap.ker l := hxy ▸ subset_span (by simp)
    exact this
  obtain ⟨u, hu⟩ : ∃ u : V, u ∉ E := by
    by_contra hc
    push Not at hc
    have : E = ⊤ := by ext v; simp [hc v]
    rw [this, finrank_top] at hE
    omega
  -- the derivative across the plane is a form of degree 2 on the double line
  obtain ⟨a, b, hab, e⟩ := quad_zero (T x x u) (2 * T x y u) (T y y u)
  set p : E := a • x + b • y with hpdef
  have hp : l p = 0 := by simp [hpdef, hx, hy]
  have hpu : T p p u = 0 := by
    have := H.square2 a b (x : V) (y : V) u
    simp only [hpdef, coe_add, coe_smul]
    rw [this]; linear_combination e
  have hsup : E ⊔ span K {u} = ⊤ := by
    apply eq_top_of_finrank_eq
    have h1 : finrank K E < finrank K (E ⊔ span K {u} : Submodule K V) := by
      apply finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne le_sup_left fun e => hu ?_
      rw [e]
      exact (le_sup_right : span K {u} ≤ _) (mem_span_singleton_self u)
    have h2 := Submodule.finrank_le (E ⊔ span K {u})
    omega
  have : (p : V) = 0 := by
    refine sm _ fun v => ?_
    have hv : v ∈ E ⊔ span K {u} := hsup ▸ trivial
    obtain ⟨v1, h1, v2, h2, rfl⟩ := mem_sup.mp hv
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp h2
    rw [map_add, map_smul, along H h hp ⟨v1, h1⟩, hpu]
    simp
  exact comb_ne_zero li hab (by exact_mod_cast this)

/-- If a plane section is a product of three linear forms, they are not 0 and no two of them
are proportional. -/
theorem factors [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] (hV : finrank K V = 4)
    (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {E : Submodule K V}
    (hE : finrank K E = 3) {l₁ l₂ l₃ : E →ₗ[K] K}
    (h : ∀ x : E, T x x x = l₁ x * l₂ x * l₃ x) :
    (l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ l₃ ≠ 0) ∧ LinearMap.ker l₁ ≠ LinearMap.ker l₂ ∧
      LinearMap.ker l₁ ≠ LinearMap.ker l₃ ∧ LinearMap.ker l₂ ≠ LinearMap.ker l₃ := by
  obtain ⟨l, hl⟩ : ∃ l : E →ₗ[K] K, l ≠ 0 := by
    have : Nontrivial E := nontrivial_of_finrank_pos (R := K) (by omega)
    exact exists_ne 0
  have n1 : l₁ ≠ 0 := fun e => no_square hV H sm hE (m := 0) hl (by simp [h, e])
  have n2 : l₂ ≠ 0 := fun e => no_square hV H sm hE (m := 0) hl (by simp [h, e])
  have n3 : l₃ ≠ 0 := fun e => no_square hV H sm hE (m := 0) hl (by simp [h, e])
  refine ⟨⟨n1, n2, n3⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨c, rfl⟩ := proportional e.le
    exact no_square hV H sm hE (m := c • l₃) n1 (fun x => by rw [h]; simp; ring)
  · obtain ⟨c, rfl⟩ := proportional e.le
    exact no_square hV H sm hE (m := c • l₂) n1 (fun x => by rw [h]; simp; ring)
  · obtain ⟨c, rfl⟩ := proportional e.le
    exact no_square hV H sm hE (m := c • l₁) n2 (fun x => by rw [h]; simp; ring)

/-- The line of the plane `E` that a linear form on `E` defines. -/
def zeros {E : Submodule K V} (l : E →ₗ[K] K) : Submodule K V := (LinearMap.ker l).map E.subtype

theorem mem_zeros {E : Submodule K V} (l : E →ₗ[K] K) (x : V) :
    x ∈ zeros l ↔ ∃ h : x ∈ E, l ⟨x, h⟩ = 0 := by
  simp [zeros]

theorem zeros_inj {E : Submodule K V} {l m : E →ₗ[K] K} :
    zeros l = zeros m ↔ LinearMap.ker l = LinearMap.ker m :=
  (map_injective_of_injective E.injective_subtype).eq_iff

/-- The lines in a plane section that is a product of three linear forms. -/
theorem lines_of_product [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    (hV : finrank K V = 4)
    (H : Sym T) (sm : ∀ x, (∀ v, T x x v = 0) → x = 0) {E : Submodule K V}
    (hE : finrank K E = 3) {l₁ l₂ l₃ : E →ₗ[K] K}
    (h : ∀ x : E, T x x x = l₁ x * l₂ x * l₃ x) :
    {L : Submodule K V | (finrank K L = 2 ∧ ∀ x ∈ L, T x x x = 0) ∧ L ≤ E} =
      {zeros l₁, zeros l₂, zeros l₃} ∧
    zeros l₁ ≠ zeros l₂ ∧ zeros l₁ ≠ zeros l₃ ∧ zeros l₂ ≠ zeros l₃ := by
  obtain ⟨⟨n1, n2, n3⟩, k1, k2, k3⟩ := factors hV H sm hE h
  have rk : ∀ l : E →ₗ[K] K, l ≠ 0 → finrank K (zeros l) = 2 := by
    intro l hl
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    rw [zeros, finrank_map_subtype_eq]
    omega
  refine ⟨?_, by rwa [Ne, zeros_inj], by rwa [Ne, zeros_inj], by rwa [Ne, zeros_inj]⟩
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hL, z⟩, hLE⟩
    have key : ∀ l : E →ₗ[K] K, l ≠ 0 → l ∘ₗ inclusion hLE = 0 → L = zeros l := by
      intro l hl e
      apply eq_of_le_of_finrank_eq
      · intro x hx
        exact (mem_zeros l x).mpr ⟨hLE hx, LinearMap.congr_fun e ⟨x, hx⟩⟩
      · rw [hL, rk l hl]
    rcases one_zero (l₁ ∘ₗ inclusion hLE) (l₂ ∘ₗ inclusion hLE) (l₃ ∘ₗ inclusion hLE)
      (fun x => by
        have := h (inclusion hLE x)
        rw [coe_inclusion, z _ x.2] at this
        exact this.symm) with e | e | e
    exacts [.inl (key _ n1 e), .inr (.inl (key _ n2 e)), .inr (.inr (key _ n3 e))]
  · have key : ∀ l : E →ₗ[K] K, l ≠ 0 → (∀ x : E, l x = 0 → T x x x = 0) →
        (finrank K (zeros l) = 2 ∧ ∀ x ∈ zeros l, T x x x = 0) ∧ zeros l ≤ E := by
      intro l hl e
      refine ⟨⟨rk l hl, fun x hx => ?_⟩, fun x hx => ?_⟩
      · obtain ⟨hx, e'⟩ := (mem_zeros l x).mp hx
        exact e ⟨x, hx⟩ e'
      · exact ((mem_zeros l x).mp hx).1
    rintro (rfl | rfl | rfl)
    · exact key _ n1 fun x e => by rw [h, e]; ring
    · exact key _ n2 fun x e => by rw [h, e]; ring
    · exact key _ n3 fun x e => by rw [h, e]; ring

/-- Step 3: a plane section that is 0 on two different lines is a product of three linear
forms, and the first two define these lines. -/
theorem split [CharZero K] [FiniteDimensional K V] (H : Sym T)
    {E L M : Submodule K V} (hE : finrank K E = 3) (hL : finrank K L = 2) (hM : finrank K M = 2)
    (zL : ∀ x ∈ L, T x x x = 0) (zM : ∀ x ∈ M, T x x x = 0) (ne : L ≠ M) (LE : L ≤ E)
    (ME : M ≤ E) :
    ∃ l₁ l₂ l₃ : E →ₗ[K] K, zeros l₁ = L ∧ zeros l₂ = M ∧
      ∀ x : E, T x x x = l₁ x * l₂ x * l₃ x := by
  -- a basis of `E`: a common point, a point of `M` and a point of `L`
  have nLM : ¬ M ≤ L := fun e => ne (eq_of_le_of_finrank_eq e (by omega)).symm
  have nML : ¬ L ≤ M := fun e => ne (eq_of_le_of_finrank_eq e (by omega))
  obtain ⟨y, yM, yL⟩ := Set.not_subset.mp nLM
  obtain ⟨z, zL', zM'⟩ := Set.not_subset.mp nML
  have hinf : L ⊓ M ≠ ⊥ := by
    intro e
    have h1 := finrank_sup_add_finrank_inf_eq L M
    have h2 := finrank_mono (sup_le LE ME)
    rw [e, finrank_bot] at h1
    omega
  obtain ⟨x, ⟨xL, xM⟩, x0⟩ := exists_mem_ne_zero_of_ne_bot hinf
  have li : LinearIndependent K
      ![(⟨x, LE xL⟩ : E), (⟨y, ME yM⟩ : E), (⟨z, LE zL'⟩ : E)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Subtype.ext_iff, coe_add,
      coe_smul, coe_zero] at hg
    have g1 : g 1 = 0 := by
      by_contra n
      apply yL
      have : y = (-(g 1)⁻¹ * g 0) • x + (-(g 1)⁻¹ * g 2) • z := by
        have e : g 1 • y = -(g 0 • x) - g 2 • z := by linear_combination (norm := module) hg
        rw [← inv_smul_smul₀ n y, e]; module
      rw [this]
      exact L.add_mem (L.smul_mem _ xL) (L.smul_mem _ zL')
    have g2 : g 2 = 0 := by
      by_contra n
      apply zM'
      have : z = (-(g 2)⁻¹ * g 0) • x + (-(g 2)⁻¹ * g 1) • y := by
        have e : g 2 • z = -(g 0 • x) - g 1 • y := by linear_combination (norm := module) hg
        rw [← inv_smul_smul₀ n z, e]; module
      rw [this]
      exact M.add_mem (M.smul_mem _ xM) (M.smul_mem _ yM)
    have g0 : g 0 = 0 := by
      rw [g1, g2] at hg
      simpa [x0] using hg
    intro i; fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [hE])
  have co : ∀ v : E, (v : V) = b.coord 0 v • x + b.coord 1 v • y + b.coord 2 v • z := by
    intro v
    have := congrArg (Subtype.val) (b.sum_repr v)
    rw [← this]
    simp [Fin.sum_univ_succ, b, add_assoc]
  refine ⟨b.coord 1, b.coord 2,
    (6 * T x y z) • b.coord 0 + (3 * T y y z) • b.coord 1 + (3 * T y z z) • b.coord 2,
    ?_, ?_, ?_⟩
  · ext v
    rw [mem_zeros]
    constructor
    · rintro ⟨hv, e⟩
      have := co ⟨v, hv⟩
      rw [e] at this
      simp only [zero_smul, add_zero] at this
      rw [this]
      exact L.add_mem (L.smul_mem _ xL) (L.smul_mem _ zL')
    · intro hv
      refine ⟨LE hv, ?_⟩
      by_contra n
      apply yL
      have e := co ⟨v, LE hv⟩
      have : b.coord 1 ⟨v, LE hv⟩ • y ∈ L := by
        have e2 : b.coord 1 ⟨v, LE hv⟩ • y =
            v - b.coord 0 ⟨v, LE hv⟩ • x - b.coord 2 ⟨v, LE hv⟩ • z := by
          linear_combination (norm := module) -e
        rw [e2]
        exact L.sub_mem (L.sub_mem hv (L.smul_mem _ xL)) (L.smul_mem _ zL')
      exact (L.smul_mem_iff n).mp this
  · ext v
    rw [mem_zeros]
    constructor
    · rintro ⟨hv, e⟩
      have := co ⟨v, hv⟩
      rw [e] at this
      simp only [zero_smul, add_zero] at this
      rw [this]
      exact M.add_mem (M.smul_mem _ xM) (M.smul_mem _ yM)
    · intro hv
      refine ⟨ME hv, ?_⟩
      by_contra n
      apply zM'
      have e := co ⟨v, ME hv⟩
      have : b.coord 2 ⟨v, ME hv⟩ • z ∈ M := by
        have e2 : b.coord 2 ⟨v, ME hv⟩ • z =
            v - b.coord 0 ⟨v, ME hv⟩ • x - b.coord 1 ⟨v, ME hv⟩ • y := by
          linear_combination (norm := module) -e
        rw [e2]
        exact M.sub_mem (M.sub_mem hv (M.smul_mem _ xM)) (M.smul_mem _ yM)
      exact (M.smul_mem_iff n).mp this
  · intro v
    obtain ⟨-, a1, a2, a3⟩ := H.zero2 x z fun a c =>
      zL _ (L.add_mem (L.smul_mem a xL) (L.smul_mem c zL'))
    obtain ⟨a0, a4, a5, a6⟩ := H.zero2 x y fun a c =>
      zM _ (M.add_mem (M.smul_mem a xM) (M.smul_mem c yM))
    rw [co v, H.cube3, a0, a1, a2, a3, a4, a5, a6]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

end Abstract

variable [CharZero K] [IsAlgClosed K]

/-- geo.classical-varieties.plane-sections.proof. For every smooth form `F` of degree 3 in four
variables: the tangent plane is a plane and contains its point, and (a), (b), (c). -/
theorem plane_sections (F : MvPolynomial (Fin 4) K) (hF : F.IsHomogeneous 3) (sm : Smooth F) :
    (∀ p, p ≠ 0 → eval p F = 0 → IsPlane (tangent F p) ∧ p ∈ tangent F p ∧
      ∀ L ∈ linesOn F, p ∈ L → L ≤ tangent F p) ∧
    (∀ E, IsPlane E → ¬ ZeroOn F E ∧
      ¬ ∃ l m : Dual K E, l ≠ 0 ∧ ∀ x : E, eval (x : Fin 4 → K) F = l x ^ 2 * m x) ∧
    (∀ E, IsPlane E → ∀ L ∈ linesOn F, ∀ M ∈ linesOn F, L ≠ M → L ≤ E → M ≤ E →
      {N ∈ linesOn F | N ≤ E}.ncard = 3 ∧
      ∃ l₁ l₂ l₃ : Dual K E, (∀ x : E, eval (x : Fin 4 → K) F = l₁ x * l₂ x * l₃ x) ∧
        zeros l₁ = L ∧ zeros l₂ = M ∧
        {N ∈ linesOn F | N ≤ E} = {zeros l₁, zeros l₂, zeros l₃}) := by
  have hV : finrank K (Fin 4 → K) = 4 := by simp
  have H := polar_sym F
  have sm' := (smooth_iff hF).mp sm
  refine ⟨fun p p0 hp => ⟨?_, ?_, fun L hL pL x hx => ?_⟩, fun E hE => ⟨fun z => ?_, ?_⟩,
    fun E hE L hL M hM ne LE ME => ?_⟩
  · -- the tangent plane is the kernel of a linear form that is not 0
    have n : polar F p p ≠ 0 := fun e => p0 (sm' p fun v => by rw [e]; rfl)
    have e : tangent F p = LinearMap.ker (polar F p p) := by
      ext x; rw [mem_tangent_iff hF, LinearMap.mem_ker]
    have := Module.Dual.finrank_ker_add_one_of_ne_zero n
    rw [IsPlane, e]; omega
  · rw [mem_tangent_iff hF, ← eval_eq hF, hp]
  · rw [mem_tangent_iff hF]
    exact flat H ((zeroOn_iff hF L).mp hL.2) pL hx
  · obtain ⟨l, hl⟩ : ∃ l : E →ₗ[K] K, l ≠ 0 := by
      have : Nontrivial E := nontrivial_of_finrank_pos (R := K) (by rw [hE]; omega)
      exact exists_ne 0
    exact no_square hV H sm' hE (m := 0) hl fun x => by
      rw [(zeroOn_iff hF E).mp z x x.2]; simp
  · rintro ⟨l, m, hl, h⟩
    exact no_square hV H sm' hE hl fun x => by rw [← eval_eq hF, h]
  · obtain ⟨l₁, l₂, l₃, h1, h2, h⟩ := split H hE hL.1 hM.1 ((zeroOn_iff hF L).mp hL.2)
      ((zeroOn_iff hF M).mp hM.2) ne LE ME
    obtain ⟨e, k1, k2, k3⟩ := lines_of_product hV H sm' hE h
    have e' : {N ∈ linesOn F | N ≤ E} = {zeros l₁, zeros l₂, zeros l₃} := by
      rw [← e]
      ext N
      simp only [linesOn, IsLine, zeroOn_iff hF, Set.mem_ofPred_eq]
    refine ⟨?_, l₁, l₂, l₃, fun x => by rw [eval_eq hF, h], h1, h2, e'⟩
    rw [e', Set.ncard_eq_three]
    exact ⟨_, _, _, k1, k2, k3, rfl⟩

end Arche.Lessons.ClassicalVarieties.PlaneSections
