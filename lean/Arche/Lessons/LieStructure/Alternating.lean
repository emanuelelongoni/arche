import Arche.Lessons.LieStructure.Linked

/-! `ring.lie-structure.weyl-character.proof`, step 5: the product of `D` and the character of `V(λ)`
is the alternating sum over the Weyl group. -/
namespace Arche.Lessons.LieStructure.Alternating
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights
  Reflections CasimirValue VermaCharacter LieStructure.Irreducible Finiteness Pieces
  LieStructure.Composition HighestWeight FormalSums Linked
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

/-- An element of the Weyl group is an isometry of the real span of the roots, and it belongs to the
Weyl group of the root system there. -/
lemma lift {w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H} (hw : w ∈ weyl hL hH) :
    letI := (core hL hH).toNormedAddCommGroup
    letI : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
    ∃ W ∈ RootSystems.Shared.weyl {x : E H | (x : Dual ℂ H) ∈ roots H},
      ∀ x : E H, (W x : Dual ℂ H) = w x := by
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  have hn (α x : E H) (hα : (α : Dual ℂ H) ∈ roots H) :
      ((RootSystems.Shared.n x α : ℝ) : ℂ) = (x : Dual ℂ H) (cow hL hH α) := by
    have ip (x y : E H) : ((inner ℝ x y : ℝ) : ℂ) = form hL hH x y := by
      obtain ⟨r, hr⟩ := real hL hH x.2 y.2
      change (((form hL hH x y).re : ℝ) : ℂ) = _
      rw [hr, Complex.ofReal_re]
    have ne : form hL hH α α ≠ 0 := by rw [form_eq]; exact root_ne hL hH hα
    rw [RootSystems.Shared.n]
    push_cast
    rw [ip, ip, ← cow_form hL hH hα, mul_div_cancel_right₀ _ ne]
  change ∃ W ∈ RootSystems.Shared.weyl {x : E H | (x : Dual ℂ H) ∈ roots H},
      ∀ x : E H, (W x : Dual ℂ H) = w x
  induction hw using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨α, hα, rfl⟩ := h
    let β : E H := ⟨α, Submodule.subset_span hα⟩
    refine ⟨RootSystems.Shared.s β, Subgroup.subset_closure ⟨β, hα, rfl⟩, fun x => ?_⟩
    rw [s_apply, ← hn β x hα, RootSystems.Shared.s_apply]
    rfl
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul u v _ _ hu hv =>
    obtain ⟨U, hU, eU⟩ := hu
    obtain ⟨V, hV, eV⟩ := hv
    refine ⟨U * V, mul_mem hU hV, fun x => ?_⟩
    change ((U (V x) : E H) : Dual ℂ H) = u (v x)
    rw [eU, eV]
  | inv u _ hu =>
    obtain ⟨U, hU, eU⟩ := hu
    refine ⟨U⁻¹, inv_mem hU, fun x => ?_⟩
    apply u.injective
    rw [← eU]
    change ((U (U⁻¹ x) : E H) : Dual ℂ H) = (u * u⁻¹) x
    rw [mul_inv_cancel]
    exact congrArg Subtype.val (U.apply_symm_apply x)

lemma weyl_root {w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H} (hw : w ∈ weyl hL hH) {β : Dual ℂ H}
    (hβ : β ∈ roots H) : w β ∈ roots H := by
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  obtain ⟨W, hW, e⟩ := lift hL hH hw
  have rs : RootSystems.Shared.IsRootSystem {x : E H | (x : Dual ℂ H) ∈ roots H} := (rootSystem hL hH).1
  have := rs.weyl_mem hW (α := ⟨β, Submodule.subset_span hβ⟩) hβ
  have h : ((W ⟨β, Submodule.subset_span hβ⟩ : E H) : Dual ℂ H) ∈ roots H := this
  rwa [e] at h

include hL hH in
/-- An element of the Weyl group is given by its values on the roots. -/
lemma ext_roots {w w' : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H} (h : ∀ β ∈ roots H, w β = w' β) : w = w' := by
  refine LinearEquiv.ext fun x => ?_
  have hx : x ∈ Submodule.span ℂ (roots H) := by rw [span_roots hL hH]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- The Weyl group is finite. -/
theorem weyl_finite : Finite (weyl hL hH) := by
  have := (roots_finite hH.1).to_subtype
  refine Finite.of_injective (β := roots H → roots H)
    (fun w β => ⟨w.1 β, weyl_root hL hH w.2 β.2⟩) fun w w' e => Subtype.ext ?_
  exact ext_roots hL hH fun β hβ => congrArg Subtype.val (congrFun e ⟨β, hβ⟩)

/-- Only the identity fixes a vector that is positive at all `h_i`. -/
theorem free (hs : IsSimpleSystem hL hH a P) {x : Dual ℂ H}
    (hx : ∀ i, ∃ z : ℤ, 0 < z ∧ x (cow hL hH (a i)) = z) {w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H}
    (hw : w ∈ weyl hL hH) (fix : w x = x) : w = 1 := by
  have hb := isBase hs
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  let Φ : Set (E H) := {x | (x : Dual ℂ H) ∈ roots H}
  have rs : RootSystems.Shared.IsRootSystem Φ := (rootSystem hL hH).1
  obtain ⟨v, reg, -, -, ran⟩ := hs
  obtain ⟨W, hW, e⟩ := lift hL hH hw
  have xE : x ∈ E H := mem_real hL hH hb fun i => by
    obtain ⟨z, -, hz⟩ := hx i
    exact ⟨z, by rw [hz]; norm_cast⟩
  have xC : (⟨x, xE⟩ : E H) ∈ RootSystems.WeylGroup.C Φ v := by
    intro α hα
    have : (α : Dual ℂ H) ∈ Set.range a := ran ▸ ⟨α, hα, rfl⟩
    obtain ⟨i, hi⟩ := this
    obtain ⟨z, z0, hz⟩ := hx i
    obtain ⟨p, p0, hp⟩ := rational_self hL hH (hb.sub (hb.mem i))
    have cf := cow_form hL hH (hb.sub (hb.mem i)) x
    rw [hz, hp] at cf
    change 0 < (form hL hH x α).re
    rw [← hi, show form hL hH x (a i) = (((z : ℝ) * p / 2 : ℝ) : ℂ) by
      push_cast; linear_combination -cf / 2, Complex.ofReal_re]
    have : (0 : ℝ) < z := by exact_mod_cast z0
    have : (0 : ℝ) < p := by exact_mod_cast p0
    positivity
  have fixW : W ⟨x, xE⟩ = ⟨x, xE⟩ := Subtype.ext (by rw [e]; exact fix)
  have W1 : W = 1 := RootSystems.WeylGroup.eq_one_of_C rs reg hW xC (by rw [fixW]; exact xC)
  refine ext_roots hL hH fun β hβ => ?_
  have := e ⟨β, Submodule.subset_span hβ⟩
  rw [W1] at this
  exact this.symm

omit [FiniteDimensional ℂ L] in
lemma sgn_ne (w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) : sgn w ≠ 0 := by
  intro z
  have := sgn_mul w w⁻¹
  rw [mul_inv_cancel, sgn_one, z, zero_mul] at this
  exact one_ne_zero this

lemma sgn_sq (hs : IsSimpleSystem hL hH a P) {w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H} (hw : w ∈ weyl hL hH) :
    sgn w * sgn w = 1 := by
  rw [weyl_eq hL hH hs] at hw
  induction hw using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; rw [sgn_s hL hH (isBase hs)]; norm_num
  | one => rw [sgn_one, one_mul]
  | mul u v _ _ hu hv => rw [sgn_mul]; linear_combination sgn v * sgn v * hu + hv
  | inv u _ hu =>
    have m : sgn u⁻¹ * sgn u = 1 := by rw [← sgn_mul, inv_mul_cancel, sgn_one]
    linear_combination (sgn u⁻¹ * sgn u + 1) * m - sgn u⁻¹ * sgn u⁻¹ * hu

/-- Step 5 without representations: an antisymmetric function supported on `P + ρ`. -/
lemma chamber (hs : IsSimpleSystem hL hH a P) {l : Dual ℂ H}
    (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) {Q : Dual ℂ H → ℂ}
    (supp : ∀ ν, Q ν ≠ 0 → ∃ μ ∈ linked hL hH a P l, ν = μ + rho P)
    (anti : ∀ w ∈ weyl hL hH, ∀ ν, Q (w ν) = sgn w * Q ν) {ν : Dual ℂ H} (hν : Q ν ≠ 0) :
    ∃ w ∈ weyl hL hH, w ν = l + rho P := by
  classical
  have hb := isBase hs
  let good (n : ℕ) : Prop := ∃ w ∈ weyl hL hH, ∃ k : ι → ℕ, ∑ i, k i = n ∧
    w ν = l + rho P - ∑ i, k i • a i
  have low (w) (hw : w ∈ weyl hL hH) : ∃ k : ι → ℕ, w ν = l + rho P - ∑ i, k i • a i ∧
      form hL hH (w ν) (w ν) = form hL hH (l + rho P) (l + rho P) := by
    obtain ⟨μ, ⟨⟨k, hk⟩, e⟩, h⟩ := supp (w ν) (by rw [anti w hw]; exact mul_ne_zero (sgn_ne w) hν)
    refine ⟨k, by rw [h, hk]; abel, ?_⟩
    rw [h]
    rwa [c, c, sub_left_inj] at e
  have ex : ∃ n, good n := by
    obtain ⟨k, hk, -⟩ := low 1 (one_mem _)
    exact ⟨_, 1, one_mem _, k, rfl, hk⟩
  obtain ⟨w, hw, k, hk, e⟩ := Nat.find_spec ex
  obtain ⟨h0, hh0⟩ := hb.level
  have intl (i) : ∃ z : ℤ, 0 < z ∧ (l + rho P) (cow hL hH (a i)) = z := by
    obtain ⟨m, hm⟩ := dom i
    exact ⟨m + 1, by omega, by rw [LinearMap.add_apply, hm, rho_cow hL hH hb]; push_cast; rfl⟩
  choose m m0 hm using intl
  choose z hz using cone_int hL hH hb (fun i => ⟨m i, hm i⟩) k
  rw [← e] at hz
  have nn (i) : 0 ≤ z i := by
    by_contra neg
    push Not at neg
    have hs' : s hL hH (a i) ∈ weyl hL hH := Subgroup.subset_closure ⟨a i, hb.sub (hb.mem i), rfl⟩
    obtain ⟨k', hk', -⟩ := low _ (mul_mem hs' hw)
    have mn := Nat.find_min' ex ⟨_, mul_mem hs' hw, k', rfl, hk'⟩
    have hk' : s hL hH (a i) (w ν) = _ := hk'
    have := congrArg (fun x : Dual ℂ H => x h0) hk'
    rw [s_apply, hz i, e] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, hh0, smul_eq_mul,
      mul_one, nsmul_eq_mul] at this
    have e : ((∑ i, k' i : ℕ) : ℤ) = ((∑ i, k i : ℕ) : ℤ) + z i := by
      have : (∑ i, (k' i : ℂ)) = ∑ i, (k i : ℂ) + z i := by linear_combination this
      push_cast
      exact_mod_cast this
    omega
  refine ⟨w, hw, ?_⟩
  obtain ⟨-, -, len⟩ := low w hw
  set σ := w ν
  choose p hp p' using fun i => rational_self hL hH (hb.sub (hb.mem i))
  have key : ((∑ i, (k i : ℝ) * (((m i + z i) * p i) / 2) : ℝ) : ℂ) = 0 := by
    have e1 : form hL hH (∑ i, k i • a i) (l + rho P + σ) = 0 := by
      have : ∑ i, k i • a i = l + rho P - σ := by rw [e]; abel
      rw [this]
      have c := form_comm hL hH (l + rho P) σ
      generalize l + rho P = τ at *
      simp only [form_eq, LinearMap.sub_apply, map_add] at c len ⊢
      linear_combination c - len
    rw [← e1, form_eq, LinearMap.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, ← form_eq, form_comm, nsmul_eq_mul]
    have := cow_form hL hH (hb.sub (hb.mem i)) (l + rho P + σ)
    rw [LinearMap.add_apply, hm, hz, p' i] at this
    rw [show form hL hH (l + rho P + σ) (a i) = (m i + z i) * p i / 2 by linear_combination -this / 2]
  have key : ∑ i, (k i : ℝ) * (((m i + z i) * p i) / 2) = 0 := by exact_mod_cast key
  have pos (i) : (0 : ℝ) < ((m i + z i) * p i) / 2 := by
    have h1 : (0 : ℝ) ≤ z i := by exact_mod_cast nn i
    have h2 : (0 : ℝ) < p i := by exact_mod_cast hp i
    have h3 : (0 : ℝ) < m i := by exact_mod_cast m0 i
    positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pos i).le).mp key
  rw [e, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have := (mul_eq_zero.mp (this i hi)).resolve_right (pos i).ne'
  rw [show k i = 0 by exact_mod_cast this, zero_smul]

/-- The alternating sum `∑ sgn(w) e^(w x)`. -/
noncomputable def alt (x : Dual ℂ H) : AddMonoidAlgebra ℂ (Dual ℂ H) :=
  ∑ᶠ w : weyl hL hH, sgn w.1 • ex (w.1 x)

open scoped Classical in
lemma alt_coeff (x ν : Dual ℂ H) [Fintype (weyl hL hH)] : (alt hL hH x).coeff ν =
    ∑ w : weyl hL hH, if w.1 x = ν then sgn w.1 else 0 := by
  rw [alt, finsum_eq_sum_of_fintype]
  simp [Finsupp.single_apply, eq_comm]

variable {hL hH}

/-- Step 5: `D ch V(λ) = ∑ sgn(w) e^(w(λ+ρ))`, as functions of the exponent. -/
theorem weyl_sum (hs : IsSimpleSystem hL hH a P) {κ : Type u} [Fintype κ] {x y : κ → L}
    (cas : IsCasimir hL hH P x y) {m : Dual ℂ H → Dual ℂ H → ℕ} (hm : IsMult (L := L) P m)
    {l : Dual ℂ H} (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m)
    (inv : ∀ w ∈ weyl hL hH, ∀ μ, m l (w μ) = m l μ) :
    act (D P) (fun ν => (m l ν : ℂ)) = fun ν => (alt hL hH (l + rho P)).coeff ν := by
  classical
  have hb := isBase hs
  have fin := linked_finite hL hH hb (l := l) fun i => by
    obtain ⟨m, hm⟩ := dom i
    exact ⟨m, by rw [hm]; norm_cast⟩
  have hF (μ) : μ ∈ fin.toFinset ↔ μ ∈ linked hL hH a P l := fin.mem_toFinset
  obtain ⟨C, C1, -, hC⟩ := inversion hb cas hm fin.toFinset hF _ l ((hF l).mpr (linked_self l)) rfl
  set Q := act (D P) (fun ν => (m l ν : ℂ)) with hQ
  have form (ν) : Q ν = ∑ μ ∈ fin.toFinset, if μ + rho P = ν then (C μ : ℂ) else 0 := by
    have : (fun ν => (m l ν : ℂ)) =
        ∑ μ ∈ fin.toFinset, (C μ : ℂ) • fun σ => (ways P (μ - σ) : ℂ) := by
      funext σ
      have := congrArg (fun z : ℤ => (z : ℂ)) (hC σ)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this
      exact this
    rw [hQ, this, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, verma hH hb, Pi.smul_apply]
    simp [Finsupp.single_apply, eq_comm]
  have supp (ν) (h : Q ν ≠ 0) : ∃ μ ∈ linked hL hH a P l, ν = μ + rho P := by
    rw [form] at h
    obtain ⟨μ, hμ, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨μ, (hF μ).mp hμ, (by by_contra no; exact ne (if_neg fun e => no e.symm))⟩
  have one : Q (l + rho P) = 1 := by
    rw [form, Finset.sum_eq_single l (fun μ _ ne => if_neg fun e => ne (add_left_injective _ e))
      (fun h => absurd ((hF l).mpr (linked_self l)) h), if_pos rfl, C1, Int.cast_one]
  have anti (w) (hw : w ∈ weyl hL hH) (ν) : Q (w ν) = sgn w * Q ν := by
    have h := act_move w.toAddEquiv (D P) (fun ν => (m l ν : ℂ)) ν
    have e : (fun x => (m l (w.toAddEquiv.symm x) : ℂ)) = fun ν => (m l ν : ℂ) := funext fun x => by
      have := inv w hw (w.symm x)
      rw [w.apply_symm_apply] at this
      exact congrArg Nat.cast this.symm
    rw [e, show move w.toAddEquiv (D P) = sgn w • D P from mv_D hL hH hs hw, map_smul] at h
    have h : sgn w * Q (w ν) = Q ν := h
    rw [← h, ← mul_assoc, sgn_sq hL hH hs hw, one_mul]
  have := weyl_finite hL hH
  have := Fintype.ofFinite (weyl hL hH)
  have intl (i) : ∃ z : ℤ, 0 < z ∧ (l + rho P) (cow hL hH (a i)) = z := by
    obtain ⟨m, hm⟩ := dom i
    exact ⟨m + 1, by omega, by rw [LinearMap.add_apply, hm, rho_cow hL hH hb]; push_cast; rfl⟩
  funext ν
  rw [alt_coeff]
  by_cases h : ∃ w : weyl hL hH, w.1 (l + rho P) = ν
  · obtain ⟨w, rfl⟩ := h
    rw [anti _ w.2, one, mul_one, Finset.sum_eq_single w _ (by simp), if_pos rfl]
    intro w' _ ne
    refine if_neg fun e => ne ?_
    have := free hL hH hs intl (mul_mem (inv_mem w.2) w'.2) (by
      change w.1.symm (w'.1 (l + rho P)) = _
      rw [e, w.1.symm_apply_apply])
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  · rw [Finset.sum_eq_zero fun w _ => if_neg fun e => h ⟨w, e⟩]
    by_contra ne
    obtain ⟨w, hw, e⟩ := chamber hL hH hs dom supp anti ne
    refine h ⟨⟨w⁻¹, inv_mem hw⟩, ?_⟩
    change w.symm _ = _
    rw [← e, w.symm_apply_apply]

end Arche.Lessons.LieStructure.Alternating
