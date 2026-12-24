import Arche.Lessons.LieStructure.RootSpaces
import Arche.Lessons.RootSystems.Shared

/-! Step 6 of `ring.lie-structure.roots.proof` and the theorem. Steps 1 and 2 are in `Toral.lean`,
the ladders in `Ladders.lean`, steps 3 to 5 in `RootSpaces.lean`. -/
namespace Arche.Lessons.LieStructure.Roots
open Module LieAlgebra LieAlgebras.Semisimple Shared Toral RootSpaces
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}

section
variable (hL : NoSolvable L) (hH : IsMaxToral H)

/-- The form `(λ, μ) = κ(t_λ, t_μ)`. -/
noncomputable def form (x y : Dual ℂ H) : ℂ := killingForm ℂ L (t hL hH x : L) (t hL hH y)

lemma form_eq (x y : Dual ℂ H) : form hL hH x y = x (t hL hH y) := t_spec hL hH x _
lemma form_comm (x y : Dual ℂ H) : form hL hH x y = form hL hH y x :=
  LieModule.traceForm_comm ℂ L L _ _
lemma form_add (x y z : Dual ℂ H) : form hL hH (x + y) z = form hL hH x z + form hL hH y z := by
  simp only [form_eq, LinearMap.add_apply]
lemma form_smul (c : ℂ) (x z : Dual ℂ H) : form hL hH (c • x) z = c * form hL hH x z := by
  simp only [form_eq, LinearMap.smul_apply, smul_eq_mul]

include hL hH in
/-- Step 6: the trace on `L = ⨁ L_γ`. -/
lemma trace_sum (h k : H) :
    killingForm ℂ L (h : L) k = ∑ γ ∈ (roots_finite hH.1).toFinset, γ h * γ k := by
  classical
  have dec := decomposition hH.1
  have int : DirectSum.IsInternal (rootSpace H) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top dec.1 dec.2
  have fin : {γ | rootSpace H γ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep dec.1
  have act (γ : Dual ℂ H) (x : L) (hx : x ∈ rootSpace H γ) :
      (ad ℂ L (h : L) ∘ₗ ad ℂ L (k : L)) x = (γ h * γ k) • x := by
    change ⁅(h : L), ⁅(k : L), x⁆⁆ = _
    rw [hx k, lie_smul, hx h, smul_smul, mul_comm]
  have maps (γ : Dual ℂ H) : Set.MapsTo (ad ℂ L (h : L) ∘ₗ ad ℂ L (k : L)) (rootSpace H γ)
      (rootSpace H γ) := fun x hx => by
    rw [act γ x hx]; exact Submodule.smul_mem _ _ hx
  rw [killingForm_apply_apply, LinearMap.trace_eq_sum_trace_restrict' int fin maps]
  have tr (γ : Dual ℂ H) : LinearMap.trace ℂ (rootSpace H γ)
      ((ad ℂ L (h : L) ∘ₗ ad ℂ L (k : L)).restrict (maps γ)) =
      γ h * γ k * finrank ℂ (rootSpace H γ) := by
    have : (ad ℂ L (h : L) ∘ₗ ad ℂ L (k : L)).restrict (maps γ) = (γ h * γ k) • LinearMap.id :=
      LinearMap.ext fun x => Subtype.ext (act γ x x.2)
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]
  simp only [tr]
  symm
  have sub : (roots_finite hH.1).toFinset ⊆ fin.toFinset := by
    intro γ hγ
    rw [Set.Finite.mem_toFinset] at hγ ⊢
    exact hγ.2
  rw [← Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [dim_one hL hH ((Set.Finite.mem_toFinset _).mp hγ), Nat.cast_one, mul_one]
  · intro γ h1 h2
    have : γ = 0 := by
      by_contra n
      exact h2 ((Set.Finite.mem_toFinset _).mpr ⟨n, (Set.Finite.mem_toFinset _).mp h1⟩)
    rw [this, LinearMap.zero_apply, zero_mul, zero_mul]

lemma form_sum (x y : Dual ℂ H) : form hL hH x y =
    ∑ γ ∈ (roots_finite hH.1).toFinset, form hL hH γ x * form hL hH γ y := by
  simp only [form_eq hL hH _ x, form_eq hL hH _ y]
  rw [← form_eq hL hH x y]
  exact trace_sum hL hH _ _

/-- Step 6: `β(h_α) (α, α) = 2 (β, α)`. -/
lemma cow_form {α : Dual ℂ H} (hα : α ∈ roots H) (β : Dual ℂ H) :
    β (cow hL hH α) * form hL hH α α = 2 * form hL hH β α := by
  have := root_ne hL hH hα
  simp only [form_eq, cow, map_smul, smul_eq_mul]
  field_simp

/-- Step 6: `(α, α)` is a positive rational number. -/
lemma rational_self {α : Dual ℂ H} (hα : α ∈ roots H) :
    ∃ q : ℚ, 0 < q ∧ form hL hH α α = q := by
  have ne : form hL hH α α ≠ 0 := by rw [form_eq]; exact root_ne hL hH hα
  choose! w hw _ using fun (γ : Dual ℂ H) (hγ : γ ∈ roots H) => reflect hL hH hα hγ
  let Q : ℚ := ∑ γ ∈ (roots_finite hH.1).toFinset, ((w γ : ℚ) / 2) ^ 2
  have hQ : (Q : ℂ) * form hL hH α α = 1 := by
    have e : form hL hH α α = (Q : ℂ) * form hL hH α α * form hL hH α α := by
      conv_lhs => rw [form_sum]
      simp only [Q]
      push_cast
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hγ := (Set.Finite.mem_toFinset _).mp hγ
      have c := cow_form hL hH hα γ
      rw [hw γ hγ] at c
      linear_combination (-(1 / 4) * (w γ * form hL hH α α + 2 * form hL hH γ α)) * c
    exact mul_right_cancel₀ ne (by rw [one_mul]; exact e.symm)
  have Qpos : 0 < Q := by
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨α, (Set.Finite.mem_toFinset _).mpr hα, ?_⟩
    have : w α = 2 := by
      have := hw α hα
      rw [cow_self hL hH hα] at this
      exact_mod_cast this.symm
    rw [this]; norm_num
  refine ⟨Q⁻¹, inv_pos.mpr Qpos, ?_⟩
  rw [Rat.cast_inv]
  exact eq_inv_of_mul_eq_one_right hQ

/-- Step 6: all `(β, α)` are rational. -/
lemma rational {α β : Dual ℂ H} (hα : α ∈ roots H) (hβ : β ∈ roots H) :
    ∃ q : ℚ, form hL hH β α = q := by
  obtain ⟨q, -, hq⟩ := rational_self hL hH hα
  obtain ⟨w, hw, -⟩ := reflect hL hH hα hβ
  refine ⟨w * q / 2, ?_⟩
  have := cow_form hL hH hα β
  rw [hq, hw] at this
  push_cast
  linear_combination -this / 2

include hL hH in
/-- Step 6: the roots span the dual space. -/
lemma span_roots : Submodule.span ℂ (roots H) = ⊤ := by
  by_contra ne
  obtain ⟨f, nf, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr ne)
  let h : H := (Module.evalEquiv ℂ H).symm f
  have hh (α : Dual ℂ H) : α h = f α := Module.apply_evalEquiv_symm_apply ℂ H α f
  have z : (h : L) = 0 := by
    apply Jordan.ad_zero hL
    refine LinearMap.ext fun x => ?_
    have all : x ∈ ⨆ γ, rootSpace H γ := by rw [(decomposition hH.1).2]; trivial
    induction all using Submodule.iSup_induction' with
    | mem γ x hx =>
      change ⁅(h : L), x⁆ = 0
      rw [hx h]
      by_cases b : γ ∈ roots H
      · rw [hh, show f γ = 0 from hf (Submodule.subset_span b), zero_smul]
      · by_cases c : γ = 0
        · rw [c, LinearMap.zero_apply, zero_smul]
        · have : rootSpace H γ = ⊥ := by by_contra d; exact b ⟨c, d⟩
          rw [this] at hx
          rw [(Submodule.mem_bot ℂ).mp hx, smul_zero]
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
  apply nf
  ext α
  rw [← hh, show h = 0 from Subtype.ext z, map_zero]; rfl

lemma form_nondeg {x : Dual ℂ H} (h : ∀ α ∈ roots H, form hL hH x α = 0) : x = 0 := by
  have all : ∀ y, form hL hH x y = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℂ (roots H) := by rw [span_roots hL hH]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => rw [form_eq, map_zero, map_zero]
    | add u v _ _ hu hv => rw [form_eq, map_add, map_add, ← form_eq, ← form_eq, hu, hv, add_zero]
    | smul c u _ hu => rw [form_eq, map_smul, map_smul, ← form_eq, hu, smul_zero]
  ext k
  have := all ((t hL hH).symm k)
  rwa [form_eq, LinearEquiv.apply_symm_apply] at this

/-- The real span `E` of the roots. -/
noncomputable abbrev E (H : LieSubalgebra ℂ L) : Submodule ℝ (Dual ℂ H) := Submodule.span ℝ (roots H)

/-- Step 6: the form is real on `E`. -/
lemma real {x y : Dual ℂ H} (hx : x ∈ E H) (hy : y ∈ E H) : ∃ r : ℝ, form hL hH x y = r := by
  induction hx using Submodule.span_induction with
  | mem α hα =>
    induction hy using Submodule.span_induction with
    | mem β hβ =>
      obtain ⟨q, hq⟩ := rational hL hH hβ hα
      exact ⟨q, by rw [hq]; norm_cast⟩
    | zero => exact ⟨0, by rw [form_eq, map_zero, map_zero]; norm_cast⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [form_comm, form_add, form_comm hL hH u, form_comm hL hH v, ha, hb]; norm_cast⟩
    | smul c u _ hu =>
      obtain ⟨a, ha⟩ := hu
      exact ⟨c * a, by
        rw [form_comm, show c • u = (c : ℂ) • u from rfl, form_smul, form_comm, ha]; norm_cast⟩
  | zero => exact ⟨0, by rw [form_eq, LinearMap.zero_apply]; norm_cast⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a + b, by rw [form_add, ha, hb]; norm_cast⟩
  | smul c u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨c * a, by rw [show c • u = (c : ℂ) • u from rfl, form_smul, ha]; norm_cast⟩

/-- Step 6: `(λ, λ)` is a sum of squares of real numbers. -/
lemma positive {x : Dual ℂ H} (hx : x ∈ E H) :
    0 ≤ (form hL hH x x).re ∧ ((form hL hH x x).re = 0 → x = 0) := by
  have e : (form hL hH x x).re =
      ∑ γ ∈ (roots_finite hH.1).toFinset, (form hL hH γ x).re ^ 2 := by
    rw [form_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    obtain ⟨r, hr⟩ := real hL hH (Submodule.subset_span ((Set.Finite.mem_toFinset _).mp hγ)) hx
    rw [hr, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, sq]
  refine ⟨by rw [e]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _, fun z => ?_⟩
  rw [e, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at z
  refine form_nondeg hL hH fun γ hγ => ?_
  obtain ⟨r, hr⟩ := real hL hH (Submodule.subset_span hγ) hx
  have := z γ ((Set.Finite.mem_toFinset _).mpr hγ)
  rw [hr, Complex.ofReal_re, sq_eq_zero_iff] at this
  rw [form_comm, hr, this, Complex.ofReal_zero]

include hL hH in
/-- Step 6: roots that form a basis over `ℂ` are a basis of `E` over `ℝ`. -/
theorem dimension : finrank ℝ (E H) = finrank ℂ H := by
  classical
  obtain ⟨S, hS, span, li⟩ := exists_linearIndependent ℂ (roots H)
  rw [span_roots hL hH] at span
  let b : Basis S ℂ (Dual ℂ H) := Basis.mk li (by rw [Subtype.range_coe, span])
  have hb (i : S) : b i = i := by simp [b]
  let _ : Fintype S := FiniteDimensional.fintypeBasisIndex b
  choose! q hq using fun (α : Dual ℂ H) (hα : α ∈ roots H) (β : Dual ℂ H) (hβ : β ∈ roots H) =>
    rational hL hH hβ hα
  -- the matrix of the products of the basis is rational and invertible
  let G : Matrix S S ℚ := fun i j => q i j
  have inj (c : S → ℂ) (h : ∀ j : S, ∑ i, c i * form hL hH i j = 0) : c = 0 := by
    have z : ∑ i, c i • (i : Dual ℂ H) = 0 := by
      apply (t hL hH).injective
      rw [map_zero]
      apply Subtype.ext
      refine nondeg_H hL hH (t hL hH _).2 fun k hk => ?_
      let y := (t hL hH).symm ⟨k, hk⟩
      have ky : k = t hL hH y := by simp [y]
      rw [ky]
      change form hL hH _ y = 0
      rw [← b.sum_repr y, form_comm]
      simp only [form_eq, LinearMap.sum_apply, LinearMap.smul_apply, hb]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← form_eq, form_comm, form_eq, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, ← form_eq, smul_eq_mul, h j, mul_zero]
    funext i
    exact Fintype.linearIndependent_iff.mp li c z i
  have det : IsUnit G.transpose := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro c hc
    have := inj (fun i => (c i : ℂ)) fun j => by
      have h1 := congrFun hc j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, G,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun r : ℚ => (r : ℂ)) h1
      push_cast at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by rw [hq i (hS i.2) j (hS j.2), mul_comm]; rfl
    funext i
    have ci : (c i : ℂ) = 0 := congrFun this i
    exact_mod_cast ci
  -- so every root is a real combination of the basis
  have mem (β : Dual ℂ H) (hβ : β ∈ roots H) : β ∈ Submodule.span ℝ (Set.range ((↑) : S → Dual ℂ H)) := by
    let r : S → ℚ := (G.transpose)⁻¹.mulVec fun j : S => q β j
    have hr : G.transpose.mulVec r = fun j : S => q β j := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp det), Matrix.one_mulVec]
    have same : (fun i => b.repr β i - r i) = 0 := inj _ fun j => by
      have h1 : ∑ i, b.repr β i * form hL hH i j = form hL hH β j := by
        conv_rhs => rw [← b.sum_repr β]
        simp only [form_eq, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_eq_mul]
      have h2 : ∑ i, (r i : ℂ) * form hL hH i j = form hL hH β j := by
        have := congrArg (fun r : ℚ => (r : ℂ)) (congrFun hr j)
        simp only [Matrix.mulVec, dotProduct, G] at this
        push_cast at this
        rw [hq β hβ j (hS j.2), ← this]
        exact Finset.sum_congr rfl fun i _ => by rw [hq i (hS i.2) j (hS j.2), mul_comm]; rfl
      simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
    rw [← b.sum_repr β]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : b.repr β i = ((r i : ℝ) : ℂ) := by
      rw [sub_eq_zero.mp (congrFun same i)]; norm_cast
    rw [this, hb]
    exact Submodule.smul_mem _ (r i : ℝ) (Submodule.subset_span ⟨i, rfl⟩)
  have eq : E H = Submodule.span ℝ (Set.range ((↑) : S → Dual ℂ H)) := by
    apply le_antisymm (Submodule.span_le.mpr mem)
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact hS i.2
  have liR : LinearIndependent ℝ ((↑) : S → Dual ℂ H) := li.restrict_scalars' ℝ
  rw [eq, finrank_span_eq_card liR, ← finrank_eq_card_basis b, Subspace.dual_finrank_eq]

/-- Step 6: the inner product on `E`. -/
@[instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ (E H) where
  inner x y := (form hL hH x y).re
  conj_inner_symm x y := by rw [form_comm]; rfl
  re_inner_nonneg x := (positive hL hH x.2).1
  add_left x y z := by
    change (form hL hH ((x : Dual ℂ H) + y) z).re = _
    rw [form_add, Complex.add_re]
  smul_left x y c := by
    change (form hL hH ((c : ℂ) • (x : Dual ℂ H)) y).re = c * _
    rw [form_smul, Complex.re_ofReal_mul]
  definite x h := Subtype.ext ((positive hL hH x.2).2 h)

theorem rootSystem :
    letI := (core hL hH).toNormedAddCommGroup
    letI : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
    RootSystems.Shared.IsRootSystem {x : E H | (x : Dual ℂ H) ∈ roots H} ∧
    ∀ α β : E H, (α : Dual ℂ H) ∈ roots H → (β : Dual ℂ H) ∈ roots H →
      ((RootSystems.Shared.n β α : ℝ) : ℂ) = (β : Dual ℂ H) (cow hL hH α) := by
  let _ := (core hL hH).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (E H) := InnerProductSpace.ofCore (core hL hH).toCore
  have hn (α β : E H) (hα : (α : Dual ℂ H) ∈ roots H) :
      ((RootSystems.Shared.n β α : ℝ) : ℂ) = (β : Dual ℂ H) (cow hL hH α) := by
    have ip (x y : E H) : ((inner ℝ x y : ℝ) : ℂ) = form hL hH x y := by
      obtain ⟨r, hr⟩ := real hL hH x.2 y.2
      change (((form hL hH x y).re : ℝ) : ℂ) = _
      rw [hr, Complex.ofReal_re]
    have ne : form hL hH α α ≠ 0 := by rw [form_eq]; exact root_ne hL hH hα
    rw [RootSystems.Shared.n]
    push_cast
    rw [ip, ip, ← cow_form hL hH hα, mul_div_cancel_right₀ _ ne]
  refine ⟨⟨?_, fun h => h.1 rfl, ?_, ?_, ?_, ?_⟩, fun α β hα _ => hn α β hα⟩
  · exact (roots_finite hH.1).preimage Subtype.val_injective.injOn
  · exact Submodule.span_span_coe_preimage
  · intro α hα β hβ
    obtain ⟨w, hw, h⟩ := reflect hL hH hα hβ
    have q : RootSystems.Shared.n β α = w := by
      have := hn α β hα
      rw [hw] at this
      exact_mod_cast this
    change (β : Dual ℂ H) - ((RootSystems.Shared.n β α : ℝ) : ℂ) • (α : Dual ℂ H) ∈ roots H
    rw [q]
    exact_mod_cast h
  · intro α hα β hβ
    obtain ⟨w, hw, -⟩ := reflect hL hH hα hβ
    refine ⟨w, ?_⟩
    have := hn α β hα
    rw [hw] at this
    exact_mod_cast this
  · intro α hα c hc
    have hc : (c : ℂ) • (α : Dual ℂ H) ∈ roots H := hc
    rcases multiples hL hH hα hc with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
end

/-- ring.lie-structure.roots.proof. Here `t` is the map `α ↦ t_α`, and `h_α` is
`(2 / α(t_α)) • t_α`. -/
theorem rootsTheorem [Nontrivial L] (hL : NoSolvable L) (H : LieSubalgebra ℂ L) (hH : IsMaxToral H) :
    -- (a)
    ((∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) ∧ H ≠ ⊥ ∧ (∀ x : L, x ∈ H ↔ ∀ h ∈ H, ⁅h, x⁆ = 0) ∧
      (roots H).Finite ∧ rootSpace H 0 = H.toSubmodule ∧ iSupIndep (rootSpace H) ∧
      H.toSubmodule ⊔ ⨆ α ∈ roots H, rootSpace H α = ⊤ ∧
      ∀ h ∈ H, (∀ k ∈ H, killingForm ℂ L h k = 0) → h = 0) ∧
    ∃ t : Dual ℂ H ≃ₗ[ℂ] H,
      (∀ α (s : H), (∀ h : H, killingForm ℂ L (s : L) h = α h) ↔ s = t α) ∧
      let co : Dual ℂ H → H := fun α => (2 / α (t α)) • t α
      -- (b)
      (∀ α ∈ roots H, finrank ℂ (rootSpace H α) = 1 ∧ -α ∈ roots H ∧ α (t α) ≠ 0 ∧
        ∀ e ∈ rootSpace H α, e ≠ 0 → ∃ f ∈ rootSpace H (-α), ⁅e, f⁆ = (co α : L) ∧
          ⁅(co α : L), e⁆ = (2 : ℂ) • e ∧ ⁅(co α : L), f⁆ = (-2 : ℂ) • f) ∧
      -- (c)
      (∀ α ∈ roots H, ∀ β ∈ roots H, (∃ w : ℤ, β (co α) = w) ∧ β - β (co α) • α ∈ roots H ∧
        (α + β ∈ roots H → Submodule.span ℂ {z | ∃ x ∈ rootSpace H α, ∃ y ∈ rootSpace H β,
          ⁅x, y⁆ = z} = rootSpace H (α + β))) ∧
      (∀ α ∈ roots H, ∀ c : ℂ, c • α ∈ roots H → c = 1 ∨ c = -1) ∧
      -- (d)
      finrank ℝ (Submodule.span ℝ (roots H)) = finrank ℂ H ∧
      ∃ core : InnerProductSpace.Core ℝ (Submodule.span ℝ (roots H)),
        (∀ x y : Submodule.span ℝ (roots H),
          ((core.inner x y : ℝ) : ℂ) = killingForm ℂ L (t x : L) (t y)) ∧
        letI := core.toNormedAddCommGroup
        letI : InnerProductSpace ℝ (Submodule.span ℝ (roots H)) := InnerProductSpace.ofCore core.toCore
        RootSystems.Shared.IsRootSystem
          {x : Submodule.span ℝ (roots H) | (x : Dual ℂ H) ∈ roots H} ∧
        ∀ α β : Submodule.span ℝ (roots H), (α : Dual ℂ H) ∈ roots H → (β : Dual ℂ H) ∈ roots H →
          ((RootSystems.Shared.n β α : ℝ) : ℂ) = (β : Dual ℂ H) (co α) := by
  refine ⟨⟨fun x hx y hy => commutative hH.1 x y hx hy, ne_zero hL hH, fun x => ?_,
    roots_finite hH.1, zero_space hL hH, (decomposition hH.1).1, sum_top hL hH,
    fun h hh => nondeg_H hL hH hh⟩,
    t hL hH, fun α s => ⟨t_unique hL hH α s, fun e h => e ▸ t_spec hL hH α h⟩, ?_, ?_,
    fun α hα c hc => multiples hL hH hα hc, dimension hL hH, core hL hH, ?_, rootSystem hL hH⟩
  · rw [← mem_zero, zero_space hL hH]; rfl
  · exact fun α hα => ⟨dim_one hL hH hα, neg_root hL hH hα, root_ne hL hH hα,
      fun e he ne => triple hL hH hα he ne⟩
  · intro α hα β hβ
    obtain ⟨w, hw, h⟩ := reflect hL hH hα hβ
    exact ⟨⟨w, hw⟩, by rw [← hw] at h; exact h, bracket_eq hL hH hα hβ⟩
  · intro x y
    obtain ⟨r, hr⟩ := real hL hH x.2 y.2
    change (((form hL hH x y).re : ℝ) : ℂ) = form hL hH x y
    rw [hr, Complex.ofReal_re]

end Arche.Lessons.LieStructure.Roots
