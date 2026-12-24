import Arche.Lessons.LieStructure.Finiteness

/-! `ring.lie-structure.highest-weight.proof`. Steps 1 to 3 are in `Weights`, `Verma` and
`Irreducible`, the first half of step 4 is in `Finiteness`. Here are the ball that contains all
weights, and the theorem. -/
namespace Arche.Lessons.LieStructure.HighestWeight
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared
  Toral RootSpaces Roots Base Weights LieStructure.Irreducible Reflections Finiteness
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
  (hb : IsBase a P) {e f : ι → L} (g : IsGen a (fun i => cow hL hH (a i)) e f)

/-- The square of the length. -/
noncomputable def q (x : Dual ℂ H) : ℝ := (form hL hH x x).re

include hL hH hb in
/-- A linear function with real values at the `h_i` lies in the real span of the roots. -/
lemma mem_real {x : Dual ℂ H} (h : ∀ i, ∃ r : ℝ, x (cow hL hH (a i)) = r) : x ∈ E H := by
  let b : Basis ι ℂ (Dual ℂ H) := Basis.mk hb.indep hb.span.ge
  have hbi (i : ι) : b i = a i := by simp [b]
  choose r hr using h
  choose w hw using fun i j => simple_int hL hH hb i j
  let c := fun i => b.repr x i
  have sx : x = ∑ i, c i • a i := by
    conv_lhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [hbi]
  have z : ∑ i, ((c i).im : ℂ) • a i = 0 := by
    refine ext_cow hL hH hb fun j => ?_
    have h1 : ∑ i, c i * w i j = r j := by
      rw [← hr j]
      conv_rhs => rw [sx]
      simp [LinearMap.sum_apply, hw]
    have h2 : ∑ i, (c i).im * w i j = 0 := by
      have := congrArg Complex.im h1
      rw [Complex.im_sum, Complex.ofReal_im] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.ofReal_intCast, Complex.im_mul_ofReal]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hw, smul_eq_mul, LinearMap.zero_apply]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) h2
  have im0 (i : ι) : (c i).im = 0 := by
    have := Fintype.linearIndependent_iff.mp hb.indep _ z i
    exact_mod_cast this
  rw [sx]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : c i = (((c i).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [im0 i])
  rw [this]
  exact Submodule.smul_mem _ (c i).re (Submodule.subset_span (hb.sub (hb.mem i)))

section Weights
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
variable [DecidableEq ι] [IsIrreducible ℂ L V]

include hL hH hb g in
/-- Step 4: all weights lie in a ball. A weight that is negative at some `h_i` is reflected, which
makes `∑ kᵢ` smaller; at a weight without such an `i` the difference is `∑ kᵢ (λ + μ, αᵢ) ≥ 0`. -/
theorem ball {v : V} {l : Dual ℂ H} (hv : IsHighest P v l)
    (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) (n : ℕ) :
    ∀ k : ι → ℕ, ∑ i, k i = n → wt H V (l - ∑ i, k i • a i) ≠ ⊥ →
      q hL hH (l - ∑ i, k i • a i) ≤ q hL hH l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk ne
    set μ := l - ∑ i, k i • a i with hμ
    choose z hz using weight_int hL hH hb g hv dom ne
    by_cases neg : ∃ i, z i < 0
    · obtain ⟨i, hi⟩ := neg
      have ne' : wt H V (s hL hH (a i) μ) ≠ ⊥ := fun b => ne (by
        have := multiplicity hL hH hb g hv dom i μ
        have fin := wt_finite hL hH hb g hv μ
        rw [b, finrank_bot] at this
        exact Submodule.finrank_eq_zero.mp this.symm)
      obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne'
      obtain ⟨m, hm, -⟩ := weight_form hL hH hb g hv nx hx
      have q1 : q hL hH (s hL hH (a i) μ) = q hL hH μ := by
        rw [q, form_s hL hH (hb.sub (hb.mem i))]; rfl
      rw [← q1, hm]
      refine ih (∑ i, m i) ?_ m rfl (by rw [← hm]; exact ne')
      obtain ⟨h0, hh0⟩ := hb.level
      have := congrArg (fun x : Dual ℂ H => x h0) hm
      rw [s_apply, hz i, hμ] at this
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, hh0, smul_eq_mul,
        mul_one, nsmul_eq_mul] at this
      have e : ((∑ i, m i : ℕ) : ℤ) = ((∑ i, k i : ℕ) : ℤ) + z i := by
        have : (∑ i, (m i : ℂ)) = ∑ i, (k i : ℂ) + z i := by linear_combination this
        push_cast
        exact_mod_cast this
      omega
    · push Not at neg
      choose m hm using dom
      choose p hp p' using fun i => rational_self hL hH (hb.sub (hb.mem i))
      have key : form hL hH l l - form hL hH μ μ =
          ((∑ i, (k i : ℝ) * (((m i + z i) * p i) / 2) : ℝ) : ℂ) := by
        have e1 : form hL hH l l - form hL hH μ μ = form hL hH (∑ i, k i • a i) (l + μ) := by
          have : ∑ i, k i • a i = l - μ := by rw [hμ]; abel
          rw [this]
          have c := form_comm hL hH l μ
          simp only [form_eq, LinearMap.sub_apply, map_add] at c ⊢
          linear_combination -c
        rw [e1, form_eq, LinearMap.sum_apply]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.smul_apply, ← form_eq, form_comm, nsmul_eq_mul]
        have := cow_form hL hH (hb.sub (hb.mem i)) (l + μ)
        rw [LinearMap.add_apply, hm, hz, p' i] at this
        rw [show form hL hH (l + μ) (a i) = (m i + z i) * p i / 2 by linear_combination -this / 2]
      have := congrArg Complex.re key
      rw [Complex.ofReal_re, Complex.sub_re] at this
      have nn : 0 ≤ ∑ i, (k i : ℝ) * (((m i + z i) * p i) / 2) := by
        refine Finset.sum_nonneg fun i _ => ?_
        have h1 : (0 : ℝ) ≤ z i := by exact_mod_cast neg i
        have h2 : (0 : ℝ) < p i := by exact_mod_cast hp i
        positivity
      change (form hL hH μ μ).re ≤ (form hL hH l l).re
      linarith

include hL hH hb g in
/-- Step 4: there are finitely many weights. -/
theorem weights_finite {v : V} {l : Dual ℂ H} (hv : IsHighest P v l)
    (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) : {μ | wt H V μ ≠ ⊥}.Finite := by
  have int (μ : Dual ℂ H) (h : wt H V μ ≠ ⊥) := weight_int hL hH hb g hv dom h
  choose p hp p' using fun i => rational_self hL hH (hb.sub (hb.mem i))
  let R : ι → ℤ := fun i => ⌈(q hL hH l + p i) / p i⌉
  refine Set.Finite.of_injOn (f := fun μ i => ⌊(μ (cow hL hH (a i))).re⌋)
    (t := Set.pi Set.univ fun i => Set.Icc (-R i) (R i)) (fun μ h i _ => ?_) (fun μ h ν h' e => ?_)
    (Set.Finite.pi fun i => Set.finite_Icc _ _)
  · obtain ⟨z, hz⟩ := int μ h i
    simp only [hz, Complex.intCast_re, Int.floor_intCast]
    obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨k, hk, -⟩ := weight_form hL hH hb g hv nx hx
    have bd : q hL hH μ ≤ q hL hH l := by
      have := ball hL hH hb g hv dom _ k rfl (by rw [← hk]; exact h)
      rwa [← hk] at this
    have mr : μ ∈ E H := mem_real hL hH hb fun j => by
      obtain ⟨z, hz⟩ := int μ h j
      exact ⟨z, by rw [hz]; norm_cast⟩
    have ar : a i ∈ E H := Submodule.subset_span (hb.sub (hb.mem i))
    have p0 : (0 : ℝ) < p i := by exact_mod_cast hp i
    have f1 : form hL hH μ (a i) = ((z * p i / 2 : ℝ) : ℂ) := by
      have := cow_form hL hH (hb.sub (hb.mem i)) μ
      rw [hz, p' i] at this
      push_cast
      linear_combination -this / 2
    have ex (c : ℝ) : form hL hH (μ + (c : ℂ) • a i) (μ + (c : ℂ) • a i) =
        form hL hH μ μ + ((c * (z * p i) + c ^ 2 * p i : ℝ) : ℂ) := by
      have c1 := form_comm hL hH (a i) μ
      have c2 := p' i
      rw [f1] at c1
      push_cast at c1 ⊢
      simp only [form_eq, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        smul_eq_mul] at c1 c2 f1 ⊢
      push_cast at f1
      linear_combination c * f1 + c * c1 + c ^ 2 * c2
    have p1 (c : ℝ) : 0 ≤ q hL hH μ + (c * (z * p i) + c ^ 2 * p i) := by
      have := (positive hL hH ((E H).add_mem mr ((E H).smul_mem c ar))).1
      change 0 ≤ (form hL hH (μ + (c : ℂ) • a i) (μ + (c : ℂ) • a i)).re at this
      rw [ex, Complex.add_re, Complex.ofReal_re] at this
      exact this
    have u1 := p1 1
    have u2 := p1 (-1)
    have top : (q hL hH l + p i) / p i ≤ R i := Int.le_ceil _
    constructor
    · have : (-(R i : ℝ)) ≤ z := by
        have : -((q hL hH l + p i) / p i) ≤ z := by
          rw [← neg_div, div_le_iff₀ p0]; nlinarith
        linarith
      exact_mod_cast this
    · have : (z : ℝ) ≤ R i := by
        have : (z : ℝ) ≤ (q hL hH l + p i) / p i := by
          rw [le_div_iff₀ p0]; nlinarith
        linarith
      exact_mod_cast this
  · refine ext_cow hL hH hb fun i => ?_
    obtain ⟨z, hz⟩ := int μ h i
    obtain ⟨z', hz'⟩ := int ν h' i
    have := congrFun e i
    simp only [hz, hz', Complex.intCast_re, Int.floor_intCast] at this
    rw [hz, hz', this]

include hL hH hb g in
/-- Step 4: if `λ` is dominant, `V(λ)` has finite dimension. -/
theorem finite_dimension {v : V} {l : Dual ℂ H} (hv : IsHighest P v l)
    (dom : ∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) : FiniteDimensional ℂ V := by
  have fin : Finite {μ | wt H V μ ≠ ⊥} := (weights_finite hL hH hb g hv dom).to_subtype
  have each (μ : {μ | wt H V μ ≠ ⊥}) : FiniteDimensional ℂ (wt H V μ.1) :=
    wt_finite hL hH hb g hv μ.1
  have top : ⨆ μ : {μ | wt H V μ ≠ ⊥}, wt H V μ.1 = ⊤ := by
    rw [eq_top_iff, ← layers_top hL hH hb g hv]
    refine iSup_le fun k => ?_
    have le := layer_weight hL hH g hv.2.1 k
    by_cases h : wt H V (l - ∑ i, k i • a i) = ⊥
    · rw [h] at le; exact le.trans bot_le
    · exact le.trans (le_iSup (fun μ : {μ | wt H V μ ≠ ⊥} => wt H V μ.1) ⟨_, h⟩)
  have := Submodule.finite_iSup fun μ : {μ | wt H V μ ≠ ⊥} => wt H V μ.1
  rw [top] at this
  exact Module.finite_def.mpr (Module.Finite.iff_fg.mp this)
end Weights

/-- ring.lie-structure.highest-weight.proof. `a` numbers the simple roots, `P` is the set of the
positive roots, `h_i` is `cow hL hH (a i)`, and `wt H V μ` is the space of the vectors with the
weight `μ`. -/
theorem highestWeight (hL : NoSolvable L) (hH : IsMaxToral H) (hs : IsSimpleSystem hL hH a P) :
    -- (a)
    (∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [IsIrreducible ℂ L V] [FiniteDimensional ℂ V], ∃ (v : V) (l : Dual ℂ H), IsHighest P v l ∧
        (∀ (v' : V) (l' : Dual ℂ H), IsHighest P v' l' → l' = l ∧ ∃ c : ℂ, v' = c • v) ∧
        (∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) ∧
        ∀ μ, wt H V μ ≠ ⊥ → ∃ k : ι → ℕ, μ = l - ∑ i, k i • a i) ∧
    -- (b)
    (∀ l : Dual ℂ H, (∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) →
      (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule L V)
        (_ : LieModule ℂ L V), IsIrreducible ℂ L V ∧ FiniteDimensional ℂ V ∧
          ∃ v : V, IsHighest P v l) ∧
      ∀ (V W : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
        [IsIrreducible ℂ L V] [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
        [IsIrreducible ℂ L W] (v : V) (w : W), IsHighest P v l → IsHighest P w l →
        Nonempty (V ≃ₗ⁅ℂ,L⁆ W)) ∧
    -- (c)
    (∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [IsIrreducible ℂ L V] [FiniteDimensional ℂ V], ∀ w ∈ weyl hL hH, ∀ μ,
        finrank ℂ (wt H V (w μ)) = finrank ℂ (wt H V μ)) ∧
    weyl hL hH = Subgroup.closure (Set.range fun i => s hL hH (a i)) ∧
    ∀ i μ, s hL hH (a i) μ = μ - μ (cow hL hH (a i)) • a i := by
  classical
  have hb := isBase hs
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  refine ⟨?_, fun l dom => ⟨?_, ?_⟩, ?_, weyl_eq hL hH hs, fun i μ => rfl⟩
  · intro V _ _ _ _ _ _
    have : Nontrivial V := nontrivial_of_isIrreducible ℂ L V
    obtain ⟨v, l, hv⟩ := exists_highest hL hH hb g V
    refine ⟨v, l, hv, fun v' l' hv' => unique_highest hL hH hb g hv hv',
      dominant hL hH hb g hv, fun μ h => ?_⟩
    obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨k, hk, -⟩ := weight_form hL hH hb g hv nx hx
    exact ⟨k, hk⟩
  · obtain ⟨V, _, _, _, _, irr, v, hv⟩ := exists_irreducible hL hH hb l
    exact ⟨V, _, _, _, _, irr, finite_dimension hL hH hb g hv dom, v, hv⟩
  · intro V W _ _ _ _ _ _ _ _ _ _ v w hv hw
    exact unique_irreducible hL hH hb hv hw
  · intro V _ _ _ _ _ _ w hw
    have : Nontrivial V := nontrivial_of_isIrreducible ℂ L V
    obtain ⟨v, l, hv⟩ := exists_highest hL hH hb g V
    have dom := dominant hL hH hb g hv
    rw [weyl_eq hL hH hs] at hw
    induction hw using Subgroup.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact multiplicity hL hH hb g hv dom i
    | one => exact fun _ => rfl
    | mul x y _ _ hx hy => intro μ; change finrank ℂ (wt H V (x (y μ))) = _; rw [hx, hy]
    | inv x _ hx =>
      intro μ
      have := hx (x⁻¹ μ)
      rw [← this]
      change finrank ℂ (wt H V ((x * x⁻¹) μ)) = _
      rw [mul_inv_cancel]; rfl

end Arche.Lessons.LieStructure.HighestWeight
