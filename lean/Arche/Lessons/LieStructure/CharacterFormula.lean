import Arche.Lessons.LieStructure.Alternating

/-! `ring.lie-structure.weyl-character.proof`: the character as a finite sum, part (a) (step 5) and
part (b) (step 6). -/
namespace Arche.Lessons.LieStructure.CharacterFormula
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights
  Reflections CasimirValue VermaCharacter LieStructure.Irreducible Finiteness Pieces
  LieStructure.Composition HighestWeight FormalSums Linked Alternating
open Filter Topology
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable {hL : NoSolvable L} {hH : IsMaxToral H} {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

section Char
variable (H) (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- The character `∑ (dim V_μ) e^μ`. -/
noncomputable def character : AddMonoidAlgebra ℂ (Dual ℂ H) :=
  ∑ᶠ μ : Dual ℂ H, (finrank ℂ (wt H V μ) : ℂ) • ex μ

variable [FiniteDimensional ℂ V]

lemma support_finite (hH : IsMaxToral H) : {μ : Dual ℂ H | wt H V μ ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (indep V hH.1)

lemma character_eq (hH : IsMaxToral H) : character H V =
    ∑ μ ∈ (support_finite H V hH).toFinset, (finrank ℂ (wt H V μ) : ℂ) • ex μ := by
  refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
  rw [Set.Finite.coe_toFinset]
  intro b
  refine hμ ?_
  change (finrank ℂ (wt H V μ) : ℂ) • ex μ = 0
  rw [b, finrank_bot, Nat.cast_zero, zero_smul]

lemma character_coeff (hH : IsMaxToral H) (ν : Dual ℂ H) :
    (character H V).coeff ν = finrank ℂ (wt H V ν) := by
  classical
  rw [character_eq H V hH]
  simp [Finsupp.single_apply]
  intro b
  rw [b, finrank_bot, Nat.cast_zero]

lemma finrank_sum (hH : IsMaxToral H) (top : ⨆ μ, wt H V μ = ⊤) :
    finrank ℂ V = ∑ μ ∈ (support_finite H V hH).toFinset, finrank ℂ (wt H V μ) := by
  classical
  let S := (support_finite H V hH).toFinset
  let W : S → Submodule ℂ V := fun μ => wt H V μ.1
  have ind : iSupIndep W := (indep V hH.1).comp Subtype.val_injective
  have top' : ⨆ o, W o = ⊤ := by
    rw [eq_top_iff, ← top]
    refine iSup_le fun θ => ?_
    by_cases b : wt H V θ = ⊥
    · rw [b]; exact bot_le
    · exact le_iSup_of_le ⟨θ, (support_finite H V hH).mem_toFinset.mpr b⟩ le_rfl
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind top'
  let T := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int
  rw [← T.finrank_eq, finrank_directSum]
  exact Finset.sum_coe_sort S fun μ => finrank ℂ (wt H V μ)
end Char

section PartA
variable {V : Type w} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [IsIrreducible ℂ L V]

variable (hL hH) in
include hL hH in
/-- The multiplicities of `V(λ)` do not depend on the universe of the representation. -/
lemma mult_any (hb : IsBase a P) {m : Dual ℂ H → Dual ℂ H → ℕ} (hm : IsMult (L := L) P m) {v : V}
    {l : Dual ℂ H} (hv : IsHighest P v l) (ν : Dual ℂ H) : finrank ℂ (wt H V ν) = m l ν := by
  classical
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  obtain ⟨M, _, _, _, _, v', hv', gv, all⟩ := Verma.exists_verma.{u, w} hL hH hb l
  obtain ⟨T, hT⟩ := all V v hv
  obtain ⟨irr, h⟩ := irreducible_quotient hL hH hb g hv' gv
  obtain ⟨S⟩ := quotient_unique hL hH hb g hv' gv T (by rw [hT]; exact hv.1)
  rw [← finrank_iso S ν]
  exact hm l _ _ h ν

/-- Step 5: `D ch V(λ)` is the alternating sum for `λ + ρ`. -/
theorem product [FiniteDimensional ℂ V] (hs : IsSimpleSystem hL hH a P) {v : V} {l : Dual ℂ H}
    (hv : IsHighest P v l) : character H V * D P = alt hL hH (l + rho P) := by
  classical
  have hb := isBase hs
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  have : Nontrivial V := nontrivial_of_isIrreducible ℂ L V
  have dom := dominant hL hH hb g hv
  obtain ⟨κ, _, x, y, cas⟩ := exists_casimir.{u, u} hL hH hb
  obtain ⟨m, hm⟩ := exists_mult hL hH hb
  have mv := mult_any hL hH hb hm hv
  have key := weyl_sum hs cas hm dom fun w hw μ => by
    rw [← mv, ← mv]; exact (highestWeight.{u, w} hL hH hs).2.2.1 V w hw μ
  have ch : (fun ν => (m l ν : ℂ)) = fun ν => (character H V).coeff ν :=
    funext fun ν => by rw [character_coeff H V hH, mv]
  rw [ch, act_coeff] at key
  rw [mul_comm]
  exact AddMonoidAlgebra.ext (Finsupp.ext fun ν => congrFun key ν)
end PartA

/-! ### The trivial representation -/
/-- The line on which `L` acts as 0. -/
def Triv (_ : Type u) : Type := ℂ
noncomputable instance : AddCommGroup (Triv L) := inferInstanceAs (AddCommGroup ℂ)
noncomputable instance : Module ℂ (Triv L) := inferInstanceAs (Module ℂ ℂ)
noncomputable instance : LieRingModule L (Triv L) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm
noncomputable instance : LieModule ℂ L (Triv L) where
  smul_lie t _ _ := (smul_zero t).symm
  lie_smul t _ _ := (smul_zero t).symm
instance : FiniteDimensional ℂ (Triv L) := inferInstanceAs (FiniteDimensional ℂ ℂ)
instance : Nontrivial (Triv L) := inferInstanceAs (Nontrivial ℂ)
omit [LieAlgebra ℂ L] [FiniteDimensional ℂ L] in
lemma triv_lie (x : L) (z : Triv L) : ⁅x, z⁆ = 0 := rfl

instance : IsIrreducible ℂ L (Triv L) := IsIrreducible.mk fun N hN => by
  obtain ⟨z, hz, nz⟩ : ∃ z ∈ N, z ≠ 0 := by
    by_contra no
    push Not at no
    exact hN ((LieSubmodule.eq_bot_iff N).mpr no)
  rw [eq_top_iff]
  intro w _
  have : w = ((show ℂ from w) / (show ℂ from z)) • z :=
    (div_mul_cancel₀ (show ℂ from w) (show (show ℂ from z) ≠ 0 from nz)).symm
  rw [this]; exact N.smul_mem _ hz

/-- Step 5: the second formula of (a). -/
theorem denominator (hs : IsSimpleSystem hL hH a P) : alt hL hH (rho P) = D P := by
  classical
  obtain ⟨o, ho⟩ := exists_ne (0 : Triv L)
  have hv : IsHighest P o (0 : Dual ℂ H) :=
    ⟨ho, fun h => by rw [triv_lie, LinearMap.zero_apply, zero_smul], fun _ _ _ _ => triv_lie _ _⟩
  have := product hs hv
  rw [zero_add] at this
  rw [← this]
  have wt0 (μ : Dual ℂ H) : wt H (Triv L) μ = if μ = 0 then ⊤ else ⊥ := by
    split_ifs with h
    · rw [eq_top_iff]; intro z _ h'
      rw [triv_lie, h, LinearMap.zero_apply, zero_smul]
    · rw [eq_bot_iff]
      intro z hz
      by_contra nz
      refine h (LinearMap.ext fun t => ?_)
      have := hz t
      rw [triv_lie] at this
      exact (smul_eq_zero.mp this.symm).resolve_right nz
  have : character H (Triv L) = 1 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [character_coeff H _ hH]
    have w0 := wt0 ν
    by_cases h : ν = 0
    · rw [if_pos h] at w0
      rw [w0, finrank_top, h, show finrank ℂ (Triv L) = 1 from finrank_self ℂ]; simp
    · rw [if_neg h] at w0
      rw [w0, finrank_bot]; simp [AddMonoidAlgebra.one_def, h]
  rw [this, one_mul]

/-! ### Step 6 -/
section Limit
variable {G : Type*} [AddCommGroup G]

/-- The homomorphism `e^ν ↦ exp(s f(ν))`. -/
noncomputable def ev (f : G →+ ℂ) (s : ℂ) : AddMonoidAlgebra ℂ G →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ G
    { toFun := fun ν => Complex.exp (s * f ν.toAdd)
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_add, Complex.exp_add] }

lemma ev_single (f : G →+ ℂ) (s : ℂ) (ν : G) (t : ℂ) :
    ev f s (AddMonoidAlgebra.single ν t) = t * Complex.exp (s * f ν) := by
  rw [ev, AddMonoidAlgebra.lift_single]; rfl

lemma ev_continuous (f : G →+ ℂ) (B : AddMonoidAlgebra ℂ G) : Continuous fun s => ev f s B := by
  induction B using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | single σ c => simp only [ev_single]; fun_prop

lemma quotient_limit (x : ℂ) :
    Tendsto (fun s : ℂ => (1 - Complex.exp (-(s * x))) / s) (𝓝[≠] 0) (𝓝 x) := by
  have d : HasDerivAt (fun s : ℂ => 1 - Complex.exp (-(s * x))) x 0 := by
    have h1 : HasDerivAt (fun s : ℂ => -(s * x)) (-x) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const x).neg
      rw [one_mul] at this
      exact this
    simpa using h1.cexp.const_sub 1
  have := hasDerivAt_iff_tendsto_slope.mp d
  refine this.congr fun s => ?_
  simp [slope_def_field]
end Limit

variable (hL hH) in
/-- The additive map `ν ↦ (σ, ν)`. -/
noncomputable def pair (σ : Dual ℂ H) : Dual ℂ H →+ ℂ :=
  AddMonoidHom.mk' (fun ν => form hL hH σ ν) fun x y => form_add' hL hH x y σ

lemma ev_alt (hs : IsSimpleSystem hL hH a P) (σ τ : Dual ℂ H) (s : ℂ) :
    ev (pair hL hH τ) s (alt hL hH σ) = ev (pair hL hH σ) s (alt hL hH τ) := by
  classical
  have := weyl_finite hL hH
  have := Fintype.ofFinite (weyl hL hH)
  rw [alt, alt, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun w => ?_
  rw [map_smul, map_smul, ev_single, ev_single]
  have h1 : form hL hH τ (w.1 σ) = form hL hH σ (w⁻¹.1 τ) := by
    rw [← form_weyl hL hH w.2 σ (w⁻¹.1 τ), form_comm]
    congr 1
    exact (w.1.apply_symm_apply τ).symm
  have h2 : sgn w.1 = sgn (w⁻¹).1 := by
    have m : sgn (w⁻¹).1 * sgn w.1 = 1 := by
      rw [← sgn_mul]; change sgn (w.1⁻¹ * w.1) = 1; rw [inv_mul_cancel, sgn_one]
    linear_combination -sgn w.1 * m + sgn (w⁻¹).1 * sgn_sq hL hH hs w.2
  change sgn w.1 • (1 * Complex.exp (s * form hL hH τ (w.1 σ))) =
    sgn (w⁻¹).1 • (1 * Complex.exp (s * form hL hH σ (w⁻¹.1 τ)))
  rw [h1, h2]

include hL hH in
lemma rho_pos (hb : IsBase a P) {α : Dual ℂ H} (hα : α ∈ P) : form hL hH (rho P) α ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := hb.coord α hα
  choose p hp p' using fun i => rational_self hL hH (hb.sub (hb.mem i))
  have e : form hL hH (rho P) α = ((∑ i, k i * p i / 2 : ℚ) : ℂ) := by
    rw [hk, form_sum']
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have := cow_form hL hH (hb.sub (hb.mem i)) (rho P)
    rw [rho_cow hL hH hb, p'] at this
    rw [← Nat.cast_smul_eq_nsmul ℂ, form_smul']
    linear_combination -(k i : ℂ) / 2 * this
  rw [e]
  have : ∃ i, k i ≠ 0 := by
    by_contra no
    push Not at no
    refine (hb.sub hα).1 ?_
    rw [hk]; exact Finset.sum_eq_zero fun i _ => by rw [no i, zero_smul]
  obtain ⟨i, hi⟩ := this
  have : 0 < ∑ i, k i * p i / 2 := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · have := hp j; positivity
    · have := hp i
      have : (0 : ℚ) < k i := by exact_mod_cast Nat.pos_of_ne_zero hi
      positivity
  exact_mod_cast this.ne'

/-- Step 6: the formula for the dimension. -/
theorem dimension {V : Type w} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [IsIrreducible ℂ L V] [FiniteDimensional ℂ V] (hs : IsSimpleSystem hL hH a P) {v : V}
    {l : Dual ℂ H} (hv : IsHighest P v l) :
    (finrank ℂ V : ℂ) = ∏ᶠ α ∈ P, form hL hH (l + rho P) α / form hL hH (rho P) α := by
  classical
  have hb := isBase hs
  obtain ⟨e, f, g⟩ := exists_gen hL hH hb
  let F := ((roots_finite hH.1).subset hb.sub).toFinset
  have mF {α} (h : α ∈ F) : α ∈ P := by simpa [F] using h
  rw [finprod_eq hH hb]
  change _ = ∏ α ∈ F, _
  let p := pair hL hH
  have D1 (σ : Dual ℂ H) (s : ℂ) : ev (p σ) s (D P) =
      Complex.exp (s * form hL hH σ (rho P)) * ∏ α ∈ F, (1 - Complex.exp (-(s * form hL hH σ α))) := by
    rw [D, finprod_eq hH hb, map_mul, map_prod, ev_single, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [map_sub, map_one, ev_single, one_mul, map_neg, mul_neg]; rfl
  have key (s : ℂ) : ev (p (rho P)) s (character H V) * ev (p (rho P)) s (D P) =
      ev (p (l + rho P)) s (D P) := by
    rw [← map_mul, product hs hv, ev_alt hs, denominator hs]
  let t (σ : Dual ℂ H) (s : ℂ) := Complex.exp (s * form hL hH σ (rho P)) *
    ∏ α ∈ F, ((1 - Complex.exp (-(s * form hL hH σ α))) / s)
  have t1 (σ : Dual ℂ H) : Tendsto (t σ) (𝓝[≠] 0) (𝓝 (∏ α ∈ F, form hL hH σ α)) := by
    have h1 : Tendsto (fun s : ℂ => Complex.exp (s * form hL hH σ (rho P))) (𝓝[≠] 0) (𝓝 1) := by
      have : Continuous fun s : ℂ => Complex.exp (s * form hL hH σ (rho P)) := by fun_prop
      have := this.tendsto 0
      rw [zero_mul, Complex.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := h1.mul (tendsto_finsetProd F fun α _ => quotient_limit (form hL hH σ α))
    rwa [one_mul] at this
  have t2 : Tendsto (fun s => ev (p (rho P)) s (character H V)) (𝓝[≠] 0) (𝓝 (finrank ℂ V : ℂ)) := by
    have := (ev_continuous (p (rho P)) (character H V)).tendsto 0
    have e : ev (p (rho P)) 0 (character H V) = finrank ℂ V := by
      rw [character_eq H V hH, map_sum, finrank_sum H V hH (sum_weights hL hH hb g V)]
      push_cast
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, ev_single]; simp
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t3 := (t2.mul (t1 (rho P))).congr' (f₂ := t (l + rho P)) (by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    have := key s
    rw [D1, D1] at this
    simp only [t, Finset.prod_div_distrib, Finset.prod_const]
    have ne : s ^ F.card ≠ 0 := pow_ne_zero _ hs0
    field_simp
    linear_combination this)
  have := tendsto_nhds_unique t3 (t1 (l + rho P))
  rw [Finset.prod_div_distrib, ← this, mul_div_cancel_right₀]
  exact Finset.prod_ne_zero_iff.mpr fun α hα => rho_pos hb (mF hα)

end Arche.Lessons.LieStructure.CharacterFormula
