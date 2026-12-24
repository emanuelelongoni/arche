import Arche.Lessons.LieStructure.VermaCharacter
import Arche.Lessons.LieStructure.Reflections
import Arche.Lessons.LieStructure.CasimirValue

/-! `ring.lie-structure.weyl-character.proof`, steps 1 and 2: finite sums of the symbols `e^μ` act on
functions of `μ`, which play the role of the infinite sums; the element `D`. -/
namespace Arche.Lessons.LieStructure.FormalSums
open Module

section General
variable {G : Type*} [AddCommGroup G]

/-- Translation of functions. -/
noncomputable def shift : Multiplicative G →* End ℂ (G → ℂ) where
  toFun σ := { toFun := fun F ν => F (ν - σ.toAdd), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext F ν; simp
  map_mul' σ τ := by
    refine LinearMap.ext fun F => funext fun ν => ?_
    change F (ν - (σ.toAdd + τ.toAdd)) = F (ν - σ.toAdd - τ.toAdd)
    rw [sub_sub]

/-- The product of a finite sum of symbols `e^σ` with a possibly infinite one. -/
noncomputable def act : AddMonoidAlgebra ℂ G →ₐ[ℂ] End ℂ (G → ℂ) := AddMonoidAlgebra.lift ℂ _ G shift

lemma act_single (σ : G) (c : ℂ) (F : G → ℂ) (ν : G) :
    act (AddMonoidAlgebra.single σ c) F ν = c * F (ν - σ) := by
  rw [act, AddMonoidAlgebra.lift_single]; rfl

/-- On finite sums it is the usual product. -/
lemma act_coeff (D B : AddMonoidAlgebra ℂ G) : act D (fun ν => B.coeff ν) = fun ν => (D * B).coeff ν := by
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => funext ν; simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]; funext ν; simp [add_mul]
  | single σ c =>
    funext ν
    rw [act_single, AddMonoidAlgebra.coeff_single_mul_apply, sub_eq_neg_add]

/-- Moving the exponents by an additive bijection. -/
noncomputable def move (e : G ≃+ G) : AddMonoidAlgebra ℂ G →+* AddMonoidAlgebra ℂ G :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (e : G →+ G)

lemma move_single (e : G ≃+ G) (σ : G) (c : ℂ) :
    move e (AddMonoidAlgebra.single σ c) = AddMonoidAlgebra.single (e σ) c := by
  simp [move]

lemma act_move (e : G ≃+ G) (D : AddMonoidAlgebra ℂ G) (F : G → ℂ) (ν : G) :
    act (move e D) (fun x => F (e.symm x)) (e ν) = act D F ν := by
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single σ c => rw [move_single, act_single, act_single, map_sub, e.symm_apply_apply,
      e.symm_apply_apply]
end General

open LieAlgebra LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights Reflections
  VermaCharacter CasimirValue
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

/-- The symbol `e^μ`. -/
noncomputable abbrev ex (μ : Dual ℂ H) : AddMonoidAlgebra ℂ (Dual ℂ H) := AddMonoidAlgebra.single μ 1

omit [FiniteDimensional ℂ L] in
lemma ex_mul (μ ν : Dual ℂ H) : ex μ * ex ν = ex (μ + ν) := by
  simp [ex, AddMonoidAlgebra.single_mul_single]

/-- `D = e^ρ ∏ (1 - e^(-α))`. -/
noncomputable def D (P : Set (Dual ℂ H)) : AddMonoidAlgebra ℂ (Dual ℂ H) :=
  ex (rho P) * ∏ᶠ α ∈ P, (1 - ex (-α))

include hH in
/-- Step 2 for a part of the positive roots. -/
lemma act_ways (hb : IsBase a P) (μ : Dual ℂ H) (S : Finset (Dual ℂ H)) : (S : Set (Dual ℂ H)) ⊆ P →
    act (∏ α ∈ S, (1 - ex (-α))) (fun ν => (ways (S : Set (Dual ℂ H)) (μ - ν) : ℂ)) =
      fun ν => (ex μ).coeff ν := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    funext ν
    simp only [Finset.prod_empty, map_one, Finset.coe_empty, ways_empty, ex, sub_eq_zero]
    simp [Finsupp.single_apply, eq_comm]
  | insert α S hα ih =>
    intro h
    rw [Finset.coe_insert] at h ⊢
    rw [Finset.prod_insert hα, mul_comm, map_mul, mul_apply_eq_comp,
      ← ih ((Set.subset_insert _ _).trans h)]
    congr 1
    funext ν
    rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, act_single, one_mul, Module.End.one_apply,
      ways_insert hH hb h (by simpa using hα) (μ - ν)]
    rw [show μ - (ν - -α) = μ - ν - α by abel]
    push_cast; ring

include hH in
lemma finprod_eq {M : Type*} [CommMonoid M] (hb : IsBase a P) (f : Dual ℂ H → M) :
    ∏ᶠ α ∈ P, f α = ∏ α ∈ ((roots_finite hH.1).subset hb.sub).toFinset, f α :=
  finprod_mem_eq_finite_toFinset_prod _ _

include hH in
/-- Step 2: `D ch M(μ) = e^(μ+ρ)`. -/
theorem verma (hb : IsBase a P) (μ : Dual ℂ H) :
    act (D P) (fun ν => (ways P (μ - ν) : ℂ)) = fun ν => (ex (μ + rho P)).coeff ν := by
  have := act_ways hH hb μ ((roots_finite hH.1).subset hb.sub).toFinset (by simp)
  rw [Set.Finite.coe_toFinset] at this
  rw [D, finprod_eq hH hb, map_mul, mul_apply_eq_comp, this, act_coeff, ex_mul, add_comm]

include hL hH in
/-- Step 1: `s_i` permutes the positive roots other than `α_i`. -/
lemma permutes (hb : IsBase a P) (i : ι) {β : Dual ℂ H} (hβ : β ∈ P) (ne : β ≠ a i) :
    s hL hH (a i) β ∈ P ∧ s hL hH (a i) β ≠ a i := by
  classical
  obtain ⟨z, hz, r⟩ := reflect hL hH (hb.sub (hb.mem i)) (hb.sub hβ)
  have e : s hL hH (a i) β = β - (z : ℂ) • a i := by rw [s_apply, hz]
  refine ⟨?_, fun q => ?_⟩
  · rw [← e] at r
    refine (hb.sign _ r).resolve_right fun neg => ne ?_
    obtain ⟨k, hk⟩ := hb.coord β hβ
    obtain ⟨m, hm⟩ := hb.coord _ neg
    have li := Fintype.linearIndependent_iff.mp hb.indep
      (fun j => (k j : ℂ) + m j - if j = i then (z : ℂ) else 0) (by
        simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_smul,
          zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_smul_eq_nsmul]
        rw [← hk, ← hm, e]; module)
    have z0 (j : ι) (hj : j ≠ i) : k j = 0 := by
      have := li j
      rw [if_neg hj, sub_zero] at this
      have : k j + m j = 0 := by exact_mod_cast this
      omega
    have hk' : β = (k i : ℂ) • a i := by
      rw [hk, Finset.sum_eq_single i (fun j _ hj => by rw [z0 j hj, zero_smul]) (by simp),
        Nat.cast_smul_eq_nsmul]
    have := multiples hL hH (hb.sub (hb.mem i)) (c := (k i : ℂ))
      (by rw [← hk']; exact hb.sub hβ)
    rcases this with h | h
    · rw [hk', h, one_smul]
    · exfalso
      have : ((k i : ℤ)) = -1 := by exact_mod_cast h
      omega
  · have b : β = s hL hH (a i) (a i) := by
      have b := congrArg (s hL hH (a i)) q
      rwa [show s hL hH (a i) (s hL hH (a i) β) = β from refl_refl hL hH (a i) β] at b
    have : β = -a i := by rw [b, s_apply, cow_simple hL hH hb]; module
    obtain ⟨h0, -, pos⟩ := height hb
    obtain ⟨m, m0, hm⟩ := pos _ hβ
    obtain ⟨n, n0, hn⟩ := pos _ (hb.mem i)
    rw [this, LinearMap.neg_apply, hn] at hm
    have : -(n : ℤ) = m := by exact_mod_cast hm
    omega

include hL hH in
/-- A product over the positive roots other than `α_i` does not change under `s_i`. -/
lemma prod_permutes {M : Type*} [CommMonoid M] [DecidableEq (Dual ℂ H)] (hb : IsBase a P) (i : ι)
    (f : Dual ℂ H → M) :
    ∏ α ∈ ((roots_finite hH.1).subset hb.sub).toFinset.erase (a i), f (s hL hH (a i) α) =
      ∏ α ∈ ((roots_finite hH.1).subset hb.sub).toFinset.erase (a i), f α := by
  have m (β) (h : β ∈ ((roots_finite hH.1).subset hb.sub).toFinset.erase (a i)) :
      s hL hH (a i) β ∈ ((roots_finite hH.1).subset hb.sub).toFinset.erase (a i) := by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at h ⊢
    exact (permutes hL hH hb i h.2 h.1).symm
  exact Finset.prod_bij' (fun β _ => s hL hH (a i) β) (fun β _ => s hL hH (a i) β) m m
    (fun β _ => refl_refl hL hH (a i) β) (fun β _ => refl_refl hL hH (a i) β) fun _ _ => rfl

include hL hH in
/-- Step 1: `ρ(h_i) = 1`. -/
theorem rho_cow (hb : IsBase a P) (i : ι) : rho P (cow hL hH (a i)) = 1 := by
  classical
  let F := ((roots_finite hH.1).subset hb.sub).toFinset
  have mi : a i ∈ F := by simpa [F] using hb.mem i
  have e : (2 : ℂ) • rho P = ∑ α ∈ F, α := by
    rw [rho, smul_smul, finsum_mem_eq_finite_toFinset_sum _ ((roots_finite hH.1).subset hb.sub)]
    norm_num; rfl
  have p := prod_permutes hL hH hb i (fun α => Multiplicative.ofAdd α)
  rw [← ofAdd_sum, ← ofAdd_sum] at p
  have p : ∑ α ∈ F.erase (a i), s hL hH (a i) α = ∑ α ∈ F.erase (a i), α := p
  have q : s hL hH (a i) ((2 : ℂ) • rho P) = (2 : ℂ) • rho P - (2 : ℂ) • a i := by
    rw [e, ← Finset.add_sum_erase F _ mi, map_add, map_sum, p, s_apply, cow_simple hL hH hb]; module
  rw [s_apply, LinearMap.smul_apply, smul_eq_mul, sub_right_inj] at q
  have c := cow_simple hL hH hb i
  have := congrArg (fun x : Dual ℂ H => x (cow hL hH (a i))) q
  simp only [LinearMap.smul_apply, smul_eq_mul, c] at this
  linear_combination this / 4

lemma s_rho (hb : IsBase a P) (i : ι) : s hL hH (a i) (rho P) = rho P - a i := by
  rw [s_apply, rho_cow hL hH hb, one_smul]

/-- The sign of an element of the Weyl group is its determinant. -/
noncomputable def sgn (w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) : ℂ :=
  LinearMap.det (w : Dual ℂ H →ₗ[ℂ] Dual ℂ H)

lemma sgn_s (hb : IsBase a P) (i : ι) : sgn (s hL hH (a i)) = -1 := by
  have : (s hL hH (a i) : Dual ℂ H →ₗ[ℂ] Dual ℂ H) =
      LinearMap.transvection (Module.Dual.eval ℂ H (cow hL hH (a i))) (-a i) := by
    refine LinearMap.ext fun x => ?_
    change s hL hH (a i) x = _
    rw [s_apply, LinearMap.transvection.apply, Module.Dual.eval_apply]; module
  rw [sgn, this, LinearMap.transvection.det, map_neg, Module.Dual.eval_apply, cow_simple hL hH hb]
  norm_num

omit [FiniteDimensional ℂ L] in
lemma sgn_mul (u v : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) : sgn (u * v) = sgn u * sgn v :=
  LinearMap.det_comp _ _
omit [FiniteDimensional ℂ L] in
lemma sgn_one : sgn (1 : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) = 1 := LinearMap.det_id

/-- The action of a linear bijection on finite sums. -/
noncomputable abbrev mv (w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) := move w.toAddEquiv

omit [FiniteDimensional ℂ L] in
lemma mv_ex (w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) (μ : Dual ℂ H) : mv w (ex μ) = ex (w μ) := move_single _ _ _

omit [FiniteDimensional ℂ L] in
lemma mv_mul (u v : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) (B : AddMonoidAlgebra ℂ (Dual ℂ H)) :
    mv (u * v) B = mv u (mv v B) := by
  induction B using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ c => rw [move_single, move_single, move_single]; rfl

omit [FiniteDimensional ℂ L] in
lemma mv_one (B : AddMonoidAlgebra ℂ (Dual ℂ H)) : mv (1 : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) B = B := by
  induction B using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single σ c => rw [move_single]; rfl

/-- Step 1 for a simple reflection. -/
lemma mv_s (hb : IsBase a P) (i : ι) : mv (s hL hH (a i)) (D P) = -D P := by
  classical
  have mi : a i ∈ ((roots_finite hH.1).subset hb.sub).toFinset := by simpa using hb.mem i
  rw [D, finprod_eq hH hb, ← Finset.mul_prod_erase _ _ mi, map_mul, map_mul, map_prod, mv_ex]
  have p := prod_permutes hL hH hb i (fun α => 1 - ex (-α))
  have q (α : Dual ℂ H) : mv (s hL hH (a i)) (1 - ex (-α)) = 1 - ex (-(s hL hH (a i) α)) := by
    rw [map_sub, map_one, mv_ex, map_neg]
  simp only [q, p]
  have si : s hL hH (a i) (a i) = -a i := by rw [s_apply, cow_simple hL hH hb]; module
  rw [si, neg_neg, s_rho hL hH hb, ← mul_assoc, ← mul_assoc, ← neg_mul]
  congr 1
  rw [mul_sub, mul_sub, ex_mul, ex_mul, mul_one, mul_one, sub_add_cancel, ← sub_eq_add_neg, neg_sub]

/-- Step 1: `w D = sgn(w) D`. -/
theorem mv_D (hs : IsSimpleSystem hL hH a P) {w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H} (hw : w ∈ weyl hL hH) :
    mv w (D P) = sgn w • D P := by
  have smul (w : Dual ℂ H ≃ₗ[ℂ] Dual ℂ H) (c : ℂ) (B : AddMonoidAlgebra ℂ (Dual ℂ H)) :
      mv w (c • B) = c • mv w B := by
    induction B using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | single σ d => rw [AddMonoidAlgebra.smul_single, move_single, move_single,
        AddMonoidAlgebra.smul_single]
  rw [weyl_eq hL hH hs] at hw
  induction hw using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; rw [mv_s hL hH (isBase hs), sgn_s hL hH (isBase hs), neg_one_smul]
  | one => rw [mv_one, sgn_one, one_smul]
  | mul u v _ _ hu hv => rw [mv_mul, hv, smul, hu, sgn_mul, smul_smul, mul_comm]
  | inv u _ hu =>
    have := congrArg (fun B => mv u⁻¹ B) hu
    rw [← mv_mul, inv_mul_cancel, mv_one, smul] at this
    have m : sgn u⁻¹ * sgn u = 1 := by rw [← sgn_mul, inv_mul_cancel, sgn_one]
    conv_rhs => rw [this]
    rw [smul_smul, m, one_smul]

end Arche.Lessons.LieStructure.FormalSums
