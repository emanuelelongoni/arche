import Arche.Lessons.MissingAlgebra.Descent.DivisionValuation

/-! The residue field of a division algebra over a local field, and the inequality `n² ≤ ef`. -/

open Module Arche.Lessons.LocalFields Basic Extension ExtensionClosure

namespace Arche.Lessons.MissingAlgebra.Descent.DivisionResidue

set_option autoImplicit false

open DivisionValuation

universe u
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable (D : Type u) [DivisionRing D] [Algebra K D] [FiniteDimensional K D] (hv : IsLocalField v)

/-- The integers of `D`. -/
def O : Subring D where
  carrier := {x | 0 ≤ w D hv x}
  mul_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, AddValuation.map_mul]; exact add_nonneg hx hy
  one_mem' := by rw [Set.mem_ofPred_eq, AddValuation.map_one]
  add_mem' hx hy := (w D hv).map_le_add hx hy
  zero_mem' := by rw [Set.mem_ofPred_eq, AddValuation.map_zero]; exact le_top
  neg_mem' {x} hx := by rw [Set.mem_ofPred_eq, AddValuation.map_neg]; exact hx

/-- The elements of positive value. -/
def PP : Ideal (O D hv) where
  carrier := {x | 0 < w D hv (x : D)}
  add_mem' hx hy := (w D hv).map_lt_add hx hy
  zero_mem' := by
    change 0 < w D hv 0
    rw [AddValuation.map_zero]; exact WithTop.coe_lt_top 0
  smul_mem' c x hx := by
    change 0 < w D hv ((c : D) * x)
    rw [AddValuation.map_mul]; exact lt_of_lt_of_le hx (le_add_of_nonneg_left c.2)

instance : (PP D hv).IsTwoSided := ⟨fun {x} c hx => by
  change 0 < w D hv ((x : D) * c)
  rw [AddValuation.map_mul]; exact add_pos_of_pos_of_nonneg hx c.2⟩

/-- The residue ring `ℓ`. -/
abbrev ell := O D hv ⧸ PP D hv

abbrev rho : O D hv →+* ell D hv := Ideal.Quotient.mk _

variable {D hv}

theorem mem_PP {x : O D hv} : x ∈ PP D hv ↔ 0 < w D hv (x : D) := Iff.rfl

theorem rho_eq_zero {x : O D hv} : rho D hv x = 0 ↔ 0 < w D hv (x : D) := Ideal.Quotient.eq_zero_iff_mem

/-- The elements outside `𝔓` are units, so `ℓ` is a division ring. -/
theorem exists_inv (x : O D hv) (h : rho D hv x ≠ 0) : ∃ y : O D hv, x * y = 1 ∧ y * x = 1 := by
  have h0 : w D hv (x : D) = 0 := le_antisymm (not_lt.1 fun h1 => h (rho_eq_zero.2 h1)) x.2
  have hx : (x : D) ≠ 0 := fun h1 => by
    rw [h1, AddValuation.map_zero] at h0; exact WithTop.top_ne_zero h0
  have h1 : w D hv (x : D)⁻¹ = 0 := by
    have := AddValuation.map_mul (w D hv) (x : D) (x : D)⁻¹
    rwa [mul_inv_cancel₀ hx, AddValuation.map_one, h0, zero_add, eq_comm] at this
  exact ⟨⟨(x : D)⁻¹, h1.ge⟩, Subtype.ext (mul_inv_cancel₀ hx), Subtype.ext (inv_mul_cancel₀ hx)⟩

instance : Nontrivial (ell D hv) := ⟨1, 0, fun h => by
  have h1 := rho_eq_zero.1 ((map_one (rho D hv)).trans h)
  change 0 < w D hv 1 at h1
  rw [AddValuation.map_one] at h1; exact lt_irrefl _ h1⟩

theorem exists_mul_inv {x : ell D hv} (h : x ≠ 0) : ∃ y, x * y = 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, h1, -⟩ := exists_inv x h
  exact ⟨rho D hv y, by rw [← map_mul, h1, map_one]⟩

noncomputable instance : DivisionRing (ell D hv) :=
  DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · left
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, h1, h2⟩ := exists_inv x h
      exact ⟨⟨rho D hv x, rho D hv y, by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one]⟩, rfl⟩

/-! ### The residue field of `K` in `ℓ` -/

variable (D hv) in
def intK : 𝒪 v →+* O D hv := ((algebraMap K D).comp (𝒪 v).subtype).codRestrict _ fun x => by
  change 0 ≤ w D hv (algebraMap K D x)
  exact_mod_cast (le_w_algebraMap hv (x : K) 0).2 x.2

theorem coe_intK (x : 𝒪 v) : (intK D hv x : D) = algebraMap K D x := rfl

noncomputable instance : Algebra (Res v) (ell D hv) :=
  (Ideal.quotientMap (PP D hv) (intK D hv) fun x hx => by
    change 0 < w D hv (algebraMap K D x)
    refine lt_of_lt_of_le ?_ ((le_w_algebraMap hv (x : K) 1).2 hx)
    exact_mod_cast one_pos (α := ℚ)).toAlgebra' fun c x => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (rho D hv) (Subtype.ext (Algebra.commutes (c : K) (x : D)))

theorem red_smul (c : 𝒪 v) (x : O D hv) : red v c • rho D hv x = rho D hv (intK D hv c * x) := by
  rw [Algebra.smul_def, map_mul]; rfl

/-- Elements with independent residues are independent over `K`. -/
theorem independent {ι : Type*} [Fintype ι] (a : ι → O D hv)
    (h : LinearIndependent (Res v) fun i => rho D hv (a i)) : LinearIndependent K fun i => (a i : D) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨j, hj⟩ := hne
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i₀, h0⟩ := Finite.exists_min fun i => v (c i)
  have hi : c i₀ ≠ 0 := fun h1 => by
    have := h0 j
    rw [h1, AddValuation.map_zero, top_le_iff, AddValuation.top_iff] at this
    exact hj this
  have hb : ∀ i, (c i₀)⁻¹ * c i ∈ 𝒪 v := fun i => by
    by_cases hci : c i = 0
    · rw [hci, mul_zero]; exact (𝒪 v).zero_mem
    · have := h0 i
      rw [← coe_ord v hi, ← coe_ord v hci, WithTop.coe_le_coe] at this
      refine (le_iff_ord v (m := 0) (mul_ne_zero (inv_ne_zero hi) hci)).2 ?_
      rw [ord_mul v (inv_ne_zero hi) hci, ord_inv v hi]; omega
  rw [Fintype.linearIndependent_iff] at h
  have h2 := h (fun i => red v ⟨_, hb i⟩) (by
    simp only [red_smul, ← map_sum]
    rw [show ∑ i, intK D hv ⟨_, hb i⟩ * a i = 0 from Subtype.ext ?_, map_zero]
    rw [AddSubmonoidClass.coe_finsetSum]
    have : ∑ i, ((c i₀)⁻¹ * c i) • (a i : D) = 0 := by
      simp only [mul_smul, ← Finset.smul_sum, hc, smul_zero]
    simp only [Algebra.smul_def] at this
    exact this) i₀
  have h3 : (⟨_, hb i₀⟩ : 𝒪 v) = 1 := Subtype.ext (inv_mul_cancel₀ hi)
  rw [h3, map_one] at h2
  exact one_ne_zero h2

instance : Module.Finite (Res v) (ell D hv) := by
  have h : Module.rank (Res v) (ell D hv) ≤ (finrank K D : ℕ) := rank_le fun s hs => by
    choose a ha using fun x : ell D hv => Ideal.Quotient.mk_surjective (I := PP D hv) x
    have h1 := independent (fun x : s => a x) (by simpa only [ha] using hs)
    simpa using h1.fintype_card_le_finrank
  exact Module.rank_lt_aleph0_iff.1 (h.trans_lt (Cardinal.natCast_lt_aleph0))

/-- `ℓ` is finite, so it is commutative. -/
theorem finite_ell : Finite (ell D hv) := by
  have := hv.finite_res
  exact Module.finite_of_finite (Res v)

/-! ### The span of the products -/

/-- The limit: if all integers are combinations of the `g i` up to elements of value at least `1`, then all
integers are combinations. -/
theorem exists_limit {ι : Type*} [Fintype ι] (g : ι → D) (hg : ∀ i, 0 ≤ w D hv (g i))
    (h : ∀ x ∈ O D hv, ∃ C : ι → 𝒪 v, 1 ≤ w D hv (x - ∑ i, (C i : K) • g i)) :
    ∀ x ∈ O D hv, ∃ c : ι → K, x = ∑ i, c i • g i := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have hπ0 : algebraMap K D π ≠ 0 := by simpa using hπ.ne_zero
  have hwπ : ∀ m : ℕ, w D hv (algebraMap K D (π ^ m)) = ((m : ℚ) : WithTop ℚ) := fun m => by
    rw [w_algebraMap, ← zpow_natCast, hπ.val_zpow, scale_coe]; simp
  choose C hC using h
  intro x hx
  have hnext : ∀ y : O D hv, (algebraMap K D π)⁻¹ * ((y : D) - ∑ i, (C y y.2 i : K) • g i) ∈ O D hv := fun y => by
    change 0 ≤ w D hv _
    have h1 := hC y y.2
    generalize (y : D) - ∑ i, (C y y.2 i : K) • g i = z at h1
    have h2 : w D hv z = 1 + w D hv ((algebraMap K D π)⁻¹ * z) := by
      have h3 := hwπ 1
      rw [pow_one, Nat.cast_one] at h3
      rw [show (1 : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) from rfl, ← h3, ← AddValuation.map_mul,
        mul_inv_cancel_left₀ hπ0]
    rw [h2] at h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 (by rwa [add_zero])
  obtain ⟨X, hX0, hXs⟩ : ∃ X : ℕ → O D hv, (X 0 : D) = x ∧ ∀ m : ℕ, (X (m + 1) : D) =
      (algebraMap K D π)⁻¹ * ((X m : D) - ∑ i, (C (X m : D) (X m).2 i : K) • g i) := by
    let step : O D hv → O D hv := fun y => ⟨_, hnext y⟩
    refine ⟨fun m => step^[m] ⟨x, hx⟩, rfl, fun m => ?_⟩
    exact congrArg Subtype.val (Function.iterate_succ_apply' step m ⟨x, hx⟩)
  have hX : ∀ m : ℕ, algebraMap K D π * (X (m + 1) : D) =
      (X m : D) - ∑ i, (C (X m : D) (X m).2 i : K) • g i := fun m => by
    rw [hXs, mul_inv_cancel_left₀ hπ0]
  let S : ι → ℕ → K := fun i m => ∑ j ∈ Finset.range m, π ^ j * (C (X j : D) (X j).2 i : K)
  have hS : ∀ m, x = ∑ i, S i m • g i + algebraMap K D (π ^ m) * X m := fun m => by
    induction m with
    | zero => simp [S, hX0]
    | succ m ih =>
      have h1 : ∑ i, S i (m + 1) • g i = ∑ i, S i m • g i +
          algebraMap K D (π ^ m) * ∑ i, (C (X m) (X m).2 i : K) • g i := by
        simp only [S, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        rw [Algebra.smul_def (π ^ m)]
      rw [h1, pow_succ, map_mul, mul_assoc, hX, mul_sub]
      rw [add_assoc, add_sub_cancel]; exact ih
  have hlim : ∀ i, ∃ c, Conv v (S i) c := fun i => hv.complete _ (toInf_of_le fun m => by
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
    have h1 := coe_add_le v (hπ.val_pow m).ge (show ((0 : ℤ) : WithTop ℤ) ≤ v (C (X m) (X m).2 i : K) from
      (C (X m) (X m).2 i).2)
    rwa [add_zero] at h1)
  choose c hc using hlim
  refine ⟨c, sub_eq_zero.1 ((w D hv).top_iff.1 ?_)⟩
  have hall : ∀ m : ℕ, ((m : ℚ) : WithTop ℚ) ≤ w D hv (x - ∑ i, c i • g i) := fun m => by
    choose N hN using fun i => hc i m
    let M := max m (Finset.univ.sup N)
    have h1 : x - ∑ i, c i • g i = algebraMap K D (π ^ M) * X M - ∑ i, (c i - S i M) • g i := by
      conv_lhs => rw [hS M]
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    rw [h1]
    refine (w D hv).map_le_sub ?_ ((w D hv).map_le_sum fun i _ => ?_)
    · rw [AddValuation.map_mul, hwπ]
      refine le_add_of_le_of_nonneg ?_ (X M).2
      exact_mod_cast le_max_left _ _
    · rw [Algebra.smul_def, AddValuation.map_mul]
      refine le_add_of_le_of_nonneg ?_ (hg i)
      have h2 := hN i M ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))
      exact_mod_cast (le_w_algebraMap hv _ m).2 h2
  by_contra hne
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨m, hm⟩ := exists_nat_gt q
  have := hall m
  rw [← hq, WithTop.coe_le_coe] at this
  exact absurd hm (not_lt.2 this)

/-- Step 2: `n² ≤ ef`. -/
theorem le_mul {e : ℕ} (he : 0 < e) {p : D} (hp : w D hv p = ((1 / e : ℚ) : WithTop ℚ))
    (hval : ∀ x : D, x ≠ 0 → ∃ j : ℤ, w D hv x = ((j / e : ℚ) : WithTop ℚ)) :
    finrank K D ≤ e * finrank (Res v) (ell D hv) := by
  classical
  let f := finrank (Res v) (ell D hv)
  let b : Basis (Fin f) (Res v) (ell D hv) := finBasis _ _
  choose a ha using fun i => Ideal.Quotient.mk_surjective (I := PP D hv) (b i)
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  have hp0 : p ≠ 0 := fun h => by rw [h, AddValuation.map_zero] at hp; exact WithTop.top_ne_coe hp
  have hpj : ∀ j : ℕ, w D hv (p ^ j) = ((j / e : ℚ) : WithTop ℚ) := fun j => by
    induction j with
    | zero => rw [pow_zero, AddValuation.map_one]; simp
    | succ j ih =>
      rw [pow_succ, AddValuation.map_mul, ih, hp, ← WithTop.coe_add]
      congr 1; push_cast; ring
  -- A positive value is at least `1/e`.
  have hpos : ∀ x : D, 0 < w D hv x → ((1 / e : ℚ) : WithTop ℚ) ≤ w D hv x := fun x hx => by
    by_cases h0 : x = 0
    · rw [h0, AddValuation.map_zero]; exact le_top
    · obtain ⟨j, hj⟩ := hval x h0
      rw [hj] at hx ⊢
      have h1 : (0 : ℚ) < j / e := by exact_mod_cast hx
      have h2 : (0 : ℚ) < j := by
        by_contra h; exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) he'.le))
      have h3 : (1 : ℤ) ≤ j := by exact_mod_cast h2
      exact WithTop.coe_le_coe.2 (div_le_div_of_nonneg_right (by exact_mod_cast h3) he'.le)
  -- One subtraction.
  have hstep : ∀ (y : D) (j : ℕ), ((j / e : ℚ) : WithTop ℚ) ≤ w D hv y → ∃ C : Fin f → 𝒪 v,
      (((j + 1 : ℕ) / e : ℚ) : WithTop ℚ) ≤ w D hv (y - ∑ i, (C i : K) • ((a i : D) * p ^ j)) := fun y j hy => by
    have hpj0 : p ^ j ≠ 0 := pow_ne_zero _ hp0
    have h1 : y * (p ^ j)⁻¹ ∈ O D hv := by
      change 0 ≤ w D hv _
      have h2 := AddValuation.map_mul (w D hv) (y * (p ^ j)⁻¹) (p ^ j)
      rw [inv_mul_cancel_right₀ hpj0, hpj] at h2
      rw [h2] at hy
      exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).1 (by rwa [zero_add])
    choose C hC using fun i => red_surjective v (b.repr (rho D hv ⟨_, h1⟩) i)
    refine ⟨C, ?_⟩
    have h2 : rho D hv (⟨_, h1⟩ - ∑ i, intK D hv (C i) * a i) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero]
      conv_lhs => rw [← b.sum_repr (rho D hv ⟨_, h1⟩)]
      exact Finset.sum_congr rfl fun i _ => by rw [← red_smul, hC]; exact congrArg _ (ha i).symm
    have h3 := hpos _ (rho_eq_zero.1 h2)
    have h4 : y - ∑ i, (C i : K) • ((a i : D) * p ^ j) =
        ((⟨_, h1⟩ - ∑ i, intK D hv (C i) * a i : O D hv) : D) * p ^ j := by
      rw [AddSubgroupClass.coe_sub, sub_mul, inv_mul_cancel_right₀ hpj0, AddSubmonoidClass.coe_finsetSum,
        Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [Subring.coe_mul, coe_intK, Algebra.smul_def, mul_assoc]
    rw [h4, AddValuation.map_mul, hpj]
    refine le_trans (le_of_eq ?_) (add_le_add_left h3 _)
    rw [← WithTop.coe_add]; congr 1; push_cast; ring
  -- All steps up to the exponent `J`.
  have hsteps : ∀ J : ℕ, ∀ x ∈ O D hv, ∃ C : ℕ → Fin f → 𝒪 v, ((J / e : ℚ) : WithTop ℚ) ≤
      w D hv (x - ∑ j ∈ Finset.range J, ∑ i, (C j i : K) • ((a i : D) * p ^ j)) := fun J x hx => by
    induction J with
    | zero => exact ⟨fun _ _ => 0, by simpa using (show 0 ≤ w D hv x from hx)⟩
    | succ J ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨C', hC'⟩ := hstep _ J hC
      refine ⟨Function.update C J C', ?_⟩
      rw [Finset.sum_range_succ, Function.update_self, ← sub_sub]
      rw [show ∑ j ∈ Finset.range J, ∑ i, (Function.update C J C' j i : K) • ((a i : D) * p ^ j) =
        ∑ j ∈ Finset.range J, ∑ i, (C j i : K) • ((a i : D) * p ^ j) from
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]]
      exact hC'
  let g : Fin e × Fin f → D := fun q => (a q.2 : D) * p ^ (q.1 : ℕ)
  have hlim := exists_limit (hv := hv) g (fun q => by
    rw [AddValuation.map_mul, hpj]
    exact add_nonneg (a q.2).2 (WithTop.coe_le_coe.2 (by positivity))) fun x hx => by
      obtain ⟨C, hC⟩ := hsteps e x hx
      refine ⟨fun q => C q.1 q.2, ?_⟩
      rw [div_self he'.ne'] at hC
      rw [Fintype.sum_prod_type]
      rwa [← Fin.sum_univ_eq_sum_range (fun j => ∑ i, (C j i : K) • ((a i : D) * p ^ j))] at hC
  have hspan : ⊤ ≤ Submodule.span K (Set.range g) := fun x _ => by
    obtain ⟨π, hπ⟩ := hv.exists_unif
    obtain ⟨s, hs⟩ : ∃ s : ℕ, algebraMap K D (π ^ s) * x ∈ O D hv := by
      by_cases hx : x = 0
      · exact ⟨0, by rw [hx, mul_zero]; exact (O D hv).zero_mem⟩
      · obtain ⟨j, hj⟩ := hval x hx
        obtain ⟨s, hs⟩ := exists_nat_ge (-(j / e : ℚ))
        refine ⟨s, ?_⟩
        change 0 ≤ w D hv _
        rw [AddValuation.map_mul, w_algebraMap, ← zpow_natCast, hπ.val_zpow, scale_coe, hj, ← WithTop.coe_add]
        refine WithTop.coe_le_coe.2 ?_
        push_cast; linarith
    obtain ⟨c, hc⟩ := hlim _ hs
    have h1 : x = (π ^ s)⁻¹ • ∑ i, c i • g i := by
      rw [← hc, ← Algebra.smul_def, inv_smul_smul₀ (pow_ne_zero _ hπ.ne_zero)]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have h1 := finrank_range_le_card (R := K) (b := g)
  rw [Set.finrank, top_le_iff.1 hspan, finrank_top, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
  exact h1

end Arche.Lessons.MissingAlgebra.Descent.DivisionResidue
