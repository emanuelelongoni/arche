import Arche.Lessons.TropicalGeometry.Valuations
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Arche.Lessons.TropicalGeometry.Kapranov

open Finset Univariate Topology

section ResidueField

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

/-- The ring `R` of the elements with `v(x) ≥ 0`. -/
def R : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    have ha : 0 ≤ v a := ha
    have hb : 0 ≤ v b := hb
    change 0 ≤ v (a * b)
    rw [v.map_mul]; exact add_nonneg ha hb
  one_mem' := by change 0 ≤ v 1; rw [v.map_one]
  add_mem' {a b} ha hb := v.map_le_add ha hb
  zero_mem' := by change 0 ≤ v 0; rw [v.map_zero]; exact le_top
  neg_mem' {a} ha := by change 0 ≤ v (-a); rw [v.map_neg]; exact ha

/-- The ideal of the elements with `v(x) > 0`. -/
def m : Ideal (R v) where
  carrier := {x | 0 < v (x : K)}
  add_mem' {a b} ha hb := v.map_lt_add ha hb
  zero_mem' := by change 0 < v ((0 : R v) : K); simp
  smul_mem' a x hx := by
    change 0 < v ((a : K) * x)
    rw [v.map_mul]; exact lt_of_lt_of_le hx (le_add_of_nonneg_left a.2)

variable {v}

theorem not_mem {x : R v} (h : x ∉ m v) : v (x : K) = 0 := le_antisymm (not_lt.1 h) x.2

/-- All elements of `R` outside `m` are units, so `m` is maximal and `R/m` is a field. -/
instance maximal : (m v).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
  · have h : 0 < v ((1 : R v) : K) := h
    simp at h
  · have h0 := not_mem hx
    have hne : (x : K) ≠ 0 := fun e => by simp [e] at h0
    have hi : 0 ≤ v (x : K)⁻¹ := by
      have := v.map_mul (x : K)⁻¹ x
      rw [inv_mul_cancel₀ hne, v.map_one, h0, add_zero] at this
      exact this.le
    have e : (1 : R v) = ⟨(x : K)⁻¹, hi⟩ * x := Subtype.ext (inv_mul_cancel₀ hne).symm
    rw [e]
    exact J.mul_mem_left _ hxJ

variable (v) in
/-- The residue field `k`. -/
abbrev k := R v ⧸ m v

noncomputable instance : Field (k v) := Ideal.Quotient.field (m v)

variable (v) in
/-- The reduction. -/
abbrev red : R v →+* k v := Ideal.Quotient.mk (m v)

theorem red_ne {x : R v} : red v x ≠ 0 ↔ v (x : K) = 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨not_mem, fun h (h' : 0 < v (x : K)) => h'.ne' h⟩

/-- Step 2. A monic polynomial of positive degree over `k` has a root in `k`. -/
theorem has_root [IsAlgClosed K] (g : Polynomial (k v)) (hg : g.Monic) (hd : 1 ≤ g.natDegree) :
    ∃ a, g.IsRoot a := by
  have hl : g ∈ Polynomial.lifts (red v) :=
    Polynomial.map_surjective _ Ideal.Quotient.mk_surjective g
  obtain ⟨G, hG, hGd, hGm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hg
  set G' := G.map (R v).subtype with hG'
  have hGm' : G'.Monic := hGm.map _
  have hN : G'.natDegree = G.natDegree := hGm.natDegree_map _
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root G' (by
    rw [Polynomial.degree_eq_natDegree hGm'.ne_zero, hN, hGd]
    exact_mod_cast (by omega : g.natDegree ≠ 0))
  have hR : 0 ≤ v α := by
    by_contra hneg
    have hneg := not_le.1 hneg
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hneg)
    rw [← hr] at hneg
    have hr0 : r < 0 := by exact_mod_cast hneg
    have pw : ∀ i : ℕ, v (α ^ i) = ((i * r : ℝ) : WithTop ℝ) := fun i => by
      rw [v.map_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul]
    -- `α ^ N` is the only term with the smallest valuation
    have h1 : v (G'.eval α) = v (α ^ G'.natDegree) := by
      rw [Polynomial.eval_eq_sum_range, val_sum_of_lt v _ _ G'.natDegree (by simp)]
      · rw [hGm'.coeff_natDegree, one_mul]
      · intro i hi hne
        have hlt : i < G'.natDegree := by have := mem_range.1 hi; omega
        have hlt' : (i : ℝ) < G'.natDegree := by exact_mod_cast hlt
        rw [hGm'.coeff_natDegree, one_mul, v.map_mul, pw, pw]
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (mul_lt_mul_of_neg_right hlt' hr0)) ?_
        have : 0 ≤ v (G'.coeff i) := by rw [hG', Polynomial.coeff_map]; exact (G.coeff i).2
        exact le_add_of_nonneg_left this
    rw [hα, v.map_zero, pw] at h1
    exact WithTop.top_ne_coe h1
  refine ⟨red v ⟨α, hR⟩, ?_⟩
  have h2 : G.eval ⟨α, hR⟩ = 0 := by
    have : (R v).subtype (G.eval ⟨α, hR⟩) = 0 := by
      rw [← Polynomial.eval_map_apply]
      exact hα
    exact Subtype.ext this
  rw [Polynomial.IsRoot, ← hG, Polynomial.eval_map_apply, h2, map_zero]

/-- Step 2. The residue field is infinite. -/
theorem infinite [IsAlgClosed K] : Infinite (k v) := by
  classical
  by_contra hfin
  have : Finite (k v) := not_infinite_iff_finite.1 hfin
  have := Fintype.ofFinite (k v)
  set p : Polynomial (k v) := ∏ b : k v, (Polynomial.X - Polynomial.C b) with hp
  have pm : p.Monic := Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b
  have pd : p.natDegree = Fintype.card (k v) := by
    rw [hp, Polynomial.natDegree_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C b]
    simp
  have pos : 0 < p.natDegree := pd ▸ Fintype.card_pos
  obtain ⟨a, ha⟩ := has_root (p + Polynomial.C 1)
    (pm.add_of_left (lt_of_le_of_lt Polynomial.degree_C_le
      (Polynomial.natDegree_pos_iff_degree_pos.1 pos)))
    (by rw [Polynomial.natDegree_add_C]; exact pos)
  have h0 : p.eval a = 0 := by
    rw [hp, Polynomial.eval_prod]
    exact prod_eq_zero (mem_univ a) (by simp)
  simp [Polynomial.IsRoot, h0] at ha

end ResidueField

/-! ### The hypersurface -/

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ)) {n : ℕ}

/-- The value `v(c_u) + u · w` of the term with the exponent `u`. -/
noncomputable def term (F : MvPolynomial (Fin (n + 1)) K) (w : Fin (n + 1) → ℝ)
    (u : Fin (n + 1) →₀ ℕ) : WithTop ℝ := v (F.coeff u) + ((∑ i, u i * w i : ℝ) : WithTop ℝ)

/-- The tropical hypersurface: the minimum of the terms is attained for at least two exponents of
the support. -/
def T (F : MvPolynomial (Fin (n + 1)) K) : Set (Fin (n + 1) → ℝ) :=
  {w | ∃ u ∈ F.support, ∃ u' ∈ F.support, u ≠ u' ∧
    term v F w u = F.support.inf (term v F w) ∧ term v F w u' = F.support.inf (term v F w)}

/-- The value group. -/
def Γ : Set ℝ := {γ | ∃ x : K, x ≠ 0 ∧ v x = γ}

variable {v}

/-- The terms as real numbers. -/
noncomputable def ℓ (v : AddValuation K (WithTop ℝ)) (F : MvPolynomial (Fin (n + 1)) K)
    (u : Fin (n + 1) →₀ ℕ) (w : Fin (n + 1) → ℝ) : ℝ :=
  (v (F.coeff u)).untopD 0 + ∑ i, u i * w i

theorem co {F : MvPolynomial (Fin (n + 1)) K} {u : Fin (n + 1) →₀ ℕ} (hu : u ∈ F.support) :
    v (F.coeff u) = (((v (F.coeff u)).untopD 0 : ℝ) : WithTop ℝ) :=
  (coe_untopD (v.ne_top_iff.2 (MvPolynomial.mem_support_iff.1 hu))).symm

theorem term_eq {F : MvPolynomial (Fin (n + 1)) K} {u : Fin (n + 1) →₀ ℕ} (hu : u ∈ F.support)
    (w : Fin (n + 1) → ℝ) : term v F w u = (ℓ v F u w : WithTop ℝ) := by
  rw [term, co hu, ← WithTop.coe_add]; rfl

theorem mem_T {F : MvPolynomial (Fin (n + 1)) K} {w : Fin (n + 1) → ℝ} : w ∈ T v F ↔
    ∃ u ∈ F.support, ∃ u' ∈ F.support, u ≠ u' ∧ ℓ v F u w = ℓ v F u' w ∧
      ∀ s ∈ F.support, ℓ v F u w ≤ ℓ v F s w := by
  constructor
  · rintro ⟨u, hu, u', hu', hne, h1, h2⟩
    refine ⟨u, hu, u', hu', hne, ?_, fun s hs => ?_⟩
    · rw [← WithTop.coe_inj, ← term_eq hu, ← term_eq hu', h1, h2]
    · rw [← WithTop.coe_le_coe, ← term_eq hu, ← term_eq hs, h1]
      exact Finset.inf_le hs
  · rintro ⟨u, hu, u', hu', hne, h1, h2⟩
    have h3 : term v F w u = F.support.inf (term v F w) :=
      le_antisymm (Finset.le_inf fun s hs => by
        rw [term_eq hu, term_eq hs, WithTop.coe_le_coe]; exact h2 s hs) (Finset.inf_le hu)
    exact ⟨u, hu, u', hu', hne, h3, by rw [term_eq hu', ← h1, ← term_eq hu, h3]⟩

/-- The valuation of `z^u`. -/
theorem val_pow {z : Fin (n + 1) → K} {w : Fin (n + 1) → ℝ} (h : ∀ i, v (z i) = w i)
    (u : Fin (n + 1) →₀ ℕ) : v (∏ i, z i ^ u i) = ((∑ i, u i * w i : ℝ) : WithTop ℝ) := by
  rw [val_prod, WithTop.coe_sum]
  exact sum_congr rfl fun i _ => by rw [v.map_pow, h, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- Step 1. Zeros give points of the hypersurface. -/
theorem zero_mem {F : MvPolynomial (Fin (n + 1)) K} (hF : F ≠ 0) {z : Fin (n + 1) → K}
    {w : Fin (n + 1) → ℝ} (h : ∀ i, v (z i) = w i) (h0 : MvPolynomial.eval z F = 0) :
    w ∈ T v F := by
  obtain ⟨u, hu, hmin⟩ := F.support.exists_min_image (fun u => ℓ v F u w)
    (MvPolynomial.support_nonempty.2 hF)
  by_contra hT
  have hv : ∀ s ∈ F.support, v (F.coeff s * ∏ i, z i ^ s i) = (ℓ v F s w : WithTop ℝ) :=
    fun s hs => by rw [v.map_mul, val_pow h, ← term_eq hs]; rfl
  have h1 : v (MvPolynomial.eval z F) = (ℓ v F u w : WithTop ℝ) := by
    rw [MvPolynomial.eval_eq', val_sum_of_lt v _ _ u hu, hv u hu]
    intro s hs hne
    rw [hv u hu, hv s hs, WithTop.coe_lt_coe]
    exact lt_of_le_of_ne (hmin s hs) fun e => hT (mem_T.2 ⟨u, hu, s, hs, hne.symm, e, hmin⟩)
  rw [h0, v.map_zero] at h1
  exact WithTop.top_ne_coe h1

/-- Step 3, when all coefficients lie in `R` and two of them, whose exponents differ in the first
coordinate, are units: there is a zero whose coordinates are units. -/
theorem units_first [IsAlgClosed K] {F : MvPolynomial (Fin (n + 1)) K}
    (hR : ∀ u, 0 ≤ v (F.coeff u)) {a b : Fin (n + 1) →₀ ℕ} (ha : v (F.coeff a) = 0)
    (hb : v (F.coeff b) = 0) (hab : a 0 ≠ b 0) :
    ∃ z : Fin (n + 1) → K, MvPolynomial.eval z F = 0 ∧ ∀ i, v (z i) = 0 := by
  classical
  have : Infinite (k v) := infinite
  -- the coefficients `f_i` of the powers of the first variable
  let f : ℕ → MvPolynomial (Fin n) K := fun i => (MvPolynomial.finSuccEquiv K n F).coeff i
  have cf : ∀ i s, (f i).coeff s = F.coeff (s.cons i) := fun i s =>
    MvPolynomial.finSuccEquiv_coeff_coeff s F i
  let G : ℕ → MvPolynomial (Fin n) (R v) := fun i =>
    ∑ s ∈ (f i).support, MvPolynomial.monomial s ⟨(f i).coeff s, by rw [cf]; exact hR _⟩
  have cG : ∀ i s, (((G i).coeff s : R v) : K) = (f i).coeff s := fun i s => by
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (MvPolynomial.notMem_support_iff.1 h).symm
  have mG : ∀ i, MvPolynomial.map (R v).subtype (G i) = f i := fun i =>
    MvPolynomial.ext _ _ fun s => by rw [MvPolynomial.coeff_map]; exact cG i s
  -- the reductions of `f_p` and `f_q` are not zero
  have nz : ∀ u, v (F.coeff u) = 0 → MvPolynomial.map (red v) (G (u 0)) ≠ 0 := fun u hu h => by
    have h1 : (MvPolynomial.map (red v) (G (u 0))).coeff u.tail = 0 := by
      rw [h]; rfl
    rw [MvPolynomial.coeff_map] at h1
    refine red_ne.2 ?_ h1
    rw [cG, cf, Finsupp.cons_tail, hu]
  have prod_nz : MvPolynomial.map (red v) (G (a 0)) * MvPolynomial.map (red v) (G (b 0)) *
      ∏ i : Fin n, MvPolynomial.X i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (nz a ha) (nz b hb)) (prod_ne_zero_iff.2 fun i _ =>
      MvPolynomial.X_ne_zero i)
  -- a point of `k^(n-1)` at which nothing vanishes, and a lift
  obtain ⟨y, hy⟩ : ∃ y : Fin n → k v, MvPolynomial.eval y (MvPolynomial.map (red v) (G (a 0)) *
      MvPolynomial.map (red v) (G (b 0)) * ∏ i : Fin n, MvPolynomial.X i) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact prod_nz (MvPolynomial.funext fun y => by rw [hc y, map_zero])
  choose r hr using fun i => Ideal.Quotient.mk_surjective (I := m v) (y i)
  have hr : (fun i => red v (r i)) = y := funext hr
  rw [map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff, prod_ne_zero_iff] at hy
  obtain ⟨⟨ya, yb⟩, yX⟩ := hy
  have unit : ∀ i, v (r i : K) = 0 := fun i => red_ne.1 (by
    have := yX i (mem_univ i)
    rw [MvPolynomial.eval_X, ← hr] at this
    exact this)
  -- the polynomial in one variable that is left
  let g : Polynomial K := (MvPolynomial.finSuccEquiv K n F).map (MvPolynomial.eval fun i => (r i : K))
  have cg : ∀ i, g.coeff i = ((MvPolynomial.eval r (G i) : R v) : K) := fun i => by
    have h1 : g.coeff i = MvPolynomial.eval (fun i => (r i : K)) (f i) := Polynomial.coeff_map _ _
    rw [h1, ← mG i, MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp (R v).subtype r (G i)).symm
  have ug : ∀ i, MvPolynomial.eval y (MvPolynomial.map (red v) (G i)) ≠ 0 → v (g.coeff i) = 0 :=
    fun i hi => by
      rw [cg]
      refine red_ne.1 ?_
      rw [MvPolynomial.eval_map, ← hr] at hi
      rwa [MvPolynomial.eval₂_comp (red v) r (G i)]
  have gne : g ≠ 0 := fun e => by
    have := ug _ ya
    rw [e, Polynomial.coeff_zero, v.map_zero] at this
    exact WithTop.top_ne_zero this
  obtain ⟨z, hz, vz⟩ := Valuations.exists_root_of_corner (v := v) gne (x := 0) (μ := 0)
    (fun i => by
      have h : 0 ≤ v ((MvPolynomial.eval r (G i) : R v) : K) := (MvPolynomial.eval r (G i)).2
      rw [cg, mul_zero, WithTop.coe_zero, add_zero]; exact h) hab
    (by rw [ug _ ya]; simp) (by rw [ug _ yb]; simp)
  refine ⟨Fin.cons z fun i => (r i : K), ?_, fun i => ?_⟩
  · rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact (Polynomial.mem_roots gne).1 hz
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa using vz
    · simpa using unit i

/-- Step 3, renaming the variables so that the exponents differ in the first coordinate. -/
theorem units [IsAlgClosed K] {F : MvPolynomial (Fin (n + 1)) K}
    (hR : ∀ u, 0 ≤ v (F.coeff u)) {a b : Fin (n + 1) →₀ ℕ} (ha : v (F.coeff a) = 0)
    (hb : v (F.coeff b) = 0) (hab : a ≠ b) :
    ∃ z : Fin (n + 1) → K, MvPolynomial.eval z F = 0 ∧ ∀ i, v (z i) = 0 := by
  obtain ⟨e, he⟩ : ∃ e, a e ≠ b e := by
    by_contra hc
    push Not at hc
    exact hab (Finsupp.ext hc)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 e
  have c : ∀ u : Fin (n + 1) →₀ ℕ,
      (MvPolynomial.rename σ F).coeff (u.mapDomain σ) = F.coeff u := fun u =>
    MvPolynomial.coeff_rename_mapDomain σ σ.injective F u
  have at0 : ∀ u : Fin (n + 1) →₀ ℕ, u.mapDomain σ 0 = u e := fun u => by
    have : σ e = 0 := Equiv.swap_apply_right 0 e
    rw [← this]; exact Finsupp.mapDomain_apply_of_injective σ.injective u e
  obtain ⟨z, h0, hz⟩ := units_first (v := v) (F := MvPolynomial.rename σ F)
    (a := a.mapDomain σ) (b := b.mapDomain σ) (fun u => by
      have h1 : (u.mapDomain σ.symm).mapDomain σ = u := by
        rw [← Finsupp.mapDomain_comp]; simp
      rw [← h1, c]; exact hR _) (by rw [c, ha]) (by rw [c, hb]) (by rw [at0, at0]; exact he)
  rw [MvPolynomial.eval_rename] at h0
  exact ⟨z ∘ σ, h0, fun i => hz _⟩

/-- Step 3. Part (a). -/
theorem lift [IsAlgClosed K] {F : MvPolynomial (Fin (n + 1)) K} {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, w i ∈ Γ v) (hT : w ∈ T v F) :
    ∃ z : Fin (n + 1) → K, MvPolynomial.eval z F = 0 ∧ ∀ i, v (z i) = w i := by
  classical
  obtain ⟨a, ha, b, hb, hab, e, hmin⟩ := mem_T.1 hT
  choose t ht0 ht using hw
  -- the coefficient `c` with the smallest valuation, after the scaling
  set c : K := F.coeff a * ∏ i, t i ^ a i with hc
  have val : ∀ u ∈ F.support, v (F.coeff u * ∏ i, t i ^ u i) = (ℓ v F u w : WithTop ℝ) :=
    fun u hu => by rw [v.map_mul, val_pow ht, ← term_eq hu]; rfl
  have c0 : c ≠ 0 := mul_ne_zero (MvPolynomial.mem_support_iff.1 ha)
    (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht0 i))
  let F' : MvPolynomial (Fin (n + 1)) K :=
    ∑ u ∈ F.support, MvPolynomial.monomial u (F.coeff u * (∏ i, t i ^ u i) / c)
  have cF : ∀ u, F'.coeff u = if u ∈ F.support then F.coeff u * (∏ i, t i ^ u i) / c else 0 :=
    fun u => by simp only [F', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_ite_eq]
  have vF : ∀ u ∈ F.support, v (F'.coeff u) = ((ℓ v F u w - ℓ v F a w : ℝ) : WithTop ℝ) :=
    fun u hu => by
      rw [cF, ite_eq_left hu, ← shift_eq, ← val a ha, ← v.map_mul, div_mul_cancel₀ _ c0, val u hu]
  obtain ⟨z, h0, hz⟩ := units (v := v) (F := F') (a := a) (b := b) (fun u => by
      by_cases hu : u ∈ F.support
      · rw [vF u hu]; exact_mod_cast sub_nonneg.2 (hmin u hu)
      · rw [cF, ite_eq_right hu, v.map_zero]; exact le_top)
    (by rw [vF a ha, sub_self]; rfl) (by rw [vF b hb, e, sub_self]; rfl) hab
  refine ⟨fun i => t i * z i, ?_, fun i => by rw [v.map_mul, ht, hz, add_zero]⟩
  have h1 : MvPolynomial.eval z F' = MvPolynomial.eval (fun i => t i * z i) F / c := by
    rw [MvPolynomial.eval_eq' _ F, map_sum, sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp only [mul_pow, prod_mul_distrib]
    ring
  rw [h1, div_eq_zero_iff] at h0
  exact h0.resolve_right c0

/-! ### The value group -/

/-- Step 4. The value group is a vector space over `ℚ`. -/
noncomputable def Γℚ [IsAlgClosed K] (v : AddValuation K (WithTop ℝ)) : Submodule ℚ ℝ where
  carrier := Γ v
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    exact ⟨x * y, mul_ne_zero hx hy, by rw [v.map_mul, ex, ey, WithTop.coe_add]⟩
  smul_mem' := by
    rintro q γ ⟨x, hx, ex⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x q.den_pos
    have hy0 : y ≠ 0 := fun e => hx (by rw [← hy, e, zero_pow q.den_nz])
    obtain ⟨δ, hδ⟩ := val_coe v hy0
    have h1 : (q.den : ℝ) * δ = γ := by
      have := congrArg v hy
      rw [v.map_pow, hδ, ex, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_inj] at this
      exact this
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    have h2 : q • γ = q.num * δ := by
      rw [Rat.smul_def, ← h1, Rat.cast_def]; field_simp
    have h3 : ∀ N : ℕ, v (y ^ N) = ((N * δ : ℝ) : WithTop ℝ) := fun N => by
      rw [v.map_pow, hδ, ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [h2]
    rcases Int.natAbs_eq q.num with h | h
    · exact ⟨y ^ q.num.natAbs, pow_ne_zero _ hy0, by rw [h3, h]; simp⟩
    · refine ⟨(y ^ q.num.natAbs)⁻¹, inv_ne_zero (pow_ne_zero _ hy0), ?_⟩
      have h4 := v.map_mul (y ^ q.num.natAbs)⁻¹ (y ^ q.num.natAbs)
      rw [inv_mul_cancel₀ (pow_ne_zero _ hy0), v.map_one, h3] at h4
      have h5 := shift_eq.1 (h4.symm.trans WithTop.coe_zero.symm)
      rw [h5, h]; simp

/-- Step 4. The value group is dense. -/
theorem dense [IsAlgClosed K] (hΓ : ∃ x : K, x ≠ 0 ∧ v x ≠ 0) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s' ∈ Γℚ v, |s' - s| < ε := by
  obtain ⟨x, hx, h0⟩ := hΓ
  obtain ⟨γ, hγ⟩ := val_coe v hx
  have g0 : γ ≠ 0 := fun e => h0 (by rw [hγ, e]; rfl)
  have ga : 0 < |γ| := abs_pos.2 g0
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show s / γ - ε / |γ| < s / γ by
    have := div_pos hε ga; linarith)
  refine ⟨q • γ, (Γℚ v).smul_mem q ⟨x, hx, hγ⟩, ?_⟩
  have h3 : q • γ - s = (q - s / γ) * γ := by rw [Rat.smul_def]; field_simp
  rw [h3, abs_mul, ← lt_div_iff₀ ga, abs_lt]
  constructor <;> have := div_pos hε ga <;> linarith

/-- Step 5, the linear algebra. Every real point has points with coordinates in `Γ` near it that
satisfy the same linear equations with rational coefficients and right sides in `Γ`. The point is
written as `w₀ + ∑ s_j b_j`, where `w₀` is a solution in `Γ` and the `b_j` are rational solutions
of the homogeneous equations; then the `s_j` are moved into `Γ`. -/
theorem approx (G : Submodule ℚ ℝ) (hG : ∀ (s : ℝ) {ε : ℝ}, 0 < ε → ∃ s' ∈ G, |s' - s| < ε)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w' : ι → ℝ, (∀ i, w' i ∈ G) ∧ (∀ i, |w' i - w i| < ε) ∧
      ∀ a : ι → ℚ, ∑ i, a i • w i ∈ G → ∑ i, a i • w' i = ∑ i, a i • w i := by
  -- `g` is linear over `ℚ` with values in `G`, and the identity on `G`
  obtain ⟨g, hg⟩ := G.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype G)
  have hg : ∀ x (hx : x ∈ G), (g x : ℝ) = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨x, hx⟩)
  -- the homogeneous part
  let d : ι → ℝ := fun i => w i - g (w i)
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range d)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range d)
  let β := Module.finBasis ℚ V
  let D : ι → V := fun i => ⟨d i, Submodule.subset_span ⟨i, rfl⟩⟩
  set B : ℝ := ∑ i, ∑ j, |((β.repr (D i) j : ℚ) : ℝ)| with hB
  have B0 : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  choose s hs1 hs2 using fun j => hG (β j : ℝ) (div_pos hε (by linarith : 0 < B + 1))
  let ψ : V →ₗ[ℚ] G := β.constr ℚ fun j => ⟨s j, hs1 j⟩
  have hψ : ∀ i, (ψ (D i) : ℝ) = ∑ j, ((β.repr (D i) j : ℚ) : ℝ) * s j := fun i => by
    simp only [ψ, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply]
    rw [Submodule.coe_sum]
    exact sum_congr rfl fun j _ => by rw [Submodule.coe_smul, Rat.smul_def]
  have hd : ∀ i, d i = ∑ j, ((β.repr (D i) j : ℚ) : ℝ) * β j := fun i => by
    have h := congrArg Subtype.val (β.sum_repr (D i))
    rw [Submodule.coe_sum] at h
    rw [show d i = (D i : ℝ) from rfl, ← h]
    exact sum_congr rfl fun j _ => by rw [Submodule.coe_smul, Rat.smul_def]
  refine ⟨fun i => g (w i) + ψ (D i), fun i => G.add_mem (g (w i)).2 (ψ (D i)).2, fun i => ?_,
    fun a ha => ?_⟩
  · have h1 : (g (w i) : ℝ) + ψ (D i) - w i =
        ∑ j, ((β.repr (D i) j : ℚ) : ℝ) * (s j - β j) := by
      have : (g (w i) : ℝ) + ψ (D i) - w i = ψ (D i) - d i := by simp only [d]; ring
      rw [this, hψ, hd, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, |((β.repr (D i) j : ℚ) : ℝ)| ≤ B :=
      single_le_sum (f := fun i => ∑ j, |((β.repr (D i) j : ℚ) : ℝ)|)
        (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i)
    rw [h1]
    calc |∑ j, ((β.repr (D i) j : ℚ) : ℝ) * (s j - β j)|
        ≤ ∑ j, |((β.repr (D i) j : ℚ) : ℝ)| * (ε / (B + 1)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs2 j).le (abs_nonneg _))
      _ ≤ B * (ε / (B + 1)) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
  · -- the sum of the `a i • d i` is zero, because the right side lies in `G`
    have h1 : ∑ i, a i • (g (w i) : ℝ) = ∑ i, a i • w i := by
      have := hg _ ha
      rw [map_sum, Submodule.coe_sum] at this
      rw [← this]
      exact sum_congr rfl fun i _ => by rw [map_smul, Submodule.coe_smul]
    have h2 : ∑ i, a i • D i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      have : ∀ i, ((a i • D i : V) : ℝ) = a i • w i - a i • (g (w i) : ℝ) := fun i => by
        rw [Submodule.coe_smul, ← smul_sub]
      rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, h1, sub_self]; rfl
    have h3 : ∑ i, a i • (ψ (D i) : ℝ) = 0 := by
      have := congrArg (fun x => ((ψ x : G) : ℝ)) h2
      simp only [map_sum, map_smul, map_zero, Submodule.coe_sum, Submodule.coe_smul] at this
      simpa using this
    simp only [smul_add, sum_add_distrib, h1, h3, add_zero]

theorem ℓ_cont (F : MvPolynomial (Fin (n + 1)) K) (u : Fin (n + 1) →₀ ℕ) :
    Continuous (ℓ v F u) := by unfold ℓ; fun_prop

/-- Step 5. The hypersurface is closed. -/
theorem closed (F : MvPolynomial (Fin (n + 1)) K) : IsClosed (T v F) := by
  classical
  let P := (F.support ×ˢ F.support).filter fun p => p.1 ≠ p.2
  have e : T v F = ⋃ p ∈ P,
      ({w | ℓ v F p.1 w = ℓ v F p.2 w} ∩ ⋂ s ∈ F.support, {w | ℓ v F p.1 w ≤ ℓ v F s w}) := by
    ext w
    rw [mem_T]
    simp only [P, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_filter, mem_product, exists_prop, Prod.exists]
    constructor
    · rintro ⟨u, hu, u', hu', hne, h1, h2⟩
      exact ⟨u, u', ⟨⟨hu, hu'⟩, hne⟩, h1, h2⟩
    · rintro ⟨u, u', ⟨⟨hu, hu'⟩, hne⟩, h1, h2⟩
      exact ⟨u, hu, u', hu', hne, h1, h2⟩
  rw [e]
  exact isClosed_biUnion_finset fun p _ => (isClosed_eq (ℓ_cont F _) (ℓ_cont F _)).inter
    (isClosed_biInter fun s _ => isClosed_le (ℓ_cont F _) (ℓ_cont F _))

/-- Step 5. Near every point of the hypersurface there is one with coordinates in `Γ`. -/
theorem near [IsAlgClosed K] (hΓ : ∃ x : K, x ≠ 0 ∧ v x ≠ 0) {F : MvPolynomial (Fin (n + 1)) K}
    {w : Fin (n + 1) → ℝ} (hw : w ∈ T v F) {U : Set (Fin (n + 1) → ℝ)} (hU : U ∈ 𝓝 w) :
    ∃ w' ∈ U, (∀ i, w' i ∈ Γ v) ∧ w' ∈ T v F := by
  obtain ⟨u, hu, u', hu', hne, e, hmin⟩ := mem_T.1 hw
  -- the terms that are larger at `w` stay larger
  have far : ∀ᶠ y in 𝓝 w, ∀ s ∈ F.support, ℓ v F u w < ℓ v F s w → ℓ v F u y < ℓ v F s y := by
    refine (Filter.eventually_all_finset _).2 fun s _ => ?_
    by_cases h : ℓ v F u w < ℓ v F s w
    · exact ((ℓ_cont F u).continuousAt.eventually_lt (ℓ_cont F s).continuousAt h).mono
        fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU far)
  obtain ⟨w', h1, h2, h3⟩ := approx (Γℚ v) (fun s ε h => dense hΓ s h) w hε
  have hw' : w' ∈ Metric.ball w ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => by rw [Real.dist_eq]; exact h2 i
  obtain ⟨hU', far'⟩ := hb hw'
  -- the equations between the smallest terms still hold
  have same : ∀ s ∈ F.support, ℓ v F u w = ℓ v F s w → ℓ v F u w' = ℓ v F s w' := by
    intro s hs h
    have lin : ∀ y : Fin (n + 1) → ℝ, ∑ i, ((u i : ℚ) - (s i : ℚ)) • y i =
        ∑ i, u i * y i - ∑ i, s i * y i := fun y => by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [Rat.smul_def]; push_cast; ring
    have h4 := h3 (fun i => (u i : ℚ) - (s i : ℚ)) (by
      rw [lin]
      have : ∑ i, u i * w i - ∑ i, s i * w i =
          (v (F.coeff s)).untopD 0 - (v (F.coeff u)).untopD 0 := by
        unfold ℓ at h; linarith
      rw [this]
      exact (Γℚ v).sub_mem ⟨_, MvPolynomial.mem_support_iff.1 hs, co hs⟩
        ⟨_, MvPolynomial.mem_support_iff.1 hu, co hu⟩)
    rw [lin, lin] at h4
    unfold ℓ at h ⊢
    linarith
  refine ⟨w', hU', h1, mem_T.2 ⟨u, hu, u', hu', hne, same u' hu' e, fun s hs => ?_⟩⟩
  rcases (hmin s hs).eq_or_lt with h | h
  · exact (same s hs h).le
  · exact (far' s hs h).le

/-- geo.tropical.kapranov.proof. Kapranov's theorem in `n + 1 ≥ 1` variables, over an algebraically
closed field with a real valuation whose value group is not `{0}`: (a) a point of `Γ^(n+1)` lies in
`T(F)` if and only if it is the point of valuations of a zero of `F`; (b) `T(F)` is the closure of
the points of valuations of the zeros with nonzero coordinates. -/
theorem kapranov {K : Type*} [Field K] [IsAlgClosed K] (v : AddValuation K (WithTop ℝ))
    (hΓ : Γ v ≠ {0}) {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (hF : F ≠ 0) :
    (∀ w : Fin (n + 1) → ℝ, (∀ i, w i ∈ Γ v) →
      (w ∈ T v F ↔ ∃ z : Fin (n + 1) → K, MvPolynomial.eval z F = 0 ∧
        ∀ i, v (z i) = (w i : WithTop ℝ))) ∧
    T v F = closure {w | ∃ z : Fin (n + 1) → K, (∀ i, z i ≠ 0) ∧ MvPolynomial.eval z F = 0 ∧
      ∀ i, v (z i) = (w i : WithTop ℝ)} := by
  have hΓ' : ∃ x : K, x ≠ 0 ∧ v x ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hΓ (Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, one_ne_zero, by simp⟩, ?_⟩)
    rintro γ ⟨x, hx, e⟩
    rw [hc x hx] at e
    exact_mod_cast e.symm
  refine ⟨fun w hw => ⟨lift hw, fun ⟨z, h0, hz⟩ => zero_mem hF hz h0⟩, ?_⟩
  refine Set.Subset.antisymm (fun w hw => mem_closure_iff_nhds.2 fun U hU => ?_)
    (closure_minimal ?_ (closed F))
  · obtain ⟨w', h1, h2, h3⟩ := near hΓ' hw hU
    obtain ⟨z, h0, hz⟩ := lift h2 h3
    exact ⟨w', h1, z, fun i => v.ne_top_iff.1 (by rw [hz]; exact WithTop.coe_ne_top), h0, hz⟩
  · rintro w ⟨z, -, h0, hz⟩
    exact zero_mem hF hz h0

end Arche.Lessons.TropicalGeometry.Kapranov
