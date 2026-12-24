import Arche.Lessons.LocalFields.Krasner
import Arche.Lessons.LocalFields.Totally
import Arche.Lessons.LocalFields.Unramified

/-!
# Finitely many extensions of a given degree

Certificate for `nt.local-fields.finitely-many.proof`.
-/

namespace Arche.Lessons.LocalFields.FinitelyMany

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.ExtensionClosure Arche.Lessons.LocalFields.Totally
  Arche.Lessons.LocalFields.Unramified Module Polynomial IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### Rational values -/

theorem scale_one (a : WithTop ℤ) : (a.map fun m : ℤ => (m : ℚ)) = scale 1 a := by simp [scale]

/-- `w(c) ≥ m` for `c ∈ K` with `v(c) ≥ m`. -/
theorem le_closureVal_algebraMap {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (hv : IsLocalField v) {c : K} {m : ℤ} (h : (m : WithTop ℤ) ≤ v c) :
    ((m : ℚ) : WithTop ℚ) ≤ closureVal Ω hv (algebraMap K Ω c) := by
  rw [closureVal_algebraMap, scale_one]
  have h1 := (scale_le_scale (e := 1) one_pos).2 h
  simpa using h1

/-- If the value of a product of `n` factors is at least `n M`, one factor has a value `≥ M`. -/
theorem exists_le_of_prod {F ι : Type*} [Field F] (w : AddValuation F (WithTop ℚ)) (s : Finset ι)
    (hs : s.Nonempty) (x : ι → F) {M : ℚ}
    (h : ((s.card * M : ℚ) : WithTop ℚ) ≤ w (∏ i ∈ s, x i)) :
    ∃ i ∈ s, ((M : ℚ) : WithTop ℚ) ≤ w (x i) := by
  classical
  by_contra hc
  push Not at hc
  have key : ∀ t ⊆ s, t.Nonempty → w (∏ i ∈ t, x i) < ((t.card * M : ℚ) : WithTop ℚ) := by
    intro t ht hne
    induction hne using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hc a (ht (by simp))
    | cons a t ha hne ih =>
      rw [Finset.prod_cons, w.map_mul, Finset.card_cons]
      have h1 := hc a (ht (by simp))
      have h2 := ih fun i hi => ht (by simp [hi])
      obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 h1.ne_top
      obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 h2.ne_top
      rw [← hp] at h1 ⊢
      rw [← hq] at h2 ⊢
      have h1' := WithTop.coe_lt_coe.1 h1
      have h2' := WithTop.coe_lt_coe.1 h2
      rw [← WithTop.coe_add]
      refine WithTop.coe_lt_coe.2 ?_
      push_cast; linarith
  exact absurd h (not_le.2 (key s subset_rfl hs))

/-! ### Step 1: totally ramified extensions -/

section Totally

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- The totally ramified extensions of degree `n` in `Ω`. -/
def totSet (Ω : Type*) [Field Ω] [Algebra K Ω] (hv : IsLocalField v) (n : ℕ) :
    Set (IntermediateField K Ω) :=
  {L | ∃ _ : FiniteDimensional K L, finrank K L = n ∧ IsTotallyRamified L hv}

/-- `L = K(β)` for a root `β` of an Eisenstein polynomial of degree `n`. -/
theorem exists_eisenstein (hv : IsLocalField v) {n : ℕ} {L : IntermediateField K Ω}
    (hL : L ∈ totSet Ω hv n) : ∃ (β : Ω) (g : K[X]), IsEisenstein v g ∧ g.natDegree = n ∧
      aeval β g = 0 ∧ L = K⟮β⟯ := by
  obtain ⟨_, hn, hf⟩ := hL
  obtain ⟨ρ, hρ⟩ := exists_unif_ext (L := L) hv
  refine ⟨ρ, minpoly K ρ, isEisenstein_minpoly hv hf hρ, (natDegree_minpoly hv hf hρ).trans hn,
    ?_, ?_⟩
  · have h := aeval_algHom_apply L.val ρ (minpoly K ρ)
    rwa [minpoly.aeval, map_zero] at h
  · have h := congrArg (IntermediateField.map L.val) (adjoin_eq_top hv hf hρ)
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h
    exact h.symm

/-- The value of a root of an Eisenstein polynomial is not negative. -/
theorem root_nonneg [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) {g : K[X]}
    (hg : IsEisenstein v g) {β : Ω} (hβ : aeval β g = 0) : 0 ≤ closureVal Ω hv β := by
  obtain ⟨-, -, _, -, -, h⟩ := of_eisenstein hv hg hβ
  have h1 := (closureVal_le_iff hv K⟮β⟯.val 1 (AdjoinSimple.gen K β)).2 (by
    rw [AddValuation.map_one, h]; exact WithTop.coe_le_coe.2 (by norm_num))
  rw [map_one, AddValuation.map_one] at h1
  exact h1

/-- **Convergence of Eisenstein polynomials**: a subsequence of the coefficients converges, and the
limits are the coefficients of an Eisenstein polynomial. -/
theorem exists_limit (hv : IsLocalField v) {n : ℕ} (g : ℕ → K[X]) (hg : ∀ j, IsEisenstein v (g j))
    (hn : ∀ j, (g j).natDegree = n) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : K[X],
      IsEisenstein v G ∧ G.natDegree = n ∧ ∀ i < n, Conv v (fun j => (g (φ j)).coeff i) (G.coeff i) := by
  have hint : ∀ j i, i < n → (g j).coeff i ∈ 𝒪 v := fun j i hi =>
    (pos_of_one_le ((hg j).coeff_mem i ((hn j).symm ▸ hi))).le
  obtain ⟨φ, hφ, y, hy⟩ := Expansion.exists_subseq_pi hv (Finset.univ : Finset (Fin n))
    fun i j => ⟨(g j).coeff i, hint j i i.2⟩
  have hn1 : 1 ≤ n := hn 0 ▸ (hg 0).one_le_natDegree
  let r : K[X] := ∑ i : Fin n, C (y i) * X ^ (i : ℕ)
  have hr : r.degree < n := degree_sum_fin_lt y
  have hd : (X ^ n + r).natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hc : ∀ i (hi : i < n), (X ^ n + r).coeff i = y ⟨i, hi⟩ := fun i hi => by
    rw [coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add, finsetSum_coeff,
      Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right fun h => hb (Fin.ext h.symm), mul_zero]
    · simp
  have hconv : ∀ i < n, Conv v (fun j => (g (φ j)).coeff i) ((X ^ n + r).coeff i) := fun i hi => by
    rw [hc i hi]; exact (hy ⟨i, hi⟩ (Finset.mem_univ _)).2
  have hle : ∀ i < n, ((1 : ℤ) : WithTop ℤ) ≤ v ((X ^ n + r).coeff i) := fun i hi =>
    (hconv i hi).le_val (M := 0) fun j _ => (hg _).coeff_mem i ((hn _).symm ▸ hi)
  refine ⟨φ, hφ, X ^ n + r, ⟨monic_X_pow_add hr, hd.symm ▸ hn1, fun i hi => hle i (hd ▸ hi), ?_⟩,
    hd, hconv⟩
  -- the value `v(a₀) = 1` is kept
  refine le_antisymm ?_ (hle 0 hn1)
  obtain ⟨N, hN⟩ := hconv 0 hn1 2
  have h1 := hN N le_rfl
  by_contra hlt
  push Not at hlt
  have h2 : ((2 : ℤ) : WithTop ℤ) ≤ v ((X ^ n + r).coeff 0) := by
    revert hlt
    generalize v ((X ^ n + r).coeff 0) = a
    induction a using WithTop.recTopCoe with
    | top => exact fun _ => le_top
    | coe a => exact fun h => WithTop.coe_le_coe.2 (by have := WithTop.coe_lt_coe.1 h; omega)
  have h3 := v.map_le_sub h2 h1
  rw [sub_sub_cancel, (hg _).coeff_zero] at h3
  have := WithTop.coe_le_coe.1 h3
  omega

/-- `w(g(β) - g'(β)) ≥ m` if the coefficients of two monic polynomials `g`, `g'` of degree `n` differ
by elements of value `≥ m` and `w(β) ≥ 0`. -/
theorem le_val_sub_eval [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) {g g' : K[X]} {n : ℕ}
    (hg : g.Monic) (hg' : g'.Monic) (hn : g.natDegree = n) (hn' : g'.natDegree = n) {β : Ω}
    (hβ : 0 ≤ closureVal Ω hv β) {m : ℤ}
    (h : ∀ i < n, (m : WithTop ℤ) ≤ v (g.coeff i - g'.coeff i)) :
    ((m : ℚ) : WithTop ℚ) ≤ closureVal Ω hv (aeval β g - aeval β g') := by
  have e : aeval β g - aeval β g' =
      ∑ i ∈ Finset.range n, algebraMap K Ω (g.coeff i - g'.coeff i) * β ^ i := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, hn, hn', Finset.sum_range_succ,
      Finset.sum_range_succ, show g.coeff n = 1 from hn ▸ hg.coeff_natDegree,
      show g'.coeff n = 1 from hn' ▸ hg'.coeff_natDegree, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, Algebra.smul_def]
  rw [e]
  refine AddValuation.map_le_sum _ fun i hi => ?_
  rw [AddValuation.map_mul, AddValuation.map_pow]
  exact le_add_of_le_of_nonneg (le_closureVal_algebraMap hv (h i (Finset.mem_range.1 hi)))
    (nsmul_nonneg hβ i)

theorem finite_totally [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (hv : IsLocalField v) {n : ℕ}
    (hn : (n : K) ≠ 0) : (totSet Ω hv n).Finite := by
  classical
  by_contra hinf
  -- infinitely many different fields `L j = K(β j)`
  let L := Set.Infinite.natEmbedding _ hinf
  choose β g hg hgn hβ hL using fun j => exists_eisenstein hv (L j).2
  obtain ⟨φ, hφ, G, hG, hGn, hconv⟩ := exists_limit hv g hg hgn
  -- `G` is separable: its derivative has the coefficient `n` in degree `n - 1`
  have hn1 : 1 ≤ n := hGn ▸ hG.one_le_natDegree
  have hsplit : (G.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_aeval_eq_zero Ω G (by
    rw [degree_eq_natDegree hG.monic.ne_zero, hGn]; exact_mod_cast (by omega : n ≠ 0))
  have hirr : Irreducible G := (of_eisenstein hv hG hα₀).1
  have hsep : G.Separable := by
    rw [separable_iff_derivative_ne_zero hirr]
    intro h
    have h1 := coeff_derivative G (n - 1)
    rw [h, coeff_zero, Nat.sub_add_cancel hn1, show G.coeff n = 1 from hGn ▸ hG.monic.coeff_natDegree,
      one_mul] at h1
    apply hn
    rw [h1, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
  -- the `n` different roots
  let R : Finset Ω := (G.aroots Ω).toFinset
  have hR : ∀ x, x ∈ R ↔ aeval x G = 0 := fun x => by
    rw [Multiset.mem_toFinset, mem_aroots]; exact and_iff_right hG.monic.ne_zero
  have hprod : ∀ x : Ω, aeval x G = ∏ a ∈ R, (x - a) := fun x => by
    have h1 := hsplit.aeval_eq_prod_aroots_of_monic hG.monic x
    rw [h1, Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Multiset.count_eq_one_of_mem (nodup_aroots_iff_of_splits hG.monic.ne_zero hsplit |>.2 hsep)
      (Multiset.mem_toFinset.1 ha), pow_one]
  have hRne : R.Nonempty := ⟨α₀, (hR α₀).2 hα₀⟩
  -- a number that is greater than all `w(α_r - α_s)`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
      closureVal Ω hv (a - b) < ((M : ℚ) : WithTop ℚ) := by
    have h1 : ∀ x : Ω × Ω, ∃ M : ℕ, x.1 ≠ x.2 → closureVal Ω hv (x.1 - x.2) < ((M : ℚ) : WithTop ℚ) :=
      fun x => by
        by_cases hx : x.1 = x.2
        · exact ⟨0, fun h => absurd hx h⟩
        · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1
            (((closureVal Ω hv).ne_top_iff).2 (sub_ne_zero.2 hx))
          obtain ⟨M, hM⟩ := exists_nat_gt q
          exact ⟨M, fun _ => hq ▸ WithTop.coe_lt_coe.2 hM⟩
    choose m hm using h1
    refine ⟨(R ×ˢ R).sup m, fun a ha b hb hab => (hm (a, b) hab).trans_le ?_⟩
    refine WithTop.coe_le_coe.2 (Nat.cast_le.2 ?_)
    exact Finset.le_sup (f := m) (Finset.mk_mem_product ha hb)
  -- for all large `j` the coefficients are close
  choose N hN using fun i : Fin n => hconv i i.2 (R.card * M : ℕ)
  let N₀ := Finset.univ.sup N
  have hfield : ∀ j, N₀ ≤ j → ∃ a ∈ R, (L (φ j) : IntermediateField K Ω) = K⟮a⟯ := fun j hj => by
    have h1 := le_val_sub_eval hv hG.monic (hg (φ j)).monic hGn (hgn _)
      (root_nonneg hv (hg (φ j)) (hβ _)) (m := (R.card * M : ℕ)) fun i hi =>
        hN ⟨i, hi⟩ j ((Finset.le_sup (Finset.mem_univ _)).trans hj)
    rw [hβ, sub_zero, hprod] at h1
    obtain ⟨a, ha, haM⟩ := exists_le_of_prod (closureVal Ω hv) R hRne (fun a => β (φ j) - a)
      (M := M) (by push_cast at h1; exact h1)
    have hmin : minpoly K a = G := (of_eisenstein hv hG ((hR a).1 ha)).2.1
    have h2 : K⟮a⟯ ≤ K⟮β (φ j)⟯ := by
      refine Krasner.krasner hv Ω (by rw [IsSeparable, hmin]; exact hsep) fun a' ha' hne => ?_
      rw [hmin] at ha'
      exact (hM a' ((hR a').2 ha') a ha hne).trans_le haM
    refine ⟨a, ha, ?_⟩
    rw [hL]
    -- both fields have degree `n`
    obtain ⟨-, -, _, h3, -⟩ := of_eisenstein hv hG ((hR a).1 ha)
    obtain ⟨-, -, _, h4, -⟩ := of_eisenstein hv (hg (φ j)) (hβ (φ j))
    exact (eq_of_le_of_finrank_eq h2 (by rw [h3, h4, hGn, hgn])).symm
  -- infinitely many `j`, but only finitely many fields `K(α_i)`
  have h1 : (Set.Ici N₀).Infinite := Set.Ici_infinite _
  refine h1 (Set.Finite.of_finite_image (f := fun j => (L (φ j) : IntermediateField K Ω))
    ((R.finite_toSet.image fun a => K⟮a⟯).subset ?_) fun i _ j _ hij => ?_)
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨a, ha, h⟩ := hfield j hj
    exact ⟨a, ha, h.symm⟩
  · exact hφ.injective (L.injective (Subtype.ext hij))

end Totally

/-! ### Step 2 and the statement -/

/-- **Finitely many extensions of a given degree** (`nt.local-fields.finitely-many.proof`). In
characteristic `0` the condition `¬ ringChar K ∣ n` holds for every `n ≥ 1`. -/
theorem finitelyMany (hv : IsLocalField v) (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {n : ℕ} (hn : 1 ≤ n) (hchar : ¬ ringChar K ∣ n) :
    {L : IntermediateField K Ω | finrank K L = n}.Finite := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have hn0 : (n : K) ≠ 0 := fun h => hchar ((ringChar.spec K n).1 h)
  -- the extensions of `K_f` that are totally ramified of degree `n / f`
  have key : ∀ f ∈ n.divisors, ∃ T : Set (IntermediateField K Ω), T.Finite ∧
      ∀ L : IntermediateField K Ω, ∀ _ : FiniteDimensional K L, finrank K L = n →
        resDeg L hv = f → L ∈ T := by
    intro f hf
    have hfn := Nat.dvd_of_mem_divisors hf
    have hf0 : 0 < f := Nat.pos_of_mem_divisors hf
    have hfin := finite_unramExt (Ω := Ω) hv hf0
    have : Algebra.IsAlgebraic (unramExt Ω v f) Ω := Algebra.IsAlgebraic.tower_top (K := K) _
    have h1 : ((n / f : ℕ) : unramExt Ω v f) ≠ 0 := by
      intro h
      apply hn0
      apply (algebraMap K (unramExt Ω v f)).injective
      rw [map_natCast, map_zero, ← Nat.div_mul_cancel hfn, Nat.cast_mul, h, zero_mul]
    refine ⟨_, (finite_totally (Ω := Ω) (isLocalField_ext (L := unramExt Ω v f) hv) h1).image
      (restrictScalars K), fun L _ hL hLf => ?_⟩
    subst hLf
    obtain ⟨h, h2, h3, h4⟩ := totallyRamified_over hv L
    refine ⟨extendScalars h, ⟨h2, ?_, h3⟩, extendScalars_restrictScalars h⟩
    rw [h4, ← hL, finrank_eq L hv, Nat.mul_div_cancel _ hf0]
  choose! T hT hmem using key
  refine (n.divisors.finite_toSet.biUnion fun f hf => hT f hf).subset fun L hL => ?_
  have hL' : finrank K L = n := hL
  have hfd : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hd : resDeg L hv ∈ n.divisors :=
    Nat.mem_divisors.2 ⟨⟨_, by rw [← hL', finrank_eq L hv, mul_comm]⟩, by omega⟩
  exact Set.mem_biUnion hd (hmem _ hd L hfd hL' rfl)

/-- In characteristic `0` there are only finitely many extensions of every degree `n ≥ 1`. -/
theorem finitelyMany_charZero (hv : IsLocalField v) [CharZero K] (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] {n : ℕ} (hn : 1 ≤ n) :
    {L : IntermediateField K Ω | finrank K L = n}.Finite :=
  finitelyMany hv Ω hn (by
    rw [ringChar.eq_zero, zero_dvd_iff]; omega)

end Arche.Lessons.LocalFields.FinitelyMany
