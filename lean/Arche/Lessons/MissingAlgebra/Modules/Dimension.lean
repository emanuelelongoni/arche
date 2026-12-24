import Arche.Lessons.MissingAlgebra.Modules.Growth
import Arche.Lessons.MissingAlgebra.Modules.WeylSize
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The dimension of a module over the Weyl algebra, as in `ring.ore.dimension`: the spaces
`Γ_k = B_k V` grow like a polynomial, whose degree does not depend on `V`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Dimension
open Weyl WeylSize Filter Polynomial

section Polynomials

/-- The sums of the values of a polynomial are given by a polynomial whose degree is larger by at
most one: `x (x+1) ⋯ (x+d)` has the difference `(d+1) x (x+1) ⋯ (x+d-1)`. -/
lemma sums (e : ℕ) : ∀ P : ℚ[X], P.degree < (e : WithBot ℕ) →
    ∃ Q : ℚ[X], Q.natDegree ≤ e ∧ ∀ x : ℚ, Q.eval x = Q.eval (x - 1) + P.eval x := by
  induction e with
  | zero =>
    intro P hP
    have : P = 0 := by simpa [Polynomial.degree_eq_bot] using hP
    exact ⟨0, by simp, by simp [this]⟩
  | succ e ih =>
    intro P hP
    let c := P.coeff e
    have low : (P - C c * ascPochhammer ℚ e).degree < (e : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hP ⊢
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | lt
      · have : (ascPochhammer ℚ e).coeff e = 1 := by
          have := monic_ascPochhammer ℚ e
          rwa [Monic, leadingCoeff, ascPochhammer_natDegree] at this
        rw [coeff_sub, coeff_C_mul, this, mul_one, sub_self]
      · rw [coeff_sub, coeff_C_mul, hP m lt,
          coeff_eq_zero_of_natDegree_lt (by rwa [ascPochhammer_natDegree]), mul_zero, sub_zero]
    obtain ⟨Q, hQ, h⟩ := ih _ low
    refine ⟨Q + C (c / (e + 1)) * ascPochhammer ℚ (e + 1), ?_, fun x => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
      exact (natDegree_C_mul_le _ _).trans (ascPochhammer_natDegree _ _).le
    · have h1 : (ascPochhammer ℚ (e + 1)).eval x = (ascPochhammer ℚ e).eval x * (x + e) := by
        rw [ascPochhammer_succ_right]; simp
      have h2 : (ascPochhammer ℚ (e + 1)).eval (x - 1) = (x - 1) * (ascPochhammer ℚ e).eval x := by
        rw [ascPochhammer_succ_left]; simp
      have ne : (e : ℚ) + 1 ≠ 0 := by positivity
      rw [eval_add, eval_add, h x, eval_C_mul, eval_C_mul, h1, h2, eval_sub, eval_C_mul]
      field_simp
      ring

/-- Polynomials that bound each other have comparable degrees. -/
lemma degree_le {h g : ℚ[X]} (H : ∀ᶠ k : ℕ in atTop, 0 ≤ h.eval (k : ℚ) ∧
    h.eval (k : ℚ) ≤ g.eval (k : ℚ)) : h.natDegree ≤ g.natDegree := by
  by_contra lt
  have h0 : h ≠ 0 := by rintro rfl; simp at lt
  have deg : g.degree < h.degree := degree_lt_degree (not_le.mp lt)
  have t := (div_tendsto_atTop_zero_of_degree_lt deg).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  have small := t.eventually (gt_mem_nhds (zero_lt_one))
  have ne : ∀ᶠ k : ℕ in atTop, h.eval (k : ℚ) ≠ 0 := by
    exact (tendsto_natCast_atTop_atTop (R := ℚ)).eventually (eventually_atTop_not_isRoot h0)
  obtain ⟨k, ⟨a, b⟩, c, d⟩ := (H.and (small.and ne)).exists
  have pos : 0 < h.eval (k : ℚ) := lt_of_le_of_ne a (Ne.symm d)
  change g.eval (k : ℚ) / h.eval (k : ℚ) < 1 at c
  rw [div_lt_one pos] at c
  exact absurd b (not_le.mpr c)

end Polynomials

noncomputable section
variable {K : Type*} [Field K] {σ : Type*} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (A K σ) M] [IsScalarTower K (A K σ) M]

/-- `B_k` as a subspace of the Weyl algebra. -/
def BA (k : ℕ) : Submodule K (A K σ) := (B k).comap (A K σ).val.toLinearMap

lemma mem_BA {k : ℕ} {D : A K σ} : D ∈ BA k ↔ D.1 ∈ (B k : Submodule K (Op K σ)) := Iff.rfl

/-- The action of the Weyl algebra as a bilinear map over `K`. -/
def smulA : A K σ →ₗ[K] M →ₗ[K] M := (Algebra.lsmul K K M).toLinearMap

lemma smulA_apply (D : A K σ) (m : M) : smulA (K := K) D m = D • m := rfl

/-- `Γ_k = B_k V`: the span of all `D v` with `D ∈ B_k` and `v ∈ V`. -/
def Γ (V : Submodule K M) (k : ℕ) : Submodule K M := Submodule.map₂ smulA (BA (σ := σ) k) V

variable {V : Submodule K M}

lemma mem_Γ {k : ℕ} {D : A K σ} (hD : D ∈ BA k) {v : M} (hv : v ∈ V) : D • v ∈ Γ (σ := σ) V k :=
  Submodule.apply_mem_map₂ smulA hD hv

lemma Γ_mono : Monotone (Γ (σ := σ) V) := fun _ _ h =>
  Submodule.map₂_le_map₂ (Submodule.comap_mono (B_mono h)) le_rfl

/-- `B_k Γ_l ⊆ Γ_(k+l)`. -/
lemma smul_Γ {k l : ℕ} {D : A K σ} (hD : D ∈ BA k) {m : M} (hm : m ∈ Γ (σ := σ) V l) :
    D • m ∈ Γ (σ := σ) V (k + l) := by
  have : Γ (σ := σ) V l ≤ (Γ (σ := σ) V (k + l)).comap (smulA D) := by
    refine Submodule.map₂_le.mpr fun E hE v hv => ?_
    change D • E • v ∈ Γ (σ := σ) V (k + l)
    rw [smul_smul]
    refine mem_Γ ?_ hv
    rw [mem_BA, ← B_mul]
    exact Submodule.mul_mem_mul hD hE
  exact this hm

/-- `x^α ∂^β` in the Weyl algebra. -/
def monA (a : Exp σ) : A K σ := ⟨mon a, mon_mem_A a⟩

/-- A generator in the Weyl algebra. -/
def genA (g : σ ⊕ σ) : A K σ := ⟨gen g, gen_mem g⟩

lemma monA_zero : (monA 0 : A K σ) = 1 := Subtype.ext mon_zero

lemma genA_mem (g : σ ⊕ σ) : (genA g : A K σ) ∈ BA 1 := by
  rw [mem_BA]
  change gen g ∈ _
  rw [← mon_ex]; exact mon_mem (deg_ex g).le

lemma BA_map (k : ℕ) : (BA k).map (A K σ).val.toLinearMap = B k :=
  Submodule.map_comap_eq_of_le (by
    intro D hD
    have : D ∈ Subalgebra.toSubmodule (A K σ) := by
      rw [← span_mon]; exact Submodule.span_mono (Set.image_subset_range _ _) hD
    exact ⟨⟨D, this⟩, rfl⟩)

lemma BA_span (k : ℕ) : (BA k : Submodule K (A K σ)) =
    Submodule.span K (monA '' {a | deg a ≤ k}) := by
  refine Submodule.map_injective_of_injective (f := (A K σ).val.toLinearMap)
    Subtype.val_injective ?_
  rw [BA_map, Submodule.map_span, ← Set.image_comp]
  rfl

lemma V_le (k : ℕ) : V ≤ Γ (σ := σ) V k := fun v hv => by
  have := mem_Γ (V := V) (σ := σ) (k := k) (D := 1) (one_mem_B k) hv
  rwa [one_smul] at this

/-- `Γ_(k+1)` is generated by `Γ_k` and its images under the generators. -/
lemma Γ_succ (k : ℕ) : Γ (σ := σ) V (k + 1) ≤
    Γ (σ := σ) V k ⊔ ⨆ g : σ ⊕ σ, (Γ (σ := σ) V k).map (smulA (genA g : A K σ)) := by
  change Submodule.map₂ smulA (BA (σ := σ) (k + 1)) V ≤ _
  rw [BA_span]
  have : Submodule.map₂ smulA (Submodule.span K (monA '' {a : Exp σ | deg a ≤ k + 1})) V =
      Submodule.map₂ smulA (Submodule.span K (monA '' {a : Exp σ | deg a ≤ k + 1}))
        (Submodule.span K (V : Set M)) := by rw [Submodule.span_eq]
  rw [this, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, v, hv, rfl⟩
  have ha : deg a ≤ k + 1 := ha
  by_cases a0 : a = 0
  · refine Submodule.mem_sup_left ?_
    rw [a0, monA_zero]
    change (1 : A K σ) • v ∈ _
    rw [one_smul]
    exact V_le k hv
  · obtain ⟨g, b, e, h⟩ := peel (K := K) a0
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem g
      ⟨monA b • v, mem_Γ (mon_mem (by have := peel_deg e; omega)) hv, ?_⟩)
    have : (monA a : A K σ) = genA g * monA b := Subtype.ext h
    change (genA g : A K σ) • (monA b : A K σ) • v = (monA a : A K σ) • v
    rw [this, mul_smul]

/-- The spaces `Γ_k`, continued by zero. -/
def F (σ : Type*) [Module (A K σ) M] [IsScalarTower K (A K σ) M]
    (V : Submodule K M) (k : ℤ) : Submodule K M :=
  if 0 ≤ k then Γ (σ := σ) V k.toNat else ⊥

lemma F_nat (k : ℕ) : F σ V k = Γ (σ := σ) V k := by
  rw [F, ite_eq_left (by positivity), Int.toNat_natCast]

lemma F_neg {k : ℤ} (h : k < 0) : F σ V k = ⊥ := by rw [F, ite_eq_right (not_le.mpr h)]

lemma finite_Γ [Finite σ] (hV : V.FG) (k : ℕ) : (Γ (σ := σ) V k).FG := by
  refine Submodule.FG.map₂ _ ?_ hV
  rw [BA_span]
  have := finite_pairs (σ := σ) k
  exact Submodule.fg_span ((Set.toFinite _).image _)

/-- The `Γ_k` satisfy the hypotheses of the general growth theorem: the generators commute up to
a constant, which sends `Γ_k` to itself. -/
lemma filtered [Finite σ] (hV : V.FG) :
    Growth.Filtered (F σ V) (fun g : σ ⊕ σ => smulA (K := K) (genA g)) where
  neg k h := F_neg h
  mono := by
    intro k l h
    rcases lt_or_ge k 0 with hk | hk
    · rw [F_neg hk]; exact bot_le
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (hk.trans h)
      rw [F_nat, F_nat]; exact Γ_mono (by omega)
  fin k := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [F_neg hk]; infer_instance
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [F_nat]; exact Module.Finite.iff_fg.mpr (finite_Γ hV n)
  up g k m hm := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [F_neg hk, Submodule.mem_bot] at hm
      rw [hm, map_zero]; exact zero_mem _
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [F_nat] at hm
      have := smul_Γ (genA_mem g) hm
      rw [add_comm 1 n, ← F_nat] at this
      exact_mod_cast this
  comm g g' k m hm := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [F_neg hk, Submodule.mem_bot] at hm
      simp only [hm, map_zero, sub_zero]; exact zero_mem _
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [F_nat] at hm
      have const : (genA g * genA g' - genA g' * genA g : A K σ) ∈ BA 0 := by
        rw [mem_BA]
        change gen g * gen g' - gen g' * gen g ∈ _
        have h1 := B2_le (l := 0) (by rw [deg_ex]) (gen_mon (K := K) g (ex g'))
        have h2 := B2_le (l := 0) (by rw [deg_ex]) (gen_mon (K := K) g' (ex g))
        have := sub_mem h1 h2
        rwa [mon_ex, mon_ex, add_comm (ex g), sub_sub_sub_cancel_right] at this
      have := Γ_mono (by omega : 0 + n ≤ n + 1) (smul_Γ const hm)
      have e : (genA g * genA g' - genA g' * genA g : A K σ) • m =
          (genA g : A K σ) • (genA g' : A K σ) • m - (genA g' : A K σ) • (genA g : A K σ) • m := by
        rw [smul_smul, smul_smul]; exact sub_smul (genA g * genA g' : A K σ) (genA g' * genA g) m
      rw [e, ← F_nat] at this
      exact_mod_cast this
  gen k hk := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have := Γ_succ (V := V) (σ := σ) n
    rw [← F_nat, ← F_nat] at this
    exact_mod_cast this

/-- `h` counts the dimensions of the `Γ_k` for large `k`. -/
def Counts (σ : Type*) [Module (A K σ) M] [IsScalarTower K (A K σ) M] (V : Submodule K M)
    (h : ℚ[X]) : Prop :=
  ∀ᶠ k : ℕ in atTop, (Module.finrank K (Γ (σ := σ) V k) : ℚ) = h.eval (k : ℚ)

/-- The growth is polynomial, of degree at most `2n`. -/
theorem exists_counts [Fintype σ] (hV : V.FG) :
    ∃ h, Counts σ V h ∧ h.natDegree ≤ 2 * Fintype.card σ := by
  obtain ⟨P, N, hP, step⟩ := Growth.differences (filtered (σ := σ) hV)
  rw [Fintype.card_sum, ← two_mul] at hP
  obtain ⟨Q, hQ, stepQ⟩ := sums _ P hP
  let c : ℚ := Module.finrank K (F σ V N) - Q.eval (N : ℚ)
  have all : ∀ k, N ≤ k → (Module.finrank K (F σ V k) : ℚ) = (Q + C c).eval (k : ℚ) := by
    intro k hk
    obtain ⟨n, rfl⟩ := Int.le.dest hk
    clear hk
    induction n with
    | zero =>
      rw [show N + ((0 : ℕ) : ℤ) = N by simp]
      simp [c]
    | succ n ih =>
      have s := step (N + (n + 1 : ℕ)) (by omega)
      have q := stepQ ((N + (n + 1 : ℕ) : ℤ) : ℚ)
      rw [show N + ((n + 1 : ℕ) : ℤ) - 1 = N + n by push_cast; ring, ih] at s
      rw [s, eval_add, eval_add, q, eval_C, eval_C]
      push_cast
      rw [show (N : ℚ) + ((n : ℚ) + 1) - 1 = N + n by ring]; ring
  refine ⟨Q + C c, ?_, by rwa [natDegree_add_C]⟩
  filter_upwards [eventually_ge_atTop N.toNat] with k hk
  have := all k (by omega)
  rw [F_nat] at this
  exact_mod_cast this

/-- For two choices of `V` there is `j` with `V ⊆ B_j V'`. -/
lemma bounded {V' : Submodule K M} (hV : V.FG)
    (gen : Submodule.span (A K σ) (V' : Set M) = ⊤) : ∃ j, V ≤ Γ (σ := σ) V' j := by
  have each (m : M) : ∃ j, m ∈ Γ (σ := σ) V' j := by
    have hm : m ∈ Submodule.span (A K σ) (V' : Set M) := by rw [gen]; trivial
    induction hm using Submodule.span_induction with
    | mem v hv => exact ⟨0, V_le 0 hv⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      exact ⟨max k l, add_mem (Γ_mono (le_max_left _ _) hk) (Γ_mono (le_max_right _ _) hl)⟩
    | smul D x _ hx =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ : ∃ l, D ∈ BA l := by
        have : D.1 ∈ Submodule.span K (Set.range (mon : Exp σ → Op K σ)) := by
          rw [span_mon]; exact D.2
        have : ∃ l, D.1 ∈ (B l : Submodule K (Op K σ)) := by
          obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp this
          refine ⟨c.support.sup deg, ?_⟩
          rw [← hc]
          exact Submodule.sum_mem _ fun a ha =>
            Submodule.smul_mem _ _ (mon_mem (Finset.le_sup ha))
        exact this
      exact ⟨l + k, smul_Γ hl hk⟩
  obtain ⟨s, rfl⟩ := hV
  choose j hj using each
  exact ⟨s.sup j, Submodule.span_le.mpr fun m hm => Γ_mono (Finset.le_sup hm) (hj m)⟩

/-- The degree does not depend on `V`: `Γ_k ⊆ Γ'_(k+j)` gives one inequality. -/
lemma degree_mono [Finite σ] {V' : Submodule K M} (hV : V.FG) (hV' : V'.FG)
    (gen : Submodule.span (A K σ) (V' : Set M) = ⊤) {h h' : ℚ[X]} (c : Counts σ V h)
    (c' : Counts σ V' h') : h.natDegree ≤ h'.natDegree := by
  obtain ⟨j, hj⟩ := bounded hV gen
  have inside (k : ℕ) : Γ (σ := σ) V k ≤ Γ (σ := σ) V' (k + j) :=
    Submodule.map₂_le.mpr fun D hD v hv => smul_Γ hD (hj hv)
  have : (h'.comp (X + C (j : ℚ))).natDegree = h'.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← this]
  apply degree_le
  filter_upwards [c, (tendsto_add_atTop_nat j).eventually c'] with k hk hk'
  have := Module.Finite.iff_fg.mpr (finite_Γ (σ := σ) hV' (k + j))
  refine ⟨by rw [← hk]; positivity, ?_⟩
  rw [← hk, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, ← hk']
  exact_mod_cast Submodule.finrank_mono (inside k)

variable (K σ M) in
omit [IsScalarTower K (A K σ) M] in
/-- A subspace of finite dimension that generates the module. -/
lemma exists_V [Module.Finite (A K σ) M] :
    ∃ V : Submodule K M, V.FG ∧ Submodule.span (A K σ) (V : Set M) = ⊤ := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (A K σ) M).FG)
  exact ⟨Submodule.span K s, ⟨s, rfl⟩, eq_top_iff.mpr
    (hs ▸ Submodule.span_mono Submodule.subset_span)⟩

variable (K σ M) in
/-- The dimension `d(M)`: the degree of the polynomial that counts the `Γ_k`, for some `V`. -/
def dim [Fintype σ] [Module.Finite (A K σ) M] : ℕ :=
  (exists_counts (σ := σ) (exists_V K σ M).choose_spec.1).choose.natDegree

/-- `d(M)` is the degree of the counting polynomial for each `V`. -/
theorem dim_eq [Fintype σ] [Module.Finite (A K σ) M] (hV : V.FG)
    (gen : Submodule.span (A K σ) (V : Set M) = ⊤) {h : ℚ[X]} (c : Counts σ V h) :
    h.natDegree = dim K σ M := by
  have s := (exists_V K σ M).choose_spec
  have t := (exists_counts (σ := σ) s.1).choose_spec
  exact le_antisymm (degree_mono hV s.1 s.2 c t.1) (degree_mono s.1 hV gen t.1 c)

end

end Arche.Lessons.MissingAlgebra.Modules.Dimension
