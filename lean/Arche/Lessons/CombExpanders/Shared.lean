import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Labelled graphs, the operator of the mean, and the number `λ`, as in the atom
comb.expanders.graph, with the facts that this atom states. -/

open Finset
namespace Arche.Lessons.CombExpanders
universe u v
variable {V : Type u} {I : Type v}

/-- A labelled graph: `rho (v, i) = (w, j)` says that the edge with the number `i` at `v` leads to
`w` and has there the number `j`. -/
structure LGraph (V : Type u) (I : Type v) where
  rho : V × I → V × I
  inv : ∀ p, rho (rho p) = p

/-- The sum `∑ f v * g v`. -/
def dot [Fintype V] (f g : V → ℝ) : ℝ := ∑ v, f v * g v

/-- `|f| = ⟨f, f⟩ ^ (1/2)`. -/
noncomputable def nrm [Fintype V] (f : V → ℝ) : ℝ := √(dot f f)

/-- The mean over the neighbours: `(M f) v = 1/D * ∑ i, f (w i)` with `rho (v, i) = (w i, j i)`. -/
noncomputable def LGraph.M [Fintype I] (G : LGraph V I) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f v := (Fintype.card I : ℝ)⁻¹ * ∑ i, f (G.rho (v, i)).1
  map_add' f g := by ext v; simp [sum_add_distrib, mul_add]
  map_smul' c f := by ext v; simp [mul_sum, mul_left_comm]

/-- `λ` is the largest value of `|M f|` for `f` with the sum `0` and `|f| = 1`. That this supremum
is attained is `lam_attained`. -/
noncomputable def LGraph.lam [Fintype V] [Fintype I] (G : LGraph V I) : ℝ :=
  sSup {r | ∃ f : V → ℝ, ∑ v, f v = 0 ∧ nrm f = 1 ∧ r = nrm (G.M f)}

/-- The infinite sequence `G` of labelled graphs with `N n` vertices and `λ`-numbers `l n` is a
family of expanders: `N` tends to infinity and one number below `1` bounds all `l n`. -/
def IsExpanderFamily (N : ℕ → ℕ) (l : ℕ → ℝ) : Prop :=
  Filter.Tendsto N Filter.atTop Filter.atTop ∧ ∃ c < 1, ∀ n, l n ≤ c

section dot
variable [Fintype V] (f g h : V → ℝ) (c : ℝ)

lemma dot_comm : dot f g = dot g f := sum_congr rfl fun _ _ => mul_comm _ _
lemma dot_add_left : dot (f + g) h = dot f h + dot g h := by simp [dot, add_mul, sum_add_distrib]
lemma dot_add_right : dot f (g + h) = dot f g + dot f h := by simp [dot, mul_add, sum_add_distrib]
lemma dot_sub_left : dot (f - g) h = dot f h - dot g h := by simp [dot, sub_mul, sum_sub_distrib]
lemma dot_sub_right : dot f (g - h) = dot f g - dot f h := by simp [dot, mul_sub, sum_sub_distrib]
lemma dot_smul_left : dot (c • f) g = c * dot f g := by simp [dot, mul_sum, mul_assoc]
lemma dot_smul_right : dot f (c • g) = c * dot f g := by simp [dot, mul_sum, mul_left_comm]
lemma dot_self_nonneg : 0 ≤ dot f f := sum_nonneg fun _ _ => mul_self_nonneg _
lemma nrm_nonneg : 0 ≤ nrm f := Real.sqrt_nonneg _
lemma nrm_sq : nrm f ^ 2 = dot f f := Real.sq_sqrt (dot_self_nonneg f)

variable {f} in
lemma eq_zero_of_dot (hf : dot f f = 0) : f = 0 := by
  ext v
  have := (sum_eq_zero_iff_of_nonneg fun v _ => mul_self_nonneg (f v)).1 hf v (mem_univ v)
  simpa using this

lemma nrm_smul : nrm (c • f) = |c| * nrm f := by
  rw [nrm, dot_smul_left, dot_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self_eq_abs, nrm]

/-- Cauchy and Schwarz. -/
lemma abs_dot_le : |dot f g| ≤ nrm f * nrm g := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg f) (nrm_nonneg g))
  rw [mul_pow, nrm_sq, nrm_sq]
  simpa [dot, sq] using sum_mul_sq_le_sq_mul_sq univ f g

end dot

variable [Fintype V] [Fintype I] (G : LGraph V I)

/-- Exchanging `(v, i)` and `(w, j)`. -/
lemma exchange {E : Type*} [AddCommMonoid E] (F : V → V → E) :
    ∑ v, ∑ i, F (G.rho (v, i)).1 v = ∑ v, ∑ i, F v (G.rho (v, i)).1 := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨G.rho, G.rho, G.inv, G.inv⟩ _ _ fun p => ?_
  simp [G.inv]

/-- `M` is symmetric. -/
lemma M_symm (f g : V → ℝ) : dot (G.M f) g = dot f (G.M g) := by
  have := exchange G fun w v => f w * g v
  simp only [dot, LGraph.M, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, sum_mul, mul_sum,
    mul_left_comm (f _)] at this ⊢
  simp only [← mul_sum, this]

omit [Fintype V] in
lemma M_const [Nonempty I] (c : ℝ) : G.M (fun _ => c) = fun _ => c := by
  ext v; simp [LGraph.M]

/-- `M` maps the functions with the sum `0` to themselves. -/
lemma M_sum [Nonempty I] (f : V → ℝ) : ∑ v, G.M f v = ∑ v, f v := by
  have := M_symm G f fun _ => 1
  rw [M_const] at this
  simpa [dot] using this

/-- The mean does not make a function larger. -/
lemma dot_M_le [Nonempty I] (f : V → ℝ) : dot (G.M f) (G.M f) ≤ dot f f := by
  have hD : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h1 (v) : G.M f v * G.M f v ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i, f (G.rho (v, i)).1 * f (G.rho (v, i)).1 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => f (G.rho (v, i)).1)
    simp only [card_univ, sq] at this
    calc _ = (Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ)⁻¹ *
          ((∑ i, f (G.rho (v, i)).1) * ∑ i, f (G.rho (v, i)).1) := by simp [LGraph.M]; ring
      _ ≤ (Fintype.card I : ℝ)⁻¹ * (Fintype.card I : ℝ)⁻¹ *
          (Fintype.card I * ∑ i, f (G.rho (v, i)).1 * f (G.rho (v, i)).1) := by gcongr
      _ = _ := by rw [mul_assoc, inv_mul_cancel_left₀ hD.ne']
  calc _ ≤ ∑ v, (Fintype.card I : ℝ)⁻¹ * ∑ i, f (G.rho (v, i)).1 * f (G.rho (v, i)).1 :=
        sum_le_sum fun v _ => h1 v
    _ = _ := by
        rw [← mul_sum, exchange G fun w _ => f w * f w]
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, dot]
        field_simp

lemma nrm_M_le [Nonempty I] (f : V → ℝ) : nrm (G.M f) ≤ nrm f := Real.sqrt_le_sqrt (dot_M_le G f)

lemma bdd [Nonempty I] :
    BddAbove {r | ∃ f : V → ℝ, ∑ v, f v = 0 ∧ nrm f = 1 ∧ r = nrm (G.M f)} :=
  ⟨1, by rintro _ ⟨f, -, h, rfl⟩; exact h ▸ nrm_M_le G f⟩

lemma lam_nonneg : 0 ≤ G.lam :=
  Real.sSup_nonneg (by rintro _ ⟨f, -, -, rfl⟩; exact nrm_nonneg _)

/-- `|M f| ≤ λ |f|` for `f` with the sum `0`. -/
lemma nrm_M_le_lam [Nonempty I] {f : V → ℝ} (hf : ∑ v, f v = 0) :
    nrm (G.M f) ≤ G.lam * nrm f := by
  by_cases h : nrm f = 0
  · have := eq_zero_of_dot (by rw [← nrm_sq, h]; ring : dot f f = 0)
    subst this
    simp [nrm, dot]
  have pos := (nrm_nonneg f).lt_of_ne' h
  have := le_csSup (bdd G) ⟨(nrm f)⁻¹ • f, by simp [← mul_sum, hf], by
    rw [nrm_smul, abs_of_pos (inv_pos.2 pos), inv_mul_cancel₀ h], rfl⟩
  rw [map_smul, nrm_smul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos] at this
  rwa [mul_comm]

/-- `|⟨M f, f⟩| ≤ λ |f|²` for `f` with the sum `0`. -/
lemma abs_dot_M_le [Nonempty I] {f : V → ℝ} (hf : ∑ v, f v = 0) :
    |dot (G.M f) f| ≤ G.lam * dot f f := by
  refine (abs_dot_le _ _).trans ?_
  rw [← nrm_sq, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (nrm_M_le_lam G hf) (nrm_nonneg f)

/-- There is a function with the sum `0` that is not `0`. -/
lemma exists_unit [Nontrivial V] : ∃ f : V → ℝ, ∑ v, f v = 0 ∧ nrm f = 1 := by
  classical
  obtain ⟨a, b, ne⟩ := exists_pair_ne V
  let g : V → ℝ := Pi.single a 1 - Pi.single b 1
  have hg : ∑ v, g v = 0 := by simp [g]
  have h0 : nrm g ≠ 0 := by
    intro h
    have := eq_zero_of_dot (by rw [← nrm_sq, h]; ring : dot g g = 0)
    simpa [g, ne] using congrFun this a
  refine ⟨(nrm g)⁻¹ • g, by simp [← mul_sum, hg], ?_⟩
  rw [nrm_smul, abs_of_pos (inv_pos.2 ((nrm_nonneg g).lt_of_ne' h0)), inv_mul_cancel₀ h0]

/-- The other description of `λ`: a bound for `|⟨M f, f⟩|` is a bound for `λ`. The number
`⟨M f, u⟩` is computed from the quadratic form at `f + u` and `f - u`. -/
lemma lam_le_of_form [Nonempty I] [Nontrivial V] {c : ℝ}
    (hc : ∀ f : V → ℝ, ∑ v, f v = 0 → |dot (G.M f) f| ≤ c * dot f f) : G.lam ≤ c := by
  obtain ⟨e, he⟩ := exists_unit (V := V)
  refine csSup_le ⟨_, e, he.1, he.2, rfl⟩ ?_
  rintro _ ⟨f, hf, h1, rfl⟩
  have ff : dot f f = 1 := by rw [← nrm_sq, h1]; ring
  by_cases h : nrm (G.M f) = 0
  · rw [h]
    have := (abs_nonneg _).trans (hc f hf)
    rwa [ff, mul_one] at this
  have pos := (nrm_nonneg _).lt_of_ne' h
  set n := nrm (G.M f)
  let u := n⁻¹ • G.M f
  have hu : ∑ v, u v = 0 := by simp [u, ← mul_sum, M_sum, hf]
  have uu : dot u u = 1 := by
    rw [dot_smul_left, dot_smul_right, ← nrm_sq]; change n⁻¹ * (n⁻¹ * n ^ 2) = 1; field_simp
  have fu : dot (G.M f) u = n := by
    rw [dot_smul_right, ← nrm_sq]; change n⁻¹ * n ^ 2 = n; field_simp
  have uf : dot (G.M u) f = n := by rw [M_symm, dot_comm, fu]
  have p := (abs_le.1 (hc (f + u) (by simp [sum_add_distrib, hf, hu]))).2
  have m := (abs_le.1 (hc (f - u) (by simp [sum_sub_distrib, hf, hu]))).1
  simp only [map_add, map_sub, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, ff, uu,
    fu, uf] at p m
  linarith

/-- The maximum in the definition of `λ` is attained: the unit sphere is compact. -/
lemma lam_attained [Nonempty I] [Nontrivial V] :
    ∃ f : V → ℝ, ∑ v, f v = 0 ∧ nrm f = 1 ∧ nrm (G.M f) = G.lam := by
  let S : Set (V → ℝ) := {f | ∑ v, f v = 0 ∧ dot f f = 1}
  have hS (f : V → ℝ) : dot f f = 1 ↔ nrm f = 1 := by
    rw [← nrm_sq]
    exact ⟨fun h => by nlinarith [nrm_nonneg f], fun h => by rw [h]; ring⟩
  have cl : IsClosed S := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by unfold dot; fun_prop) continuous_const)
  have bd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset fun f hf => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    have : f v * f v ≤ dot f f :=
      single_le_sum (f := fun v => f v * f v) (fun v _ => mul_self_nonneg _) (mem_univ v)
    rw [hf.2] at this
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 this
  obtain ⟨e, he⟩ := exists_unit (V := V)
  obtain ⟨f, hf, mx⟩ := (Metric.isCompact_of_isClosed_isBounded cl bd).exists_isMaxOn
    ⟨e, he.1, (hS e).2 he.2⟩ (f := fun f => nrm (G.M f)) (by
      have : Continuous G.M := LinearMap.continuous_of_finiteDimensional _
      unfold nrm dot; fun_prop)
  refine ⟨f, hf.1, (hS f).1 hf.2, le_antisymm (le_csSup (bdd G) ⟨f, hf.1, (hS f).1 hf.2, rfl⟩) ?_⟩
  refine csSup_le ⟨_, e, he.1, he.2, rfl⟩ ?_
  rintro _ ⟨g, h0, h1, rfl⟩
  exact mx ⟨h0, (hS g).2 h1⟩

/-- `λ` is the largest absolute value of an eigenvalue of `M` on the functions with the sum `0`. -/
lemma lam_eigen [Nonempty I] [Nontrivial V] :
    (∃ (μ : ℝ) (f : V → ℝ), ∑ v, f v = 0 ∧ f ≠ 0 ∧ G.M f = μ • f ∧ |μ| = G.lam) ∧
    ∀ (μ : ℝ) (f : V → ℝ), ∑ v, f v = 0 → f ≠ 0 → G.M f = μ • f → |μ| ≤ G.lam := by
  constructor
  · obtain ⟨f, hf, h1, hl⟩ := lam_attained G
    have ff : dot f f = 1 := by rw [← nrm_sq, h1]; ring
    have f0 : f ≠ 0 := by rintro rfl; simp [dot] at ff
    -- `f` is an eigenvector of `M²`; so `M f + λ f` is `0` or an eigenvector of `M`.
    have s : G.M (G.M f) = G.lam ^ 2 • f := by
      have key : dot (G.M (G.M f) - G.lam ^ 2 • f) (G.M (G.M f) - G.lam ^ 2 • f) ≤ 0 := by
        have a : dot (G.M (G.M f)) f = G.lam ^ 2 := by rw [M_symm, ← nrm_sq, hl]
        have b : dot (G.M (G.M f)) (G.M (G.M f)) ≤ G.lam ^ 4 := by
          have := nrm_M_le_lam G (f := G.M f) (by rw [M_sum, hf])
          rw [hl] at this
          rw [← nrm_sq]
          calc _ ≤ (G.lam * G.lam) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) this 2
            _ = _ := by ring
        simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, a, ff,
          dot_comm f (G.M (G.M f))]
        nlinarith
      exact sub_eq_zero.1 (eq_zero_of_dot (le_antisymm key (dot_self_nonneg _)))
    by_cases h : G.M f + G.lam • f = 0
    · exact ⟨-G.lam, f, hf, f0, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h, by
        rw [abs_neg, abs_of_nonneg (lam_nonneg G)]⟩
    · refine ⟨G.lam, _, ?_, h, ?_, abs_of_nonneg (lam_nonneg G)⟩
      · simp [sum_add_distrib, M_sum, ← mul_sum, hf]
      · rw [map_add, map_smul, s, smul_add, smul_smul, ← sq, add_comm]
  · intro μ f hf f0 e
    have := nrm_M_le_lam G hf
    rw [e, nrm_smul] at this
    refine le_of_mul_le_mul_right this ((nrm_nonneg f).lt_of_ne' fun h => f0 ?_)
    exact eq_zero_of_dot (by rw [← nrm_sq, h]; ring)

/-- What the definition comb.expanders.graph states: `M` is symmetric, fixes the constants and
keeps the sum; the two maxima exist and agree with `λ`; and `λ ≤ 1`. -/
theorem graph [Nonempty I] [Nontrivial V] :
    (∀ f g : V → ℝ, dot (G.M f) g = dot f (G.M g)) ∧ (G.M (fun _ => 1) = fun _ => 1) ∧
    (∀ f : V → ℝ, ∑ v, f v = 0 → ∑ v, G.M f v = 0) ∧
    IsGreatest {r | ∃ f : V → ℝ, ∑ v, f v = 0 ∧ nrm f = 1 ∧ r = nrm (G.M f)} G.lam ∧
    IsGreatest {r | ∃ f : V → ℝ, ∑ v, f v = 0 ∧ nrm f = 1 ∧ r = |dot (G.M f) f|} G.lam ∧
    G.lam ≤ 1 := by
  refine ⟨M_symm G, M_const G 1, fun f h => by rw [M_sum, h], ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, h0, h1, h⟩ := lam_attained G
    exact ⟨⟨f, h0, h1, h.symm⟩, by
      rintro _ ⟨g, h0, h1, rfl⟩; exact le_csSup (bdd G) ⟨g, h0, h1, rfl⟩⟩
  · obtain ⟨⟨μ, f, h0, hf, e, h⟩, -⟩ := lam_eigen G
    have n : nrm f ≠ 0 := fun h => hf (eq_zero_of_dot (by rw [← nrm_sq, h]; ring))
    refine ⟨(nrm f)⁻¹ • f, by simp [← mul_sum, h0], ?_, ?_⟩
    · rw [nrm_smul, abs_of_pos (inv_pos.2 ((nrm_nonneg f).lt_of_ne' n)), inv_mul_cancel₀ n]
    · rw [map_smul, e, dot_smul_left, dot_smul_right, dot_smul_left, ← nrm_sq, ← h]
      congr 1; field_simp
  · rintro _ ⟨f, h0, h1, rfl⟩
    have := abs_dot_M_le G h0
    rwa [← nrm_sq, h1, one_pow, mul_one] at this
  · obtain ⟨e, he⟩ := exists_unit (V := V)
    refine csSup_le ⟨_, e, he.1, he.2, rfl⟩ ?_
    rintro _ ⟨f, -, h1, rfl⟩
    exact h1 ▸ nrm_M_le G f

/-- `G` with other names for the labels. -/
def LGraph.relabel {I' : Type*} (G : LGraph V I) (e : I ≃ I') : LGraph V I' where
  rho p := ((G.rho (p.1, e.symm p.2)).1, e (G.rho (p.1, e.symm p.2)).2)
  inv p := by simp [G.inv]

lemma relabel_lam {I' : Type*} [Fintype I'] (e : I ≃ I') : (G.relabel e).lam = G.lam := by
  have : (G.relabel e).M = G.M := by
    ext f v
    simp only [LGraph.M, LGraph.relabel, Fintype.card_congr e, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  simp [LGraph.lam, this]

/-! ### Complete systems of orthogonal functions -/

/-- As many orthogonal complex functions as there are points form a basis: only `0` is orthogonal
to all of them. -/
lemma complete {ι : Type*} [Fintype ι] (χ : ι → V → ℂ) (card : Fintype.card ι = Fintype.card V)
    (one : ∀ c, ∑ v, χ c v * star (χ c v) ≠ 0)
    (orth : ∀ c d, c ≠ d → ∑ v, χ c v * star (χ d v) = 0) :
    LinearIndependent ℂ χ ∧ ∀ f : V → ℂ, (∀ c, ∑ v, f v * star (χ c v) = 0) → f = 0 := by
  classical
  have li : LinearIndependent ℂ χ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha d
    have : ∑ v, (∑ c, a c • χ c) v * star (χ d v) = a d * ∑ v, χ d v * star (χ d v) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
      rw [sum_comm]
      rw [sum_eq_single d (fun c _ h => by rw [← mul_sum, orth c d h, mul_zero]) (by simp),
        mul_sum]
    rw [ha] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simp))).resolve_right (one d)
  refine ⟨li, fun f hf => ?_⟩
  let b := basisOfLinearIndependentOfCardEqFinrank' χ li (by simp [card])
  have : ∑ v, f v * star (f v) = 0 := by
    have h : ∀ g : V → ℂ, ∑ v, f v * star (g v) = 0 := by
      intro g
      rw [← b.sum_repr g]
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank', Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, star_sum, star_mul', mul_sum, mul_left_comm (f _)]
      rw [sum_comm]
      simp only [← mul_sum, hf, mul_zero, sum_const_zero]
    exact h f
  ext v
  have h2 : ∑ v, Complex.normSq (f v) = 0 := by
    have := congrArg Complex.re this
    simpa [Complex.mul_conj] using this
  have := (sum_eq_zero_iff_of_nonneg fun v _ => Complex.normSq_nonneg (f v)).1 h2 v (mem_univ v)
  simpa using this

/-! ### Complex functions -/

/-- The operator `M` on complex functions. -/
noncomputable def LGraph.MC {V : Type u} {I : Type v} [Fintype I] (G : LGraph V I) :
    (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f v := (Fintype.card I : ℂ)⁻¹ * ∑ i, f (G.rho (v, i)).1
  map_add' f g := by ext v; simp [sum_add_distrib, mul_add]
  map_smul' c f := by ext v; simp [mul_sum, mul_left_comm]

lemma MC_symm (f g : V → ℂ) : ∑ v, G.MC f v * g v = ∑ v, f v * G.MC g v := by
  have := exchange G fun w v => f w * g v
  simp only [LGraph.MC, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, sum_mul, mul_sum,
    mul_left_comm (f _)] at this ⊢
  simp only [← mul_sum, this]

omit [Fintype V] in
lemma MC_real (f : V → ℝ) : G.MC (fun v => (f v : ℂ)) = fun v => (G.M f v : ℂ) := by
  ext v; simp [LGraph.MC, LGraph.M]

omit [Fintype V] in
lemma MC_star (f : V → ℂ) : G.MC (star f) = star (G.MC f) := by
  ext v; simp [LGraph.MC]

/-- If eigenvectors `χ c` of `M` form a complete system, an eigenvalue `μ` of `M` is the eigenvalue
of some `χ c`, and the eigenvector is not orthogonal to this `χ c`. -/
lemma eigen_of_complete {ι : Type*} {χ : ι → V → ℂ} {ν : ι → ℝ}
    (hχ : ∀ f : V → ℂ, (∀ c, ∑ v, f v * star (χ c v) = 0) → f = 0)
    (he : ∀ c, G.MC (χ c) = (ν c : ℂ) • χ c) {f : V → ℝ} {μ : ℝ} (hf : f ≠ 0)
    (hμ : G.M f = μ • f) : ∃ c, μ = ν c ∧ ∑ v, (f v : ℂ) * star (χ c v) ≠ 0 := by
  by_contra! h
  refine hf ?_
  have := hχ (fun v => (f v : ℂ)) fun c => by
    by_contra ne
    refine ne (h c ?_)
    have s := MC_symm G (fun v => (f v : ℂ)) (star (χ c))
    rw [MC_real, hμ, MC_star, he] at s
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Pi.star_apply, star_mul', mul_assoc,
      mul_left_comm (f _ : ℂ), ← mul_sum] at s
    have := mul_right_cancel₀ ne s
    simpa using this
  ext v
  simpa using congrFun this v

/-! ### Roots of unity -/

variable {q : ℕ} [NeZero q]

/-- `ζ ^ t` with `ζ = e ^ (2πi/q)`. -/
noncomputable def ζ (t : ZMod q) : ℂ := ZMod.stdAddChar t

lemma ζ_int (t : ℤ) : ζ (t : ZMod q) = Complex.exp (2 * Real.pi * Complex.I / q) ^ t := by
  rw [ζ, ZMod.stdAddChar_coe, ← Complex.exp_intCast_mul]
  congr 1; ring

lemma ζ_add (s t : ZMod q) : ζ (s + t) = ζ s * ζ t := AddChar.map_add_eq_mul _ _ _

lemma ζ_star (t : ZMod q) : star (ζ t) = ζ (-t) :=
  (AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := q)) t).symm

/-- `∑ ζ ^ (c t)` over all `t` is `0` for `c ≠ 0`, and `q` for `c = 0`. -/
lemma ζ_sum (c : ZMod q) : ∑ t, ζ (t * c) = if c = 0 then (q : ℂ) else 0 := by
  have := AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar q)
  simpa [ζ, ZMod.card] using this

end Arche.Lessons.CombExpanders
