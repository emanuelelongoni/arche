import Arche.Lessons.RiemannSurfaces.MonodromyFree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Contractible

/-! The plane without the points `0, -1, …, -(k - 1)`: the plane without the rays below the points
and the plane without the rays above them are simply connected, and their intersection consists of
`k + 1` open strips. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyPlane
noncomputable section
open Set Topology Filter Complex FundamentalGroup Path.Homotopic.Quotient MonodromyTwo MonodromyFree
open scoped unitInterval
set_option linter.unusedSectionVars false

variable {k : ℕ}

/-- The plane without the points `0, -1, …, -(k - 1)`. -/
abbrev Pl (k : ℕ) := {z : ℂ // ∀ i : Fin k, z ≠ -(i : ℂ)}

/-- The part without the rays below (`ε = 1`) or above (`ε = -1`) the points. -/
def cut (k : ℕ) (ε : ℝ) : Set (Pl k) := {z | ∀ i : Fin k, z.1.re = -(i : ℝ) → 0 < ε * z.1.im}

/-- The strip between the points number `j` and `j - 1`. -/
def strip (k : ℕ) (j : Fin (k + 1)) : Set (Pl k) :=
  {z | (∀ i : Fin k, i.1 < j.1 → z.1.re < -(i : ℝ)) ∧ ∀ i : Fin k, j.1 ≤ i.1 → -(i : ℝ) < z.1.re}

lemma eq_point {z : ℂ} {i : Fin k} (h : z = -(i : ℂ)) : z.re = -(i : ℝ) ∧ z.im = 0 := by
  rw [h]; simp

lemma mem_of_im {z : ℂ} {ε : ℝ} (h : ∀ i : Fin k, z.re = -(i : ℝ) → 0 < ε * z.im) (i : Fin k) :
    z ≠ -(i : ℂ) := fun e => by
  have := h i (eq_point e).1
  rw [(eq_point e).2, mul_zero] at this
  exact lt_irrefl _ this

lemma cut_open (ε : ℝ) : IsOpen (cut k ε) := by
  have : cut k ε = ⋂ i : Fin k, {z : Pl k | z.1.re ≠ -(i : ℝ)} ∪ {z | 0 < ε * z.1.im} := by
    ext z; simp [cut, imp_iff_not_or]
  rw [this]
  refine isOpen_iInter_of_finite fun i => (isOpen_ne_fun (by fun_prop) (by fun_prop)).union
    (isOpen_lt (by fun_prop) (by fun_prop))

/-- The plane without the rays can be moved upwards and then contracted. -/
lemma cut_simply {ε : ℝ} (h : ε * ε = 1) : IsSimplyConnected (cut k ε) := by
  have aε (y : ℝ) : 0 ≤ ε * y + |y| := by
    have : |ε| = 1 := by
      rcases mul_self_eq_one_iff.mp h with rfl | rfl <;> simp
    have := neg_abs_le (ε * y)
    rw [abs_mul, ‹|ε| = 1›, one_mul] at this
    linarith
  let up (s : ℝ) (z : ℂ) : ℂ := ⟨z.re, z.im + ε * (s * (|z.im| + 1))⟩
  have cup : Continuous fun p : ℝ × ℂ => up p.1 p.2 := by
    have : (fun p : ℝ × ℂ => up p.1 p.2) = fun p : ℝ × ℂ =>
        (p.2.re : ℂ) + ((p.2.im + ε * (p.1 * (|p.2.im| + 1)) : ℝ) : ℂ) * Complex.I := by
      ext p : 1; exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]; fun_prop
  have eup (s : ℝ) (z : ℂ) : ε * (up s z).im = ε * z.im + s * (|z.im| + 1) := by
    simp only [up]; linear_combination (s * (|z.im| + 1)) * h
  have big (z : ℂ) : 1 ≤ ε * (up 1 z).im := by rw [eup]; have := aε z.im; linarith
  let mk' (z : ℂ) (hz : ∀ i : Fin k, z.re = -(i : ℝ) → 0 < ε * z.im) : cut k ε := ⟨⟨z, mem_of_im hz⟩, hz⟩
  have h1 (s : I) (z : cut k ε) (i : Fin k) (e : (up s z.1.1).re = -(i : ℝ)) :
      0 < ε * (up s z.1.1).im := by
    have := z.2 i e
    rw [eup]
    have : 0 ≤ (s : ℝ) * (|z.1.1.im| + 1) := mul_nonneg s.2.1 (by positivity)
    linarith
  let c : ℂ := ⟨0, ε⟩
  have h2 (s : I) (z : cut k ε) (i : Fin k)
      (e : ((1 - (s : ℝ) : ℝ) • up 1 z.1.1 + (s : ℝ) • c).re = -(i : ℝ)) :
      0 < ε * ((1 - (s : ℝ) : ℝ) • up 1 z.1.1 + (s : ℝ) • c).im := by
    have b := big z.1.1
    have e1 : ε * ((1 - (s : ℝ) : ℝ) • up 1 z.1.1 + (s : ℝ) • c).im =
        (1 - s) * (ε * (up 1 z.1.1).im) + s := by
      simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, c]
      linear_combination (s : ℝ) * h
    rw [e1]
    have : (1 - (s : ℝ)) * 1 ≤ (1 - s) * (ε * (up 1 z.1.1).im) :=
      mul_le_mul_of_nonneg_left b (by linarith [s.2.2])
    linarith
  have hc (i : Fin k) (_ : c.re = -(i : ℝ)) : 0 < ε * c.im := by simp only [c]; rw [h]; norm_num
  let f : C(cut k ε, cut k ε) := ⟨fun z => mk' (up 1 z.1.1) (h1 1 z), by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact cup.comp (continuous_const.prodMk (by fun_prop))⟩
  have H1 : (ContinuousMap.id (cut k ε)).Homotopic f := ⟨{
    toFun := fun p => mk' (up p.1 p.2.1.1) (h1 p.1 p.2)
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact cup.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    map_zero_left := fun z => Subtype.ext (Subtype.ext (by apply Complex.ext <;> simp [mk', up]))
    map_one_left := fun z => rfl }⟩
  have H2 : f.Homotopic (ContinuousMap.const _ (mk' c hc)) := ⟨{
    toFun := fun p => mk' _ (h2 p.1 p.2)
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have : Continuous fun p : I × cut k ε => up 1 p.2.1.1 :=
        cup.comp (continuous_const.prodMk (by fun_prop))
      fun_prop
    map_zero_left := fun z => Subtype.ext (Subtype.ext (by simp [mk', f]))
    map_one_left := fun z => Subtype.ext (Subtype.ext (by simp [mk'])) }⟩
  have : ContractibleSpace (cut k ε) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨_, H1.trans H2⟩
  exact (inferInstance : SimplyConnectedSpace (cut k ε))

lemma strip_im {j : Fin (k + 1)} {z : ℂ} (h1 : ∀ i : Fin k, i.1 < j.1 → z.re < -(i : ℝ))
    (h2 : ∀ i : Fin k, j.1 ≤ i.1 → -(i : ℝ) < z.re) (i : Fin k) : z.re ≠ -(i : ℝ) := by
  rcases lt_or_ge i.1 j.1 with h | h
  · exact (h1 i h).ne
  · exact (h2 i h).ne'

lemma strip_path (j : Fin (k + 1)) : IsPathConnected (strip k j) := by
  let C : Set ℂ := {z | (∀ i : Fin k, i.1 < j.1 → z.re < -(i : ℝ)) ∧
    ∀ i : Fin k, j.1 ≤ i.1 → -(i : ℝ) < z.re}
  have cC : Convex ℝ C := by
    have : C = (⋂ i : Fin k, ⋂ _ : i.1 < j.1, {z : ℂ | z.re < -(i : ℝ)}) ∩
        ⋂ i : Fin k, ⋂ _ : j.1 ≤ i.1, {z : ℂ | -(i : ℝ) < z.re} := by ext z; simp [C]
    rw [this]
    exact (convex_iInter fun i => convex_iInter fun _ => convex_halfSpace_re_lt _).inter
      (convex_iInter fun i => convex_iInter fun _ => convex_halfSpace_re_gt _)
  have ne : C.Nonempty := by
    refine ⟨((1 / 2 - (j.1 : ℝ) : ℝ) : ℂ), fun i hi => ?_, fun i hi => ?_⟩
    · have : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast hi
      rw [ofReal_re]; linarith
    · have : (j.1 : ℝ) ≤ i.1 := by exact_mod_cast hi
      rw [ofReal_re]; linarith
  have : (Subtype.val : Pl k → ℂ) '' strip k j = C := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hz
      exact ⟨⟨z, fun i e => strip_im hz.1 hz.2 i (eq_point e).1⟩, hz, rfl⟩
  have h := (⟨rfl⟩ : IsInducing (Subtype.val : Pl k → ℂ)).isPathConnected_iff
    (F := strip k j)
  rw [h, this]
  exact cC.isPathConnected ne

lemma strips : Strips (cut k 1) (cut k (-1)) (strip k) where
  oU := cut_open _
  oV := cut_open _
  cover z := by
    by_contra h
    simp only [cut, mem_ofPred_eq, not_or, not_forall] at h
    obtain ⟨⟨i, e, h1⟩, ⟨i', -, h2⟩⟩ := h
    exact z.2 i (Complex.ext (by simpa using e) (by simp; linarith))
  sU := cut_simply (by norm_num)
  sV := cut_simply (by norm_num)
  oS j := by
    have : strip k j = (⋂ i : Fin k, ⋂ _ : i.1 < j.1, {z : Pl k | z.1.re < -(i : ℝ)}) ∩
        ⋂ i : Fin k, ⋂ _ : j.1 ≤ i.1, {z : Pl k | -(i : ℝ) < z.1.re} := by ext z; simp [strip]
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (by fun_prop) (by fun_prop))
  pS := strip_path
  sub j z hz := ⟨fun i e => absurd e (strip_im hz.1 hz.2 i), fun i e => absurd e (strip_im hz.1 hz.2 i)⟩
  inter z h1 h2 := by
    classical
    have ne (i : Fin k) : z.1.re ≠ -(i : ℝ) := fun e => by
      have := h1 i e; have := h2 i e; linarith
    have ex : ∃ j, j ≤ k ∧ ∀ i : Fin k, j ≤ i.1 → -(i : ℝ) < z.1.re :=
      ⟨k, le_rfl, fun i hi => absurd i.2 (by omega)⟩
    obtain ⟨m1, m2⟩ := Nat.find_spec ex
    refine ⟨⟨Nat.find ex, by omega⟩, fun i hi => ?_, m2⟩
    have hi : i.1 < Nat.find ex := hi
    have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    rw [not_and] at this
    have := this (by omega)
    simp only [not_forall, not_lt] at this
    obtain ⟨i', hi', le⟩ := this
    refine lt_of_le_of_ne (le.trans ?_) (ne i)
    have : (i.1 : ℝ) ≤ i'.1 := by exact_mod_cast (by omega)
    linarith
  disj a b z ha hb := by
    have key {a b : Fin (k + 1)} (ha : z ∈ strip k a) (hb : z ∈ strip k b) : ¬ a.1 < b.1 := fun h => by
      have h1 := ha.2 ⟨a.1, by omega⟩ le_rfl
      have h2 := hb.1 ⟨a.1, by omega⟩ h
      exact lt_asymm h1 h2
    exact Fin.ext (by have := key ha hb; have := key hb ha; omega)

end
end Arche.Lessons.RiemannSurfaces.MonodromyPlane
