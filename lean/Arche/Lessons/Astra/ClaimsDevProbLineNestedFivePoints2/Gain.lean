import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Gain

open Module Real
noncomputable section

abbrev I := Fin 20
abbrev V := I → ℝ
abbrev Space := Submodule ℝ V

def extend (W : Space) (v : V) := W ⊔ Submodule.span ℝ {v}

def rss (W : Space) (y : V) (r : ℝ) :=
  (∃ p ∈ W, (y-p) ⬝ᵥ (y-p) = r) ∧ ∀ q ∈ W, r ≤ (y-q) ⬝ᵥ (y-q)

lemma monotone {W : Space} {y v : V} {r s : ℝ}
    (a : rss W y r) (b : rss (extend W v) y s) : s ≤ r := by
  obtain ⟨p, hp, eq⟩ := a.1
  exact (b.2 p (show p ∈ extend W v from Submodule.mem_sup_left hp)).trans_eq eq

lemma observed {W : Space} {y v : V} (dim : finrank ℝ W = 5)
    (a : rss W y 50) (b : rss (extend W v) y 48) :
    v ∉ W ∧ finrank ℝ (extend W v) = 6 ∧ 20 - finrank ℝ (extend W v) = 14 ∧
      (50 : ℝ) - 48 < 48 / (20 - (finrank ℝ (extend W v) : ℝ)) := by
  have hv : v ∉ W := by
    intro h
    have eq : extend W v = W := sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem.mpr h)
    rw [eq] at b
    obtain ⟨p,hp,e⟩ := b.1
    linarith [a.2 p hp]
  have d : finrank ℝ (extend W v) = 6 := by
    rw [extend, Submodule.finrank_sup_span_singleton hv, dim]
  exact ⟨hv, d, by rw [d], by rw [d]; norm_num⟩

lemma fit {W : Space} {y p : V} (hp : p ∈ W) (ort : ∀ q ∈ W, (y-p) ⬝ᵥ q = 0) :
    rss W y ((y-p) ⬝ᵥ (y-p)) := by
  refine ⟨⟨p,hp,rfl⟩, ?_⟩
  intro q hq
  have hn : 0 ≤ (p-q) ⬝ᵥ (p-q) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hz := ort (p-q) (W.sub_mem hp hq)
  rw [show y-q = (y-p)+(p-q) by abel, add_dotProduct, dotProduct_add,
    dotProduct_add, hz, dotProduct_comm (p-q) (y-p), hz]
  linarith

def embed : (Fin 5 → ℝ) →ₗ[ℝ] V where
  toFun x i := if h : i.val < 5 then x ⟨i.val,h⟩ else 0
  map_add' x y := by ext i; simp; split <;> simp
  map_smul' a x := by ext i; simp; split <;> simp

def old := LinearMap.range embed

lemma rank_old : finrank ℝ old = 5 := by
  have hi : Function.Injective embed := by
    intro x y h
    funext i
    simpa [embed, i.isLt] using congrFun h (⟨i.val, by omega⟩ : I)
  rw [old, LinearMap.finrank_range_of_inj hi]
  simp

def column : V := Pi.single 5 1 + Pi.single 6 (sqrt 24)

lemma vanish {q : V} (hq : q ∈ old) : q 5 = 0 ∧ q 6 = 0 := by
  obtain ⟨x,rfl⟩ := hq
  norm_num [embed]

lemma length : column ⬝ᵥ column = 25 := by
  unfold column
  rw [add_dotProduct, single_dotProduct, single_dotProduct]
  norm_num [Pi.single_apply, ← sq, Real.sq_sqrt]

abbrev Ω := I × Bool
def noise (o : Ω) : V := Pi.single o.1 (if o.2 then sqrt 50 else -sqrt 50)
def mean (f : Ω → ℝ) := (∑ o, f o) / Fintype.card Ω

lemma centered (i : I) : mean (fun o => noise o i) = 0 := by
  simp [mean, noise, Fintype.sum_prod_type, Pi.single_apply]

lemma covariance (i j : I) :
    mean (fun o => noise o i * noise o j) = if i = j then 5/2 else 0 := by
  simp [mean, noise, Fintype.sum_prod_type, Pi.single_apply, ite_mul, mul_ite,
    ← sq, Real.sq_sqrt, Finset.sum_add_distrib]
  split <;> norm_num
