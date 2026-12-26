import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Extra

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
    have eq : extend W v = W := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr h)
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
  map_smul' a x := by ext i; simp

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
    ← sq, Real.sq_sqrt]
  split <;> norm_num

def gain (y : V) := (y ⬝ᵥ column)^2 / 25

lemma ort {q : V} (h : q ∈ old) : column ⬝ᵥ q = 0 := by
  rw [column, add_dotProduct, single_dotProduct, single_dotProduct, (vanish h).1,
    (vanish h).2]
  ring

lemma fits (y : V) : ∃ r, rss old y r ∧ rss (extend old column) y (r - gain y) := by
  let p := embed (fun i => y ⟨i.val, by omega⟩)
  have hp : p ∈ old := ⟨_, rfl⟩
  have ho (q : V) (hq : q ∈ old) : (y-p) ⬝ᵥ q = 0 := by
    obtain ⟨x,rfl⟩ := hq
    apply Finset.sum_eq_zero
    intro i _
    simp [p, embed]
    split <;> simp_all
  let c := y ⬝ᵥ column / 25
  have hnew : p + c • column ∈ extend old column := Submodule.mem_sup.mpr
    ⟨p,hp,c • column,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩
  have hz : (y-p) ⬝ᵥ column = y ⬝ᵥ column := by
    rw [sub_dotProduct, dotProduct_comm p, ort hp, sub_zero]
  refine ⟨_, fit hp ho, ?_⟩
  have identity : (y-(p+c • column)) ⬝ᵥ (y-(p+c • column)) =
      (y-p) ⬝ᵥ (y-p) - gain y := by
    rw [← sub_sub, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
      dotProduct_sub column, dotProduct_smul, dotProduct_comm column (y-p), length, hz]
    simp only [smul_eq_mul, gain, c]
    ring
  rw [← identity]
  apply fit hnew
  intro q hq
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [← sub_sub, sub_dotProduct, dotProduct_add, ho a ha, dotProduct_smul, hz,
    smul_dotProduct, dotProduct_add, ort ha, dotProduct_smul, length]
  simp only [smul_eq_mul,c]
  ring

lemma expected : mean (fun o => gain (noise o)) = 5/2 := by
  unfold mean
  rw [Fintype.sum_prod_type]
  have t (i : I) : (∑ b : Bool, gain (noise (i,b))) = 4 * (column i * column i) := by
    simp [gain, noise, single_dotProduct]
    nlinarith [congrArg (fun a : ℝ => a * (column i)^2)
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50))]
  simp_rw [t]
  rw [← Finset.mul_sum]
  change 4 * (column ⬝ᵥ column) / _ = _
  rw [length]
  norm_num [Ω, I]

lemma sample : rss old (noise (5,true)) 50 ∧ rss (extend old column) (noise (5,true)) 48 := by
  let y := noise (5,true)
  have h : rss old y 50 := by
    have aux := fit old.zero_mem (y := y) (fun q hq => by
      rw [sub_zero]
      simp [y, noise, single_dotProduct, (vanish hq).1])
    simpa [y, noise, single_dotProduct, ← sq, Real.sq_sqrt] using aux
  obtain ⟨r, h1, h2⟩ := fits y
  obtain ⟨a,ha,ea⟩ := h.1
  obtain ⟨b,hb,eb⟩ := h1.1
  have er : r = 50 := by linarith [h.2 b hb, h1.2 a ha]
  have g : gain y = 2 := by
    norm_num [gain, y, noise, single_dotProduct, column, Pi.single_apply]
  rw [er, g] at h2
  exact ⟨h, by norm_num at h2; exact h2⟩

/-- All 40 signed coordinate outcomes have equal positive probability.
The signal is zero, hence belongs to the old model. -/
theorem what_a_gain_shows :
    (∀ (W : Space) (v y : V) (r s : ℝ), rss W y r → rss (extend W v) y s → s ≤ r) ∧
    (∀ (W : Space) (v y : V), finrank ℝ W = 5 → rss W y 50 → rss (extend W v) y 48 →
      v ∉ W ∧ finrank ℝ (extend W v) = 6 ∧ 20 - finrank ℝ (extend W v) = 14 ∧
        (50 : ℝ) - 48 < 48 / (20 - (finrank ℝ (extend W v) : ℝ))) ∧
    finrank ℝ old = 5 ∧ (0 : V) ∈ old ∧
    (∀ a : ℝ, a • column ∈ old → a = 0) ∧
    (∀ i, mean (fun o => noise o i) = 0) ∧
    (∀ i j, mean (fun o => noise o i * noise o j) = if i = j then 5/2 else 0) ∧
    (∀ o, ∃ r, rss old (noise o) r ∧ rss (extend old column) (noise o) (r - gain (noise o))) ∧
    mean (fun o => gain (noise o)) = 5/2 ∧
    Fintype.card Ω = 40 ∧
    rss old (noise (5,true)) 50 ∧ rss (extend old column) (noise (5,true)) 48 := by
  refine ⟨fun _ _ _ _ _ => monotone, fun _ _ _ => observed, rank_old, old.zero_mem, ?_,
    centered, covariance, fun o => fits _, expected, by simp [Ω,I], sample⟩
  intro a ha
  have h := ort ha
  rw [dotProduct_smul, length, smul_eq_mul] at h
  linarith

end
end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Gain
