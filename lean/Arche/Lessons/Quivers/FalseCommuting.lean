import Arche.Lessons.Quivers.FourLines

/-! Commuting families on a grid: four lines at four points of a staircase refute the claim that
for each `m` there are only finitely many indecomposable families. -/

namespace Arche.Lessons.Quivers.FalseCommuting

open Rep FourLines

universe u
variable {K : Type u} [Field K]

/-- The grid with the vertices `(a, b)`, `0 ≤ a, b ≤ m`, and the arrows `(a, b) → (a + 1, b)` and
`(a, b) → (a, b + 1)`. -/
@[reducible] def grid (m : ℕ) :
    Quiv (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin (m + 1) ⊕ Fin (m + 1) × Fin m) where
  src := Sum.elim (fun p => (p.1.castSucc, p.2)) fun p => (p.1, p.2.castSucc)
  tgt := Sum.elim (fun p => (p.1.succ, p.2)) fun p => (p.1, p.2.succ)

/-- All squares commute. -/
def Commutes {m : ℕ} (V : Rep K (grid m)) : Prop :=
  ∀ (a b : Fin m) (x : V.obj (a.castSucc, b.castSucc)),
    V.map (.inr (a.succ, b)) (V.map (.inl (a, b.castSucc)) x) =
      V.map (.inl (a, b.succ)) (V.map (.inr (a.castSucc, b)) x)

/-- The claim `ring.quivers.false-commuting` for the field `K`: for each `m ≥ 1` there are, up to
isomorphism, only finitely many indecomposable commuting families. -/
def Claim (K : Type u) [Field K] : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ (n : ℕ) (F : Fin n → Rep K (grid m)),
    ∀ V : Rep K (grid m), Commutes V → V.Indec → ∃ k, V.Iso (F k)

/-- The four points of the staircase: `(0, 3), (1, 2), (2, 1), (3, 0)`. -/
def pt (i : Fin 4) : Fin 4 × Fin 4 := (i, i.rev)

/-- The sum of the lines `L i` with `pt i ≤ (a, b)` in both coordinates. -/
def space (l : K) (p : Fin 4 × Fin 4) : Submodule K (K × K) :=
  ⨆ (i : Fin 4) (_ : pt i ≤ p), K ∙ gen l i

lemma space_mono (l : K) {p q : Fin 4 × Fin 4} (h : p ≤ q) : space l p ≤ space l q :=
  iSup₂_le fun i hi => le_iSup₂_of_le i (hi.trans h) le_rfl

lemma src_le_tgt (a) : (grid 3).src a ≤ (grid 3).tgt a := by
  rcases a with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨Fin.castSucc_lt_succ.le, le_rfl⟩
  · exact ⟨le_rfl, Fin.castSucc_lt_succ.le⟩

/-- The family `V(l)`. -/
def V (l : K) : Rep K (grid 3) := ofSub (space l) fun a => space_mono l (src_le_tgt a)

lemma commutes (l : K) : Commutes (V l) := fun _ _ _ => rfl

/-- None of the four points is `≤` another one. -/
lemma pt_le {i j : Fin 4} : pt i ≤ pt j ↔ i = j := by revert i j; decide

/-- At the four points one finds the four lines. -/
lemma space_pt (l : K) (i : Fin 4) : space l (pt i) = K ∙ gen l i := by
  simp only [space, pt_le]
  exact iSup_iSup_eq_left

/-- At the last point one finds the whole plane. -/
lemma space_last (l : K) : space l (3, 3) = ⊤ := by
  have h (i : Fin 4) : gen l i ∈ space l (3, 3) := by
    have : pt i ≤ (3, 3) := by revert i; decide
    exact (space_mono l this) (space_pt l i ▸ Submodule.mem_span_singleton_self _)
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have e : ((x, y) : K × K) = x • gen l 0 + y • gen l 1 := by simp [gen]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h 0)) (Submodule.smul_mem _ _ (h 1))

/-- Every point of the grid is joined to `(3, 3)` by a path. -/
lemma reach (P : Fin 4 × Fin 4 → Prop) (h0 : P (3, 3))
    (h : ∀ a, P ((grid 3).tgt a) → P ((grid 3).src a)) : ∀ i, P i := by
  have h1 (b : Fin 4) : P (3, b) := by
    induction b using Fin.reverseInduction with
    | last => exact h0
    | cast b ih => exact h (.inr (3, b)) ih
  rintro ⟨a, b⟩
  induction a using Fin.reverseInduction with
  | last => exact h1 b
  | cast a ih => exact h (.inl (a, b)) ih

/-- An isomorphism is a linear bijection of the plane that preserves the numbering of the lines. -/
theorem eq_of_iso {l m : K} (h : (V l).Iso (V m)) : l = m := by
  obtain ⟨g, hg⟩ := ofSub_iso (3, 3) reach (space_last l) (space_last m) h
  exact eq_of_lines g fun a => space_pt m a ▸ hg (pt a) _
    (space_pt l a ▸ Submodule.mem_span_singleton_self _)

/-- A decomposition is one of the plane in which each line lies in one of the summands. -/
theorem indec (l : K) : (V l).Indec := by
  refine indec_of_sub ?_ fun T U hT hU h => ?_
  · intro z
    have h1 : (1, 0) ∈ space l (3, 3) := by rw [space_last]; trivial
    have : (⟨(1, 0), h1⟩ : space l (3, 3)) = ⟨0, Submodule.zero_mem _⟩ := (z (3, 3)).elim _ _
    exact one_ne_zero (congrArg (fun x : space l (3, 3) => x.1.1) this)
  · obtain ⟨X, Y, hc, hl, hX, hY⟩ := ofSub_compl (3, 3) reach (space_last l) T U hT hU h
    exact (trivial_of_lines l hc fun a => hl (pt a) _ (space_pt l a)).imp hX hY

/-- For `l ≠ 0, 1` any two of the four lines span the plane. -/
lemma two_lines {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) {i j : Fin 4} (hij : i ≠ j) :
    K ∙ gen l i ⊔ K ∙ gen l j = ⊤ := by
  -- the determinant of the two generators
  have hd : (gen l i).1 * (gen l j).2 - (gen l i).2 * (gen l j).1 ≠ 0 := by
    have h2 : l - 1 ≠ 0 := sub_ne_zero.2 h1
    have h3 : 1 - l ≠ 0 := sub_ne_zero.2 h1.symm
    fin_cases i <;> fin_cases j <;> simp_all [gen]
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  rw [Submodule.mem_sup]
  generalize gen l i = v at *
  generalize gen l j = w at *
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  simp only at hd
  refine ⟨((x * d - y * c) / (a * d - b * c)) • (a, b), Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self _), ((a * y - b * x) / (a * d - b * c)) • (c, d),
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  ext <;> simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd] <;> ring

/-- The dimension of the space at `p` depends only on the number of the points `pt i ≤ p`. -/
lemma finrank_space {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) (p : Fin 4 × Fin 4) :
    Module.finrank K (space l p) = min 2 (Finset.univ.filter fun i => pt i ≤ p).card := by
  rcases Nat.lt_trichotomy (Finset.univ.filter fun i => pt i ≤ p).card 1 with h | h | h
  · have h2 : (Finset.univ.filter fun i => pt i ≤ p) = ∅ := Finset.card_eq_zero.1 (by omega)
    have : space l p = ⊥ := by
      refine iSup₂_eq_bot.2 fun i hi => ?_
      have := Finset.filter_eq_empty_iff.1 h2 (Finset.mem_univ i)
      exact absurd hi this
    rw [this, h2]; simp
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    have hi' (j : Fin 4) : pt j ≤ p ↔ j = i := by
      have := Finset.ext_iff.1 hi j
      simpa using this
    have : space l p = K ∙ gen l i := by
      simp only [space, hi']
      exact iSup_iSup_eq_left
    rw [this, h, finrank_span_singleton]
    · rfl
    · fin_cases i <;> simp [gen]
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
    have : space l p = ⊤ := by
      rw [eq_top_iff, ← two_lines h0 h1 hij]
      exact sup_le (le_iSup₂_of_le i (by simpa using hi) le_rfl)
        (le_iSup₂_of_le j (by simpa using hj) le_rfl)
    rw [this, finrank_top, Module.finrank_prod, Module.finrank_self]
    omega

/-- Certifies `ring.quivers.false-commuting.witness`: over an infinite field the families `V(l)`
on the grid with `m = 3` commute, have the four lines at the four points and the plane at
`(3, 3)`, and are indecomposable and pairwise not isomorphic. So the claim is false. For
`l ≠ 0, 1` the rank of the map from `p` to `q` does not depend on `l`. -/
theorem commuting_false [Infinite K] :
    (∀ l : K, Commutes (V l) ∧ (∀ i, space l (pt i) = K ∙ gen l i) ∧ space l (3, 3) = ⊤ ∧
      (V l).Indec) ∧
    (∀ l m : K, (V l).Iso (V m) → l = m) ∧
    (¬ ∃ (n : ℕ) (F : Fin n → Rep K (grid 3)),
      ∀ V : Rep K (grid 3), Commutes V → V.Indec → ∃ k, V.Iso (F k)) ∧
    ¬ Claim K ∧
    ∀ l m : K, l ≠ 0 → l ≠ 1 → m ≠ 0 → m ≠ 1 → ∀ (p q : Fin 4 × Fin 4) (h : p ≤ q),
      Module.finrank K (LinearMap.range (Submodule.inclusion (space_mono l h))) =
        Module.finrank K (LinearMap.range (Submodule.inclusion (space_mono m h))) := by
  have key : ¬ ∃ (n : ℕ) (F : Fin n → Rep K (grid 3)),
      ∀ V : Rep K (grid 3), Commutes V → V.Indec → ∃ k, V.Iso (F k) := by
    rintro ⟨n, F, hF⟩
    choose k hk using fun l : K => hF (V l) (commutes l) (indec l)
    -- two different members of the family have the same type
    obtain ⟨l, m, hlm, e⟩ := Finite.exists_ne_map_eq_of_infinite k
    exact hlm (eq_of_iso ((hk l).trans (e ▸ (hk m).symm)))
  refine ⟨fun l => ⟨commutes l, space_pt l, space_last l, indec l⟩, fun _ _ => eq_of_iso, key,
    fun h => key (h 3 (by norm_num)), ?_⟩
  intro l m l0 l1 m0 m1 p q h
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _),
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _),
    finrank_space l0 l1, finrank_space m0 m1]

end Arche.Lessons.Quivers.FalseCommuting
