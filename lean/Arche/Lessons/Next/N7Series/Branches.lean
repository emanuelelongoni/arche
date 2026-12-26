import Arche.Lessons.Partitions.Lagrange
import Arche.Lessons.Counting.Dividers

/-!
The equation `f = X + f^r` and the trees in which every branching has `r` branches
(`comb.series.many-branches.proof`). Below `r = q + 1` with `q ≥ 1`.
-/

namespace Arche.Lessons.Next.N7Series.Branches
open PowerSeries Finset Partitions.Lagrange

/-! ### Step 1: Lagrange's form -/

/-- `φ = 1/(1 - X^q)`. -/
noncomputable def φ (q : ℕ) : ℚ⟦X⟧ := (1 - X ^ q)⁻¹

lemma φ_mul {q : ℕ} (hq : 0 < q) : φ q * (1 - X ^ q) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [hq.ne'])

lemma φ_unit {q : ℕ} (hq : 0 < q) : IsUnit (constantCoeff (φ q)) := by
  have := congrArg constantCoeff (φ_mul hq)
  rw [map_mul, map_one] at this
  exact .of_mul_eq_one _ this

/-- For a series with constant coefficient `0` the equation `f = X + f^{q+1}` says that
`f (1 - f^q) = X`, that is, `f = X φ(f)`. -/
lemma form {q : ℕ} (hq : 0 < q) (f : ℚ⟦X⟧) :
    (constantCoeff f = 0 ∧ f = X + f ^ (q + 1)) ↔ Sol (φ q) f := by
  refine and_congr_right fun h₀ => ?_
  have hs := HasSubst.of_constantCoeff_zero' h₀
  have inv : (φ q).subst f * (1 - f ^ q) = 1 := by
    have := congrArg (PowerSeries.subst f) (φ_mul hq)
    rwa [← coe_substAlgHom hs, map_mul, map_sub, map_pow, map_one, substAlgHom_X, coe_substAlgHom] at this
  constructor
  · intro h
    have e : f * (1 - f ^ q) = X := by linear_combination h
    linear_combination (φ q).subst f * e - f * inv
  · intro h
    linear_combination (1 - f ^ q) * h + X * inv

/-! ### Step 2: the coefficients -/

/-- `φ = 1 + X^q + X^{2q} + ⋯`. -/
lemma coeff_φ {q : ℕ} (hq : 0 < q) (n : ℕ) : coeff n (φ q) = if q ∣ n then 1 else 0 := by
  have : φ q = mk fun n => if q ∣ n then 1 else 0 := by
    symm
    rw [φ, PowerSeries.eq_inv_iff_mul_eq_one (by simp [hq.ne'])]
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
    by_cases h : q ≤ n
    · rw [ite_eq_left h, coeff_mk, ite_eq_right (by omega : n ≠ 0)]
      simp only [Nat.dvd_sub_iff_left h dvd_rfl, sub_self]
    · rw [ite_eq_right h, sub_zero]
      refine if_congr ⟨fun k => ?_, fun k => k ▸ dvd_zero q⟩ rfl rfl
      by_contra hn
      exact h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) k)
  rw [this, coeff_mk]

/-- The coefficients of a product of `n` series. -/
lemma coeff_prod_fin (n N : ℕ) (f : Fin n → ℚ⟦X⟧) : coeff N (∏ i, f i) =
    ∑ l ∈ piAntidiag (univ : Finset (Fin n)) N, ∏ i, coeff (l i) (f i) := by
  rw [coeff_prod]
  refine sum_bij' (fun l _ => ⇑l) (fun l _ => Finsupp.equivFunOnFinite.symm l) ?_ ?_ ?_ ?_ ?_
  · exact fun l hl => mem_piAntidiag.mpr ⟨(mem_finsuppAntidiag.mp hl).1, fun _ _ => mem_univ _⟩
  · exact fun l hl => mem_finsuppAntidiag.mpr ⟨(mem_piAntidiag.mp hl).1, subset_univ _⟩
  · exact fun l _ => Finsupp.ext fun _ => rfl
  · exact fun l _ => rfl
  · exact fun l _ => rfl

/-- The coefficient of `X^N` in `φ^n` counts the ordered sums of `n` multiples of `q` with the
value `N`. -/
lemma coeff_pow_φ {q : ℕ} (hq : 0 < q) (n N : ℕ) :
    coeff N (φ q ^ n) = #{l ∈ piAntidiag (univ : Finset (Fin n)) N | ∀ i, q ∣ l i} := by
  have : φ q ^ n = ∏ _i : Fin n, φ q := by simp
  rw [this, coeff_prod_fin, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  simp_rw [coeff_φ hq]
  by_cases h : ∀ i, q ∣ l i
  · rw [ite_eq_left h, Nat.cast_one]
    exact prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h, Nat.cast_zero]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- There is none unless `q` divides `N`, and for `N = q m` they are the ordered sums of `n` numbers
with the value `m`, which stars and bars count. -/
lemma coeff_pow_mul {q : ℕ} (hq : 0 < q) (n m : ℕ) (hn : 0 < n) :
    coeff (q * m) (φ q ^ n) = (n + m - 1).choose m := by
  rw [coeff_pow_φ hq]
  have e : Counting.Dividers.weak m n ≃
      ↥{l ∈ piAntidiag (univ : Finset (Fin n)) (q * m) | ∀ i, q ∣ l i} :=
    Equiv.ofBijective (fun l => ⟨fun i => q * l.1.get (i.cast l.2.1.symm), by
      refine mem_filter.mpr ⟨mem_piAntidiag.mpr ⟨?_, fun _ _ => mem_univ _⟩, fun i => dvd_mul_right _ _⟩
      rw [← Finset.mul_sum]
      obtain ⟨l, rfl, rfl⟩ := l
      exact congrArg _ (List.sum_ofFn.symm.trans (congrArg List.sum (List.ofFn_get l)))⟩) <| by
    constructor
    · rintro ⟨l, rfl, hl⟩ ⟨k, hk, hk'⟩ h
      refine Subtype.ext (List.ext_get hk.symm fun i h₁ h₂ => ?_)
      exact Nat.eq_of_mul_eq_mul_left hq (congrFun (congrArg Subtype.val h) ⟨i, h₁⟩)
    · rintro ⟨l, hl⟩
      obtain ⟨hl, dv⟩ := mem_filter.mp hl
      choose k hk using dv
      have hs := (mem_piAntidiag.mp hl).1
      refine ⟨⟨List.ofFn k, List.length_ofFn, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
      · rw [List.sum_ofFn]
        refine Nat.eq_of_mul_eq_mul_left hq ?_
        rw [Finset.mul_sum, ← hs]
        exact sum_congr rfl fun i _ => (hk i).symm
      · change q * (List.ofFn k).get _ = l i
        rw [hk i]; simp
  have h := (Counting.Dividers.dividers m n hn).2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  rw [h, add_comm m n, ← Nat.choose_symm (by omega : m ≤ n + m - 1)]
  congr 2
  omega

lemma coeff_pow_zero {q : ℕ} (hq : 0 < q) (n N : ℕ) (h : ¬ q ∣ N) : coeff N (φ q ^ n) = 0 := by
  rw [coeff_pow_φ hq, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro l hl dv
  exact h ((mem_piAntidiag.mp hl).1 ▸ dvd_sum fun i _ => dv i)

/-- The coefficients of a solution, by Lagrange inversion with the exponent `1`. -/
lemma coeffs {q : ℕ} (hq : 0 < q) {f : ℚ⟦X⟧} (hf : Sol (φ q) f) :
    (∀ m, coeff (q * m + 1) f = 1 / ((q * m + 1 : ℕ) : ℚ) * ((q + 1) * m).choose m) ∧
    ∀ n, (∀ m, n ≠ q * m + 1) → coeff n f = 0 := by
  have h (n : ℕ) (hn : 1 ≤ n) : coeff n f = 1 / (n : ℚ) * coeff (n - 1) (φ q ^ n) := by
    simpa using (byResidues (φ q) (φ_unit hq)).2 f hf n 1 le_rfl hn
  constructor
  · intro m
    rw [h _ (by omega), Nat.add_sub_cancel, coeff_pow_mul hq _ _ (by omega)]
    congr 3
    rw [Nat.add_mul]; omega
  · intro n hn
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff_apply, hf.1]
    · rw [h _ (by omega), Nat.add_sub_cancel, coeff_pow_zero hq, mul_zero]
      rintro ⟨m, rfl⟩
      exact hn m rfl

/-! ### Step 3: the trees -/

/-- An `r`-tree is a single end or a list of `r` trees. -/
inductive Tree (r : ℕ) : Type
  | tip : Tree r
  | node (t : Fin r → Tree r) : Tree r

/-- The number of ends. -/
def Tree.ends {r : ℕ} : Tree r → ℕ
  | tip => 1
  | node t => ∑ i, (t i).ends

/-- The number `b_n` of the trees with `n` ends. -/
noncomputable def b (r n : ℕ) : ℕ := Nat.card {t : Tree r // t.ends = n}

variable {r : ℕ}

lemma ends_pos (hr : 2 ≤ r) (t : Tree r) : 0 < t.ends := by
  induction t with
  | tip => exact Nat.one_pos
  | node t ih => exact sum_pos (fun i _ => ih i) ⟨⟨0, by omega⟩, mem_univ _⟩

/-- A branch has fewer ends than the tree. -/
lemma branch_lt (hr : 2 ≤ r) (t : Fin r → Tree r) (i : Fin r) :
    (t i).ends < (Tree.node t).ends := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨j, hj⟩ := exists_ne i
  exact single_lt_sum (f := fun i => (t i).ends) hj (mem_univ i) (mem_univ j) (ends_pos hr _)
    fun _ _ _ => Nat.zero_le _

/-- A tree is an end or a list. -/
def cases (r n : ℕ) : {t : Tree r // t.ends = n} ≃
    {_u : Unit // 1 = n} ⊕ {t : Fin r → Tree r // ∑ i, (t i).ends = n} where
  toFun
    | ⟨.tip, h⟩ => .inl ⟨(), h⟩
    | ⟨.node t, h⟩ => .inr ⟨t, h⟩
  invFun
    | .inl u => ⟨.tip, u.2⟩
    | .inr t => ⟨.node t.1, t.2⟩
  left_inv := by rintro ⟨_ | t, h⟩ <;> rfl
  right_inv := by rintro (u | t) <;> rfl

/-- There are finitely many trees with `n` ends. -/
lemma finite_trees (hr : 2 ≤ r) (n : ℕ) : Finite {t : Tree r // t.ends = n} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have : ∀ k : Fin n, Finite {t : Tree r // t.ends = k} := fun k => ih k k.2
    have : Finite {t : Fin r → Tree r // ∑ i, (t i).ends = n} :=
      .of_injective (β := Fin r → Σ k : Fin n, {t : Tree r // t.ends = k})
        (fun t i => ⟨⟨(t.1 i).ends, (branch_lt hr t.1 i).trans_eq t.2⟩, t.1 i, rfl⟩) fun t u h =>
          Subtype.ext (funext fun i => congrArg (fun z => z.2.1) (congrFun h i))
    exact .of_equiv _ (cases r n).symm

lemma same_trees {r n : ℕ} {s u : Σ l : ↥(piAntidiag (univ : Finset (Fin r)) n),
    ∀ i, {t : Tree r // t.ends = l.1 i}} (h : ∀ i, (s.2 i).1 = (u.2 i).1) : s = u := by
  obtain ⟨⟨l, hl⟩, t⟩ := s
  obtain ⟨⟨k, hk⟩, u⟩ := u
  obtain rfl : l = k := funext fun i => (t i).2.symm.trans ((congrArg Tree.ends (h i)).trans (u i).2)
  exact Sigma.ext rfl (heq_of_eq (funext fun i => Subtype.ext (h i)))

/-- A list of trees with `n` ends together: choose the numbers of ends, then the trees. -/
def lists (r n : ℕ) : {t : Fin r → Tree r // ∑ i, (t i).ends = n} ≃
    Σ l : ↥(piAntidiag (univ : Finset (Fin r)) n), ∀ i, {t : Tree r // t.ends = l.1 i} where
  toFun t := ⟨⟨fun i => (t.1 i).ends, mem_piAntidiag.mpr ⟨t.2, fun _ _ => mem_univ _⟩⟩,
    fun i => ⟨t.1 i, rfl⟩⟩
  invFun s := ⟨fun i => (s.2 i).1, by
    exact (sum_congr rfl fun i _ => (s.2 i).2).trans (mem_piAntidiag.mp s.1.2).1⟩
  left_inv _ := rfl
  right_inv _ := same_trees fun _ => rfl

/-- The series of the `b_n`. -/
noncomputable def B (r : ℕ) : ℚ⟦X⟧ := mk fun n => (b r n : ℚ)

/-- A single end contributes `X`, and the lists contribute the power. -/
lemma equation (hr : 2 ≤ r) : constantCoeff (B r) = 0 ∧ B r = X + B r ^ r := by
  have fin := finite_trees hr
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, B, coeff_mk, Nat.cast_eq_zero]
    have : IsEmpty {t : Tree r // t.ends = 0} := ⟨fun t => (ends_pos hr t.1).ne' t.2⟩
    exact Nat.card_of_isEmpty
  · ext n
    have : Finite {t : Fin r → Tree r // ∑ i, (t i).ends = n} :=
      .of_injective _ ((cases r n).symm.injective.comp Sum.inr_injective)
    have p : B r ^ r = ∏ _i : Fin r, B r := by simp
    have e : coeff n (B r ^ r) = Nat.card {t : Fin r → Tree r // ∑ i, (t i).ends = n} := by
      rw [p, coeff_prod_fin, Nat.card_congr (lists r n), Nat.card_sigma, Nat.cast_sum,
        ← sum_coe_sort]
      refine sum_congr rfl fun l _ => ?_
      rw [Nat.card_pi, Nat.cast_prod]
      exact prod_congr rfl fun i _ => by rw [B, coeff_mk, b]
    rw [map_add, e, B, coeff_mk, b, Nat.card_congr (cases r n), Nat.card_sum, Nat.cast_add]
    congr 1
    rw [coeff_X]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]

/-- **comb.series.many-branches.proof.** For `r ≥ 2` exactly one series `f` has the constant
coefficient `0` and satisfies `f = X + f^r`. Its coefficients are the given ones, and they count the
`r`-trees by their ends. The last part is the example `r = 5`, up to the exponent `20`. -/
theorem many_branches {r : ℕ} (hr : 2 ≤ r) :
    (∃! f : ℚ⟦X⟧, constantCoeff f = 0 ∧ f = X + f ^ r) ∧
    ∀ f : ℚ⟦X⟧, constantCoeff f = 0 ∧ f = X + f ^ r →
      (∀ m : ℕ, coeff ((r - 1) * m + 1) f =
        1 / (((r - 1) * m + 1 : ℕ) : ℚ) * ((r * m).choose m : ℚ)) ∧
      (∀ n : ℕ, (∀ m, n ≠ (r - 1) * m + 1) → coeff n f = 0) ∧
      (∀ n : ℕ, Finite {t : Tree r // t.ends = n} ∧
        coeff n f = Nat.card {t : Tree r // t.ends = n}) ∧
      (r = 5 → (List.range 21).map (fun n => coeff n f) =
        [0, 1, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 0, 35, 0, 0, 0, 285, 0, 0, 0]) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hq : 0 < q := by omega
  have uniq : ∃! f : ℚ⟦X⟧, constantCoeff f = 0 ∧ f = X + f ^ (q + 1) := by
    simp_rw [form hq]
    exact (byResidues (φ q) (φ_unit hq)).1
  refine ⟨uniq, fun f hf => ?_⟩
  have c := coeffs hq ((form hq f).mp hf)
  refine ⟨c.1, c.2, fun n => ⟨finite_trees hr n, ?_⟩, fun h => ?_⟩
  · rw [uniq.unique hf (equation hr), B, coeff_mk, b]
  · obtain rfl : q = 4 := by omega
    have z (n : ℕ) (hn : n % 4 ≠ 1) : coeff n f = 0 := c.2 n fun m => by omega
    have v (m : ℕ) := c.1 m
    have v₀ := v 0; have v₁ := v 1; have v₂ := v 2; have v₃ := v 3; have v₄ := v 4
    norm_num [Nat.choose] at v₀ v₁ v₂ v₃ v₄
    simp only [List.range_succ_eq_map, List.range_zero, List.map]
    simp [z, v₀, v₁, v₂, v₃, v₄]

end Arche.Lessons.Next.N7Series.Branches
