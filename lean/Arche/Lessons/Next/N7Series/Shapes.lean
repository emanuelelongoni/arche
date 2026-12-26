import Arche.Lessons.Species.ParentMaps
import Arche.Lessons.Species.Virtual
import Arche.Lessons.Partitions.ExpLog
import Arche.Lessons.Next.N7Series.Branches

/-!
Two sums over shapes: the structures of a species, weighted by their symmetries
(`comb.series.weighted-shapes.proof`), and the collections of shapes (`comb.series.multisets.proof`).
-/

namespace Arche.Lessons.Next.N7Series.Shapes
open Species.Shared Species.Shared.Joyal Finset

/-! ### Dividing by `n!` -/

section weighted
open Species.Virtual Species.ParentMaps
variable (F : Joyal) (n : ℕ)

/-- `a` and `b` have the same shape: a permutation of the names carries `a` to `b`. -/
def SameShape {F : Joyal} {n : ℕ} (a b : F.Str (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), F.map σ a = b

/-- The number of symmetries of `a`. -/
noncomputable def symmetries {F : Joyal} {n : ℕ} (a : F.Str (Fin n)) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // F.map σ a = a}

/-- Having the same shape is an equivalence relation. -/
def shape : Setoid (F.Str (Fin n)) where
  r := SameShape
  iseqv := ⟨fun a => ⟨Equiv.refl _, F.map_id a⟩,
    fun ⟨σ, h⟩ => ⟨σ.symm, by rw [← h, F.map_symm_map]⟩,
    fun ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, by rw [F.map_comp, h, k]⟩⟩

variable {F n}

/-- Step 1. The shape of `a` is its orbit, and the symmetries of `a` form the stabiliser. -/
lemma card_shape (a : F.Str (Fin n)) :
    Nat.card {b // SameShape a b} * symmetries a = n.factorial := by
  classical
  have := Fintype.ofFinite (MulAction.orbit (Equiv.Perm (Fin n)) a)
  have := Fintype.ofFinite (MulAction.stabilizer (Equiv.Perm (Fin n)) a)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) a
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [← h, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rfl

lemma symmetries_pos (a : F.Str (Fin n)) : 0 < symmetries a :=
  Nat.pos_of_mul_pos_left (card_shape a ▸ n.factorial_pos)

/-- Step 1, last sentence: the number is the same for all structures of one shape. -/
lemma symmetries_eq {a b : F.Str (Fin n)} (h : SameShape a b) : symmetries a = symmetries b := by
  have e : Nat.card {c // SameShape a c} = Nat.card {c // SameShape b c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      ⟨(shape F n).trans ((shape F n).symm h), (shape F n).trans h⟩)
  have ha := card_shape a
  rw [e, ← card_shape b] at ha
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun z => ?_) ha
  have := card_shape b
  rw [z, zero_mul] at this
  exact n.factorial_ne_zero this.symm

/-- Step 2. Add the sizes of the shapes, and divide by `n!`. -/
lemma sum_shapes (rep : Quotient (shape F n) → F.Str (Fin n)) (h : ∀ q, Quotient.mk _ (rep q) = q) :
    (Nat.card (F.Str (Fin n)) : ℚ) / n.factorial = ∑ᶠ q, 1 / (symmetries (rep q) : ℚ) := by
  classical
  have := Fintype.ofFinite (Quotient (shape F n))
  have e : Nat.card (F.Str (Fin n)) = ∑ q, Nat.card {b // SameShape (rep q) b} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (shape F n))), Nat.card_sigma]
    refine sum_congr rfl fun q _ => Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)
    conv_lhs => rw [← h q]
    exact Quotient.eq.trans ⟨(shape F n).symm, (shape F n).symm⟩
  rw [finsum_eq_sum_of_fintype, e, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun q _ => ?_
  have hs : (symmetries (rep q) : ℚ) ≠ 0 := by exact_mod_cast (symmetries_pos _).ne'
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [div_eq_div_iff hf hs, one_mul]
  exact_mod_cast card_shape (rep q)

/-- The star with the centre `0`. -/
def star : trees.Str (Fin 4) := ⟨tree ![0, 0, 0, 0], isTree (o := 0) ⟨by
  intro P base step v; fin_cases v
  · exact base 0 rfl
  all_goals exact step _ (by decide) (base 0 rfl), by decide⟩⟩

/-- The path `0, 1, 2, 3`. -/
def path : trees.Str (Fin 4) := ⟨tree ![0, 0, 1, 2], isTree (o := 0) ⟨by
  intro P base step v
  have h₀ : P 0 := base 0 rfl
  have h₁ : P 1 := step 1 (by decide) h₀
  have h₂ : P 2 := step 2 (by decide) h₁
  have h₃ : P 3 := step 3 (by decide) h₂
  fin_cases v <;> assumption, by decide⟩⟩

lemma carries (f g : Fin 4 → Fin 4) (hf : (tree f).IsTree) (hg : (tree g).IsTree)
    (σ : Equiv.Perm (Fin 4)) : trees.map σ ⟨tree f, hf⟩ = ⟨tree g, hg⟩ ↔
      ∀ x y, (x ≠ y ∧ (f x = y ∨ f y = x)) ↔
        (σ x ≠ σ y ∧ (g (σ x) = σ y ∨ g (σ y) = σ x)) := by
  constructor
  · intro h x y
    have := congrArg (fun t : trees.Str (Fin 4) => t.1.Adj (σ x) (σ y)) h
    have := iff_of_eq this
    change (tree f).Adj (σ.symm (σ x)) (σ.symm (σ y)) ↔ _ at this
    rwa [σ.symm_apply_apply, σ.symm_apply_apply] at this
  · intro h
    refine Subtype.ext (SimpleGraph.ext (funext₂ fun x y => propext ?_))
    have := h (σ.symm x) (σ.symm y)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this

lemma symm_star : symmetries star = 6 := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun σ => carries _ _ star.2 star.2 σ)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma symm_path : symmetries path = 2 := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun σ => carries _ _ path.2 path.2 σ)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma count_trees : Nat.card (trees.Str (Fin 4)) = 16 := Graphs.Pitman.cayley (n := 2) rfl

/-- Every tree with four vertices is a star or a path: the two shapes have `4 + 12` members. -/
lemma star_or_path (t : trees.Str (Fin 4)) : SameShape star t ∨ SameShape path t := by
  classical
  have := Fintype.ofFinite (trees.Str (Fin 4))
  have hs := card_shape star
  have hp := card_shape path
  rw [symm_star] at hs
  rw [symm_path] at hp
  have ne : ∀ t, SameShape star t → ¬ SameShape path t := fun t h k => by
    have := (symmetries_eq h).trans (symmetries_eq k).symm
    rw [symm_star, symm_path] at this
    omega
  have d : Disjoint (univ.filter (SameShape star)) (univ.filter (SameShape path)) :=
    disjoint_filter.mpr fun t _ => ne t
  have c := count_trees
  have f : Nat.factorial 4 = 24 := rfl
  rw [Nat.card_eq_fintype_card] at c hs hp
  rw [Fintype.card_subtype, f] at hs hp
  replace hs : #(univ.filter (SameShape star)) * 6 = 24 := by convert hs
  replace hp : #(univ.filter (SameShape path)) * 2 = 24 := by convert hp
  have full : univ.filter (SameShape star) ∪ univ.filter (SameShape path) = univ :=
    eq_univ_of_card _ (by rw [card_union_of_disjoint d, c]; omega)
  have ht := mem_univ t
  rw [← full, mem_union, mem_filter, mem_filter] at ht
  exact ht.imp And.right And.right

/-- **comb.series.weighted-shapes.proof.** The number of symmetries depends only on the shape, and
`|F[n]| / n!` is the sum of `1 / symmetries`, for each choice `rep` of one structure in each shape.
Then the example: the trees with four vertices are stars and paths. -/
theorem weighted_shapes :
    (∀ (F : Joyal) (n : ℕ),
      (∀ a b : F.Str (Fin n), SameShape a b → symmetries a = symmetries b) ∧
      ∀ rep : Quotient (shape F n) → F.Str (Fin n), (∀ q, Quotient.mk _ (rep q) = q) →
        (Nat.card (F.Str (Fin n)) : ℚ) / n.factorial = ∑ᶠ q, 1 / (symmetries (rep q) : ℚ)) ∧
    (Nat.card (trees.Str (Fin 4)) = 16 ∧ symmetries star = 6 ∧ symmetries path = 2 ∧
      ¬ SameShape star path ∧ (∀ t : trees.Str (Fin 4), SameShape star t ∨ SameShape path t) ∧
      (16 / 24 : ℚ) = 1 / 6 + 1 / 2) := by
  refine ⟨fun F n => ⟨fun a b => symmetries_eq, sum_shapes⟩, count_trees, symm_star, symm_path,
    fun h => ?_, star_or_path, by norm_num⟩
  have := symmetries_eq h
  rw [symm_star, symm_path] at this
  omega

end weighted

/-! ### Collections of shapes -/

section collections
open PowerSeries Partitions.ExpLog

variable (g : ℕ → ℕ)

/-- The things: `g m` of them have the size `m`, for each `m ≥ 1`. The first entry is `m - 1`. -/
abbrev Thing : Type := Σ m : ℕ, Fin (g (m + 1))

variable {g}

/-- The size of a thing. -/
def size (t : Thing g) : ℕ := t.1 + 1

/-- The size of a collection, which takes the thing `t` with the multiplicity `c t`. -/
def total (c : Thing g →₀ ℕ) : ℕ := c.sum fun t j => j * size t

/-- The things whose size is `m + 1` for an `m` in `s`. -/
def things (s : Finset ℕ) : Finset (Thing g) := s.sigma fun _ => univ

open Classical in
/-- Step 1. A collection of size `n` chooses a multiplicity for each thing of size at most `n`: write
down the part of `n` that each thing contributes. -/
noncomputable def shares (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    {c : Thing g →₀ ℕ // total c = n} ≃
      ↥((finsuppAntidiag (things s : Finset (Thing g)) n).filter fun l => ∀ t, size t ∣ l t) :=
  Equiv.ofBijective (fun c => ⟨Finsupp.onFinset c.1.support (fun t => c.1 t * size t)
      (fun t h => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h)), by
    have hc : ∑ t ∈ c.1.support, c.1 t * size t = n := c.2
    have sub : c.1.support ⊆ things s := fun t ht => by
      refine mem_sigma.mpr ⟨hs (mem_range.mpr ?_), mem_univ _⟩
      have h₁ : c.1 t * size t ≤ n := (single_le_sum (f := fun t => c.1 t * size t)
        (fun _ _ => Nat.zero_le _) ht).trans hc.le
      have h₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
      have h₃ := Nat.le_mul_of_pos_left (size t) h₂
      unfold size at h₁ h₃
      omega
    refine mem_filter.mpr ⟨mem_finsuppAntidiag.mpr ⟨?_, ?_⟩, fun t => Dvd.intro_left _ rfl⟩
    · refine Eq.trans ?_ hc
      refine (sum_subset sub fun t _ ht => ?_).symm
      simp [Finsupp.notMem_support_iff.mp ht]
    · exact Finsupp.support_onFinset_subset.trans sub⟩) <| by
  constructor
  · intro c d h
    refine Subtype.ext (Finsupp.ext fun t => ?_)
    have := DFunLike.congr_fun (congrArg Subtype.val h) t
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t.1) this
  · rintro ⟨l, hl⟩
    obtain ⟨hl, dv⟩ := mem_filter.mp hl
    obtain ⟨sum, sup⟩ := mem_finsuppAntidiag.mp hl
    have e (t : Thing g) : l t / size t * size t = l t := Nat.div_mul_cancel (dv t)
    refine ⟨⟨Finsupp.onFinset (things s) (fun t => l t / size t) fun t h => sup
      (Finsupp.mem_support_iff.mpr fun z => h (by rw [z, Nat.zero_div])), ?_⟩, ?_⟩
    · refine (Finsupp.onFinset_sum (g := fun t j => j * size t) _ fun t => Nat.zero_mul _).trans ?_
      exact (sum_congr rfl fun t _ => e t).trans sum
    · exact Subtype.ext (Finsupp.ext e)

lemma finite_collections (n : ℕ) : Finite {c : Thing g →₀ ℕ // total c = n} :=
  .of_equiv _ (shares n (range n) subset_rfl).symm

/-- Step 1. The coefficient of `X^n` in the product over any finite set of sizes that contains
`1, …, n` is the number of collections of size `n`. -/
lemma product (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    coeff n (∏ m ∈ s, ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ g (m + 1)) =
      Nat.card {c : Thing g →₀ ℕ // total c = n} := by
  classical
  have h : ∏ m ∈ s, ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ g (m + 1) =
      ∏ t ∈ (things s : Finset (Thing g)), (1 - X ^ size t : ℚ⟦X⟧)⁻¹ := by
    rw [things, prod_sigma]
    exact prod_congr rfl fun m _ => by simp [size]
  rw [h, coeff_prod, Nat.card_congr (shares n s hs), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_filter, Nat.cast_sum]
  refine sum_congr rfl fun l hl => ?_
  have sup := (mem_finsuppAntidiag.mp hl).2
  have geo (t : Thing g) (j : ℕ) : coeff j (1 - X ^ size t : ℚ⟦X⟧)⁻¹ = if size t ∣ j then 1 else 0 := by
    exact Branches.coeff_φ (q := size t) (Nat.succ_pos _) j
  simp_rw [geo]
  rw [prod_ite_zero, prod_const_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ⟨fun k t => ?_, fun k t _ => k t⟩ rfl rfl
  by_cases ht : t ∈ (things s : Finset (Thing g))
  · exact k t ht
  · rw [Finsupp.notMem_support_iff.mp fun z => ht (sup z)]; exact dvd_zero _

/-- The series `∑ X^{dk}/k` over `k ≥ 1`. -/
noncomputable def lg (d : ℕ) : ℚ⟦X⟧ := mk fun n => ∑ k ∈ range n, if d * (k + 1) = n then 1 / ((k : ℚ) + 1) else 0

lemma lg_zero (d : ℕ) : constantCoeff (lg d) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, lg, coeff_mk, sum_range_zero]

/-- Step 2. `log 1/(1 - X^d) = ∑ X^{dk}/k`. -/
lemma log_geometric {d : ℕ} (hd : 0 < d) : L ((1 - X ^ d : ℚ⟦X⟧)⁻¹) = lg d := by
  have c : constantCoeff (1 - X ^ d : ℚ⟦X⟧) = 1 := by simp [hd.ne']
  have c' : constantCoeff ((1 - X ^ d : ℚ⟦X⟧)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, c, inv_one]
  have hs : HasSubst (-X ^ d : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp [hd.ne'])
  have one : L (1 : ℚ⟦X⟧) = 0 := by
    have := (laws (A := (0 : ℚ⟦X⟧)) (B := 0) (map_zero _) (map_zero _)
      (D := (1 : ℚ⟦X⟧)) (F := 1) (map_one _) (map_one _)).2
    rw [mul_one] at this
    exact left_eq_add.mp this
  have h := (laws (A := (0 : ℚ⟦X⟧)) (B := 0) (map_zero _) (map_zero _) c c').2
  rw [PowerSeries.mul_inv_cancel _ (by rw [c]; exact one_ne_zero), one] at h
  rw [← neg_eq_of_add_eq_zero_right h.symm]
  ext n
  have pow (k : ℕ) : coeff k (PowerSeries.log ℚ) • coeff n ((-X ^ d : ℚ⟦X⟧) ^ k) =
      if d * k = n then coeff k (PowerSeries.log ℚ) * (-1) ^ k else 0 := by
    have : ((-X ^ d : ℚ⟦X⟧)) ^ k = C ((-1) ^ k) * X ^ (d * k) := by
      rw [neg_pow, ← pow_mul, map_pow, map_neg, map_one]
    rw [this, coeff_C_mul, coeff_X_pow, smul_eq_mul]
    by_cases e : d * k = n
    · simp [e]
    · simp [e, Ne.symm e]
  rw [map_neg, L, sub_sub_cancel_left, coeff_subst' hs, lg, coeff_mk, finsum_congr pow,
    finsum_eq_sum_of_support_subset (s := range (n + 1)), sum_range_succ']
  · have z : coeff 0 (PowerSeries.log ℚ) = 0 := by simp
    rw [z, zero_mul, ite_self, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [coeff_log, ite_eq_right k.succ_ne_zero, eq_ratCast, Rat.cast_id, div_mul_eq_mul_div,
        ← pow_add, Odd.neg_one_pow ⟨k + 1, by ring⟩]
      push_cast; ring
    · exact neg_zero
  · intro k hk
    by_contra hn
    have : d * k ≠ n := by
      have := Nat.le_mul_of_pos_left k hd
      simp at hn; omega
    simp [this] at hk

lemma exp_smul {A : ℚ⟦X⟧} (h : constantCoeff A = 0) (n : ℕ) : E (n • A) = E A ^ n := by
  induction n with
  | zero =>
    have := (laws h (map_zero constantCoeff) (D := (1 : ℚ⟦X⟧)) (F := 1) (map_one _) (map_one _)).1
    rw [add_zero] at this
    have u : IsUnit (E A) := isUnit_iff_constantCoeff.mpr (by rw [ec h]; exact isUnit_one)
    rw [zero_smul, pow_zero]
    exact u.mul_left_cancel (this.symm.trans (mul_one _).symm)
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    exact (laws (by simp [h]) h (D := (1 : ℚ⟦X⟧)) (F := 1) (map_one _) (map_one _)).1

/-- Part (b) of `comb.partitions.exp-log` for an infinite sum, written with coefficients: if the
coefficient of `X^n` in `∑ a_i` is that of `A` as soon as the sum contains `a_0, …, a_{n-1}`, then
the coefficients of `∏ exp a_i` are at last those of `exp A`. -/
lemma exp_sum {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R⟦X⟧) (A : R⟦X⟧)
    (h₀ : ∀ i, constantCoeff (a i) = 0)
    (h : ∀ n s, range n ⊆ s → coeff n (∑ i ∈ s, a i) = coeff n A) (n : ℕ) :
    ∃ s₀ : Finset ℕ, ∀ s, s₀ ⊆ s → coeff n (∏ i ∈ s, E (a i)) = coeff n (E A) := by
  open scoped PowerSeries.WithPiTopology Topology in
  let : UniformSpace R := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  have hs : HasSum a A := by
    refine (WithPiTopology.tendsto_iff_coeff_tendsto R _ _ A).mpr fun n => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (range n)] with s hs using (h n s hs).symm
  have hp := (WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mp (infinite a h₀ hs) n
  have ev := hp.eventually (show ∀ᶠ x in nhds (coeff n (E A)), x = coeff n (E A) by
    simp [nhds_discrete])
  exact Filter.eventually_atTop.mp ev

variable (g) in
/-- The series `G`, whose coefficient of `X^m` is `g m` for `m ≥ 1`. -/
noncomputable def G : ℚ⟦X⟧ := mk fun m => if m = 0 then 0 else (g m : ℚ)

/-- The coefficients of `G(X^k)`. -/
lemma coeff_G (k n : ℕ) : coeff n ((G g).subst (X ^ (k + 1) : ℚ⟦X⟧)) =
    ∑ m ∈ range n, if (m + 1) * (k + 1) = n then (g (m + 1) : ℚ) else 0 := by
  have hs : HasSubst (X ^ (k + 1) : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have pow (m : ℕ) : coeff m (G g) • coeff n ((X ^ (k + 1) : ℚ⟦X⟧) ^ m) =
      if m * (k + 1) = n then coeff m (G g) else 0 := by
    rw [← pow_mul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_comm (k + 1)]
    exact if_congr eq_comm rfl rfl
  rw [coeff_subst' hs, finsum_congr pow, finsum_eq_sum_of_support_subset (s := range (n + 1)),
    sum_range_succ']
  · have z : coeff 0 (G g) = 0 := by rw [G, coeff_mk, ite_eq_left rfl]
    rw [z, ite_self, add_zero]
    exact sum_congr rfl fun m _ => by rw [G, coeff_mk, ite_eq_right (Nat.succ_ne_zero m)]
  · intro m hm
    by_contra hn
    have : m * (k + 1) ≠ n := by
      have : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m k.succ_pos
      simp at hn; omega
    simp [this] at hm

/-- Step 2. The two double sums over `m` and `k`, for the coefficient of `X^n`. -/
lemma double (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    coeff n (∑ m ∈ s, g (m + 1) • lg (m + 1)) = ∑ m ∈ range n, ∑ k ∈ range n,
      (if (m + 1) * (k + 1) = n then (g (m + 1) : ℚ) * (1 / ((k : ℚ) + 1)) else 0) ∧
    coeff n (∑ k ∈ s, C (1 / ((k : ℚ) + 1)) * (G g).subst (X ^ (k + 1) : ℚ⟦X⟧)) =
      ∑ k ∈ range n, ∑ m ∈ range n,
      (if (m + 1) * (k + 1) = n then (g (m + 1) : ℚ) * (1 / ((k : ℚ) + 1)) else 0) := by
  have big {m k : ℕ} (hk : k < n) (hm : m ∉ range n) :
      (m + 1) * (k + 1) ≠ n ∧ (k + 1) * (m + 1) ≠ n := by
    have : m + 1 ≤ (m + 1) * (k + 1) := Nat.le_mul_of_pos_right (m + 1) k.succ_pos
    rw [mem_range] at hm
    rw [mul_comm (k + 1)]
    omega
  constructor
  · rw [map_sum, ← sum_subset hs fun m _ hm => ?_]
    · refine sum_congr rfl fun m _ => ?_
      rw [map_nsmul, nsmul_eq_mul, lg, coeff_mk, Finset.mul_sum]
      exact sum_congr rfl fun k _ => by rw [mul_ite, mul_zero]
    · rw [map_nsmul, lg, coeff_mk, sum_eq_zero, smul_zero]
      exact fun k hk => ite_eq_right (big (mem_range.mp hk) hm).1
  · rw [map_sum, ← sum_subset hs fun k _ hk => ?_]
    · refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_G, Finset.mul_sum]
      exact sum_congr rfl fun m _ => by rw [mul_ite, mul_zero, mul_comm (1 / _)]
    · rw [coeff_C_mul, coeff_G, sum_eq_zero, mul_zero]
      exact fun m hm => ite_eq_right (big (mem_range.mp hm) hk).2

/-- **comb.series.multisets.proof.** `g m` is the number of things of size `m` for `m ≥ 1`, and a
collection is a finitely supported function `c` on the things. There are finitely many collections
of each size `n`. The product and the sum over `k` converge: a coefficient of a partial product or
sum no longer changes when the first `n` factors or terms are there. The product is the series of
the numbers of collections, and it is `exp S`, where `S = ∑ G(X^k)/k`. -/
theorem multisets (g : ℕ → ℕ) :
    (∀ n, Finite {c : Thing g →₀ ℕ // total c = n}) ∧
    (∀ (n : ℕ) (s : Finset ℕ), range n ⊆ s →
      coeff n (∏ m ∈ s, ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ g (m + 1)) =
        Nat.card {c : Thing g →₀ ℕ // total c = n}) ∧
    ∃ S : ℚ⟦X⟧, constantCoeff S = 0 ∧
      (∀ (n : ℕ) (s : Finset ℕ), range n ⊆ s →
        coeff n (∑ k ∈ s, C (1 / ((k : ℚ) + 1)) * (G g).subst (X ^ (k + 1) : ℚ⟦X⟧)) = coeff n S) ∧
      (mk fun n => (Nat.card {c : Thing g →₀ ℕ // total c = n} : ℚ)) = (exp ℚ).subst S := by
  let S : ℚ⟦X⟧ := mk fun n => ∑ m ∈ range n, ∑ k ∈ range n,
    if (m + 1) * (k + 1) = n then (g (m + 1) : ℚ) * (1 / ((k : ℚ) + 1)) else 0
  refine ⟨finite_collections, product, S, ?_, fun n s hs => ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, sum_range_zero]
  · rw [(double n s hs).2, coeff_mk, sum_comm]
  · ext n
    obtain ⟨s₀, h⟩ := exp_sum (fun m => g (m + 1) • lg (m + 1)) S (fun m => by simp [lg_zero])
      (fun n s hs => by rw [(double n s hs).1, coeff_mk]) n
    have h := h (s₀ ∪ range n) subset_union_left
    have e (m : ℕ) : E (g (m + 1) • lg (m + 1)) = ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ g (m + 1) := by
      rw [exp_smul (lg_zero _), ← log_geometric m.succ_pos]
      congr 1
      exact (inverse (map_zero constantCoeff) (by simp)).2.2.2
    simp_rw [e] at h
    rw [product n _ subset_union_right] at h
    rw [coeff_mk, h, E]

end collections

end Arche.Lessons.Next.N7Series.Shapes
