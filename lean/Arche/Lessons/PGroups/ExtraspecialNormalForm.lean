import Arche.Lessons.PGroups.ExtraspecialSymplecticForm

/-!
# The normal form in an extraspecial group

With a symplectic family `x₁, y₁, …, xₙ, yₙ` for `z`, every element is a word
`x₁^a₁ y₁^b₁ ⋯ xₙ^aₙ yₙ^bₙ z^c` with exponents in `0, …, p - 1`, in exactly one way. The product of two
words is a word, and the rule depends only on the `p`-th powers of the family. So these data determine
the group.
-/

namespace Arche.Lessons.PGroups.ExtraspecialNormalForm

open Subgroup Module CentralProducts ClassTwoCommutators ExtraspecialSymplecticForm
open scoped commutatorElement

universe u v
variable {G : Type u} [Group G] {n : ℕ}

/-- `w(a, b, c) = x₁^a₁ y₁^b₁ ⋯ xₙ^aₙ yₙ^bₙ z^c`, the factors in this order. -/
def word (x y : Fin n → G) (z : G) (a b : Fin n → ℤ) (c : ℤ) : G :=
  (List.ofFn fun i => x i ^ a i * y i ^ b i).prod * z ^ c

/-! ## Ordered products -/

/-- The second product is moved into the first, block by block. -/
theorem prod_mul_prod : ∀ {n : ℕ} (A B : Fin n → G), (∀ i j, i < j → Commute (B i) (A j)) →
    (List.ofFn A).prod * (List.ofFn B).prod = (List.ofFn fun i => A i * B i).prod
  | 0, _, _, _ => by simp
  | n + 1, A, B, hc => by
    have c : Commute (B 0) (List.ofFn fun i : Fin n => A i.succ).prod := by
      refine Commute.list_prod_right _ _ fun g hg => ?_
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hg
      exact hc 0 j.succ (Fin.succ_pos j)
    have ih := prod_mul_prod (fun i : Fin n => A i.succ) (fun i => B i.succ)
      fun i j hij => hc _ _ (Fin.succ_lt_succ_iff.2 hij)
    simp only [List.ofFn_succ, List.prod_cons, ← ih]
    calc A 0 * (List.ofFn fun i : Fin n => A i.succ).prod *
          (B 0 * (List.ofFn fun i : Fin n => B i.succ).prod)
        = A 0 * ((List.ofFn fun i : Fin n => A i.succ).prod * B 0) *
          (List.ofFn fun i : Fin n => B i.succ).prod := by simp only [mul_assoc]
      _ = _ := by rw [← c.eq]; simp only [mul_assoc]

theorem prod_zpow (z : G) : ∀ {n : ℕ} (e : Fin n → ℤ),
    (List.ofFn fun i => z ^ e i).prod = z ^ ∑ i, e i
  | 0, _ => by simp
  | n + 1, e => by
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, zpow_add,
      prod_zpow z fun i : Fin n => e i.succ]

/-- Central factors are collected at the end. -/
theorem prod_mul_central {z : G} (hz : z ∈ center G) (C : Fin n → G) (e : Fin n → ℤ) :
    (List.ofFn fun i => C i * z ^ e i).prod = (List.ofFn C).prod * z ^ ∑ i, e i := by
  rw [← prod_zpow, prod_mul_prod]
  exact fun i j _ => (mem_center_iff.1 (zpow_mem hz (e i)) (C j)).symm

theorem prod_single : ∀ {n : ℕ} (A : Fin n → G) (i : Fin n), (∀ j, j ≠ i → A j = 1) →
    (List.ofFn A).prod = A i
  | n + 1, A, i, hA => by
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      have : (fun i : Fin n => A i.succ) = fun i => (1 : G) ^ (0 : ℤ) :=
        funext fun j => by simpa using hA _ (Fin.succ_ne_zero j)
      rw [this, prod_zpow]; simp
    | succ i =>
      rw [hA 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact prod_single (fun i : Fin n => A i.succ) i fun j hj =>
        hA _ fun h => hj (Fin.succ_injective _ h)

/-! ## Part 2: the product rule and the reductions -/

section Rules

variable {x y : Fin n → G} {z : G}

theorem word_mul (hG : commutator G ≤ center G) (hz : z ∈ center G) (s : IsSymplecticFamily z x y)
    (a b a' b' : Fin n → ℤ) (c c' : ℤ) :
    word x y z a b c * word x y z a' b' c' =
      word x y z (a + a') (b + b') (c + c' - ∑ i, b i * a' i) := by
  have comm {g k : G} (hgk : ⁅g, k⁆ = 1) : Commute g k := commutatorElement_eq_one_iff_mul_comm.1 hgk
  have blocks (i j : Fin n) (hij : i < j) :
      Commute (x i ^ a' i * y i ^ b' i) (x j ^ a j * y j ^ b j) := by
    refine Commute.mul_left (Commute.mul_right ?_ ?_) (Commute.mul_right ?_ ?_)
    · exact (comm (s.left i j)).zpow_zpow _ _
    · exact (comm (s.off i j hij.ne)).zpow_zpow _ _
    · exact (comm (s.off j i hij.ne')).symm.zpow_zpow _ _
    · exact (comm (s.right i j)).zpow_zpow _ _
  have block (i : Fin n) : x i ^ a i * y i ^ b i * (x i ^ a' i * y i ^ b' i) =
      x i ^ (a + a') i * y i ^ (b + b') i * z ^ (-(b i * a' i)) := by
    have e : ⁅y i ^ b i, x i ^ a' i⁆ = z ^ (-(b i * a' i)) := by
      rw [zpow_left hG, zpow_right hG, (swap (x i) (y i)).1, s.pair, ← zpow_mul, inv_zpow, zpow_neg,
        mul_comm]
    have m := (swap (y i ^ b i) (x i ^ a' i)).2
    rw [e, ← mem_center_iff.1 (zpow_mem hz _)] at m
    calc _ = x i ^ a i * (y i ^ b i * x i ^ a' i) * y i ^ b' i := by simp only [mul_assoc]
      _ = x i ^ a i * x i ^ a' i * y i ^ b i * (z ^ (-(b i * a' i)) * y i ^ b' i) := by
        rw [m]; simp only [mul_assoc]
      _ = _ := by
        rw [← mem_center_iff.1 (zpow_mem hz _) (y i ^ b' i)]
        simp only [Pi.add_apply, zpow_add, mul_assoc]
  unfold word
  calc _ = (List.ofFn fun i => x i ^ a i * y i ^ b i).prod *
        (List.ofFn fun i => x i ^ a' i * y i ^ b' i).prod * (z ^ c * z ^ c') := by
        rw [mul_assoc, ← mul_assoc (z ^ c), ← mem_center_iff.1 (zpow_mem hz c)]
        simp only [mul_assoc]
    _ = _ := by
        rw [prod_mul_prod _ _ blocks]
        simp only [block]
        rw [prod_mul_central hz, mul_assoc, ← zpow_add, ← zpow_add, Finset.sum_neg_distrib]
        congr 2; ring

/-- The reductions, all at once: multiples of `p` in the exponents are absorbed by `z`. -/
theorem word_shift (hz : z ∈ center G) {p : ℕ} {ε δ : Fin n → ℕ} (hε : ∀ i, x i ^ p = z ^ ε i)
    (hδ : ∀ i, y i ^ p = z ^ δ i) (a b k l : Fin n → ℤ) (c : ℤ) :
    word x y z (fun i => a i + p * k i) (fun i => b i + p * l i) c =
      word x y z a b (c + ∑ i, (k i * ε i + l i * δ i)) := by
  have pw {g : G} {e : ℕ} (hg : g ^ p = z ^ e) (a k : ℤ) :
      g ^ (a + p * k) = g ^ a * z ^ (k * e) := by
    rw [zpow_add, zpow_mul, zpow_natCast, hg, ← zpow_natCast, ← zpow_mul, mul_comm (e : ℤ)]
  have block (i : Fin n) : x i ^ (a i + p * k i) * y i ^ (b i + p * l i) =
      x i ^ a i * y i ^ b i * z ^ (k i * ε i + l i * δ i) := by
    rw [pw (hε i), pw (hδ i), mul_assoc, ← mul_assoc (z ^ _),
      ← mem_center_iff.1 (zpow_mem hz _) (y i ^ b i), zpow_add]
    simp only [mul_assoc]
  unfold word
  simp only [block]
  rw [prod_mul_central hz, mul_assoc, ← zpow_add, add_comm c]

theorem word_reductions (hz : z ∈ center G) {p : ℕ} (hzp : z ^ p = 1) {ε δ : Fin n → ℕ}
    (hε : ∀ i, x i ^ p = z ^ ε i) (hδ : ∀ i, y i ^ p = z ^ δ i) (a b : Fin n → ℤ) (c : ℤ) :
    (∀ i, word x y z (Function.update a i (a i + p)) b (c - ε i) = word x y z a b c) ∧
    (∀ i, word x y z a (Function.update b i (b i + p)) (c - δ i) = word x y z a b c) ∧
    word x y z a b (c + p) = word x y z a b c := by
  have up (a : Fin n → ℤ) (i : Fin n) : Function.update a i (a i + p) =
      fun j => a j + p * (Pi.single i 1 : Fin n → ℤ) j := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := word_shift hz hε hδ a b (Pi.single i 1) 0 (c - ε i)
    rw [up]
    simpa [Pi.single_apply] using this
  · have := word_shift hz hε hδ a b 0 (Pi.single i 1) (c - δ i)
    rw [up]
    simpa [Pi.single_apply] using this
  · simp only [word, zpow_add, zpow_natCast, hzp, mul_one]

theorem word_letters (x y : Fin n → G) (z : G) :
    (∀ i, word x y z (Pi.single i 1) 0 0 = x i) ∧ (∀ i, word x y z 0 (Pi.single i 1) 0 = y i) ∧
    word x y z 0 0 1 = z := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [word, prod_single _ i fun j hj => by simp [hj]]; simp
  · rw [word, prod_single _ i fun j hj => by simp [hj]]; simp
  · simp [word]

end Rules

/-! ## Part 1: existence and uniqueness -/

section Normal

variable {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G) {x y : Fin n → G} {z : G}

omit hp in
theorem bar_prod : ∀ {n : ℕ} (A : Fin n → G), bar h (List.ofFn A).prod = ∑ i, bar h (A i)
  | 0, _ => by simpa using bar_one h
  | n + 1, A => by
    rw [List.ofFn_succ, List.prod_cons, bar_mul, bar_prod fun i : Fin n => A i.succ,
      Fin.sum_univ_succ]

/-- The word whose exponents are the representatives in `0, …, p - 1` of residues. -/
def reduced (p : ℕ) (x y : Fin n → G) (z : G)
    (t : (Fin n → ZMod p) × (Fin n → ZMod p) × ZMod p) : G :=
  word x y z (fun i => (t.1 i).val) (fun i => (t.2.1 i).val) (t.2.2).val

theorem bar_word (hz : zpowers z = center G) (a b : Fin n → ℤ) (c : ℤ) : bar h (word x y z a b c) =
    ∑ i, ((a i : ZMod p) • bar h (x i) + (b i : ZMod p) • bar h (y i)) := by
  rw [word, bar_mul, (bar_eq_zero h).2 (zpow_mem (generator_mem hz) c), add_zero, bar_prod]
  exact Finset.sum_congr rfl fun i _ => by
    rw [bar_mul, bar_zpow, bar_zpow, intCast_smul, intCast_smul]

include h in
/-- Every element is a reduced word in exactly one way: its class has unique coordinates in the basis
of `V`, and then the power of `z` is unique. -/
theorem reduced_bijective (hn : Nat.card G = p ^ (1 + 2 * n)) (hz : zpowers z = center G)
    (s : IsSymplecticFamily z x y) : Function.Bijective (reduced p x y z) := by
  have o := orderOf_generator h hz
  obtain ⟨f, hf, -⟩ := exists_form h hz
  obtain ⟨-, b, hx, hy⟩ := s.exists_basis h hn hf hz
  have cls (t : (Fin n → ZMod p) × (Fin n → ZMod p) × ZMod p) :
      bar h (reduced p x y z t) = b.equivFun.symm (Sum.elim t.1 t.2.1) := by
    rw [reduced, bar_word h hz, Basis.equivFun_symm_apply, Fintype.sum_sum_type,
      Finset.sum_add_distrib]
    simp [hx, hy]
  constructor
  · rintro ⟨a, b₁, c⟩ ⟨a', b₁', c'⟩ e
    have e' := b.equivFun.symm.injective ((cls _).symm.trans ((congrArg (bar h) e).trans (cls _)))
    obtain rfl : a = a' := funext fun i => congrFun e' (.inl i)
    obtain rfl : b₁ = b₁' := funext fun i => congrFun e' (.inr i)
    have : z ^ c.val = z ^ c'.val := by
      simpa only [reduced, word, zpow_natCast, mul_right_inj] using e
    rw [pow_val_inj o this]
  · intro g
    let k := b.equivFun (bar h g)
    have e : bar h (reduced p x y z (k ∘ .inl, k ∘ .inr, 0)) = bar h g := by
      rw [cls]
      have : Sum.elim (k ∘ Sum.inl) (k ∘ Sum.inr) = k := Sum.elim_comp_inl_inr k
      simp only [this]
      exact b.equivFun.symm_apply_apply _
    obtain ⟨c, hc⟩ := exists_exponent h hz ((bar_eq_iff h).1 e)
    refine ⟨(k ∘ .inl, k ∘ .inr, c), ?_⟩
    rw [inv_mul_eq_iff_eq_mul] at hc
    rw [hc]
    simp only [reduced, word, zpow_natCast, ZMod.val_zero, pow_zero, mul_one]

include h in
/-- For all integers, `w(a, b, c)` is the reduced word whose last exponent is given by the data. -/
theorem word_eq_reduced (hz : zpowers z = center G) {ε δ : Fin n → ℕ}
    (hε : ∀ i, x i ^ p = z ^ ε i) (hδ : ∀ i, y i ^ p = z ^ δ i) (a b : Fin n → ℤ) (c : ℤ) :
    word x y z a b c = reduced p x y z (fun i => (a i : ZMod p), fun i => (b i : ZMod p),
      ((c + ∑ i, (a i / p * ε i + b i / p * δ i) : ℤ) : ZMod p)) := by
  have dm (m : ℤ) : m = ((m : ZMod p).val : ℤ) + p * (m / p) := by
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
  have := word_shift (generator_mem hz) hε hδ (fun i => ((a i : ZMod p).val : ℤ))
    (fun i => ((b i : ZMod p).val : ℤ)) (fun i => a i / p) (fun i => b i / p) c
  simp only [← dm] at this
  rw [this, reduced, word, word, zpow_eq (orderOf_generator h hz), zpow_natCast]

end Normal

/-- grp.pgroups.extraspecial-normal-form.proof-collect-and-compare-products: the data of a symplectic
family exist and are unique; every element is a reduced word in exactly one way; the product rule and
the reductions; and two groups with families of the same data are isomorphic by the map that matches
the families. -/
theorem normalForm {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G)
    (hn : Nat.card G = p ^ (1 + 2 * n)) {z : G} (hz : zpowers z = center G) {x y : Fin n → G}
    (s : IsSymplecticFamily z x y) :
    (∀ i, (∃! e : ℕ, e < p ∧ x i ^ p = z ^ e) ∧ ∃! d : ℕ, d < p ∧ y i ^ p = z ^ d) ∧
    (∀ g : G, ∃! t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ, (∀ i, 0 ≤ t.1 i ∧ t.1 i < p) ∧
      (∀ i, 0 ≤ t.2.1 i ∧ t.2.1 i < p) ∧ (0 ≤ t.2.2 ∧ t.2.2 < p) ∧
      g = word x y z t.1 t.2.1 t.2.2) ∧
    (∀ (a b a' b' : Fin n → ℤ) (c c' : ℤ), word x y z a b c * word x y z a' b' c' =
      word x y z (a + a') (b + b') (c + c' - ∑ i, b i * a' i)) ∧
    ∀ ε δ : Fin n → ℕ, (∀ i, x i ^ p = z ^ ε i) → (∀ i, y i ^ p = z ^ δ i) →
      (∀ (a b : Fin n → ℤ) (c : ℤ),
        (∀ i, word x y z (Function.update a i (a i + p)) b (c - ε i) = word x y z a b c) ∧
        (∀ i, word x y z a (Function.update b i (b i + p)) (c - δ i) = word x y z a b c) ∧
        word x y z a b (c + p) = word x y z a b c) ∧
      ∀ (G' : Type v) [Group G'], IsExtraspecial p G' → Nat.card G' = p ^ (1 + 2 * n) →
        ∀ z' : G', zpowers z' = center G' → ∀ x' y' : Fin n → G', IsSymplecticFamily z' x' y' →
          (∀ i, x' i ^ p = z' ^ ε i) → (∀ i, y' i ^ p = z' ^ δ i) →
          ∃ φ : G ≃* G', (∀ i, φ (x i) = x' i) ∧ (∀ i, φ (y i) = y' i) ∧ φ z = z' := by
  have o := orderOf_generator h hz
  have cz := generator_mem hz
  have data (g : G) : ∃! e : ℕ, e < p ∧ g ^ p = z ^ e := by
    obtain ⟨k, hk⟩ := exists_exponent h hz (pow_mem_center h g)
    refine ⟨k.val, ⟨k.val_lt, hk⟩, ?_⟩
    rintro e ⟨he, he'⟩
    exact (pow_injOn_Iio_orderOf (by simpa [o] using he) (by simpa [o] using k.val_lt)
      (he'.symm.trans hk))
  refine ⟨fun i => ⟨data _, data _⟩, fun g => ?_, word_mul h.derived.le cz s, ?_⟩
  · obtain ⟨t, rfl⟩ := (reduced_bijective h hn hz s).2 g
    have bd (k : ZMod p) : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < p :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast k.val_lt⟩
    refine ⟨(fun i => (t.1 i).val, fun i => (t.2.1 i).val, t.2.2.val),
      ⟨fun i => bd _, fun i => bd _, bd _, rfl⟩, ?_⟩
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc, e⟩
    have cast {m : ℤ} (hm : 0 ≤ m ∧ m < p) : (((m : ZMod p).val : ℕ) : ℤ) = m := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hm.1 hm.2]
    have e2 : reduced p x y z t = reduced p x y z (fun i => (a i : ZMod p), fun i => (b i : ZMod p),
        (c : ZMod p)) := by
      rw [e, reduced]
      simp only [cast (ha _), cast (hb _), cast hc]
    obtain rfl := (reduced_bijective h hn hz s).1 e2
    simp only [cast (ha _), cast (hb _), cast hc]
  · intro ε δ hε hδ
    refine ⟨word_reductions cz (o ▸ pow_orderOf_eq_one z) hε hδ, ?_⟩
    intro G' _ h' hn' z' hz' x' y' s' hε' hδ'
    let φ : G ≃ G' := (Equiv.ofBijective _ (reduced_bijective h hn hz s)).symm.trans
      (Equiv.ofBijective _ (reduced_bijective h' hn' hz' s'))
    have red (t) : φ (reduced p x y z t) = reduced p x' y' z' t := by
      simp only [φ, Equiv.trans_apply]
      rw [show (Equiv.ofBijective _ (reduced_bijective h hn hz s)).symm (reduced p x y z t) = t from
        (Equiv.ofBijective _ (reduced_bijective h hn hz s)).symm_apply_apply t]
      rfl
    -- the same equation holds for all integer exponents
    have all (a b : Fin n → ℤ) (c : ℤ) : φ (word x y z a b c) = word x' y' z' a b c := by
      rw [word_eq_reduced h hz hε hδ, word_eq_reduced h' hz' hε' hδ', red]
    have mul (g k : G) : φ (g * k) = φ g * φ k := by
      obtain ⟨t, rfl⟩ := (reduced_bijective h hn hz s).2 g
      obtain ⟨t', rfl⟩ := (reduced_bijective h hn hz s).2 k
      simp only [reduced]
      rw [word_mul h.derived.le cz s, all, all, all,
        word_mul h'.derived.le (generator_mem hz') s']
    refine ⟨MulEquiv.mk' φ mul, fun i => ?_, fun i => ?_, ?_⟩
    · have := all (Pi.single i 1) 0 0
      rwa [(word_letters x y z).1, (word_letters x' y' z').1] at this
    · have := all 0 (Pi.single i 1) 0
      rwa [(word_letters x y z).2.1, (word_letters x' y' z').2.1] at this
    · have := all 0 0 1
      rwa [(word_letters x y z).2.2, (word_letters x' y' z').2.2] at this

end Arche.Lessons.PGroups.ExtraspecialNormalForm
