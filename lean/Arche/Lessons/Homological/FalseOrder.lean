import Arche.Lessons.Homological.Koszul

/-! # The order in a regular sequence -/

namespace Arche.Lessons.Homological.FalseOrder

open Function Finset Koszul

section Witness
open MvPolynomial
variable (k : Type*) [Field k]

/-- The ring `k[x, y, z]`. -/
abbrev S := MvPolynomial (Fin 3) k

/-- The sequence `x, y(1-x), z(1-x)`. -/
noncomputable def good : Fin 3 → S k := ![X 0, X 1 * (1 - X 0), X 2 * (1 - X 0)]

/-- The sequence `y(1-x), z(1-x), x`. -/
noncomputable def bad : Fin 3 → S k := ![X 1 * (1 - X 0), X 2 * (1 - X 0), X 0]

lemma below_zero : (univ.filter (· < (0 : Fin 3))) = ∅ := by decide
lemma below_one : (univ.filter (· < (1 : Fin 3))) = {0} := by decide
lemma below_two : (univ.filter (· < (2 : Fin 3))) = {0, 1} := by decide

/-- Modulo `x` and `y(1-x)` is the same as modulo `x` and `y`. -/
lemma part_two : part (good k) (S k) {0, 1} = part (X : Fin 3 → S k) (S k) {0, 1} := by
  ext f
  rw [mem_part, mem_part]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨![m 0, (1 - X 0) * m 1, 0], ?_⟩
    simp [good]
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨![m 0 + X 1 * m 1, m 1, 0], ?_⟩
    simp [good]
    ring

/-- `x, y(1-x), z(1-x)` is regular. -/
theorem good_regular : Regular (good k) (S k) := by
  rw [regular_iff]
  intro i f hf
  fin_cases i
  · -- `x` is not a zero divisor in `S`
    change _ ∈ part _ _ (univ.filter (· < (0 : Fin 3))) at hf ⊢
    rw [below_zero, mem_part] at hf ⊢
    obtain ⟨m, hm⟩ := hf
    refine ⟨m, ?_⟩
    rw [sum_empty] at hm ⊢
    exact ((mul_eq_zero.mp hm.symm).resolve_left (X_ne_zero 0)).symm
  · -- modulo `x` the ring is `k[y, z]`, and the second element becomes `y`
    change _ ∈ part _ _ (univ.filter (· < (1 : Fin 3))) at hf ⊢
    have same : part (good k) (S k) {0} = part (X : Fin 3 → S k) (S k) {0} := by
      ext f; simp [mem_part, good]
    rw [below_one, same, mem_part_iff] at hf ⊢
    change kill k _ (X 1 * (1 - X 0) * f) = 0 at hf
    have h : kill k ({0} : Finset (Fin 3)) (X 1 * (1 - X 0)) = X 1 := by simp [kill]
    rw [map_mul, h] at hf
    exact (mul_eq_zero.mp hf).resolve_left (X_ne_zero 1)
  · -- modulo `x` and `y` the third element becomes `z`
    change _ ∈ part _ _ (univ.filter (· < (2 : Fin 3))) at hf ⊢
    rw [below_two, part_two, mem_part_iff] at hf ⊢
    change kill k _ (X 2 * (1 - X 0) * f) = 0 at hf
    have h : kill k ({0, 1} : Finset (Fin 3)) (X 2 * (1 - X 0)) = X 2 := by simp [kill]
    rw [map_mul, h] at hf
    exact (mul_eq_zero.mp hf).resolve_left (X_ne_zero 2)

/-- `y(1-x), z(1-x), x` is not regular: the second element multiplies `y` into the multiples of the
first one. -/
theorem bad_not_regular : ¬ Regular (bad k) (S k) := by
  rw [regular_iff]
  intro h
  have h1 := h 1 (X 1)
  rw [below_one] at h1
  obtain ⟨m, hm⟩ := mem_part.mp (h1 (mem_part.mpr ⟨fun _ => X 2, by
    simp only [sum_singleton, bad]
    change X 1 * (1 - X 0) * X 2 = X 2 * (1 - X 0) * X 1
    ring⟩))
  rw [sum_singleton] at hm
  change X 1 * (1 - X 0) * m 0 = X 1 at hm
  have hm' : (1 - X 0) * m 0 = 1 := mul_left_cancel₀ (X_ne_zero 1) (by rw [← mul_assoc, hm, mul_one])
  have := congrArg (aeval (R := k) (fun _ : Fin 3 => (1 : k))) hm'
  simp at this

/-- The second sequence is the first one in another order. -/
lemma reorder : bad k = good k ∘ finRotate 3 := by
  ext i : 1
  fin_cases i <;> rfl

end Witness

/-! ### What is true: the complexes for two orders are isomorphic -/

section Reorder
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}

/-- One factor `-1` for each inversion of `σ`. -/
def inv (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) (i j : Fin n) : R :=
  if i < j ∧ σ j < σ i then -1 else 1

/-- The sign with which `σ` sorts the elements of `I`. -/
def sorting (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) : R :=
  ∏ i ∈ I, ∏ j ∈ I, inv R σ i j

lemma sign_prod (i : Fin n) (J : Finset (Fin n)) :
    sign R i J = ∏ j ∈ J, if j < i then -1 else 1 := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  rfl

lemma sorting_sq (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    sorting R σ I * sorting R σ I = 1 := by
  unfold sorting
  rw [← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  unfold inv
  split_ifs <;> simp

/-- A new element changes the sorting sign by the quotient of its two boundary signs. -/
lemma sorting_insert (σ : Equiv.Perm (Fin n)) (i : Fin n) (J : Finset (Fin n)) (hi : i ∉ J) :
    sign R i J * sorting R σ (insert i J) =
      sorting R σ J * sign R (σ i) (J.map σ.toEmbedding) := by
  have h0 : inv R σ i i = 1 := ite_eq_right fun h => lt_irrefl _ h.1
  have e : sorting R σ (insert i J) =
      (∏ j ∈ J, inv R σ i j) * (∏ j ∈ J, inv R σ j i) * sorting R σ J := by
    unfold sorting
    rw [prod_insert hi, prod_insert hi, h0, one_mul,
      prod_congr rfl fun j _ => prod_insert hi, prod_mul_distrib, mul_assoc]
  rw [e, sign_prod, sign_prod, prod_map, ← mul_assoc, ← mul_assoc, ← prod_mul_distrib,
    ← prod_mul_distrib, mul_comm]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hij : i ≠ j := by rintro rfl; exact hi hj
  have hσ : σ i ≠ σ j := σ.injective.ne hij
  unfold inv
  change _ = if σ j < σ i then (-1 : R) else 1
  rcases lt_or_gt_of_ne hij with q | q <;> rcases lt_or_gt_of_ne hσ with r | r <;>
    simp [q, r, q.asymm, r.asymm]

/-- `e_J ↦ ± e_{σ J}`, as a map of the coefficients. -/
def swap (σ : Equiv.Perm (Fin n)) (p : ℕ) : K n p M ≃ₗ[R] K n p M where
  toFun c J := sorting R σ J.1 • c ⟨J.1.map σ.toEmbedding, by rw [card_map]; exact J.2⟩
  map_add' a b := by ext J; simp
  map_smul' r a := by ext J; simp [smul_comm r]
  invFun c J := sorting R σ (J.1.map σ.symm.toEmbedding) •
    c ⟨J.1.map σ.symm.toEmbedding, by rw [card_map]; exact J.2⟩
  left_inv c := by
    ext J
    have : (J.1.map σ.symm.toEmbedding).map σ.toEmbedding = J.1 := by ext; simp
    simp only [this, smul_smul, sorting_sq, one_smul]
  right_inv c := by
    ext J
    have : (J.1.map σ.toEmbedding).map σ.symm.toEmbedding = J.1 := by ext; simp
    simp only [this, smul_smul, sorting_sq, one_smul]

/-- The complexes for `x` and for `x ∘ σ` are isomorphic. -/
theorem swap_boundary (x : Fin n → R) (σ : Equiv.Perm (Fin n)) (p : ℕ) (c : K n (p + 1) M) :
    boundary (x ∘ σ) p M (swap (R := R) σ (p + 1) c) =
      swap (R := R) σ p (boundary x p M c) := by
  ext J
  change _ = sorting R σ J.1 • (boundary x p M c) _
  rw [d_apply, d_apply, smul_sum]
  refine (sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp σ _)
  have hm : σ i ∈ J.1.map σ.toEmbedding ↔ i ∈ J.1 := by simp
  by_cases hi : i ∈ J.1
  · rw [dite_eq_left hi, dite_eq_left (hm.mpr hi), smul_zero]
  · rw [dite_eq_right hi, dite_eq_right (mt hm.mp hi)]
    change (_ * x (σ i)) • (sorting R σ (insert i J.1) • c _) = _ • (_ * x (σ i)) • c _
    rw [smul_smul, smul_smul]
    congr 1
    · rw [mul_right_comm, sorting_insert σ i J.1 hi, mul_assoc]
    · congr 1
      exact Subtype.ext (by simp [map_insert])

/-- So the vanishing in positive degrees does not depend on the order. -/
theorem exact_reorder (x : Fin n → R) (σ : Equiv.Perm (Fin n))
    (h : ∀ p, Exact (boundary x (p + 1) M) (boundary x p M)) (p : ℕ) :
    Exact (boundary (x ∘ σ) (p + 1) M) (boundary (x ∘ σ) p M) := by
  intro z
  obtain ⟨c, rfl⟩ := (swap (R := R) (M := M) σ (p + 1)).surjective z
  rw [swap_boundary, LinearEquiv.map_eq_zero_iff, h p c]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, swap_boundary x σ (p + 1) w⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (swap (R := R) (M := M) σ (p + 1 + 1)).surjective w
    rw [swap_boundary] at hw
    exact ⟨w, (swap (R := R) (M := M) σ (p + 1)).injective hw⟩

end Reorder

/-! ### What is true: in the graded case the vanishing implies regularity -/

section Graded
open ExactSequences.LongExact DirectSum
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
  {σ : Type*} [SetLike σ M] [AddSubgroupClass σ M] (ℳ : ℕ → σ) [Decomposition ℳ]

/-- The part of degree `a` of an element. -/
def comp (a : ℕ) (m : M) : M := decompose ℳ m a

lemma comp_smul {r : R} {w : ℕ} (hr : ∀ a, ∀ m ∈ ℳ a, r • m ∈ ℳ (a + w)) (b : ℕ) (m : M) :
    comp ℳ b (r • m) = if w ≤ b then r • comp ℳ (b - w) m else 0 := by
  unfold comp
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous a m =>
    rw [decompose_of_mem ℳ (hr a m m.2), decompose_coe]
    by_cases h : w ≤ b
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [ite_eq_left h, Nat.add_sub_cancel]
      by_cases h' : a = c
      · subst h'
        rw [of_eq_same, of_eq_same]
      · rw [of_eq_of_ne _ _ _ (by omega), of_eq_of_ne _ _ _ (by omega)]
        simp
    · rw [ite_eq_right h, of_eq_of_ne _ _ _ (by omega)]
      rfl
  | add a b ha hb =>
    rw [smul_add, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply, AddMemClass.coe_add, ha, hb]
    split_ifs <;> simp

/-- The part of degree `D` of a chain, where `e_I` has the degree `∑_{i ∈ I} w_i`. -/
def homPart (w : Fin n → ℕ) (D : ℕ) {P : ℕ → Prop} (c : Chain n P M) : Chain n P M := fun I =>
  if ∑ i ∈ I.1, w i ≤ D then comp ℳ (D - ∑ i ∈ I.1, w i) (c I) else 0

lemma comp_add (b : ℕ) (u v : M) : comp ℳ b (u + v) = comp ℳ b u + comp ℳ b v := by
  unfold comp
  rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add]

lemma comp_sum {ι : Type*} (s : Finset ι) (f : ι → M) (b : ℕ) :
    comp ℳ b (∑ i ∈ s, f i) = ∑ i ∈ s, comp ℳ b (f i) :=
  map_sum (⟨⟨comp ℳ b, by simp [comp]⟩, comp_add ℳ b⟩ : M →+ M) f s

lemma comp_comp (b : ℕ) (u : M) : comp ℳ b (comp ℳ b u) = comp ℳ b u := by
  unfold comp
  rw [decompose_coe, of_eq_same]

lemma homPart_add (w : Fin n → ℕ) (D : ℕ) {P : ℕ → Prop} (a b : Chain n P M) :
    homPart ℳ w D (a + b) = homPart ℳ w D a + homPart ℳ w D b := by
  ext I
  unfold homPart
  rw [Pi.add_apply, Pi.add_apply]
  split_ifs
  · exact comp_add ℳ _ _ _
  · simp

lemma homPart_zero (w : Fin n → ℕ) (D : ℕ) {P : ℕ → Prop} :
    homPart ℳ w D (0 : Chain n P M) = 0 := by
  ext I
  simp [homPart, comp]

lemma homPart_homPart (w : Fin n → ℕ) (D : ℕ) {P : ℕ → Prop} (a : Chain n P M) :
    homPart ℳ w D (homPart ℳ w D a) = homPart ℳ w D a := by
  ext I
  unfold homPart
  split_ifs
  · exact comp_comp ℳ _ _
  · rfl

/-- The boundary map preserves degrees. -/
lemma homPart_d (x : Fin n → R) (w : Fin n → ℕ) (hx : ∀ i a, ∀ m ∈ ℳ a, x i • m ∈ ℳ (a + w i))
    (D : ℕ) (P Q : ℕ → Prop) (h : ∀ c, Q c → P (c + 1)) (c : Chain n P M) :
    homPart ℳ w D (d x P Q h c) = d x P Q h (homPart ℳ w D c) := by
  have hs : ∀ i J a, ∀ m ∈ ℳ a, (sign R i J * x i) • m ∈ ℳ (a + w i) := by
    intro i J a m hm
    unfold sign
    rcases neg_one_pow_eq_or R (J.filter (· < i)).card with e | e
    · rw [e, one_mul]; exact hx i a m hm
    · rw [e, neg_one_mul, neg_smul]; exact neg_mem (hx i a m hm)
  ext J
  unfold homPart
  rw [d_apply, d_apply]
  by_cases hJ : ∑ i ∈ J.1, w i ≤ D
  · rw [ite_eq_left hJ, comp_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J.1
    · rw [dite_eq_left hi, dite_eq_left hi]; simp [comp]
    · rw [dite_eq_right hi, dite_eq_right hi, comp_smul ℳ (hs i J.1)]
      simp only [sum_insert hi]
      by_cases h' : w i ≤ D - ∑ i ∈ J.1, w i
      · rw [ite_eq_left h', ite_eq_left (by omega)]
        rw [Nat.sub_sub, add_comm (w i)]
      · rw [ite_eq_right h', ite_eq_right (by omega), smul_zero]
  · rw [ite_eq_right hJ]
    refine (sum_eq_zero fun i _ => ?_).symm
    by_cases hi : i ∈ J.1
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      simp only [sum_insert hi]
      rw [ite_eq_right (by omega), smul_zero]

/-- A chain is the sum of finitely many homogeneous parts. -/
lemma sum_homPart (w : Fin n → ℕ) {P : ℕ → Prop} (c : Chain n P M) :
    ∃ N, ∑ D ∈ range N, homPart ℳ w D c = c := by
  classical
  let top : {I : Finset (Fin n) // P I.card} → ℕ := fun I =>
    (∑ i ∈ I.1, w i) + (decompose ℳ (c I)).support.sup id + 1
  refine ⟨∑ I, top I, ?_⟩
  ext I
  have hI : top I ≤ ∑ I, top I := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ I)
  rw [Finset.sum_apply]
  conv_rhs => rw [← sum_support_decompose ℳ (c I)]
  symm
  apply sum_of_injOn (fun a => a + ∑ i ∈ I.1, w i) (fun a _ b _ h => by simpa using h)
  · intro a ha
    have : a ≤ (decompose ℳ (c I)).support.sup id := le_sup (f := id) ha
    simp only [coe_range, Set.mem_Iio]
    change a + _ < _
    refine lt_of_lt_of_le ?_ hI
    change _ < _ + _ + 1
    omega
  · intro D _ hD
    unfold homPart comp
    split_ifs with h
    · by_contra q
      refine hD ⟨D - ∑ i ∈ I.1, w i, ?_, by change _ - _ + _ = D; omega⟩
      rw [mem_coe, DFinsupp.mem_support_iff]
      exact fun h' => q (by rw [h']; rfl)
    · rfl
  · intro a _
    unfold homPart comp
    rw [ite_eq_left (Nat.le_add_left _ _)]
    change _ = (decompose ℳ (c I) (a + _ - _) : M)
    rw [Nat.add_sub_cancel]

/-- Nakayama's lemma for the homology of the shorter complex: if the multiplication by `x_n` is
surjective in a positive degree, the homology is zero there, by induction on the degree. -/
theorem nakayama (y : Fin n → R) (w : Fin n → ℕ) (hy : ∀ i a, ∀ m ∈ ℳ a, y i • m ∈ ℳ (a + w i))
    (r : R) (v : ℕ) (hv : 0 < v) (hr : ∀ a, ∀ m ∈ ℳ a, r • m ∈ ℳ (a + v)) (p : ℕ)
    (sur : ∀ z, boundary y p M z = 0 → ∃ z', boundary y p M z' = 0 ∧
      ∃ u, z = r • z' + boundary y (p + 1) M u) :
    Exact (boundary y (p + 1) M) (boundary y p M) := by
  have hom : ∀ D z, boundary y p M (homPart ℳ w D z) = 0 →
      homPart ℳ w D z ∈ LinearMap.range (boundary y (p + 1) M) := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro z hz
      obtain ⟨z', hz', u, hu⟩ := sur _ hz
      have hsm : homPart ℳ w D (r • z') =
          if v ≤ D then r • homPart ℳ w (D - v) z' else 0 := by
        ext I
        unfold homPart
        rw [Pi.smul_apply, comp_smul ℳ hr]
        by_cases h : v ≤ D
        · rw [ite_eq_left h, Pi.smul_apply]
          by_cases h' : ∑ i ∈ I.1, w i ≤ D - v
          · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h', Nat.sub_right_comm]
          · rw [ite_eq_right h', smul_zero]
            split_ifs
            · omega
            · rfl
            · rfl
        · rw [ite_eq_right h, Pi.zero_apply]
          split_ifs
          · omega
          · rfl
          · rfl
      have hz2 := congrArg (homPart ℳ w D) hu
      rw [homPart_homPart, homPart_add, homPart_d ℳ y w hy, hsm] at hz2
      rw [hz2]
      refine Submodule.add_mem _ ?_ ⟨_, rfl⟩
      split_ifs with h
      · refine Submodule.smul_mem _ _ (ih (D - v) (by omega) z' ?_)
        rw [← homPart_d ℳ y w hy, hz', homPart_zero]
      · exact Submodule.zero_mem _
  intro z
  refine ⟨fun hz => ?_, fun ⟨u, hu⟩ => hu ▸ d_d _ _ _ _ _ _ u⟩
  obtain ⟨N, hN⟩ := sum_homPart ℳ w z
  rw [← hN]
  refine Submodule.sum_mem (LinearMap.range (boundary y (p + 1) M)) fun D _ => hom D z ?_
  rw [← homPart_d ℳ y w hy, hz, homPart_zero]

/-- A sequence is regular if its beginning is and the last element is a nonzerodivisor modulo the
others. -/
lemma regular_snoc {x : Fin (n + 1) → R} (h : Regular (fun i => x i.castSucc) M)
    (l : ∀ m : M, x (Fin.last n) • m ∈ part (fun i => x i.castSucc) M univ →
      m ∈ part (fun i => x i.castSucc) M univ) : Regular x M := by
  rw [regular_iff] at h ⊢
  intro i m
  induction i using Fin.lastCases with
  | last => rw [below_last, part_castSucc]; exact l m
  | cast i => rw [below_castSucc, part_castSucc]; exact h i m

/-- If the elements act with positive degrees on a module graded by `ℕ`, the vanishing of the
homology in positive degrees implies that the sequence is regular. -/
theorem regular_of_exact : ∀ {n : ℕ} (x : Fin n → R) (w : Fin n → ℕ), (∀ i, 0 < w i) →
    (∀ i a, ∀ m ∈ ℳ a, x i • m ∈ ℳ (a + w i)) →
    (∀ p, Exact (boundary x (p + 1) M) (boundary x p M)) → Regular x M := by
  intro n
  induction n with
  | zero => intro x _ _ _ _ i; exact i.elim0
  | succ n ih =>
    intro x w hw hx hex
    let y : Fin n → R := fun i => x i.castSucc
    have van := fun p => (exact_iff_homology _ _ (d_d x _ _ _ _ _)).mp (hex p)
    apply regular_snoc
    · refine ih y (fun i => w i.castSucc) (fun i => hw _) (fun i => hx _) fun p => ?_
      -- `x_n` is surjective on the homology of the shorter complex in the degree `p + 1`
      refine nakayama ℳ y (fun i => w i.castSucc) (fun i => hx _) (x (Fin.last n)) _ (hw _)
        (hx _) p fun z hz => ?_
      obtain ⟨F, G, δ, F', -, -, ex, rule⟩ := long_exact (M := M) x (fun c => c = p + 1 + 1 + 1)
        (fun c => c = p + 1 + 1) (fun c => c = p + 1) (fun c => c = p) (fun _ h => by rw [h])
        (fun _ h => by rw [h]) (fun _ h => by rw [h])
      have := van p
      obtain ⟨b, hb⟩ := (ex (Submodule.mkQ _ ⟨z, hz⟩)).mp (Subsingleton.elim _ _)
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
      let b' : K n (p + 1) M := fun J => b.1 ⟨J.1, by rw [J.2]⟩
      have hb' : boundary y p M b' = 0 := by
        have h := b.2
        rw [LinearMap.mem_ker] at h
        ext J
        exact congrFun h ⟨J.1, by rw [J.2]⟩
      have h2 : boundary y p M (((-1) ^ (p + 1) * x (Fin.last n)) • b') = 0 := by
        rw [map_smul, hb', smul_zero]
      rw [rule b ⟨((-1) ^ (p + 1) * x (Fin.last n)) • b', h2⟩ (fun J => by
        have e : (-1 : R) ^ (p + 1) * x (Fin.last n) = (-1) ^ J.1.card * x (Fin.last n) := by
          rw [J.2]
        exact congrArg (· • b' J) e)] at hb
      obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).mp hb
      refine ⟨(-1 : R) ^ (p + 1) • b', by rw [map_smul, hb', smul_zero], -u, ?_⟩
      have hu : boundary y (p + 1) M u = ((-1) ^ (p + 1) * x (Fin.last n)) • b' - z := hu
      rw [map_neg, hu, smul_smul, mul_comm (x _)]
      abel
    · -- `x_n` is injective on `H_0`
      intro m hm
      obtain ⟨F, G, δ, F', -, ex, -, rule⟩ := long_exact (M := M) x (fun c => c = 0 + 1 + 1)
        (fun c => c = 0 + 1) (fun c => c = 0) (fun c => c + 1 = 0) (fun _ h => by rw [h])
        (fun _ h => by rw [h]) (fun _ h => h)
      have := van 0
      have none : IsEmpty {I : Finset (Fin n) // I.card + 1 = 0} := ⟨fun I => by cases I.2⟩
      let z : Chain n (fun c => c + 1 = 0 + 1) M := fun _ => m
      have hz : d (M := M) y (fun c => c + 1 = 0 + 1) (fun c => c + 1 = 0)
        (fun c h => by omega) z = 0 := Subsingleton.elim _ _
      have hr' := rule ⟨z, hz⟩ ⟨fun J => ((-1) ^ J.1.card * x (Fin.last n)) • m,
        Subsingleton.elim _ _⟩ fun J => rfl
      have hs : (-1) ^ (∅ : Finset (Fin n)).card * x (Fin.last n) = x (Fin.last n) := by
        rw [card_empty, pow_zero, one_mul]
      have h0 := (Submodule.Quotient.mk_eq_zero (boundaries (d (M := M) y (fun c => c = 0 + 1)
        (fun c => c = 0) (fun _ h => by rw [h])) (d y (fun c => c = 0) (fun c => c + 1 = 0)
        (fun _ h => h)))).mpr (show (⟨fun J => ((-1) ^ J.1.card * x (Fin.last n)) • m,
        Subsingleton.elim _ _⟩ : LinearMap.ker (d (M := M) y (fun c => c = 0) (fun c => c + 1 = 0)
        (fun _ h => h))) ∈ _ from
        (mem_range_zero y _ _ _ (fun _ h => h) rfl _).mpr (by
          change ((-1) ^ (∅ : Finset (Fin n)).card * x (Fin.last n)) • m ∈ _
          rw [hs]; exact hm))
      obtain ⟨t, ht⟩ := (ex _).mp (hr'.trans h0)
      rw [Subsingleton.elim t 0, map_zero] at ht
      have ht := ht.symm
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ht
      exact (mem_range_zero y (fun c => c + 1 = 0 + 1 + 1) (fun c => c + 1 = 0 + 1) _
        (fun c h => by omega) rfl z).mp ht

end Graded

/-- mod.homological.false-order.witness. In `k[x, y, z]` the sequence `x, y(1-x), z(1-x)` is regular
and its reordering `y(1-x), z(1-x), x` is not, so the claim fails. What is true: the Koszul complexes
of two orders are isomorphic, so the homology of both vanishes in positive degrees. For elements of
positive degree in a graded ring and a graded module this vanishing implies that the sequence is
regular, so there the order does not matter. -/
theorem certificate (k : Type*) [Field k] :
    (Regular (good k) (S k) ∧ bad k = good k ∘ finRotate 3 ∧ ¬ Regular (bad k) (S k)) ∧
    (∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) (x : Fin n → R)
      (σ : Equiv.Perm (Fin n)),
      (∃ Φ : ∀ p, K n p M ≃ₗ[R] K n p M, ∀ p c,
        boundary (x ∘ σ) p M (Φ (p + 1) c) = Φ p (boundary x p M c)) ∧
      (Regular x M → (∀ p, Exact (boundary x (p + 1) M) (boundary x p M)) ∧
        ∀ p, Exact (boundary (x ∘ σ) (p + 1) M) (boundary (x ∘ σ) p M)) ∧
      ∀ (𝒜 : ℕ → AddSubgroup R) (ℳ : ℕ → AddSubgroup M) [GradedRing 𝒜]
        [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (w : Fin n → ℕ),
        (∀ i, 0 < w i) → (∀ i, x i ∈ 𝒜 (w i)) →
        ((∀ p, Exact (boundary x (p + 1) M) (boundary x p M)) → Regular x M) ∧
        (Regular x M → Regular (x ∘ σ) M)) := by
  refine ⟨⟨good_regular k, reorder k, bad_not_regular k⟩, fun R M _ _ _ n x σ =>
    ⟨⟨swap σ, swap_boundary x σ⟩, fun h => ⟨regular_exact x h,
      exact_reorder x σ (regular_exact x h)⟩, ?_⟩⟩
  intro 𝒜 ℳ _ _ _ w hw hx
  have hx' : ∀ i a, ∀ m ∈ ℳ a, x i • m ∈ ℳ (a + w i) := fun i a m hm => by
    rw [add_comm]
    exact SetLike.GradedSMul.smul_mem (hx i) hm
  exact ⟨regular_of_exact ℳ x w hw hx', fun h => regular_of_exact ℳ (x ∘ σ) (w ∘ σ)
    (fun i => hw _) (fun i => hx' _) (exact_reorder x σ (regular_exact x h))⟩

end Arche.Lessons.Homological.FalseOrder

