import Arche.Lessons.CliffordAlgebras.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Certificate for `ring.clifford.universal.proof`: the universal property and the basis
of ordered products. Orthogonality is `QuadraticMap.IsOrtho`, that is
`q (v + w) = q v + q w`; when `2 ≠ 0` this is `b(v, w) = 0`. The condition `1 + 1 ≠ 0` serves
only to define `b` from `q`, so it is not needed below. -/

namespace Arche.Lessons.CliffordAlgebras.Universal

open CliffordAlgebra Module

universe u v w
variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
  (q : QuadraticForm k V)

/-! ### Step 1: the universal property -/

/-- The homomorphism of the tensor algebra vanishes on the relations. -/
theorem exists_lift {A : Type w} [Ring A] [Algebra k A] (φ : V →ₗ[k] A)
    (h : ∀ v, φ v * φ v = algebraMap k A (q v)) :
    ∃ F : CliffordAlgebra q →ₐ[k] A, ∀ v, F (ι q v) = φ v := by
  have rel : CliffordAlgebra.ringCon q ≤ RingCon.ker (TensorAlgebra.lift k φ : TensorAlgebra k V →+* A) := by
    refine RingCon.ringConGen_le.2 fun x y (r : Rel q x y) => ?_
    induction r with
    | of m => simp [h]
  refine ⟨RingCon.liftₐ (CliffordAlgebra.ringCon q) (TensorAlgebra.lift k φ) rel, fun v => ?_⟩
  exact (RingCon.liftₐ_mk _ _ _ _).trans (TensorAlgebra.lift_ι_apply _ v)

/-- Vectors generate the algebra, so a homomorphism is known from its values on them. -/
theorem lift_unique {A : Type w} [Ring A] [Algebra k A] {F G : CliffordAlgebra q →ₐ[k] A}
    (h : ∀ v, F (ι q v) = G (ι q v)) : F = G := by
  refine AlgHom.ext fun x => ?_
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => exact h v
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

variable {q} {n : ℕ} (b : Basis (Fin n) k V)

lemma ortho_iff {x y : V} : q.IsOrtho x y ↔ q.polarBilin x y = 0 := by
  rw [QuadraticMap.isOrtho_def, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
    sub_sub, sub_eq_zero]

/-- The form in an orthogonal basis. -/
lemma form_sum (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) (x : Fin n → k) :
    q (∑ i, x i • b i) = ∑ i, x i * x i * q (b i) := by
  have h : ∀ s : Finset (Fin n), q (∑ i ∈ s, x i • b i) = ∑ i ∈ s, x i * x i * q (b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have o : q.IsOrtho (x i • b i) (∑ j ∈ s, x j • b j) := by
        rw [ortho_iff, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij : i ≠ j := fun e => hi (e ▸ hj)
        have := ortho_iff.1 (hb i j hij)
        simp_all
      rw [Finset.sum_insert hi, Finset.sum_insert hi, o, ih, QuadraticMap.map_smul, smul_eq_mul]
  exact h _

/-- In the square of `∑ xᵢ aᵢ` the mixed products cancel. -/
lemma sum_sq {A : Type w} [Ring A] [Algebra k A] (a : Fin n → A) (c : Fin n → k)
    (sq : ∀ i, a i * a i = algebraMap k A (c i)) (anti : ∀ i j, i ≠ j → a i * a j = -(a j * a i))
    (x : Fin n → k) :
    (∑ i, x i • a i) * (∑ i, x i • a i) = algebraMap k A (∑ i, x i * x i * c i) := by
  have h : ∀ s : Finset (Fin n), (∑ i ∈ s, x i • a i) * (∑ i ∈ s, x i • a i) =
      algebraMap k A (∑ i ∈ s, x i * x i * c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have o : (x i • a i) * (∑ j ∈ s, x j • a j) = -((∑ j ∈ s, x j • a j) * (x i • a i)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := fun e => hi (e ▸ hj)
        simp only [smul_mul_smul_comm, anti i j hij, smul_neg, mul_comm]
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, o, ih,
        smul_mul_smul_comm, sq, map_add, map_mul _ (x i * x i), ← Algebra.smul_def]
      abel
  exact h _

/-- Elements with the relations of an orthogonal basis give a map with `φ(v)² = q(v)`. -/
lemma constr_sq (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) {A : Type w} [Ring A] [Algebra k A]
    (a : Fin n → A) (sq : ∀ i, a i * a i = algebraMap k A (q (b i)))
    (anti : ∀ i j, i ≠ j → a i * a j = -(a j * a i)) (v : V) :
    b.constr k a v * b.constr k a v = algebraMap k A (q v) := by
  have e := form_sum b hb (b.equivFun v)
  rw [Basis.sum_equivFun] at e
  rw [Basis.constr_apply_fintype, sum_sq a _ sq anti, e]

/-- The homomorphism that is given on an orthogonal basis. -/
theorem exists_lift_basis (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) {A : Type w} [Ring A]
    [Algebra k A] (a : Fin n → A) (sq : ∀ i, a i * a i = algebraMap k A (q (b i)))
    (anti : ∀ i j, i ≠ j → a i * a j = -(a j * a i)) :
    ∃ F : CliffordAlgebra q →ₐ[k] A, ∀ i, F (ι q (b i)) = a i := by
  obtain ⟨F, hF⟩ := exists_lift q (b.constr k a) (constr_sq b hb a sq anti)
  exact ⟨F, fun i => by rw [hF, Basis.constr_basis]⟩

/-- A homomorphism is known from its values on a basis. -/
theorem lift_unique_basis {A : Type w} [Ring A] [Algebra k A] {F G : CliffordAlgebra q →ₐ[k] A}
    (h : ∀ i, F (ι q (b i)) = G (ι q (b i))) : F = G := by
  refine lift_unique q fun v => ?_
  have : F.toLinearMap ∘ₗ ι q = G.toLinearMap ∘ₗ ι q := b.ext h
  exact LinearMap.congr_fun this v

/-! ### Step 2: the sorted products span -/

variable (q)

/-- The product of the `eᵢ` along a list. -/
noncomputable def listProd (l : List (Fin n)) : CliffordAlgebra q := (l.map fun i => ι q (b i)).prod

/-- The product `e_I` in increasing order. -/
noncomputable def prodE (I : Finset (Fin n)) : CliffordAlgebra q := listProd q b (I.sort (· ≤ ·))

variable {q}

/-- One more factor in front of a sorted product can be moved to its place. -/
lemma sort_step (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) (i : Fin n) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) : ∃ (c : k) (l' : List (Fin n)), l'.Pairwise (· < ·) ∧
      (∀ x ∈ l', x = i ∨ x ∈ l) ∧ ι q (b i) * listProd q b l = c • listProd q b l' := by
  induction l with
  | nil => exact ⟨1, [i], by simp, by simp, by simp [listProd]⟩
  | cons j t ih =>
    obtain ⟨hj, ht⟩ := List.pairwise_cons.1 hl
    rcases lt_trichotomy i j with h | h | h
    · refine ⟨1, i :: j :: t, List.pairwise_cons.2 ⟨?_, hl⟩, by simp, by simp [listProd]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact h.trans (hj x hx)
    · subst h
      refine ⟨q (b i), t, ht, fun x hx => Or.inr (List.mem_cons_of_mem _ hx), ?_⟩
      simp only [listProd, List.map_cons, List.prod_cons]
      rw [← mul_assoc, ι_sq_scalar, ← Algebra.smul_def]
    · obtain ⟨c, l', h1, h2, h3⟩ := ih ht
      refine ⟨-c, j :: l', List.pairwise_cons.2 ⟨fun x hx => ?_, h1⟩, ?_, ?_⟩
      · rcases h2 x hx with rfl | hx
        · exact h
        · exact hj x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · rcases h2 x hx with rfl | hx <;> simp_all
      · have o := ι_mul_ι_comm_of_isOrtho (hb i j h.ne')
        have e : ι q (b i) * listProd q b (j :: t) = -(ι q (b j) * (ι q (b i) * listProd q b t)) := by
          simp only [listProd, List.map_cons, List.prod_cons]
          rw [← mul_assoc, o, neg_mul, mul_assoc]
        rw [e, h3]
        simp [listProd]

lemma listProd_sorted (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    listProd q b l = prodE q b l.toFinset := by
  rw [prodE, List.SortedLT.sort_toFinset hl.sortedLT]

theorem prodE_span (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    Submodule.span k (Set.range (prodE q b)) = ⊤ := by
  set S := Submodule.span k (Set.range (prodE q b)) with hS
  have gen : ∀ v, ∀ s ∈ S, ι q v * s ∈ S := by
    intro v s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨I, rfl⟩ := hx
      rw [← b.sum_equivFun v, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨c, l, h1, -, h3⟩ := sort_step b hb i (I.sort (· ≤ ·)) (Finset.sortedLT_sort I).pairwise
      rw [prodE, h3, listProd_sorted b l h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have all : ∀ x : CliffordAlgebra q, ∀ s ∈ S, x * s ∈ S := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r => intro s hs; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hs
    | ι v => exact gen v
    | mul x y hx hy => intro s hs; rw [mul_assoc]; exact hx _ (hy _ hs)
    | add x y hx hy => intro s hs; rw [add_mul]; exact Submodule.add_mem _ (hx _ hs) (hy _ hs)
  have one : (1 : CliffordAlgebra q) ∈ S := Submodule.subset_span ⟨∅, by simp [prodE, listProd]⟩
  exact Submodule.eq_top_iff'.2 fun x => by simpa using all x 1 one

/-! ### Step 3: an action on a space with a basis of subsets -/

/-- The number of elements of `J` below `i`. -/
def below (J : Finset (Fin n)) (i : Fin n) : ℕ := (J.filter (· < i)).card

variable (n k) in
/-- The space `W` with the basis `f_J`. -/
abbrev W := Finset (Fin n) →₀ k

/-- The basis vector `f_J`. -/
noncomputable abbrev f (J : Finset (Fin n)) : W k n := Finsupp.single J 1

/-- The operator `E_i`. -/
noncomputable def op (a : Fin n → k) (i : Fin n) : W k n →ₗ[k] W k n :=
  Finsupp.basisSingleOne.constr k fun J =>
    (-1 : k) ^ below J i • (if i ∈ J then a i • f (J.erase i) else f (insert i J))

lemma op_f (a : Fin n → k) (i : Fin n) (J : Finset (Fin n)) :
    op a i (f J) =
      (-1 : k) ^ below J i • (if i ∈ J then a i • f (J.erase i) else f (insert i J)) := by
  have := (Finsupp.basisSingleOne (R := k)).constr_basis k (fun J =>
    (-1 : k) ^ below J i • (if i ∈ J then a i • f (k := k) (J.erase i) else f (insert i J))) J
  rw [Finsupp.coe_basisSingleOne] at this
  exact this

lemma below_erase {J : Finset (Fin n)} {i l : Fin n} (h : i ≤ l) : below (J.erase l) i = below J i := by
  unfold below; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, a⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨(c.trans_le h).ne, a⟩, c⟩⟩

lemma below_insert {J : Finset (Fin n)} {i l : Fin n} (h : i ≤ l) :
    below (insert l J) i = below J i := by
  unfold below; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_insert]
  refine ⟨fun ⟨a, c⟩ => ⟨a.resolve_left (c.trans_le h).ne, c⟩, fun ⟨a, c⟩ => ⟨Or.inr a, c⟩⟩

lemma below_insert_lt {J : Finset (Fin n)} {i l : Fin n} (h : i < l) (hi : i ∉ J) :
    below (insert i J) l = below J l + 1 := by
  unfold below
  rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem (by simp [hi])]

lemma below_erase_lt {J : Finset (Fin n)} {i l : Fin n} (h : i < l) (hi : i ∈ J) :
    below J l = below (J.erase i) l + 1 := by
  conv_lhs => rw [← Finset.insert_erase hi]
  exact below_insert_lt h (by simp)

lemma op_sq (a : Fin n → k) (i : Fin n) : op a i * op a i = algebraMap k _ (a i) := by
  refine Finsupp.basisSingleOne.ext fun J => ?_
  have s : (-1 : k) ^ below J i * (-1) ^ below J i = 1 := by rw [← mul_pow]; simp
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp, Module.algebraMap_end_apply]
  rw [op_f, map_smul]
  by_cases h : i ∈ J
  · rw [ite_eq_left h, map_smul, op_f, below_erase le_rfl, ite_eq_right (by simp), Finset.insert_erase h,
      smul_comm (a i), smul_smul, s, one_smul]
  · rw [ite_eq_right h, op_f, below_insert le_rfl, ite_eq_left (by simp), Finset.erase_insert h,
      smul_smul, s, one_smul]

lemma op_anti_lt (a : Fin n → k) {i l : Fin n} (h : i < l) :
    op a l * op a i = -(op a i * op a l) := by
  refine Finsupp.basisSingleOne.ext fun J => ?_
  simp only [Finsupp.coe_basisSingleOne, mul_apply_eq_comp, LinearMap.neg_apply]
  rw [op_f, op_f, map_smul, map_smul]
  by_cases hi : i ∈ J <;> by_cases hl : l ∈ J
  · rw [ite_eq_left hi, ite_eq_left hl, map_smul, map_smul, op_f, op_f,
      ite_eq_left (Finset.mem_erase.2 ⟨h.ne', hl⟩), ite_eq_left (Finset.mem_erase.2 ⟨h.ne, hi⟩),
      below_erase h.le, below_erase_lt h hi, Finset.erase_right_comm]
    module
  · rw [ite_eq_left hi, ite_eq_right hl, map_smul, op_f, op_f,
      ite_eq_right (by simp [hl]), ite_eq_left (Finset.mem_insert_of_mem hi),
      below_insert h.le, below_erase_lt h hi, Finset.erase_insert_of_ne h.ne']
    module
  · rw [ite_eq_right hi, ite_eq_left hl, map_smul, op_f, op_f,
      ite_eq_left (Finset.mem_insert_of_mem hl), ite_eq_right (by simp [hi]),
      below_erase h.le, below_insert_lt h hi, Finset.erase_insert_of_ne h.ne]
    module
  · rw [ite_eq_right hi, ite_eq_right hl, op_f, op_f, ite_eq_right (by simp [hl, h.ne']), ite_eq_right (by simp [hi, h.ne]),
      below_insert h.le, below_insert_lt h hi, Finset.insert_comm]
    module

lemma op_anti (a : Fin n → k) (i l : Fin n) (h : i ≠ l) :
    op a i * op a l = -(op a l * op a i) := by
  rcases h.lt_or_gt with h | h
  · rw [op_anti_lt a h]; exact (neg_neg (op a i * op a l)).symm
  · exact op_anti_lt a h

theorem exists_action (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    ∃ F : CliffordAlgebra q →ₐ[k] Module.End k (W k n),
      ∀ i, F (ι q (b i)) = op (fun i => q (b i)) i :=
  exists_lift_basis (A := Module.End k (W k n)) b hb (op fun i => q (b i)) (op_sq _) (op_anti _)

/-! ### Step 4: independence -/

/-- The greatest index is added first, so no sign appears. -/
lemma op_list (a : Fin n → k) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    (l.map (op a)).prod (f ∅) = f l.toFinset := by
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := List.pairwise_cons.1 hl
    have h0 : below t.toFinset i = 0 := by
      unfold below
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      exact (hi x (List.mem_toFinset.1 hx)).not_gt
    have h1 : i ∉ t.toFinset := fun h => (hi i (List.mem_toFinset.1 h)).false
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih ht, op_f, h0, ite_eq_right h1]
    simp

lemma action_prodE (F : CliffordAlgebra q →ₐ[k] Module.End k (W k n))
    (hF : ∀ i, F (ι q (b i)) = op (fun i => q (b i)) i) (I : Finset (Fin n)) :
    F (prodE q b I) (f ∅) = f I := by
  have : F (prodE q b I) = ((I.sort (· ≤ ·)).map (op fun i => q (b i))).prod := by
    rw [prodE, listProd, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hF i
  rw [this, op_list _ _ (Finset.sortedLT_sort I).pairwise, Finset.sort_toFinset]

theorem prodE_independent (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    LinearIndependent k (prodE q b) := by
  obtain ⟨F, hF⟩ := exists_action b hb
  refine LinearIndependent.of_comp ((LinearMap.applyₗ (f ∅)).comp F.toLinearMap) ?_
  have : ⇑((LinearMap.applyₗ (f (k := k) ∅)).comp F.toLinearMap) ∘ prodE q b =
      ⇑(Finsupp.basisSingleOne (R := k) (ι := Finset (Fin n))) := by
    ext1 I
    simpa using action_prodE b F hF I
  rw [this]
  exact Basis.linearIndependent _

/-- The basis `e_I` of `C(V, q)`. -/
noncomputable def basisE (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    Basis (Finset (Fin n)) k (CliffordAlgebra q) :=
  Basis.mk (prodE_independent b hb) (prodE_span b hb).ge

@[simp] lemma basisE_apply (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) (I : Finset (Fin n)) :
    basisE b hb I = prodE q b I := by simp [basisE]

theorem finrank_eq (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    finrank k (CliffordAlgebra q) = 2 ^ n := by
  rw [finrank_eq_card_basis (basisE b hb)]; simp

lemma prodE_singleton (i : Fin n) : prodE q b {i} = ι q (b i) := by simp [prodE, listProd]

theorem ι_injective (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    Function.Injective (ι q) := by
  have h : LinearIndependent k (ι q ∘ b) := by
    have := (prodE_independent b hb).comp (fun i : Fin n => ({i} : Finset (Fin n)))
      Finset.singleton_injective
    convert this using 1
    ext1 i
    exact (prodE_singleton b i).symm
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [← b.sum_equivFun v, map_sum] at hv
  have := Fintype.linearIndependent_iff.1 h (b.equivFun v) (by simpa using hv)
  exact b.equivFun.injective (by ext i; simpa using this i)

/-- **`ring.clifford.universal.proof`**. Let `b = (e_1, …, e_n)` be an orthogonal basis.

(a) A linear `φ` with `φ(v)² = q(v)` extends in exactly one way to `C(V, q)`; and elements `a_i`
with `a_i² = q(e_i)` that anticommute give such a `φ` with `φ(e_i) = a_i`, so exactly one
homomorphism with `e_i ↦ a_i`.

(b) The products `e_I` in increasing order form a basis, the dimension is `2ⁿ`, and `V` is
contained in `C(V, q)`. -/
theorem universal (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) :
    (∀ (A : Type w) [Ring A] [Algebra k A] (φ : V →ₗ[k] A),
      (∀ v, φ v * φ v = algebraMap k A (q v)) →
        ∃! F : CliffordAlgebra q →ₐ[k] A, ∀ v, F (ι q v) = φ v) ∧
    (∀ (A : Type w) [Ring A] [Algebra k A] (a : Fin n → A),
      (∀ i, a i * a i = algebraMap k A (q (b i))) → (∀ i j, i ≠ j → a i * a j = -(a j * a i)) →
        (∀ v, b.constr k a v * b.constr k a v = algebraMap k A (q v)) ∧
        ∃! F : CliffordAlgebra q →ₐ[k] A, ∀ i, F (ι q (b i)) = a i) ∧
    (∃ B : Basis (Finset (Fin n)) k (CliffordAlgebra q),
      ∀ I, B I = ((I.sort (· ≤ ·)).map fun i => ι q (b i)).prod) ∧
    finrank k (CliffordAlgebra q) = 2 ^ n ∧ Function.Injective (ι q) := by
  refine ⟨fun A _ _ φ h => ?_, fun A _ _ a sq anti => ⟨constr_sq b hb a sq anti, ?_⟩,
    ⟨basisE b hb, fun I => basisE_apply b hb I⟩, finrank_eq b hb, ι_injective b hb⟩
  · obtain ⟨F, hF⟩ := exists_lift q φ h
    exact ⟨F, hF, fun G hG => lift_unique q fun v => (hG v).trans (hF v).symm⟩
  · obtain ⟨F, hF⟩ := exists_lift_basis b hb a sq anti
    exact ⟨F, hF, fun G hG => lift_unique_basis b fun i => (hG i).trans (hF i).symm⟩

end Arche.Lessons.CliffordAlgebras.Universal
