import Arche.Lessons.CliffordAlgebras.SharedA
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Certificate for `ring.clifford.graded.proof`: the even and odd parts, the orthogonal sum
as a graded tensor product, and the even part as a Clifford algebra. The parts `C⁰` and `C¹`
are Mathlib's `evenOdd q 0` and `evenOdd q 1`. -/

namespace Arche.Lessons.CliffordAlgebras.Graded

open CliffordAlgebra Module Universal SharedA Defs
open scoped TensorProduct

universe u v w
variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]
  (q : QuadraticForm k V)

/-! ### Step 1: the parts -/

/-- The products of the vectors in a list. -/
noncomputable def vecProd (l : List V) : CliffordAlgebra q := (l.map (ι q)).prod

lemma vecProd_mem_pow (l : List V) : vecProd q l ∈ LinearMap.range (ι q) ^ l.length := by
  induction l with
  | nil => simpa [vecProd] using Submodule.one_le.1 (le_refl (1 : Submodule k (CliffordAlgebra q)))
  | cons v t ih =>
    rw [List.length_cons, pow_succ']
    simp only [vecProd, List.map_cons, List.prod_cons]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ih

/-- Mathlib's parts are the spans of the products of an even or odd number of vectors. -/
theorem evenOdd_eq_span (i : ZMod 2) :
    evenOdd q i = Submodule.span k {x | ∃ l : List V, (l.length : ZMod 2) = i ∧ x = vecProd q l} := by
  apply le_antisymm
  · refine iSup_le fun ⟨m, hm⟩ => ?_
    have : ∀ m : ℕ, LinearMap.range (ι q) ^ m ≤
        Submodule.span k {x | ∃ l : List V, l.length = m ∧ x = vecProd q l} := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, Submodule.one_le]
        exact Submodule.subset_span ⟨[], rfl, by simp [vecProd]⟩
      | succ m ih =>
        rw [pow_succ', Submodule.mul_le]
        rintro _ ⟨v, rfl⟩ y hy
        replace hy := ih hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨l, rfl, rfl⟩ := hy
          exact Submodule.subset_span ⟨v :: l, rfl, by simp [vecProd]⟩
        | zero => simp
        | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    refine (this m).trans (Submodule.span_mono ?_)
    rintro x ⟨l, hl, rfl⟩
    exact ⟨l, by rw [hl]; exact hm, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨l, hl, rfl⟩
    exact Submodule.mem_iSup_of_mem ⟨l.length, hl⟩ (vecProd_mem_pow q l)

/-- The relations hold for `-v` too: the homomorphism `α` with `α(v) = -v`. -/
theorem exists_alpha : ∃ α : CliffordAlgebra q →ₐ[k] CliffordAlgebra q,
    ∀ v, α (ι q v) = -ι q v :=
  exists_lift q (-ι q) (fun v => by simp)

variable {q}

lemma alpha_vecProd {α : CliffordAlgebra q →ₐ[k] CliffordAlgebra q}
    (hα : ∀ v, α (ι q v) = -ι q v) (l : List V) :
    α (vecProd q l) = (-1 : k) ^ l.length • vecProd q l := by
  induction l with
  | nil => simp [vecProd]
  | cons v t ih =>
    have e : vecProd q (v :: t) = ι q v * vecProd q t := by simp [vecProd]
    rw [e, map_mul, hα, ih, List.length_cons, pow_succ]
    simp

lemma alpha_even {α : CliffordAlgebra q →ₐ[k] CliffordAlgebra q}
    (hα : ∀ v, α (ι q v) = -ι q v) {x : CliffordAlgebra q} (hx : x ∈ evenOdd q 0) : α x = x := by
  rw [evenOdd_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have : Even l.length := (ZMod.natCast_eq_zero_iff_even).1 hl
    rw [alpha_vecProd hα, this.neg_one_pow, one_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

lemma alpha_odd {α : CliffordAlgebra q →ₐ[k] CliffordAlgebra q}
    (hα : ∀ v, α (ι q v) = -ι q v) {x : CliffordAlgebra q} (hx : x ∈ evenOdd q 1) : α x = -x := by
  rw [evenOdd_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have : Odd l.length := (ZMod.natCast_eq_one_iff_odd).1 hl
    rw [alpha_vecProd hα, this.neg_one_pow, neg_smul, one_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
  | smul c x _ hx => rw [map_smul, hx, smul_neg]

variable (q)

theorem parts_disjoint (h2 : (2 : k) ≠ 0) : Disjoint (evenOdd q 0) (evenOdd q 1) := by
  obtain ⟨α, hα⟩ := exists_alpha q
  rw [Submodule.disjoint_def]
  intro x h0 h1
  have e : x = -x := (alpha_even hα h0).symm.trans (alpha_odd hα h1)
  have : (2 : k) • x = 0 := by rw [two_smul]; nth_rw 2 [e]; exact add_neg_cancel x
  exact (smul_eq_zero.1 this).resolve_left h2

lemma vecProd_append (l m : List V) : vecProd q (l ++ m) = vecProd q l * vecProd q m := by
  simp [vecProd]

/-- The rule for products. -/
theorem parts_mul {i j : ZMod 2} {x y : CliffordAlgebra q} (hx : x ∈ evenOdd q i)
    (hy : y ∈ evenOdd q j) : x * y ∈ evenOdd q (i + j) := by
  rw [evenOdd_eq_span] at hx hy ⊢
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  exact ⟨l ++ m, by simp [hl, hm], (vecProd_append q l m).symm⟩

theorem parts_top : evenOdd q 0 ⊔ evenOdd q 1 = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine Submodule.mem_sup_left ?_
    rw [Algebra.algebraMap_eq_smul_one, evenOdd_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp, by simp [vecProd]⟩)
  | ι v =>
    refine Submodule.mem_sup_right ?_
    rw [evenOdd_eq_span]
    exact Submodule.subset_span ⟨[v], by simp, by simp [vecProd]⟩
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | mul x y hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
    have e : (a + b) * (c + d) = (a * c + b * d) + (a * d + b * c) := by noncomm_ring
    rw [e]
    have h1 := parts_mul q ha hc
    have h2 := parts_mul q hb hd
    have h3 := parts_mul q ha hd
    have h4 := parts_mul q hb hc
    rw [add_zero] at h1 h4
    rw [show (1 + 1 : ZMod 2) = 0 by decide] at h2
    rw [zero_add] at h3
    exact Submodule.add_mem_sup (Submodule.add_mem _ h1 h2) (Submodule.add_mem _ h3 h4)

variable {q} {n : ℕ} (b : Basis (Fin n) k V)

lemma prodE_mem (I : Finset (Fin n)) : prodE q b I ∈ evenOdd q (I.card : ZMod 2) := by
  rw [evenOdd_eq_span]
  exact Submodule.subset_span ⟨(I.sort (· ≤ ·)).map b, by simp,
    by simp [prodE, listProd, vecProd, Function.comp_def]⟩

/-- A part is spanned by the `e_I` with the right parity of `|I|`. -/
theorem part_eq_span (h2 : (2 : k) ≠ 0) (hb : ∀ i j, i ≠ j → q.IsOrtho (b i) (b j)) (i : ZMod 2) :
    evenOdd q i = Submodule.span k (Set.range fun I : {I : Finset (Fin n) // (I.card : ZMod 2) = i} =>
      prodE q b I) := by
  set S : ZMod 2 → Submodule k (CliffordAlgebra q) := fun i => Submodule.span k
    (Set.range fun I : {I : Finset (Fin n) // (I.card : ZMod 2) = i} => prodE q b I) with hS
  have le : ∀ i, S i ≤ evenOdd q i := by
    intro i
    rw [hS, Submodule.span_le]
    rintro _ ⟨⟨I, hI⟩, rfl⟩
    exact hI ▸ prodE_mem b I
  have cases2 : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  have top : S 0 ⊔ S 1 = ⊤ := by
    rw [← top_le_iff, ← prodE_span b hb, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    rcases cases2 (I.card : ZMod 2) with h | h
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨I, h⟩, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨I, h⟩, rfl⟩)
  have dis := Submodule.disjoint_def.1 (parts_disjoint q h2)
  refine le_antisymm (fun x hx => ?_) (le i)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (top ▸ Submodule.mem_top (x := x))
  rcases cases2 i with rfl | rfl
  · have : z ∈ evenOdd q 0 := by
      have := Submodule.sub_mem _ hx (le 0 hy); rwa [add_sub_cancel_left] at this
    rw [dis z this (le 1 hz), add_zero]; exact hy
  · have : y ∈ evenOdd q 1 := by
      have := Submodule.sub_mem _ hx (le 1 hz); rwa [add_sub_cancel_right] at this
    rw [dis y (le 0 hy) this, zero_add]; exact hz

/-- Half of the subsets of a nonempty set have a given parity. -/
lemma card_parity (m : ℕ) (i : ZMod 2) :
    Fintype.card {I : Finset (Fin (m + 1)) // (I.card : ZMod 2) = i} = 2 ^ m := by
  -- Add or remove the element `0`.
  let t : Finset (Fin (m + 1)) → Finset (Fin (m + 1)) := fun I =>
    if 0 ∈ I then I.erase 0 else insert 0 I
  have tt : ∀ I, t (t I) = I := by
    intro I; by_cases h : 0 ∈ I <;> simp [t, h]
  have tc : ∀ I, ((t I).card : ZMod 2) = I.card + 1 := by
    intro I
    by_cases h : 0 ∈ I
    · have := Finset.card_erase_add_one h
      simp only [t, h, ite_true]
      rw [← this]; push_cast
      rw [add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]
    · simp [t, h, Finset.card_insert_of_notMem h]
  have two : ∀ j : ZMod 2, j + 1 + 1 = j := by decide
  have ex : ∀ j : ZMod 2, Fintype.card {I : Finset (Fin (m + 1)) // (I.card : ZMod 2) = j} =
      Fintype.card {I : Finset (Fin (m + 1)) // (I.card : ZMod 2) = j + 1} := fun j =>
    Fintype.card_congr
      { toFun := fun I => ⟨t I, by rw [tc, I.2]⟩
        invFun := fun I => ⟨t I, by rw [tc, I.2, two]⟩
        left_inv := fun I => Subtype.ext (tt I)
        right_inv := fun I => Subtype.ext (tt I) }
  have tot : Fintype.card {I : Finset (Fin (m + 1)) // (I.card : ZMod 2) = i} +
      Fintype.card {I : Finset (Fin (m + 1)) // (I.card : ZMod 2) = i + 1} = 2 ^ (m + 1) := by
    have c := Fintype.card_subtype_compl (fun I : Finset (Fin (m + 1)) => (I.card : ZMod 2) = i)
    have e : Fintype.card {I : Finset (Fin (m + 1)) // ¬ (I.card : ZMod 2) = i} =
        Fintype.card {I : Finset (Fin (m + 1)) // (I.card : ZMod 2) = i + 1} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun I => ?_)
      generalize (I.card : ZMod 2) = a
      clear * -
      revert a i; decide
    have le := Fintype.card_subtype_le (fun I : Finset (Fin (m + 1)) => (I.card : ZMod 2) = i)
    rw [Fintype.card_finset, Fintype.card_fin] at c le
    omega
  have := ex i
  rw [pow_succ] at tot
  omega

/-- For `n ≥ 1` both parts have the dimension `2 ^ (n - 1)`. -/
theorem finrank_part [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (q : QuadraticForm k V)
    (pos : 1 ≤ finrank k V) (i : ZMod 2) : finrank k (evenOdd q i) = 2 ^ (finrank k V - 1) := by
  obtain ⟨b, hb⟩ := exists_ortho h2 q
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 pos)
  have li : LinearIndependent k (fun I : {I : Finset (Fin (finrank k V)) //
      (I.card : ZMod 2) = i} => prodE q b I) :=
    (prodE_independent b hb).comp _ Subtype.val_injective
  rw [part_eq_span b h2 hb i, finrank_span_eq_card li]
  have := card_parity m i
  rw [hm]
  simpa using this

/-! ### Step 2: orthogonal sums -/

section Sum
variable {W : Type w} [AddCommGroup W] [Module k W] (q) (q' : QuadraticForm k W)

local notation "GT" => evenOdd q ᵍ⊗[k] evenOdd q'

/-- The rule for signs. -/
lemma sign_rule {j l : ZMod 2} (a : CliffordAlgebra q) {b : CliffordAlgebra q'}
    (hb : b ∈ evenOdd q' j) {a' : CliffordAlgebra q} (ha : a' ∈ evenOdd q l)
    (b' : CliffordAlgebra q') :
    (a ᵍ⊗ₜ[k] b * a' ᵍ⊗ₜ[k] b' : GT) =
      (-1 : k) ^ (j.val * l.val) • ((a * a') ᵍ⊗ₜ[k] (b * b') : GT) := by
  have h := GradedTensorProduct.tmul_coe_mul_coe_tmul (R := k) (evenOdd q) (evenOdd q') a
    ⟨b, hb⟩ ⟨a', ha⟩ b'
  rw [h]
  have cases2 : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  rcases cases2 j with rfl | rfl <;> rcases cases2 l with rfl | rfl <;>
    simp [ZMod.val_one, Units.smul_def]

/-- `(v ⊗ 1 + 1 ⊗ w)² = q(v) + q'(w)`. -/
lemma sum_vec_sq (v : V) (w : W) :
    ((ι q v ᵍ⊗ₜ[k] 1 + 1 ᵍ⊗ₜ[k] ι q' w : GT)) * (ι q v ᵍ⊗ₜ[k] 1 + 1 ᵍ⊗ₜ[k] ι q' w) =
      algebraMap k _ (q v + q' w) := by
  have one : (1 : CliffordAlgebra q) ∈ evenOdd q 0 := SetLike.GradedOne.one_mem
  have one' : (1 : CliffordAlgebra q') ∈ evenOdd q' 0 := SetLike.GradedOne.one_mem
  have hv := ι_mem_evenOdd_one q v
  have hw := ι_mem_evenOdd_one q' w
  rw [add_mul, mul_add, mul_add, sign_rule q q' _ one' hv, sign_rule q q' _ one' one,
    sign_rule q q' _ hw hv, sign_rule q q' _ hw one, map_add,
    GradedTensorProduct.algebraMap_def, GradedTensorProduct.algebraMap_def']
  simp [ZMod.val_one]

theorem sum_equiv [FiniteDimensional k V] [FiniteDimensional k W] (h2 : (2 : k) ≠ 0) :
    ∃ T : CliffordAlgebra (q.prod q') ≃ₐ[k] GT,
      ∀ v w, T (ι (q.prod q') (v, w)) = ι q v ᵍ⊗ₜ[k] 1 + 1 ᵍ⊗ₜ[k] ι q' w := by
  let L := (GradedTensorProduct.includeLeft (evenOdd q) (evenOdd q')).toLinearMap ∘ₗ ι q
  let R := (GradedTensorProduct.includeRight (evenOdd q) (evenOdd q')).toLinearMap ∘ₗ ι q'
  obtain ⟨F, hF⟩ := exists_lift (q.prod q') (LinearMap.coprod L R)
    (fun x => by simpa [L, R] using sum_vec_sq q q' x.1 x.2)
  have hF' : ∀ v w, F (ι (q.prod q') (v, w)) = ι q v ᵍ⊗ₜ[k] 1 + 1 ᵍ⊗ₜ[k] ι q' w := by
    intro v w; rw [hF]; simp [L, R]
  -- The image contains `a ⊗ 1` and `1 ⊗ b`.
  have left : ∀ a : CliffordAlgebra q, (a ᵍ⊗ₜ[k] 1 : GT) ∈ F.range := by
    intro a
    change GradedTensorProduct.includeLeft (evenOdd q) (evenOdd q') a ∈ F.range
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact F.range.algebraMap_mem r
    | ι v => exact ⟨ι _ (v, 0), by simp [hF, L, R]⟩
    | mul x y hx hy => rw [map_mul]; exact F.range.mul_mem hx hy
    | add x y hx hy => rw [map_add]; exact F.range.add_mem hx hy
  have right : ∀ a : CliffordAlgebra q', (1 ᵍ⊗ₜ[k] a : GT) ∈ F.range := by
    intro a
    change GradedTensorProduct.includeRight (evenOdd q) (evenOdd q') a ∈ F.range
    induction a using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact F.range.algebraMap_mem r
    | ι v => exact ⟨ι _ (0, v), by simp [hF, L, R]⟩
    | mul x y hx hy => rw [map_mul]; exact F.range.mul_mem hx hy
    | add x y hx hy => rw [map_add]; exact F.range.add_mem hx hy
  have surj : Function.Surjective F := by
    intro x
    obtain ⟨x, rfl⟩ := (GradedTensorProduct.of k (evenOdd q) (evenOdd q')).surjective x
    change _ ∈ F.range
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have := F.range.mul_mem (left a) (right b)
      rwa [GradedTensorProduct.tmul_one_mul_one_tmul] at this
    | add x y hx hy => rw [map_add]; exact F.range.add_mem hx hy
  have d : finrank k (CliffordAlgebra (q.prod q')) = finrank k GT := by
    rw [← (GradedTensorProduct.of k (evenOdd q) (evenOdd q')).finrank_eq,
      finrank_tensorProduct, finrank_clifford h2, finrank_clifford h2, finrank_clifford h2,
      finrank_prod, pow_add]
  obtain ⟨T, hT⟩ := equiv_of_surj F surj d (by rw [finrank_clifford h2]; positivity)
  exact ⟨T, fun v w => (hT _).trans (hF' v w)⟩

/-- Over a field a pure tensor of nonzero vectors is nonzero. -/
lemma tmul_ne {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₜ[k] b ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k a).1 ha)
  obtain ⟨g, hg⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k b).1 hb)
  have := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map f g) h
  exact mul_ne_zero hf hg (by simpa using this)

/-- For the usual tensor product there is not even a homomorphism with these values, because
`v ⊗ 1` and `1 ⊗ w` commute. -/
theorem usual_false [FiniteDimensional k V] [FiniteDimensional k W] (h2 : (2 : k) ≠ 0)
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    ¬ ∃ F : CliffordAlgebra (q.prod q') →ₐ[k] CliffordAlgebra q ⊗[k] CliffordAlgebra q',
      ∀ v w, F (ι (q.prod q') (v, w)) = ι q v ⊗ₜ 1 + 1 ⊗ₜ ι q' w := by
  rintro ⟨F, hF⟩
  have anti : ι (q.prod q') (v, 0) * ι (q.prod q') (0, w) =
      -(ι (q.prod q') (0, w) * ι (q.prod q') (v, 0)) :=
    ι_mul_ι_comm_of_isOrtho (QuadraticMap.IsOrtho.inl_inr v w)
  have h := congrArg F anti
  rw [map_neg, map_mul, map_mul, hF, hF] at h
  simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h
  have z : (2 : k) • (ι q v ⊗ₜ[k] ι q' w) = 0 := by
    rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  have z := (smul_eq_zero.1 z).resolve_left h2
  obtain ⟨b, hb⟩ := exists_ortho h2 q
  obtain ⟨b', hb'⟩ := exists_ortho h2 q'
  have i1 : ι q v ≠ 0 := fun h => hv (ι_injective b hb (by simpa using h))
  have i2 : ι q' w ≠ 0 := fun h => hw (ι_injective b' hb' (by simpa using h))
  exact tmul_ne i1 i2 z

end Sum

/-! ### Step 3: the even part -/

/-- The even part is generated by products of two vectors. -/
lemma even_le (S : Subalgebra k (CliffordAlgebra q)) (h : ∀ v w, ι q v * ι q w ∈ S)
    {x : CliffordAlgebra q} (hx : x ∈ even q) : x ∈ S := by
  replace hx : x ∈ evenOdd q 0 := hx
  induction x, hx using even_induction with
  | algebraMap r => exact S.algebraMap_mem r
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | ι_mul_ι_mul v w x _ hx => exact S.mul_mem (h v w) hx

/-- Part (c), for a space `U` that is mapped to the vectors orthogonal to `v`. -/
theorem even_equiv_of [FiniteDimensional k V] {U : Type w} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] (h2 : (2 : k) ≠ 0) (p : QuadraticForm k U) (j : U →ₗ[k] V) (v : V)
    (hv : q v ≠ 0) (hp : ∀ u, p u = -q v * q (j u)) (ho : ∀ u, q.IsOrtho (j u) v)
    (hs : ∀ x : V, ∃ (c : k) (u : U), x = c • v + j u) (hd : finrank k V = finrank k U + 1) :
    ∃ ψ : CliffordAlgebra p ≃ₐ[k] even q,
      ∀ u, (ψ (ι p u) : CliffordAlgebra q) = ι q v * ι q (j u) := by
  have anti : ∀ u, ι q (j u) * ι q v = -(ι q v * ι q (j u)) := fun u =>
    ι_mul_ι_comm_of_isOrtho (ho u)
  -- `(v u) (v u') = -q(v) u u'`
  have key : ∀ u u', (ι q v * ι q (j u)) * (ι q v * ι q (j u')) =
      (-q v) • (ι q (j u) * ι q (j u')) := by
    intro u u'
    calc _ = ι q v * (ι q (j u) * ι q v) * ι q (j u') := by noncomm_ring
      _ = -((ι q v * ι q v) * (ι q (j u) * ι q (j u'))) := by rw [anti]; noncomm_ring
      _ = _ := by rw [ι_sq_scalar, ← Algebra.smul_def, neg_smul]
  let φ : U →ₗ[k] even q := LinearMap.codRestrict (Subalgebra.toSubmodule (even q))
    (LinearMap.mulLeft k (ι q v) ∘ₗ ι q ∘ₗ j) (fun u => ι_mul_ι_mem_evenOdd_zero q v (j u))
  have φv : ∀ u, (φ u : CliffordAlgebra q) = ι q v * ι q (j u) := fun u => rfl
  obtain ⟨ψ, hψ⟩ := exists_lift p φ (fun u => by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, φv, key, ι_sq_scalar, hp, Subalgebra.coe_algebraMap, map_mul,
      ← Algebra.smul_def])
  -- The image in `C(V, q)`.
  let S : Subalgebra k (CliffordAlgebra q) := ((even q).val.comp ψ).range
  have vu : ∀ u, ι q v * ι q (j u) ∈ S := fun u => ⟨ι p u, by simp [hψ, φv]⟩
  have uv : ∀ u, ι q (j u) * ι q v ∈ S := fun u => by rw [anti]; exact S.neg_mem (vu u)
  have uu : ∀ u u', ι q (j u) * ι q (j u') ∈ S := by
    intro u u'
    have := S.smul_mem (S.mul_mem (vu u) (vu u')) (-q v)⁻¹
    rwa [key, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hv), one_smul] at this
  have vv : ι q v * ι q v ∈ S := by rw [ι_sq_scalar]; exact S.algebraMap_mem _
  have all : ∀ x y, ι q x * ι q y ∈ S := by
    intro x y
    obtain ⟨c, u, rfl⟩ := hs x
    obtain ⟨d, u', rfl⟩ := hs y
    have e : ι q (c • v + j u) * ι q (d • v + j u') = (c * d) • (ι q v * ι q v) +
        c • (ι q v * ι q (j u')) + d • (ι q (j u) * ι q v) + ι q (j u) * ι q (j u') := by
      simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [e]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem vv _) (S.smul_mem (vu _) _))
      (S.smul_mem (uv _) _)) (uu _ _)
  have surj : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := even_le S all hx
    exact ⟨y, Subtype.ext hy⟩
  have d : finrank k (CliffordAlgebra p) = finrank k (even q) := by
    have := finrank_part h2 q (by omega) 0
    rw [finrank_clifford h2, show finrank k (even q) = finrank k (evenOdd q 0) from rfl, this, hd]
    rfl
  obtain ⟨T, hT⟩ := equiv_of_surj ψ surj d (by rw [finrank_clifford h2]; positivity)
  exact ⟨T, fun u => by rw [hT, hψ]; rfl⟩

/-- The vectors orthogonal to `v`. -/
def perp (q : QuadraticForm k V) (v : V) : Submodule k V := LinearMap.ker (q.polarBilin v)

lemma mem_perp {v u : V} : u ∈ perp q v ↔ q.IsOrtho v u := ortho_iff.symm

theorem even_equiv [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (q : QuadraticForm k V) (v : V)
    (hv : q v ≠ 0) :
    ∃ ψ : CliffordAlgebra ((-q v) • q.comp (perp q v).subtype) ≃ₐ[k] even q,
      ∀ u, (ψ (ι _ u) : CliffordAlgebra q) = ι q v * ι q u := by
  have pv : q.polarBilin v v = 2 * q v := by
    simp [QuadraticMap.polar_self]
  have ne : q.polarBilin v v ≠ 0 := by rw [pv]; exact mul_ne_zero h2 hv
  refine even_equiv_of h2 _ (perp q v).subtype v hv (fun u => by simp) (fun u => ?_)
    (fun x => ?_) ?_
  · exact (mem_perp.1 u.2).symm
  · refine ⟨q.polarBilin v x / q.polarBilin v v,
      ⟨x - (q.polarBilin v x / q.polarBilin v v) • v, ?_⟩, by simp⟩
    rw [perp, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ne, sub_self]
  · have : q.polarBilin v ≠ 0 := fun h => ne (by rw [h]; rfl)
    exact (Module.Dual.finrank_ker_add_one_of_ne_zero this).symm

/-- `ℝⁿ` in `ℝⁿ⁺¹`, with the last coordinate `0`. -/
noncomputable def incl (n : ℕ) : E n →ₗ[ℝ] E (n + 1) where
  toFun u := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) u 0)
  map_add' u u' := by ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  map_smul' c u := by ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

@[simp] lemma incl_last (n : ℕ) (u : E n) : incl n u (Fin.last n) = 0 := by simp [incl]
@[simp] lemma incl_castSucc (n : ℕ) (u : E n) (i : Fin n) : incl n u i.castSucc = u i := by
  simp [incl]

lemma incl_norm (n : ℕ) (u : E n) : ‖incl n u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

lemma incl_single (n : ℕ) (i : Fin n) :
    incl n (EuclideanSpace.single i 1) = EuclideanSpace.single i.castSucc 1 := by
  ext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp [(Fin.castSucc_lt_last i).ne']
  · simp

/-- `C_n ≅ C⁰_{n+1}`, with `e_i ↦ e_{n+1} e_i`. -/
theorem even_C (n : ℕ) : ∃ ψ : C n ≃ₐ[ℝ] even (negForm (n + 1)),
    ∀ i, (ψ (e i) : C (n + 1)) = e (Fin.last n) * e i.castSucc := by
  obtain ⟨ψ, h⟩ := even_equiv_of (q := negForm (n + 1)) two_ne_zero (negForm n) (incl n)
    (EuclideanSpace.single (Fin.last n) 1) (by simp) (fun u => by simp [incl_norm])
    (fun u => negForm_ortho (by simp [EuclideanSpace.inner_single_right]))
    (fun x => ⟨x (Fin.last n), WithLp.toLp 2 fun i => x i.castSucc, by
      ext l; refine Fin.lastCases ?_ (fun l => ?_) l
      · simp
      · simp [(Fin.castSucc_lt_last l).ne]⟩)
    (by simp)
  exact ⟨ψ, fun i => by rw [e, h, incl_single]; rfl⟩

/-- **`ring.clifford.graded.proof`**. All parts of the statement for quadratic spaces of finite
dimension over a field with `2 ≠ 0`. -/
theorem graded [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (q : QuadraticForm k V) :
    -- the parts are the spans of products of an even and of an odd number of vectors
    (∀ i, evenOdd q i =
      Submodule.span k {x | ∃ l : List V, (l.length : ZMod 2) = i ∧ x = (l.map (ι q)).prod}) ∧
    -- (a)
    (IsCompl (evenOdd q 0) (evenOdd q 1) ∧
      (∀ i j, evenOdd q i * evenOdd q j ≤ evenOdd q (i + j)) ∧
      Subalgebra.toSubmodule (even q) = evenOdd q 0 ∧
      (1 ≤ finrank k V → finrank k (evenOdd q 0) = 2 ^ (finrank k V - 1) ∧
        finrank k (evenOdd q 1) = 2 ^ (finrank k V - 1))) ∧
    -- (b)
    (∀ (W : Type w) [AddCommGroup W] [Module k W] [FiniteDimensional k W] (q' : QuadraticForm k W),
      (∀ (j l : ZMod 2) (a a' : CliffordAlgebra q) (b b' : CliffordAlgebra q'),
        b ∈ evenOdd q' j → a' ∈ evenOdd q l →
        (a ᵍ⊗ₜ[k] b * a' ᵍ⊗ₜ[k] b' : evenOdd q ᵍ⊗[k] evenOdd q') =
          (-1 : k) ^ (j.val * l.val) • (a * a') ᵍ⊗ₜ[k] (b * b')) ∧
      (∃ T : CliffordAlgebra (q.prod q') ≃ₐ[k] evenOdd q ᵍ⊗[k] evenOdd q',
        ∀ v w, T (ι (q.prod q') (v, w)) = ι q v ᵍ⊗ₜ[k] 1 + 1 ᵍ⊗ₜ[k] ι q' w) ∧
      -- the last remark: this fails for the usual tensor product
      (Nontrivial V → Nontrivial W →
        ¬ ∃ F : CliffordAlgebra (q.prod q') →ₐ[k] CliffordAlgebra q ⊗[k] CliffordAlgebra q',
          ∀ v w, F (ι (q.prod q') (v, w)) = ι q v ⊗ₜ 1 + 1 ⊗ₜ ι q' w)) ∧
    -- (c)
    (∀ v, q v ≠ 0 → ∃ ψ : CliffordAlgebra ((-q v) • q.comp (perp q v).subtype) ≃ₐ[k] even q,
      ∀ u, (ψ (ι _ u) : CliffordAlgebra q) = ι q v * ι q u) ∧
    (∀ n, Nonempty (even (negForm (n + 1)) ≃ₐ[ℝ] C n)) := by
  refine ⟨evenOdd_eq_span q, ⟨⟨parts_disjoint q h2, codisjoint_iff.2 (parts_top q)⟩,
    fun i j => Submodule.mul_le.2 fun x hx y hy => parts_mul q hx hy, rfl,
    fun pos => ⟨finrank_part h2 q pos 0, finrank_part h2 q pos 1⟩⟩,
    fun W _ _ _ q' => ⟨fun j l a a' b b' hb ha => sign_rule q q' a hb ha b',
      sum_equiv q q' h2, fun hV hW => ?_⟩, fun v hv => even_equiv h2 q v hv, fun n => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact usual_false q q' h2 hv hw
  · obtain ⟨ψ, -⟩ := even_C n
    exact ⟨ψ.symm⟩

end Arche.Lessons.CliffordAlgebras.Graded
