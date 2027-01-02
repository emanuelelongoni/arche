import Mathlib.ModelTheory.Satisfiability
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic

/-! The rational and the real numbers with addition have the same true sentences. -/

namespace Arche.Lessons.Next.N8Compact.RationalsReals

open FirstOrder FirstOrder.Language Cardinal BoundedFormula Module

/-- The symbols `+` and `0`. -/
inductive Op : ℕ → Type
  | add : Op 2
  | zero : Op 0

/-- The language that has only the symbols `+` and `0`. -/
def sums : Language.{0, 0} := ⟨Op, fun _ => Empty⟩

/-- `+` and `0` denote the addition and the zero of `M`. -/
@[reducible] def structOf (M : Type) [Add M] [Zero M] : sums.Structure M where
  funMap f x := match f with
    | Op.add => x 0 + x 1
    | Op.zero => 0
  RelMap r _ := nomatch r

attribute [local instance] structOf

instance (α : Type) : Add (sums.Term α) :=
  ⟨Functions.apply₂ (L := sums) (Op.add : sums.Functions 2)⟩
instance (α : Type) : Zero (sums.Term α) :=
  ⟨Constants.term (L := sums) (Op.zero : sums.Functions 0)⟩

/-- The sum `y + ⋯ + y` with `n` summands. -/
def times {M : Type} [Add M] [Zero M] : ℕ → M → M
  | 0, _ => 0
  | 1, y => y
  | n + 2, y => times (n + 1) y + y

section
variable {M : Type} [Add M] [Zero M] {α : Type}

@[simp] theorem realize_add (v : α → M) (t s : sums.Term α) :
    (t + s).realize v = t.realize v + s.realize v := rfl
@[simp] theorem realize_zero (v : α → M) : (0 : sums.Term α).realize v = 0 := rfl
@[simp] theorem realize_times (v : α → M) (t : sums.Term α) :
    ∀ n, (times n t).realize v = times n (t.realize v)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [times, realize_times v t (n + 1)]
end

theorem times_eq {G : Type} [AddCommGroup G] (y : G) : ∀ n, times n y = n • y
  | 0 => (zero_nsmul y).symm
  | 1 => (one_nsmul y).symm
  | n + 2 => by rw [times, times_eq y (n + 1), ← succ_nsmul]

/-- Names for the axioms in step 2. The number `n` of `div` stands for `n + 2`. -/
inductive Ax
  | assoc | comm | zeroAdd | neg | nonzero
  | div (n : ℕ)

/-- The axioms of commutative groups, "there is `x ≠ 0`", and for each `n ≥ 2` "for every `x` there
is exactly one `y` with `y + ⋯ + y = x`". -/
def Ax.sentence : Ax → sums.Sentence
  | .assoc => ∀' ∀' ∀' (((&0 + &1) + &2 : sums.Term (Empty ⊕ Fin 3)) =' (&0 + (&1 + &2)))
  | .comm => ∀' ∀' ((&0 + &1 : sums.Term (Empty ⊕ Fin 2)) =' (&1 + &0))
  | .zeroAdd => ∀' ((0 + &0 : sums.Term (Empty ⊕ Fin 1)) =' &0)
  | .neg => ∀' ∃' ((&1 + &0 : sums.Term (Empty ⊕ Fin 2)) =' 0)
  | .nonzero => ∃' ∼((&0 : sums.Term (Empty ⊕ Fin 1)) =' 0)
  | .div n => ∀' ∃' ((times (n + 2) (&1 : sums.Term (Empty ⊕ Fin 2)) =' &0) ⊓
      ∀' ((times (n + 2) (&2 : sums.Term (Empty ⊕ Fin 3)) =' &0) ⟹ (&2 =' &1)))

/-- What the axioms say. -/
def Ax.Holds (M : Type) [Add M] [Zero M] : Ax → Prop
  | .assoc => ∀ x y z : M, x + y + z = x + (y + z)
  | .comm => ∀ x y : M, x + y = y + x
  | .zeroAdd => ∀ x : M, 0 + x = x
  | .neg => ∀ x : M, ∃ y, y + x = 0
  | .nonzero => ∃ x : M, x ≠ 0
  | .div n => ∀ x : M, ∃ y, times (n + 2) y = x ∧ ∀ z, times (n + 2) z = x → z = y

theorem realize_ax {M : Type} [Add M] [Zero M] (a : Ax) : M ⊨ a.sentence ↔ a.Holds M := by
  cases a <;> simp [Ax.sentence, Ax.Holds, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- The theory `T` of step 2. -/
def T : sums.Theory := Set.range Ax.sentence

/-- Multiplication by each `n ≥ 1` can be undone in exactly one way. -/
def Divides (G : Type) [AddCommGroup G] : Prop := ∀ n : ℕ, n ≠ 0 → ∀ x : G, ∃! y, n • y = x

theorem models_group {G : Type} [AddCommGroup G] : G ⊨ T ↔ (∃ x : G, x ≠ 0) ∧ Divides G := by
  have key : G ⊨ T ↔ ∀ a : Ax, a.Holds G := by
    rw [Theory.model_iff]
    exact ⟨fun h a => (realize_ax a).mp (h _ ⟨a, rfl⟩),
      by rintro h _ ⟨a, rfl⟩; exact (realize_ax a).mpr (h a)⟩
  rw [key]
  constructor
  · refine fun h => ⟨h .nonzero, fun n hn x => ?_⟩
    match n, hn with
    | 1, _ => exact ⟨x, one_nsmul x, fun y hy => by simpa using hy⟩
    | n + 2, _ =>
      obtain ⟨y, hy, hu⟩ := h (.div n) x
      simp only [times_eq] at hy hu
      exact ⟨y, hy, hu⟩
  · rintro ⟨h0, hd⟩ (_ | _ | _ | _ | _ | n)
    · exact add_assoc
    · exact add_comm
    · exact zero_add
    · exact fun x => ⟨-x, neg_add_cancel x⟩
    · exact h0
    · intro x
      obtain ⟨y, hy, hu⟩ := hd (n + 2) (by omega) x
      simp only [times_eq]
      exact ⟨y, hy, hu⟩

/-- A model of `T` is a commutative group, with the operations that the symbols denote. -/
theorem group_of_model (M : Type) [s : sums.Structure M] (h : M ⊨ T) :
    ∃ _ : AddCommGroup M, structOf M = s := by
  let a : Add M := ⟨fun x y => Structure.funMap (L := sums) (Op.add : sums.Functions 2) ![x, y]⟩
  let z : Zero M := ⟨Structure.funMap (L := sums) (Op.zero : sums.Functions 0) ![]⟩
  have e : structOf M = s := by
    apply Language.Structure.ext
    · funext n f x
      cases f
      · change Structure.funMap (L := sums) (Op.add : sums.Functions 2) ![x 0, x 1] = _
        congr 1
        funext i; fin_cases i <;> rfl
      · change Structure.funMap (L := sums) (Op.zero : sums.Functions 0) ![] = _
        congr 1
        exact Subsingleton.elim _ _
    · funext n r; cases r
  have ax (b : Ax) : b.Holds M := by
    rw [← realize_ax, e]
    exact Theory.realize_sentence_of_mem T ⟨b, rfl⟩
  choose neg hneg using ax .neg
  let i : Neg M := ⟨neg⟩
  let g : AddGroup M := AddGroup.ofLeftAxioms (ax .assoc) (ax .zeroAdd) hneg
  exact ⟨{ g with add_comm := ax .comm }, e⟩

/-- Step 2: one can multiply by fractions, and a commutative group in which multiplication by each
`n ≥ 1` can be undone in one way becomes a vector space over `ℚ`. -/
theorem vector_space {V : Type} [AddCommGroup V] (h : Divides V) : Nonempty (Module ℚ V) := by
  have inj (n : ℕ) (hn : n ≠ 0) {a b : V} (e : (n : ℤ) • a = (n : ℤ) • b) : a = b := by
    rw [natCast_zsmul, natCast_zsmul] at e
    exact (h n hn (n • b)).unique e rfl
  choose d hd _ using h
  let f (q : ℚ) (x : V) : V := q.num • d q.den q.den_nz x
  -- `f q x` is `(k/m) x` for every way to write `q = k/m`
  have key (q : ℚ) (x : V) (k : ℤ) (m : ℕ) (hm : m ≠ 0) (hq : q = k / m) :
      (m : ℤ) • f q x = k • x := by
    have hden : (q.den : ℤ) • f q x = q.num • x := by
      change (q.den : ℤ) • q.num • d q.den q.den_nz x = _
      rw [smul_comm, natCast_zsmul, hd]
    have hc : q.num * m = k * q.den := by
      have h1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      have h2 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have h3 : (q.num : ℚ) / q.den = k / m := by rw [Rat.num_div_den, hq]
      rw [div_eq_div_iff h1 h2] at h3
      exact_mod_cast h3
    apply inj q.den q.den_nz
    rw [smul_comm, hden, smul_smul, smul_smul, mul_comm, hc, mul_comm]
  have own (q : ℚ) (x : V) : (q.den : ℤ) • f q x = q.num • x :=
    key q x _ _ q.den_nz (Rat.num_div_den q).symm
  refine ⟨{ smul := f, mul_smul := ?_, one_smul := ?_, smul_zero := ?_, smul_add := ?_,
            add_smul := ?_, zero_smul := ?_ }⟩
  · intro q r x
    change f (q * r) x = f q (f r x)
    apply inj (q.den * r.den) (Nat.mul_ne_zero q.den_nz r.den_nz)
    rw [key (q * r) x (q.num * r.num) (q.den * r.den) (Nat.mul_ne_zero q.den_nz r.den_nz)
      (by push_cast; rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den])]
    rw [Nat.cast_mul, mul_smul q.num, mul_comm, mul_smul, own, smul_comm (r.den : ℤ) q.num, own]
  · intro x
    change f 1 x = x
    simpa using key 1 x 1 1 one_ne_zero (by simp)
  · intro q
    change f q 0 = 0
    apply inj q.den q.den_nz
    rw [own, smul_zero, smul_zero]
  · intro q x y
    change f q (x + y) = f q x + f q y
    apply inj q.den q.den_nz
    rw [smul_add, own, own, own, smul_add]
  · intro q r x
    change f (q + r) x = f q x + f r x
    have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    apply inj (q.den * r.den) (Nat.mul_ne_zero q.den_nz r.den_nz)
    rw [key (q + r) x (q.num * r.den + r.num * q.den) (q.den * r.den)
      (Nat.mul_ne_zero q.den_nz r.den_nz) (by
        push_cast
        rw [add_div, mul_div_mul_right _ _ hr, mul_comm (q.den : ℚ), mul_div_mul_right _ _ hq,
          Rat.num_div_den, Rat.num_div_den])]
    have e1 : ((q.den * r.den : ℕ) : ℤ) • f q x = (q.num * r.den) • x := by
      rw [Nat.cast_mul, mul_comm, mul_smul, own, smul_smul, mul_comm]
    have e2 : ((q.den * r.den : ℕ) : ℤ) • f r x = (r.num * q.den) • x := by
      rw [Nat.cast_mul, mul_smul, own, smul_smul, mul_comm]
    rw [smul_add, e1, e2, add_smul]
  · intro x
    change f 0 x = 0
    simpa using key 0 x 0 1 one_ne_zero (by simp)

/-- Step 3: a basis of a vector space over `ℚ` of the size of `ℝ` has the size of `ℝ`, since
each vector is given by a finite sequence of elements of `B × ℚ`. -/
theorem basis_size {V B : Type} [AddCommGroup V] [Module ℚ V] (b : Basis B ℚ V)
    (hV : #V = 𝔠) : #B = 𝔠 := by
  have onto : Function.Surjective fun l : List (B × ℚ) => (l.map fun p => p.2 • b p.1).sum := by
    intro v
    refine ⟨(b.repr v).support.toList.map fun i => (i, b.repr v i), ?_⟩
    simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
    exact b.linearCombination_repr v
  have h1 : 𝔠 ≤ max ℵ₀ #(B × ℚ) := hV ▸ (mk_le_of_surjective onto).trans (mk_list_le_max _)
  have h2 : 𝔠 ≤ #(B × ℚ) := (le_max_iff.mp h1).resolve_left aleph0_lt_continuum.not_ge
  -- if `B` were finite or countable, `V` would be countable
  have hB : ℵ₀ ≤ #B := by
    by_contra hc
    have : Countable B := mk_le_aleph0_iff.mp (not_le.mp hc).le
    exact (h2.trans (mk_le_aleph0 (α := B × ℚ))).not_gt aleph0_lt_continuum
  apply le_antisymm
  · rw [← hV]; exact mk_le_of_injective b.injective
  · rwa [mk_prod, lift_id, lift_id, Cardinal.mkRat, mul_aleph0_eq hB] at h2

/-- Step 3: a bijection between bases extends to an isomorphism. -/
theorem isomorphic {V W : Type} [AddCommGroup V] [AddCommGroup W] (hV : Divides V)
    (hW : Divides W) (cV : #V = 𝔠) (cW : #W = 𝔠) : Nonempty (V ≃+ W) := by
  obtain ⟨_⟩ := vector_space hV
  obtain ⟨_⟩ := vector_space hW
  let b := Basis.ofVectorSpace ℚ V
  let c := Basis.ofVectorSpace ℚ W
  obtain ⟨σ⟩ := Cardinal.eq.mp ((basis_size b cV).trans (basis_size c cW).symm)
  exact ⟨(b.equiv c σ).toAddEquiv⟩

theorem divides_field (K : Type) [Field K] [CharZero K] : Divides K := by
  intro n hn x
  have h : (n : K) ≠ 0 := by exact_mod_cast hn
  refine ⟨x / n, ?_, fun y hy => ?_⟩
  · simp only [nsmul_eq_mul]; field_simp
  · rw [← hy, nsmul_eq_mul]; field_simp

theorem models_field (K : Type) [Field K] [CharZero K] : K ⊨ T :=
  models_group.mpr ⟨⟨1, one_ne_zero⟩, divides_field K⟩

/-- Step 3: any two models of `T` of the size of `ℝ` are isomorphic. -/
theorem categorical : Cardinal.Categorical.{0, 0, 0} 𝔠 T := by
  rintro ⟨M⟩ ⟨N⟩ hM hN
  rename_i sM mM _ sN mN _
  obtain ⟨gM, rfl⟩ := group_of_model M mM
  obtain ⟨gN, rfl⟩ := group_of_model N mN
  obtain ⟨e⟩ := isomorphic (models_group.mp mM).2 (models_group.mp mN).2 hM hN
  refine ⟨{ e.toEquiv with map_fun' := ?_, map_rel' := fun r => nomatch r }⟩
  intro n f x
  cases f
  · exact map_add e _ _
  · exact map_zero e

/-- Step 3, by `logic.models.vaught`: the theory `T` is complete. -/
theorem complete : T.IsComplete := by
  refine categorical.isComplete 𝔠 T aleph0_le_continuum ?_ ?_ ?_
  · have hf : Finite (Σ n, sums.Functions n) := by
      refine Finite.of_surjective (fun b : Bool => (if b then ⟨2, Op.add⟩ else ⟨0, Op.zero⟩ :
        Σ n, sums.Functions n)) ?_
      rintro ⟨_, _ | _⟩
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    have hr : IsEmpty (Σ n, sums.Relations n) := ⟨fun x => nomatch x.2⟩
    have : Finite sums.Symbols := by unfold Language.Symbols; infer_instance
    have h : sums.card ≤ ℵ₀ := (mk_lt_aleph0 _).le
    simpa using h.trans aleph0_le_continuum
  · have := models_field ℚ
    exact Theory.Model.isSatisfiable ℚ
  · rintro ⟨M⟩
    rename_i s m _
    obtain ⟨g, rfl⟩ := group_of_model M m
    obtain ⟨⟨x, hx⟩, hd⟩ := models_group.mp m
    obtain ⟨_⟩ := vector_space hd
    exact Infinite.of_injective (fun q : ℚ => q • x) (smul_left_injective ℚ hx)

/-- Step 4: each sentence of `T` is true in the groups of order `p`, if `p` is a large prime. -/
theorem large_primes {ψ : sums.Sentence} (hψ : ψ ∈ T) :
    ∀ᶠ p in Filter.atTop, p.Prime → ∀ (G : Type) [AddCommGroup G], Nat.card G = p → G ⊨ ψ := by
  obtain ⟨a, rfl⟩ := hψ
  have triv (G : Type) [AddCommGroup G] : (Ax.Holds G .assoc ∧ Ax.Holds G .comm) ∧
      Ax.Holds G .zeroAdd ∧ Ax.Holds G .neg :=
    ⟨⟨add_assoc, add_comm⟩, zero_add, fun x => ⟨-x, neg_add_cancel x⟩⟩
  simp only [realize_ax]
  cases a with
  | assoc => exact .of_forall fun p _ G _ _ => (triv G).1.1
  | comm => exact .of_forall fun p _ G _ _ => (triv G).1.2
  | zeroAdd => exact .of_forall fun p _ G _ _ => (triv G).2.1
  | neg => exact .of_forall fun p _ G _ _ => (triv G).2.2
  | nonzero =>
    refine .of_forall fun p hp G _ hG => ?_
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hp.ne_zero)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hG ▸ hp.one_lt)
    exact exists_ne 0
  | div n =>
    filter_upwards [Filter.eventually_gt_atTop (n + 2)] with p hn hp G _ hG x
    have hc : (Nat.card G).Coprime (n + 2) := by
      rw [hG]
      exact Nat.coprime_of_lt_prime (by omega) hn hp
    simp only [times_eq]
    exact ⟨(nsmulCoprime hc).symm x, (nsmulCoprime hc).apply_symm_apply x,
      fun z hz => ((nsmulCoprime hc).symm_apply_eq.mpr hz.symm).symm⟩

/-- "For every `x` there is `y` with `y + y = x`." -/
def halves : sums.Sentence := ∀' ∃' ((&1 + &1 : sums.Term (Empty ⊕ Fin 2)) =' &0)

theorem realize_halves {M : Type} [Add M] [Zero M] : M ⊨ halves ↔ ∀ x : M, ∃ y, y + y = x := by
  simp [halves, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- `x.logic.compact.rationals-and-reals.solution`. (a) `halves` is true in `ℚ` and false in `ℤ`.
(b) The same sentences are true in `ℚ` and in `ℝ`. (c) A sentence that is true in `ℚ` is true in
the groups of order `p` for all sufficiently large primes `p`. -/
theorem rationals_and_reals :
    (ℚ ⊨ halves ∧ ¬ ℤ ⊨ halves) ∧
    (∀ φ : sums.Sentence, ℚ ⊨ φ ↔ ℝ ⊨ φ) ∧
    (∀ φ : sums.Sentence, ℚ ⊨ φ → ∃ N : ℕ, ∀ p ≥ N, p.Prime →
      ∀ (G : Type) [AddCommGroup G], Nat.card G = p → G ⊨ φ) := by
  have mQ := models_field ℚ
  have mR := models_field ℝ
  refine ⟨⟨realize_halves.mpr fun x => ⟨x / 2, add_halves x⟩, fun h => ?_⟩, fun φ => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨y, hy⟩ := realize_halves.mp h 1
    omega
  · rw [complete.realize_sentence_iff φ ℚ, complete.realize_sentence_iff φ ℝ]
  · obtain ⟨T0, h0, hT0⟩ := Theory.models_iff_finset_models.mp
      ((complete.realize_sentence_iff φ ℚ).mp hφ)
    have ev := (Filter.eventually_all_finset T0).mpr fun ψ hψ => large_primes (h0 hψ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ev
    refine ⟨N, fun p hp hpp G _ hG => ?_⟩
    have : G ⊨ (T0 : sums.Theory) := (Theory.model_iff _).mpr fun ψ hψ => hN p hp ψ hψ hpp G hG
    exact hT0.realize_sentence G

end Arche.Lessons.Next.N8Compact.RationalsReals
