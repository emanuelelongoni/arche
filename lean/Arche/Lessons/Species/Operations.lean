import Arche.Lessons.Species.Shared
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.Finprod

/-!
The exponential series of the operations on species. The counting is done for structures that
carry a weight in a commutative ring, which is multiplied over the parts; the weight `1` gives
the numbers of structures.
-/

namespace Arche.Lessons.Species.Operations
open Shared Shared.Joyal PowerSeries Finset
set_option linter.unusedSectionVars false

variable {F G H : Joyal} {R : Type*} [CommRing R] [Algebra ℚ R] {U V : Type} [Finite U] [Finite V]

/-! ### Finite sums over structures -/

lemma sumSigma {ι : Type*} {β : ι → Type*} [Finite ι] [∀ i, Finite (β i)] (f : Sigma β → R) :
    ∑ᶠ x, f x = ∑ᶠ i, ∑ᶠ y, f ⟨i, y⟩ := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (β i)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma]

lemma sumProd {α β : Type*} [Finite α] [Finite β] (f : α → R) (g : β → R) :
    ∑ᶠ x : α × β, f x.1 * g x.2 = (∑ᶠ a, f a) * ∑ᶠ b, g b := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma sumPi {ι : Type*} {β : ι → Type*} [Finite ι] [∀ i, Finite (β i)] (f : ∀ i, β i → R) :
    ∑ᶠ b : ∀ i, β i, ∏ᶠ i, f i (b i) = ∏ᶠ i, ∑ᶠ y, f i y := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (β i)
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum]

/-! ### Weights -/

/-- A weight of structures that does not change under transport. -/
structure Weight (F : Joyal) (R : Type*) where
  /-- The weight of a structure. -/
  w : (U : Type) → [Finite U] → F.Str U → R
  inv : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.Str U), w V (F.map σ a) = w U a

/-- The weight `1`. -/
def unit (F : Joyal) : Weight F R := ⟨fun _ _ _ => 1, fun _ _ => rfl⟩

/-- The sum of the weights of all structures on `U`. -/
noncomputable def total (w : Weight F R) (U : Type) [Finite U] : R := ∑ᶠ a, w.w U a

/-- The transport along a bijection shows that the total depends only on the size. -/
lemma total_congr (w : Weight F R) (σ : U ≃ V) : total w U = total w V :=
  finsum_eq_of_bijective (F.map σ) (F.mapEquiv σ).bijective fun a => (w.inv σ a).symm

lemma total_fin (w : Weight F R) (U : Type) [Finite U] :
    total w U = total w (Fin (Nat.card U)) := total_congr w (Finite.equivFin U)

lemma total_unit (F : Joyal) (U : Type) [Finite U] :
    total (unit F : Weight F R) U = Nat.card (F.Str U) := by
  have := Fintype.ofFinite (F.Str U)
  simp [total, unit, finsum_eq_sum_of_fintype]

/-- The rational number `1/n!` in `R`. -/
noncomputable def invFact (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : R :=
  algebraMap ℚ R (1 / n.factorial)

lemma fact_mul_invFact (n : ℕ) : (n.factorial : R) * invFact R n = 1 := by
  rw [invFact, ← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel (by positivity), map_one]

/-- The exponential series of a weighted species. -/
noncomputable def series (w : Weight F R) : R⟦X⟧ := mk fun n => invFact R n * total w (Fin n)

/-- The exponential series of a species. -/
noncomputable def egf (F : Joyal) : ℚ⟦X⟧ := mk fun n => (F.count n : ℚ) / n.factorial

lemma egf_eq (F : Joyal) : egf F = series (unit F) := by
  ext n
  simp [egf, series, total_unit, invFact, count, div_eq_inv_mul]

lemma fact_coeff (w : Weight F R) (n : ℕ) :
    (n.factorial : R) * coeff n (series w) = total w (Fin n) := by
  rw [series, coeff_mk, ← mul_assoc, fact_mul_invFact, one_mul]

/-- A series is determined by the totals. -/
lemma eq_series (w : Weight F R) (p : R⟦X⟧)
    (h : ∀ n, (n.factorial : R) * coeff n p = total w (Fin n)) : p = series w := by
  ext n
  rw [series, coeff_mk, ← h, ← mul_assoc, mul_comm (invFact R n), fact_mul_invFact, one_mul]

lemma series_iso (e : Iso F G) (v : Weight F R) (w : Weight G R)
    (h : ∀ (U : Type) [Finite U] (a : F.Str U), w.w U (e.app U a) = v.w U a) :
    series v = series w := by
  refine eq_series _ _ fun n => ?_
  rw [fact_coeff]
  exact finsum_eq_of_bijective _ (e.app (Fin n)).bijective fun a => (h _ a).symm

lemma egf_iso (e : Iso F G) : egf F = egf G := by
  ext n; simp [egf, e.count_eq]

/-! ### Step 1: sum, product and derivative -/

/-- The weight on a sum. -/
def addWeight (v : Weight F R) (w : Weight G R) : Weight (add F G) R :=
  ⟨fun U _ => Sum.elim (v.w U) (w.w U), by
    rintro U V _ _ σ (a | a)
    · exact v.inv σ a
    · exact w.inv σ a⟩

theorem series_add (v : Weight F R) (w : Weight G R) :
    series (addWeight v w) = series v + series w := by
  refine (eq_series _ _ fun n => ?_).symm
  rw [map_add, mul_add, fact_coeff, fact_coeff]
  classical
  have := Fintype.ofFinite (F.Str (Fin n))
  have := Fintype.ofFinite (G.Str (Fin n))
  have h := finsum_eq_sum_of_fintype
    fun x : F.Str (Fin n) ⊕ G.Str (Fin n) => Sum.elim (v.w (Fin n)) (w.w (Fin n)) x
  rw [Fintype.sum_sum_type] at h
  simp only [total, finsum_eq_sum_of_fintype (fun a => v.w (Fin n) a),
    finsum_eq_sum_of_fintype (fun a => w.w (Fin n) a)]
  exact h.symm

/-- The weight on a product. -/
def mulWeight (v : Weight F R) (w : Weight G R) : Weight (mul F G) R :=
  ⟨fun U _ s => v.w _ s.2.1 * w.w _ s.2.2, fun σ s => by
    exact congrArg₂ _ (v.inv _ _) (w.inv _ _)⟩

/-- Choose the set `A`, then the two structures. -/
lemma total_mul (v : Weight F R) (w : Weight G R) (U : Type) [Finite U] :
    total (mulWeight v w) U = ∑ᶠ A : Set U, total v A * total w (Aᶜ : Set U) := by
  refine (sumSigma (β := fun A : Set U => F.Str A × G.Str (Aᶜ : Set U)) _).trans ?_
  exact finsum_congr fun A => sumProd (v.w A) (w.w (Aᶜ : Set U))

/-- There are `n.choose k` sets with `k` elements. -/
lemma sum_sets (n : ℕ) (φ ψ : ℕ → R) :
    ∑ᶠ A : Set (Fin n), φ (Nat.card A) * ψ (Nat.card (Aᶜ : Set (Fin n))) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (φ k * ψ (n - k)) := by
  classical
  rw [← finsum_comp_equiv Fintype.finsetEquivSet, finsum_eq_sum_of_fintype, ← powerset_univ]
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin n))) (fun k => φ k * ψ (n - k))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← h]
  refine sum_congr rfl fun A _ => ?_
  have h₁ : Nat.card (Fintype.finsetEquivSet A : Set (Fin n)) = #A := by simp
  have h₂ : Nat.card ((Fintype.finsetEquivSet A)ᶜ : Set (Fin n)) = n - #A := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl]
    simp [Set.ncard_coe_finset]
  rw [h₁, h₂]

theorem series_mul (v : Weight F R) (w : Weight G R) :
    series (mulWeight v w) = series v * series w := by
  refine (eq_series _ _ fun n => ?_).symm
  rw [total_mul]
  rw [finsum_congr fun A : Set (Fin n) =>
    congrArg₂ (· * ·) (total_fin v A) (total_fin w (Aᶜ : Set (Fin n))), sum_sets n (fun k => total v (Fin k)) (fun k => total w (Fin k)), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← fact_coeff, ← fact_coeff]
  have h : (n.factorial : R) = n.choose k * k.factorial * (n - k).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]; push_cast; rfl
  rw [h]
  ring

theorem egf_add : egf (add F G) = egf F + egf G := by
  rw [egf_eq, egf_eq, egf_eq, ← series_add]
  refine congrArg series ((Weight.mk.injEq _ _ _ _).mpr ?_)
  funext U _ a
  rcases a with a | a <;> rfl

theorem egf_mul : egf (mul F G) = egf F * egf G := by
  rw [egf_eq, egf_eq, egf_eq, ← series_mul]
  congr 1
  simp [unit, mulWeight]

/-- `F'[U]` has `f_{n+1}` elements. -/
theorem egf_deriv : egf (deriv F) = derivative (egf F) := by
  ext n
  have h : (deriv F).count n = F.count (n + 1) := by
    refine (F.card_str (Option (Fin n))).trans ?_
    simp
  rw [coeff_derivative, egf, egf, coeff_mk, coeff_mk, h, Nat.factorial_succ]
  push_cast
  field_simp

/-! ### Step 2: substitution -/

/-- Ordered lists of `k` disjoint blocks with union `U`, and a structure of `G` on each.
The list is given by the map that sends a point to the place of its block. -/
def lists (G : Joyal) (k : ℕ) : Joyal where
  Str U _ := Σ f : U → Fin k, ∀ i, G.Str {x // f x = i}
  map σ s := ⟨s.1 ∘ σ.symm, fun i => G.map
    (σ.subtypeEquiv (q := fun y => (s.1 ∘ σ.symm) y = i) fun x => by simp) (s.2 i)⟩
  fin U _ := inferInstance
  map_id := by
    rintro U _ ⟨f, b⟩
    exact Sigma.ext rfl (heq_of_eq (funext fun i => G.map_eq_self (fun _ => rfl) _))
  map_comp := by
    rintro U V W _ _ _ σ τ ⟨f, b⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    exact ((G.map_comp (σ.subtypeEquiv _) (τ.subtypeEquiv _) (b i)).symm.trans
      (G.map_eq_map (fun _ => rfl) _)).symm

lemma lists_ext {k : ℕ} {s t : (lists G k).Str U} (h : s.1 = t.1)
    (h₂ : ∀ i, G.map (Equiv.subtypeEquivRight fun y => by rw [h]) (s.2 i) = t.2 i) : s = t := by
  obtain ⟨A, a⟩ := s
  obtain ⟨B, c⟩ := t
  obtain rfl : A = B := h
  exact Sigma.ext rfl (heq_of_eq (funext fun i => (G.map_eq_self (fun _ => rfl) _).symm.trans (h₂ i)))

/-- The product of the weights over the list. -/
noncomputable def listsWeight (w : Weight G R) (k : ℕ) : Weight (lists G k) R :=
  ⟨fun _ _ s => ∏ i, w.w _ (s.2 i), fun σ s => prod_congr rfl fun i _ =>
    w.inv (σ.subtypeEquiv _) (s.2 i)⟩

open Classical in
/-- Put a block `A` in front of a list on the complement of `A`: the new places. -/
noncomputable def push {k : ℕ} (A : Set U) (g : (Aᶜ : Set U) → Fin k) (x : U) : Fin (k + 1) :=
  if h : x ∈ A then 0 else (g ⟨x, h⟩).succ

lemma push_mem {k : ℕ} {A : Set U} (g : (Aᶜ : Set U) → Fin k) {x : U} (h : x ∈ A) :
    push A g x = 0 := by simp [push, h]

lemma push_not {k : ℕ} {A : Set U} (g : (Aᶜ : Set U) → Fin k) {x : U} (h : x ∉ A) :
    push A g x = (g ⟨x, h⟩).succ := by simp [push, h]

lemma mem_of_push {k : ℕ} {A : Set U} (g : (Aᶜ : Set U) → Fin k) {x : U} (h : push A g x = 0) :
    x ∈ A := by
  by_contra h'
  exact Fin.succ_ne_zero _ ((push_not g h').symm.trans h)

lemma not_of_push {k : ℕ} {A : Set U} (g : (Aᶜ : Set U) → Fin k) {x : U} {i : Fin k}
    (h : push A g x = i.succ) : x ∉ A := fun h' =>
  Fin.succ_ne_zero _ (h.symm.trans (push_mem g h'))

/-- The first block. -/
noncomputable def headBlock {k : ℕ} (A : Set U) (g : (Aᶜ : Set U) → Fin k) :
    A ≃ {x // push A g x = 0} :=
  ⟨fun x => ⟨x, push_mem g x.2⟩, fun y => ⟨y, mem_of_push g y.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- The later blocks. -/
noncomputable def tailBlock {k : ℕ} (A : Set U) (g : (Aᶜ : Set U) → Fin k) (i : Fin k) :
    {x // g x = i} ≃ {x // push A g x = i.succ} :=
  ⟨fun x => ⟨x.1, (push_not g x.1.2).trans (congrArg _ x.2)⟩,
    fun y => ⟨⟨y, not_of_push g y.2⟩,
      Fin.succ_injective _ ((push_not g (not_of_push g y.2)).symm.trans y.2)⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Put a block with a structure in front of a list. -/
noncomputable def cons (k : ℕ) (s : (mul G (lists G k)).Str U) : (lists G (k + 1)).Str U :=
  ⟨push s.1 s.2.2.1, Fin.cases (G.map (headBlock s.1 s.2.2.1) s.2.1)
      fun i => G.map (tailBlock s.1 s.2.2.1 i) (s.2.2.2 i)⟩

/-- The places after the first block has been taken off. -/
def rest {k : ℕ} (f : U → Fin (k + 1)) (x : ({x | f x = 0}ᶜ : Set U)) : Fin k := (f x).pred x.2

/-- The later blocks as blocks of the shorter list. -/
def restBlock {k : ℕ} (f : U → Fin (k + 1)) (i : Fin k) :
    {x // f x = i.succ} ≃ {x // rest f x = i} :=
  ⟨fun x => ⟨⟨x, fun h => Fin.succ_ne_zero i (x.2.symm.trans h)⟩, by simp [rest, x.2]⟩,
    fun y => ⟨y.1, (Fin.succ_pred _ y.1.2).symm.trans (congrArg _ y.2)⟩, fun _ => rfl, fun _ => rfl⟩

/-- Take off the first block of a list. -/
def uncons (k : ℕ) (s : (lists G (k + 1)).Str U) : (mul G (lists G k)).Str U :=
  ⟨{x | s.1 x = 0}, G.map (Equiv.refl {x // s.1 x = 0}) (s.2 0),
    ⟨rest s.1, fun i => G.map (restBlock s.1 i) (s.2 i.succ)⟩⟩

lemma uncons_cons (k : ℕ) (s : (mul G (lists G k)).Str U) : uncons k (cons k s) = s := by
  have h : (uncons k (cons k s)).1 = s.1 := by
    ext x
    exact ⟨mem_of_push _, push_mem _⟩
  refine mul_ext h ?_ (lists_ext ?_ fun i => ?_)
  · exact G.map_three (fun _ => rfl) _
  · funext x
    have h' : (x : U) ∉ s.1 := x.2
    have e : push s.1 s.2.2.1 x = (s.2.2.1 x).succ := push_not s.2.2.1 h'
    exact Fin.succ_injective _ ((Fin.succ_pred _ (fun z => Fin.succ_ne_zero _ (e.symm.trans z))).trans e)
  · exact G.map_four (fun _ => rfl) _

lemma cons_uncons (k : ℕ) (s : (lists G (k + 1)).Str U) : cons k (uncons k s) = s := by
  refine lists_ext ?_ fun i => ?_
  · funext x
    by_cases h : s.1 x = 0
    · exact (push_mem _ h).trans h.symm
    · exact (push_not (A := {x | s.1 x = 0}) _ h).trans (Fin.succ_pred _ h)
  · induction i using Fin.cases with
    | zero => exact G.map_three (fun _ => rfl) _
    | succ i => exact G.map_three (fun _ => rfl) _

/-- A list of `k + 1` blocks is a first block and a list of `k` blocks. -/
noncomputable def listsSucc (G : Joyal) (k : ℕ) : Iso (lists G (k + 1)) (mul G (lists G k)) where
  app U _ := ⟨uncons k, cons k, cons_uncons k, uncons_cons k⟩
  nat σ s := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))))
    · refine G.map_square (V' := {x // s.1 x = 0}) (fun x => ?_) (s.2 0)
      rfl
    · change G.map (restBlock _ i) (G.map (σ.subtypeEquiv _) (s.2 i.succ)) =
        G.map ((restrict σ {x | s.1 x = 0}ᶜ).subtypeEquiv _) (G.map (restBlock s.1 i) (s.2 i.succ))
      refine G.map_square (fun x => ?_) _
      rfl

/-- The first step, applied again and again: the lists of `k` blocks have the series `G(x)^k`. -/
theorem series_lists (w : Weight G R) (k : ℕ) : series (listsWeight w k) = series w ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine (eq_series _ _ fun n => ?_).symm
    refine Eq.trans ?_ (sumSigma (β := fun f : Fin n → Fin 0 => ∀ i, G.Str {x // f x = i})
      ((listsWeight w 0).w (Fin n))).symm
    rcases n with _ | n
    · rw [finsum_unique, finsum_unique]; simp [listsWeight]
    · have : IsEmpty (Fin (n + 1) → Fin 0) := ⟨fun f => (f 0).elim0⟩
      rw [finsum_of_isEmpty]; simp [coeff_one]
  | succ k ih =>
    rw [pow_succ', ← ih, ← series_mul]
    refine series_iso (listsSucc G k) _ _ fun U _ s => ?_
    refine Eq.trans ?_ (Fin.prod_univ_succ fun i => w.w _ (s.2 i)).symm
    have h (i : Fin k) := w.inv (restBlock s.1 i) (s.2 i.succ)
    refine congrArg₂ _ (w.inv _ (s.2 0)) (Eq.trans ?_ (Fintype.prod_congr _ _ h))
    rfl

/-- The product of the weights over the blocks. -/
noncomputable def compWeight (v : Weight F R) (w : Weight G R) : Weight (comp F G) R :=
  ⟨fun _ _ t => v.w _ t.2.1 * ∏ᶠ q, w.w _ (t.2.2 q), fun σ t => by
    refine congrArg₂ _ (v.inv _ _) ?_
    refine (finprod_congr fun q => w.inv _ _).trans ?_
    exact finprod_comp_equiv (blocks σ t.1).symm (f := fun q => w.w _ (t.2.2 q))⟩

/-- A numbering of the blocks of a partition by `Fin k` is a map onto `Fin k`. -/
noncomputable def numbered (U : Type) (k : ℕ) :
    (Σ s : Setoid U, Quotient s ≃ Fin k) ≃ {f : U → Fin k // Function.Surjective f} :=
  Equiv.ofBijective (fun p => ⟨p.2 ∘ Quotient.mk p.1, p.2.surjective.comp Quotient.mk_surjective⟩) <| by
    constructor
    · rintro ⟨s, u⟩ ⟨t, v⟩ h
      have e (x : U) : u (Quotient.mk s x) = v (Quotient.mk t x) :=
        congrFun (congrArg Subtype.val h) x
      obtain rfl : s = t := Setoid.ext fun x y => by
        have h₁ : s x y ↔ u (Quotient.mk s x) = u (Quotient.mk s y) := by
          rw [u.apply_eq_iff_eq, Quotient.eq]
        have h₂ : t x y ↔ v (Quotient.mk t x) = v (Quotient.mk t y) := by
          rw [v.apply_eq_iff_eq, Quotient.eq]
        rw [h₁, h₂, e, e]
      congr 1
      exact Equiv.ext fun q => Quotient.inductionOn q e
    · rintro ⟨f, hf⟩
      refine ⟨⟨Setoid.ker f, Equiv.ofBijective (Quotient.lift f fun _ _ h => h) ⟨?_, ?_⟩⟩, rfl⟩
      · rintro ⟨x⟩ ⟨y⟩ h
        exact Quotient.sound h
      · intro i
        obtain ⟨x, rfl⟩ := hf i
        exact ⟨Quotient.mk _ x, rfl⟩

/-- The sum over the lists of `k` blocks, sorted by the partition: each partition with `k` blocks
belongs to `k!` lists. The blocks of a list are not empty, since `G` has no structure on `∅`. -/
lemma total_lists (w : Weight G R) (h₀ : G.count 0 = 0) (U : Type) [Finite U] (k : ℕ) :
    total (listsWeight w k) U =
      ∑ᶠ s : Setoid U, (Nat.card (Quotient s ≃ Fin k) : R) * ∏ᶠ q, total w (Block s q) := by
  classical
  have z : total w (Fin 0) = 0 := by
    have : IsEmpty (G.Str (Fin 0)) := Finite.card_eq_zero_iff.mp h₀
    exact finsum_of_isEmpty _
  refine (sumSigma (β := fun f : U → Fin k => ∀ i, G.Str {x // f x = i})
    ((listsWeight w k).w U)).trans ?_
  have h₁ (f : U → Fin k) : ∑ᶠ b : (∀ i, G.Str {x // f x = i}),
      (listsWeight w k).w U ⟨f, b⟩ = ∏ i, total w {x // f x = i} := by
    have := sumPi (R := R) (fun i (b : G.Str {x // f x = i}) => w.w _ b)
    simp only [finprod_eq_prod_of_fintype] at this
    exact this
  simp_rw [h₁]
  have : Fintype U := Fintype.ofFinite U
  have (s : Setoid U) : Fintype (Quotient s ≃ Fin k) := Fintype.ofFinite _
  have : Fintype (Setoid U) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype Function.Surjective,
    ← (numbered U k).sum_comp, Fintype.sum_sigma, finsum_eq_sum_of_fintype,
    sum_eq_zero (s := univ (α := {f : U → Fin k // ¬ Function.Surjective f})), add_zero]
  · refine sum_congr rfl fun s _ => ?_
    rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun e _ => ?_
    rw [← finprod_eq_prod_of_fintype, ← finprod_comp_equiv e]
    refine finprod_congr fun q => total_congr w (Equiv.subtypeEquivRight fun x => ?_)
    exact e.apply_eq_iff_eq
  · rintro ⟨f, hf⟩ _
    obtain ⟨i, hi⟩ := not_forall.mp hf
    refine prod_eq_zero (mem_univ i) ?_
    have : IsEmpty {x // f x = i} := ⟨fun x => hi ⟨x, x.2⟩⟩
    rw [total_fin, Nat.card_eq_zero.mpr (Or.inl this), z]

/-- Among the numbers `k`, only the number of blocks has numberings, and it has `k!`. -/
lemma sum_numberings (s : Setoid U) (φ : ℕ → R) (n : ℕ) (hn : Nat.card U ≤ n) :
    ∑ k ∈ range (n + 1), invFact R k * φ k * (Nat.card (Quotient s ≃ Fin k) : R) =
      φ (Nat.card (Quotient s)) := by
  classical
  have hj : Nat.card (Quotient s) ≤ n := (Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := s))).trans hn
  rw [sum_eq_single_of_mem _ (mem_range_succ_iff.mpr hj)]
  · have := Fintype.ofFinite (Quotient s)
    rw [Nat.card_eq_fintype_card (α := _ ≃ _), Fintype.card_equiv (Finite.equivFin _),
      ← Nat.card_eq_fintype_card, mul_right_comm, mul_comm (invFact R _), fact_mul_invFact, one_mul]
  · intro k _ h
    have : IsEmpty (Quotient s ≃ Fin k) := ⟨fun e => h (by simpa using (Nat.card_congr e).symm)⟩
    simp

theorem series_comp (v : Weight F R) (w : Weight G R) (h₀ : G.count 0 = 0) :
    series (compWeight v w) = (series v).subst (series w) := by
  have z : constantCoeff (series w) = 0 := by
    have : IsEmpty (G.Str (Fin 0)) := Finite.card_eq_zero_iff.mp h₀
    rw [← coeff_zero_eq_constantCoeff_apply, series, coeff_mk, total, finsum_of_isEmpty, mul_zero]
  refine (eq_series _ _ fun n => ?_).symm
  rw [coeff_subst' (.of_constantCoeff_zero' z),
    finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · classical
    have : Fintype (Setoid (Fin n)) := Fintype.ofFinite _
    have h₁ : total (compWeight v w) (Fin n) = ∑ s : Setoid (Fin n),
        total v (Fin (Nat.card (Quotient s))) * ∏ᶠ q, total w (Block s q) := by
      refine (sumSigma (β := fun s : Setoid (Fin n) => F.Str (Quotient s) ×
        ∀ q, G.Str (Block s q)) ((compWeight v w).w (Fin n))).trans ?_
      rw [finsum_eq_sum_of_fintype]
      refine sum_congr rfl fun s _ => ?_
      rw [← total_fin v]
      refine (sumProd (fun a => v.w _ a) (fun b : ∀ q, G.Str (Block s q) =>
        ∏ᶠ q, w.w _ (b q))).trans ?_
      rw [sumPi]
      rfl
    rw [h₁, Finset.mul_sum]
    have h₂ (k : ℕ) : (n.factorial : R) * (coeff k (series v) • coeff n (series w ^ k)) =
        ∑ s : Setoid (Fin n), invFact R k * total v (Fin k) * (Nat.card (Quotient s ≃ Fin k) : R) *
          ∏ᶠ q, total w (Block s q) := by
      rw [smul_eq_mul, mul_left_comm, ← series_lists, fact_coeff, total_lists w h₀,
        finsum_eq_sum_of_fintype, Finset.mul_sum, series, coeff_mk]
      exact sum_congr rfl fun s _ => by ring
    simp_rw [h₂]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, sum_numberings s (fun k => total v (Fin k)) n (by simp)]
  · intro k hk
    by_contra hn
    simp only [mem_coe, mem_range] at hn
    exact hk (by simp [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr z) k) n (by omega)])

theorem egf_comp (h₀ : G.count 0 = 0) : egf (comp F G) = (egf F).subst (egf G) := by
  rw [egf_eq, egf_eq, egf_eq, ← series_comp _ _ h₀]
  congr 1
  simp [unit, compWeight]

/-- `comb.species.operations.proof`: the four constructions are species (`Shared.Joyal.add`,
`mul`, `deriv`, `comp`), and their exponential series are `F + G`, `F G`, `F'` and `F(G(x))`. -/
theorem operations (F G : Joyal) :
    egf (add F G) = egf F + egf G ∧ egf (mul F G) = egf F * egf G ∧
      egf (deriv F) = derivative (egf F) ∧
      (IsEmpty (G.Str Empty) → egf (comp F G) = (egf F).subst (egf G)) := by
  refine ⟨egf_add, egf_mul, egf_deriv, fun h => egf_comp ?_⟩
  have := G.card_str Empty
  rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty] at this
  exact this.symm

end Arche.Lessons.Species.Operations
