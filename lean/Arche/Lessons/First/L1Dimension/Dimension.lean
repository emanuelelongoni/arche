import Arche.Lessons.First.L1Dimension.Exchange
import Arche.Lessons.MissingAlgebra.Linear.BasisSize
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# Dimension, isomorphism and chains of subspaces

Certificates of `lin.exchange.subspace.proof`, `lin.exchange.isomorphic.proof` and
`lin.exchange.chains.proof`. The bound for independent and spanning lists is taken from `Exchange.lean`.
-/

open Set Submodule Module

namespace Arche.Lessons.First.L1Dimension.Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The bound (a) of `lin.exchange.steinitz`. -/
lemma bound {n m : ℕ} (w : Fin n → V) (hw : span K (range w) = ⊤) (u : Fin m → V)
    (hu : LinearIndependent K u) : m ≤ n :=
  ((Exchange.steinitz_by_exchange.{_, _, 0} K V).1 n m w u hw hu).1

/-! ### Counting to the dimension -/

/-- Step 1: `n` independent vectors span. -/
lemma enough_independent {n : ℕ} (e : Basis (Fin n) K V) (u : Fin n → V)
    (hu : LinearIndependent K u) : span K (range u) = ⊤ := by
  by_contra h
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 h)
  have := bound e e.span_eq _ (linearIndependent_finSnoc.2 ⟨hu, hx⟩)
  omega

/-- Step 2: `n` spanning vectors are independent. -/
lemma enough_spanning {n : ℕ} (e : Basis (Fin n) K V) (w : Fin n → V)
    (hw : span K (range w) = ⊤) : LinearIndependent K w := by
  by_contra h
  rw [linearIndependent_iff_notMem_span] at h
  push Not at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := k.2; omega⟩
  have others : w '' (univ \ {k}) ⊆ range fun j => w (k.succAbove j) := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ k by simpa using hi)
    exact ⟨j, rfl⟩
  have sp : span K (range fun j => w (k.succAbove j)) = ⊤ := by
    rw [eq_top_iff, ← hw, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · rw [hi]; exact span_mono others hk
    · exact subset_span (others ⟨i, by simpa using hi, rfl⟩)
  have := bound _ sp e e.linearIndependent
  omega

/-- Step 3: a longest independent list in `W` is a basis of `W`. -/
lemma sub_basis {n : ℕ} (e : Basis (Fin n) K V) (W : Submodule K V) :
    ∃ d ≤ n, ∃ _ : Basis (Fin d) K W, d = n → W = ⊤ := by
  classical
  let P : ℕ → Prop := fun d => ∃ u : Fin d → W, LinearIndependent K u
  have inV : ∀ {d} (u : Fin d → W), LinearIndependent K u → LinearIndependent K fun i => (u i : V) :=
    fun u hu => hu.map' W.subtype W.ker_subtype
  have le : ∀ d, P d → d ≤ n := fun d ⟨u, hu⟩ => bound e e.span_eq _ (inV u hu)
  have p0 : P 0 := ⟨Fin.elim0, linearIndependent_empty_type⟩
  obtain ⟨u, hu⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) p0
  have most : ∀ d, P d → d ≤ Nat.findGreatest P n := fun d hd => Nat.le_findGreatest (le d hd) hd
  generalize Nat.findGreatest P n = d at u hu most
  have sp : span K (range u) = ⊤ := by
    by_contra h
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 h)
    have := most _ ⟨_, linearIndependent_finSnoc.2 ⟨hu, hx⟩⟩
    omega
  refine ⟨d, le d ⟨u, hu⟩, Basis.mk hu sp.ge, ?_⟩
  rintro rfl
  rw [eq_top_iff, ← enough_independent e _ (inV u hu), span_le]
  rintro _ ⟨i, rfl⟩
  exact (u i).2

/-- Certifies `lin.exchange.subspace.proof`. That `V` has dimension `n` is given by a basis `e` with `n`
members. -/
theorem subspace {n : ℕ} (e : Basis (Fin n) K V) :
    (∀ u : Fin n → V, LinearIndependent K u → LinearIndependent K u ∧ span K (range u) = ⊤) ∧
    (∀ w : Fin n → V, span K (range w) = ⊤ → LinearIndependent K w ∧ span K (range w) = ⊤) ∧
    (∀ W : Submodule K V, (∃ d : ℕ, Nonempty (Basis (Fin d) K W)) ∧ finrank K W ≤ n ∧
      (finrank K W = n → W = ⊤)) := by
  refine ⟨fun u hu => ⟨hu, enough_independent e u hu⟩, fun w hw => ⟨enough_spanning e w hw, hw⟩,
    fun W => ?_⟩
  obtain ⟨d, hd, b, h⟩ := sub_basis e W
  have : finrank K W = d := by simpa using finrank_eq_card_basis b
  exact ⟨⟨d, ⟨b⟩⟩, this ▸ hd, this ▸ h⟩

/-! ### Isomorphic spaces -/

section Iso
variable {Y : Type*} [AddCommGroup Y] [Module K Y] {I J : Type*}

/-- What the prose cites from `lin.bases.map-on-basis`: the image of a basis under `T`. -/
lemma apply_eq (b : Basis I K V) (T : V →ₗ[K] Y) (v : V) :
    T v = Finsupp.linearCombination K (fun i => T (b i)) (b.repr v) := by
  conv_lhs => rw [← b.linearCombination_repr v]
  rw [Finsupp.apply_linearCombination]
  rfl

/-- Step 1: an isomorphism carries `b` to a basis of `Y`, and two bases have the same size. -/
lemma to_bijection (b : Basis I K V) (c : Basis J K Y) (T : V ≃ₗ[K] Y) : Nonempty (I ≃ J) := by
  have li : LinearIndependent K fun i => T (b i) :=
    b.linearIndependent.map' (T : V →ₗ[K] Y) T.ker
  have sp : ⊤ ≤ span K (range fun i => T (b i)) := by
    intro y _
    obtain ⟨v, rfl⟩ := T.surjective y
    have := apply_eq b (T : V →ₗ[K] Y) v
    rw [LinearEquiv.coe_toLinearMap] at this
    rw [this]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  exact MissingAlgebra.Linear.BasisSize.basisSize (Basis.mk li sp) c

/-- Step 2: a bijection between the index sets gives an isomorphism with `T (b i) = c (β i)`. -/
lemma to_isomorphism (b : Basis I K V) (c : Basis J K Y) (β : I ≃ J) :
    ∃ T : V ≃ₗ[K] Y, ∀ i, T (b i) = c (β i) := by
  let T : V →ₗ[K] Y := b.constr ℕ fun i => c (β i)
  have hT : ∀ i, T (b i) = c (β i) := fun i => b.constr_basis ℕ _ i
  have li : LinearIndependent K fun i => T (b i) := by
    simp only [hT]
    exact c.linearIndependent.comp β β.injective
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv => ?_
    rw [apply_eq b] at hv
    simpa using linearIndependent_iff.1 li _ hv
  have sur : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← c.span_eq, span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨b (β.symm j), by simp [hT]⟩
  exact ⟨LinearEquiv.ofBijective T ⟨inj, sur⟩, hT⟩

/-- Step 3, coordinates: the standard basis of `K ^ n` has `n` vectors. -/
lemma to_columns {n : ℕ} (b : Basis (Fin n) K V) : Nonempty (V ≃ₗ[K] (Fin n → K)) :=
  ⟨(to_isomorphism b (Pi.basisFun K (Fin n)) (Equiv.refl _)).choose⟩

/-- Certifies `lin.exchange.isomorphic.proof`: the criterion, with an isomorphism that takes `b i` to
`c (β i)`; the case of finite dimension; `K ^ n`; and the number of vectors over a field with `q`
elements. -/
theorem isomorphic (K : Type*) [Field K] :
    (∀ (V Y I J : Type*) [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (b : Basis I K V) (c : Basis J K Y),
      (Nonempty (V ≃ₗ[K] Y) ↔ Nonempty (I ≃ J)) ∧
      ∀ β : I ≃ J, ∃ T : V ≃ₗ[K] Y, ∀ i, T (b i) = c (β i)) ∧
    (∀ (V Y : Type*) [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y] (n m : ℕ),
      Nonempty (Basis (Fin n) K V) → Nonempty (Basis (Fin m) K Y) →
      (Nonempty (V ≃ₗ[K] Y) ↔ n = m)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (n : ℕ), Nonempty (Basis (Fin n) K V) →
      Nonempty (V ≃ₗ[K] (Fin n → K)) ∧ ∀ q : ℕ, Finite K → Nat.card K = q →
        Finite V ∧ Nat.card V = q ^ n) := by
  refine ⟨fun V Y I J _ _ _ _ b c => ⟨⟨fun ⟨T⟩ => to_bijection b c T, fun ⟨β⟩ => ?_⟩,
    to_isomorphism b c⟩, ?_, ?_⟩
  · exact ⟨(to_isomorphism b c β).choose⟩
  · rintro V Y _ _ _ _ n m ⟨b⟩ ⟨c⟩
    refine ⟨fun ⟨T⟩ => ?_, ?_⟩
    · obtain ⟨β⟩ := to_bijection b c T
      simpa using Fintype.card_congr β
    · rintro rfl
      exact ⟨(to_isomorphism b c (Equiv.refl _)).choose⟩
  · rintro V _ _ n ⟨b⟩
    obtain ⟨T⟩ := to_columns b
    refine ⟨⟨T⟩, ?_⟩
    rintro q _ rfl
    exact ⟨Finite.of_equiv _ T.symm.toEquiv, by simp [Nat.card_congr T.toEquiv, Nat.card_fun]⟩

end Iso

/-! ### Chains of subspaces -/

/-- Step 1, from `subspace` applied to `A` inside `B`: a proper subspace has smaller dimension. -/
lemma dim_lt {n : ℕ} (e : Basis (Fin n) K V) {A B : Submodule K V} (h : A < B) :
    finrank K A < finrank K B := by
  obtain ⟨d, _, b, -⟩ := sub_basis e B
  have hd : finrank K B = d := by simpa using finrank_eq_card_basis b
  have inside := (subspace b).2.2 (A.submoduleOf B)
  rw [(submoduleOfEquivOfLe h.le).finrank_eq] at inside
  rw [hd]
  refine lt_of_le_of_ne inside.2.1 fun eq => h.not_ge ?_
  exact submoduleOf_eq_top.1 (inside.2.2 eq)

/-- Step 1: along a chain the dimension is at least the number of steps. -/
lemma climbs {n k : ℕ} (e : Basis (Fin n) K V) (U : Fin (k + 1) → Submodule K V)
    (hU : ∀ i : Fin k, U i.castSucc < U i.succ) (i : Fin (k + 1)) : (i : ℕ) ≤ finrank K (U i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have := dim_lt e (hU i)
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

/-- Step 2, the subspace between: if the dimension jumps by at least `2`, complete a basis of `A` to one
of `B` and add one new vector to `A`. -/
lemma between {n : ℕ} (e : Basis (Fin n) K V) {A B : Submodule K V} (h : A < B)
    (jump : finrank K A + 2 ≤ finrank K B) : ∃ C, A < C ∧ C < B := by
  obtain ⟨d, _, a, -⟩ := sub_basis e A
  have hd : finrank K A = d := by simpa using finrank_eq_card_basis a
  let a' : Fin d → V := fun i => a i
  have ha : LinearIndependent K a' := a.linearIndependent.map' A.subtype A.ker_subtype
  have sa : span K (range a') = A := by
    have : range a' = A.subtype '' range a := by rw [← range_comp]; rfl
    rw [this, ← map_span, a.span_eq, Submodule.map_top, range_subtype]
  have aB : range a' ⊆ B := by
    rintro _ ⟨i, rfl⟩
    exact h.le (a i).2
  -- the completed basis `c` of `B`
  obtain ⟨c, cB, ac, Bc, hc⟩ := exists_linearIndepOn_id_extension ha.linearIndepOn_id aB
  obtain ⟨x, xc, xa⟩ : ∃ x ∈ c, x ∉ range a' := by
    by_contra no
    push Not at no
    exact h.not_ge ((show B ≤ span K c from Bc).trans ((span_mono no).trans sa.le))
  have xA : x ∉ span K (range a') := by
    have := hc.notMem_span_image (s := {y : c | (y : V) ∈ range a'}) (x := ⟨x, xc⟩) xa
    have same : (fun y : c => id (y : V)) '' {y : c | (y : V) ∈ range a'} = range a' := by
      ext y
      exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hy => ⟨⟨y, ac hy⟩, hy, rfl⟩⟩
    rwa [same] at this
  have li : LinearIndependent K (Fin.snoc a' x : Fin (d + 1) → V) := linearIndependent_finSnoc.2 ⟨ha, xA⟩
  have rs : range (Fin.snoc a' x : Fin (d + 1) → V) = insert x (range a') := Fin.range_snoc _ _
  refine ⟨span K (insert x (range a')), ?_, ?_⟩
  · refine lt_of_le_of_ne (sa.ge.trans (span_mono (subset_insert _ _))) fun eq => xA ?_
    rw [sa, eq]
    exact subset_span (mem_insert _ _)
  · refine lt_of_le_of_ne (span_le.2 (insert_subset (cB xc) aB)) fun eq => ?_
    have := finrank_span_eq_card li
    rw [rs, eq, Fintype.card_fin] at this
    omega

/-- Inserting `C` at the place `p` of a chain. -/
lemma insert_chain {k : ℕ} (U : Fin (k + 1) → Submodule K V) (hU : ∀ i : Fin k, U i.castSucc < U i.succ)
    (p : Fin (k + 2)) (C : Submodule K V) (below : ∀ j : Fin (k + 1), j.castSucc < p → U j < C)
    (above : ∀ j : Fin (k + 1), p ≤ j.castSucc → C < U j) :
    ∃ U' : Fin (k + 2) → Submodule K V, (∀ i : Fin (k + 1), U' i.castSucc < U' i.succ) ∧
      ∃ q : Fin (k + 2), ∀ j, U' (q.succAbove j) = U j := by
  have mono : StrictMono U := Fin.strictMono_iff_lt_succ.2 hU
  refine ⟨p.insertNth C U, ?_, p, fun j => by simp⟩
  refine Fin.strictMono_iff_lt_succ.1 fun x y hxy => ?_
  induction x using p.succAboveCases with
  | x =>
    induction y using p.succAboveCases with
    | x => exact absurd hxy (lt_irrefl _)
    | p j => simpa using above j ((Fin.lt_succAbove_iff_le_castSucc _ _).1 hxy)
  | p i =>
    induction y using p.succAboveCases with
    | x => simpa using below i ((Fin.succAbove_lt_iff_castSucc_lt _ _).1 hxy)
    | p j => simpa using mono (Fin.succAbove_lt_succAbove_iff.1 hxy)

/-- Step 2: a chain with `k < n` can be made longer by one subspace. -/
lemma refine_chain {n k : ℕ} (e : Basis (Fin n) K V) (U : Fin (k + 1) → Submodule K V)
    (hU : ∀ i : Fin k, U i.castSucc < U i.succ) (hk : k < n) :
    ∃ U' : Fin (k + 2) → Submodule K V, (∀ i : Fin (k + 1), U' i.castSucc < U' i.succ) ∧
      ∃ q : Fin (k + 2), ∀ j, U' (q.succAbove j) = U j := by
  have mono : StrictMono U := Fin.strictMono_iff_lt_succ.2 hU
  by_cases h0 : U 0 = ⊥
  swap
  · exact insert_chain U hU 0 ⊥ (fun j hj => absurd hj (Fin.not_lt_zero _))
      fun j _ => (bot_lt_iff_ne_bot.2 h0).trans_le (mono.monotone (Fin.zero_le j))
  by_cases h1 : U (Fin.last k) = ⊤
  swap
  · exact insert_chain U hU (Fin.last _) ⊤
      (fun j _ => (mono.monotone (Fin.le_last j)).trans_lt (lt_top_iff_ne_top.2 h1))
      fun j hj => absurd hj (Fin.castSucc_lt_last j).not_ge
  -- in some step the dimension grows by at least 2
  obtain ⟨i, hi⟩ : ∃ i : Fin k, finrank K (U i.castSucc) + 2 ≤ finrank K (U i.succ) := by
    by_contra no
    push Not at no
    have slow : ∀ i : Fin (k + 1), finrank K (U i) ≤ i := by
      intro i
      induction i using Fin.induction with
      | zero => rw [h0]; simp
      | succ i ih =>
        have := no i
        simp only [Fin.val_castSucc, Fin.val_succ] at *
        omega
    have := slow (Fin.last k)
    rw [h1, finrank_top, finrank_eq_card_basis e, Fintype.card_fin, Fin.val_last] at this
    omega
  obtain ⟨C, hC, hC'⟩ := between e (hU i) hi
  refine insert_chain U hU i.succ.castSucc C (fun j hj => ?_) fun j hj => ?_
  · refine (mono.monotone ?_).trans_lt hC
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *
    omega
  · refine hC'.trans_le (mono.monotone ?_)
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *
    omega

/-- Step 3: without a finite basis one independent vector after another can be chosen. `L k` is the list of
the first `k` vectors. -/
lemma endless (h : ¬ ∃ n : ℕ, Nonempty (Basis (Fin n) K V)) :
    ∃ u : ℕ → V, LinearIndependent K u ∧
      ∀ k, span K (u '' {j | j < k}) < span K (u '' {j | j < k + 1}) := by
  classical
  have next : ∀ S : Submodule K V, ∃ x, S ≠ ⊤ → x ∉ S := fun S => by
    by_cases hS : S = ⊤
    · exact ⟨0, fun h => absurd hS h⟩
    · obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hS)
      exact ⟨x, fun _ => hx⟩
  choose g hg using next
  let L : ℕ → Set V := fun k => Nat.rec ∅ (fun _ s => insert (g (span K s)) s) k
  let u : ℕ → V := fun k => g (span K (L k))
  have step : ∀ k, u '' {j | j < k + 1} = insert (u k) (u '' {j | j < k}) := by
    intro k
    rw [← image_insert_eq]
    congr 1
    ext j
    simp only [mem_ofPred_eq, mem_insert_iff]
    omega
  have hL : ∀ k, L k = u '' {j | j < k} := by
    intro k
    induction k with
    | zero => simp [L]
    | succ k ih => rw [step, ← ih]
  have ran : ∀ k, range (fun i : Fin k => u i) = u '' {j | j < k} := by
    intro k
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩⟩
  have outside : ∀ k, LinearIndependent K (fun i : Fin k => u i) → u k ∉ span K (u '' {j | j < k}) := by
    intro k hk
    rw [← hL]
    refine hg _ fun top => h ⟨k, ⟨Basis.mk hk ?_⟩⟩
    rw [ran, ← hL, top]
  have li : ∀ k, LinearIndependent K fun i : Fin k => u i := by
    intro k
    induction k with
    | zero => exact linearIndependent_empty_type
    | succ k ih =>
      have := linearIndependent_finSnoc.2 ⟨ih, (ran k).symm ▸ outside k ih⟩
      convert this using 1
      ext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  refine ⟨u, ?_, fun k => ?_⟩
  · rw [linearIndependent_iff_linearIndepOn_finset]
    intro s
    have all : LinearIndepOn K u {j | j < s.sup id + 1} := by
      have := (linearIndepOn_range_iff (Fin.val_injective (n := s.sup id + 1)) u).2 (li _)
      rwa [Fin.range_val] at this
    exact all.mono fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  · refine lt_of_le_of_ne (span_mono (image_mono fun j (hj : j < k) => Nat.lt_succ_of_lt hj)) fun eq => ?_
    exact outside k (li k) (eq ▸ subset_span ⟨k, Nat.lt_succ_self k, rfl⟩)

/-- Certifies `lin.exchange.chains.proof`. A chain `U 0 ⊊ ⋯ ⊊ U k` is a family on `Fin (k + 1)`. The longer
chain `U'` contains the members of `U` in their order at all places except `q`. In (b) the spans of the
first `k` vectors of one independent sequence form a chain without end. -/
theorem chains (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ n : ℕ, Nonempty (Basis (Fin n) K V) →
      (∀ (k : ℕ) (U : Fin (k + 1) → Submodule K V), (∀ i : Fin k, U i.castSucc < U i.succ) → k ≤ n) ∧
      (∃ U : Fin (n + 1) → Submodule K V, ∀ i : Fin n, U i.castSucc < U i.succ) ∧
      (∀ (k : ℕ) (U : Fin (k + 1) → Submodule K V), (∀ i : Fin k, U i.castSucc < U i.succ) → k < n →
        ∃ U' : Fin (k + 2) → Submodule K V, (∀ i : Fin (k + 1), U' i.castSucc < U' i.succ) ∧
          ∃ q : Fin (k + 2), ∀ j, U' (q.succAbove j) = U j)) ∧
    ((¬ ∃ n : ℕ, Nonempty (Basis (Fin n) K V)) →
      (∃ u : ℕ → V, LinearIndependent K u ∧
        ∀ k, span K (u '' {j | j < k}) < span K (u '' {j | j < k + 1})) ∧
      ∀ k : ℕ, ∃ U : Fin (k + 1) → Submodule K V, ∀ i : Fin k, U i.castSucc < U i.succ) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro n ⟨e⟩
    refine ⟨fun k U hU => ?_, ?_, fun k U hU hk => refine_chain e U hU hk⟩
    · exact (climbs e U hU (Fin.last k)).trans ((subspace e).2.2 _).2.1
    · have : ∀ k ≤ n, ∃ U : Fin (k + 1) → Submodule K V, ∀ i : Fin k, U i.castSucc < U i.succ := by
        intro k
        induction k with
        | zero => exact fun _ => ⟨fun _ => ⊥, fun i => i.elim0⟩
        | succ k ih =>
          intro hk
          obtain ⟨U, hU⟩ := ih (by omega)
          obtain ⟨U', hU', -⟩ := refine_chain e U hU hk
          exact ⟨U', hU'⟩
      exact this n le_rfl
  · obtain ⟨u, hu, hs⟩ := endless h
    exact ⟨⟨u, hu, hs⟩, fun k => ⟨fun i => span K (u '' {j | j < (i : ℕ)}), fun i => hs i⟩⟩

end Arche.Lessons.First.L1Dimension.Dimension
