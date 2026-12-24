import Mathlib.LinearAlgebra.Matrix.Rank
import Arche.Lessons.UniversalAlgebra.Lefschetz

/-! # Sperner's theorem by raising operators

An injective matrix contains a matching; the matchings between neighbouring levels divide the
subsets into chains through the middle level. -/

namespace Arche.Lessons.UniversalAlgebra.SpernerRaising
open Lefschetz

/-! ## A determinant that is not zero has a term that is not zero -/

/-- If the columns of a matrix are independent, one can choose for each column a row, different ones
for different columns, with an entry different from `0`. -/
lemma matching {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] (M : Matrix B A ℂ)
    (h : LinearIndependent ℂ M.col) :
    ∃ φ : A → B, Function.Injective φ ∧ ∀ a, M (φ a) a ≠ 0 := by
  classical
  -- some rows form a basis: a square submatrix with all columns
  obtain ⟨κ, r, inj, sp, li⟩ := exists_linearIndependent' ℂ M.row
  have top : Submodule.span ℂ (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_col, finrank_span_eq_card h]
    simp
  let b : Module.Basis κ ℂ (A → ℂ) := Module.Basis.mk li (by rw [sp, top])
  let e : A ≃ κ := (Pi.basisFun ℂ A).indexEquiv b
  let N : Matrix A A ℂ := M.submatrix (r ∘ e) id
  have rows : LinearIndependent ℂ N.row := li.comp e e.injective
  have det : N.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det N).mp (Matrix.linearIndependent_row_iff_isUnit.mp rows)).ne_zero
  -- some product in the expansion is not `0`
  rw [Matrix.det_apply] at det
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero det
  have hs : ∏ a, N (s a) a ≠ 0 := fun z => hs (by rw [z, smul_zero])
  refine ⟨fun a => r (e (s a)), inj.comp (e.injective.comp s.injective), fun a => ?_⟩
  exact Finset.prod_ne_zero_iff.mp hs a (Finset.mem_univ a)

/-! ## The matrix of `e` -/
variable {n : ℕ}

/-- The subsets with `k` elements. -/
abbrev Lev (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- The matrix records the inclusions. -/
noncomputable def incl (n k : ℕ) : Matrix (Lev n (k + 1)) (Lev n k) ℂ :=
  fun T S => if S.1 ⊆ T.1 then 1 else 0

/-- It is the matrix of `e` in the bases of subsets. -/
lemma entry (k : ℕ) (T : Lev n (k + 1)) (S : Lev n k) : (E n (bas S.1)) T.1 = incl n k T S := by
  have c := Finset.exists_eq_insert_iff (s := S.1) (t := T.1)
  rw [S.2, T.2, and_iff_left rfl] at c
  rw [E_bas, _root_.sum_apply, incl]
  split_ifs with h
  · obtain ⟨x, hx, e⟩ := c.mpr h
    rw [Finset.sum_eq_single x, e, Finsupp.single_eq_same]
    · intro y hy ne
      refine Finsupp.single_eq_of_ne fun q => ne ?_
      have m : y ∈ insert x S.1 := by rw [e, q]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp m).resolve_right (Finset.mem_compl.mp hy)
    · exact fun m => absurd (Finset.mem_compl.mpr hx) m
  · refine Finset.sum_eq_zero fun x hx => Finsupp.single_eq_of_ne fun q => h (c.mp ?_)
    exact ⟨x, Finset.mem_compl.mp hx, q.symm⟩

lemma bas_mem {k : ℕ} (S : Lev n k) : bas S.1 ∈ level n k := Submodule.subset_span ⟨S.1, S.2, rfl⟩

lemma level_zero {k : ℕ} {x : V n} (hx : x ∈ level n k) {T : Finset (Fin n)} (h : T.card ≠ k) :
    x T = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, rfl, rfl⟩ := hx
    exact Finsupp.single_eq_of_ne fun q => h (by rw [q])
  | zero => rfl
  | add x y _ _ hx hy => rw [add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_apply, hx, smul_zero]

/-- Below the middle the columns are independent, since `e` is injective. -/
lemma columns (k : ℕ) (hk : 2 * k < n) : LinearIndependent ℂ (incl n k).col := by
  obtain ⟨maps, inj⟩ := (lefschetz n).2.2.1 k hk
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let x : V n := ∑ S : Lev n k, c S • bas S.1
  have mx : x ∈ level n k := Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (bas_mem S)
  have zero : E n x = 0 := by
    ext T
    by_cases h : T.card = k + 1
    · have t := congrFun hc ⟨T, h⟩
      simp only [Finset.sum_apply, Pi.smul_apply] at t
      simp only [x, map_sum, map_smul, _root_.sum_apply, smul_apply]
      refine (Finset.sum_congr rfl fun S _ => ?_).trans t
      rw [entry k ⟨T, h⟩ S]
      rfl
    · exact level_zero (maps mx) h
  have x0 : x = 0 := inj mx (Submodule.zero_mem _) (by rw [zero, map_zero])
  intro S
  have t := DFunLike.congr_fun x0 S.1
  simp only [x, _root_.sum_apply, smul_apply] at t
  rw [Finset.sum_eq_single S] at t
  · simpa using t
  · intro S' _ ne
    rw [Finsupp.single_eq_of_ne fun q => ne (Subtype.ext q.symm), smul_zero]
  · exact fun m => absurd (Finset.mem_univ S) m

/-- Above the middle the rows are independent, since `e` is surjective. -/
lemma rows (k : ℕ) (hk : n - 1 ≤ 2 * k) (hn : k < n) : LinearIndependent ℂ (incl n k).row := by
  obtain ⟨-, sur⟩ := (lefschetz n).2.2.2 k (by omega) hn
  rw [Fintype.linearIndependent_iff]
  intro d hd
  -- the combination of coordinates vanishes on the image of `e`
  let l : V n →ₗ[ℂ] ℂ := ∑ T : Lev n (k + 1), d T • FunLike.evalLinearMap ℂ (V n) T.1
  have lx (x : V n) : l x = ∑ T : Lev n (k + 1), d T * x T.1 := by
    simp [l, LinearMap.sum_apply]
  have zero : ∀ x ∈ level n k, l (E n x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, hS, rfl⟩ := hx
      have t := congrFun hd ⟨S, hS⟩
      simp only [Finset.sum_apply, Pi.smul_apply] at t
      rw [lx]
      refine (Finset.sum_congr rfl fun T _ => ?_).trans t
      rw [entry k T ⟨S, hS⟩]
      rfl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  intro T
  obtain ⟨x, hx, e⟩ := sur (bas_mem T)
  have t := zero x hx
  rw [e, lx, Finset.sum_eq_single T] at t
  · simpa using t
  · intro T' _ ne
    rw [Finsupp.single_eq_of_ne fun q => ne (Subtype.ext q), mul_zero]
  · exact fun m => absurd (Finset.mem_univ T) m

/-- Step 1. An injective map from the level `k` to the level `k + 1` with `S ⊆ φ(S)`. -/
lemma up (k : ℕ) (hk : 2 * k < n) :
    ∃ φ : Lev n k → Lev n (k + 1), Function.Injective φ ∧ ∀ S, S.1 ⊆ (φ S).1 := by
  obtain ⟨φ, inj, h⟩ := matching (incl n k) (columns k hk)
  exact ⟨φ, inj, fun S => by_contra fun z => h S (ite_eq_right z)⟩

/-- Step 2. An injective map from the level `k + 1` to the level `k` with `ψ(T) ⊆ T`. -/
lemma down (k : ℕ) (hk : n - 1 ≤ 2 * k) (hn : k < n) :
    ∃ ψ : Lev n (k + 1) → Lev n k, Function.Injective ψ ∧ ∀ T, (ψ T).1 ⊆ T.1 := by
  obtain ⟨ψ, inj, h⟩ := matching (incl n k).transpose (rows k hk hn)
  exact ⟨ψ, inj, fun T => by_contra fun z => h T (ite_eq_right z)⟩

/-! ## Step 3 -/

/-- The steps of all levels below the middle, as one map. -/
lemma up_all : ∃ φ : Finset (Fin n) → Finset (Fin n), ∀ S, 2 * S.card < n →
    S ⊆ φ S ∧ (φ S).card = S.card + 1 ∧ ∀ T, T.card = S.card → φ S = φ T → S = T := by
  classical
  choose φ inj sub using up (n := n)
  refine ⟨fun S => if h : 2 * S.card < n then (φ S.card h ⟨S, rfl⟩).1 else S, fun S h => ?_⟩
  simp only [dite_eq_left h]
  refine ⟨sub _ h ⟨S, rfl⟩, (φ _ h ⟨S, rfl⟩).2, fun T c e => ?_⟩
  rw [dite_eq_left (by omega : 2 * T.card < n)] at e
  have g : ∀ k (hk : 2 * k < n) (c : T.card = k) (h' : 2 * T.card < n),
      (φ T.card h' ⟨T, rfl⟩).1 = (φ k hk ⟨T, c⟩).1 := by rintro k hk rfl h'; rfl
  rw [g _ h c] at e
  exact congrArg Subtype.val (inj _ h (Subtype.ext e))

/-- The steps of all levels above the middle, as one map. -/
lemma down_all : ∃ ψ : Finset (Fin n) → Finset (Fin n), ∀ S, n / 2 < S.card →
    ψ S ⊆ S ∧ (ψ S).card + 1 = S.card ∧ ∀ T, T.card = S.card → ψ S = ψ T → S = T := by
  classical
  have le (S : Finset (Fin n)) : S.card ≤ n := by simpa using S.card_le_univ
  choose ψ inj sub using down (n := n)
  refine ⟨fun S => if h : n / 2 < S.card then
    (ψ (S.card - 1) (by omega) (by have := le S; omega) ⟨S, by omega⟩).1 else S, fun S h => ?_⟩
  have := le S
  simp only [dite_eq_left h]
  refine ⟨sub _ (by omega) (by omega) ⟨S, by omega⟩, ?_, fun T c e => ?_⟩
  · rw [(ψ (S.card - 1) (by omega) (by omega) ⟨S, by omega⟩).2]; omega
  rw [dite_eq_left (by omega : n / 2 < T.card)] at e
  have g : ∀ k (h1 : n - 1 ≤ 2 * k) (h2 : k < n) (c : T.card = k + 1) (h1' h2' c'),
      (ψ (T.card - 1) h1' h2' ⟨T, c'⟩).1 = (ψ k h1 h2 ⟨T, c⟩).1 := by
    intro k h1 h2 c h1' h2' c'
    obtain rfl : k = T.card - 1 := by omega
    rfl
  rw [g (S.card - 1) (by omega) (by omega) (by omega)] at e
  exact congrArg Subtype.val (inj _ _ _ (Subtype.ext e))

/-- Paths that reach the same end from the same distance agree, because the steps are injective. -/
lemma same_path {α : Type*} (N : α → α) (P : α → Prop) (d : α → ℕ)
    (step : ∀ s, P s → 0 < d s → P (N s) ∧ d (N s) + 1 = d s)
    (inj : ∀ s t, P s → P t → d s = d t → 0 < d s → N s = N t → s = t) :
    ∀ r s t, P s → P t → d s = r → d t = r → N^[r] s = N^[r] t → s = t := by
  intro r
  induction r with
  | zero => exact fun s t _ _ _ _ e => e
  | succ r ih =>
    intro s t hs ht ds dt e
    obtain ⟨ps, es⟩ := step s hs (by omega)
    obtain ⟨pt, et⟩ := step t ht (by omega)
    exact inj s t hs ht (by omega) (by omega) (ih _ _ ps pt (by omega) (by omega) e)

/-- A path runs through each closer set that ends in the same place. -/
lemma on_path {α : Type*} (N : α → α) (P : α → Prop) (d : α → ℕ)
    (step : ∀ s, P s → 0 < d s → P (N s) ∧ d (N s) + 1 = d s)
    (inj : ∀ s t, P s → P t → d s = d t → 0 < d s → N s = N t → s = t)
    (s t : α) (hs : P s) (ht : P t) (le : d t ≤ d s) (e : N^[d s] s = N^[d t] t) :
    N^[d s - d t] s = t := by
  have go : ∀ j, j ≤ d s → P (N^[j] s) ∧ d (N^[j] s) = d s - j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hs, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨p, q⟩ := ih (by omega)
      obtain ⟨p', q'⟩ := step _ p (by omega)
      rw [Function.iterate_succ_apply']
      exact ⟨p', by omega⟩
  obtain ⟨p, q⟩ := go (d s - d t) (by omega)
  refine same_path N P d step inj (d t) _ _ p ht (by omega) rfl ?_
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le le, e]

/-- Step 3. The subsets are the disjoint union of chains, one through each set of the level
`⌊n/2⌋`: the chain of a set of this level is the fibre of `c` over it. -/
theorem chains (n : ℕ) : ∃ c : Finset (Fin n) → Lev n (n / 2),
    (∀ M : Lev n (n / 2), c M.1 = M) ∧ ∀ S T, c S = c T → S ⊆ T ∨ T ⊆ S := by
  classical
  obtain ⟨φ, hφ⟩ := up_all (n := n)
  obtain ⟨ψ, hψ⟩ := down_all (n := n)
  -- one step towards the middle
  let N : Finset (Fin n) → Finset (Fin n) := fun S =>
    if S.card < n / 2 then φ S else if n / 2 < S.card then ψ S else S
  let d1 : Finset (Fin n) → ℕ := fun S => n / 2 - S.card
  let d2 : Finset (Fin n) → ℕ := fun S => S.card - n / 2
  have N1 {S} (h : S.card < n / 2) : N S = φ S := ite_eq_left h
  have N2 {S} (h : n / 2 < S.card) : N S = ψ S := by
    simp only [N]; rw [ite_eq_right (by omega), ite_eq_left h]
  have step1 : ∀ S, S.card ≤ n / 2 → 0 < d1 S → (N S).card ≤ n / 2 ∧ d1 (N S) + 1 = d1 S := by
    intro S _ h
    simp only [d1] at h ⊢
    rw [N1 (by omega)]
    have := (hφ S (by omega)).2.1
    omega
  have step2 : ∀ S, n / 2 ≤ S.card → 0 < d2 S → n / 2 ≤ (N S).card ∧ d2 (N S) + 1 = d2 S := by
    intro S _ h
    simp only [d2] at h ⊢
    rw [N2 (by omega)]
    have := (hψ S (by omega)).2.1
    omega
  have inj1 : ∀ S T, S.card ≤ n / 2 → T.card ≤ n / 2 → d1 S = d1 T → 0 < d1 S → N S = N T → S = T := by
    intro S T _ _ e h q
    simp only [d1] at e h
    rw [N1 (by omega), N1 (by omega)] at q
    exact (hφ S (by omega)).2.2 T (by omega) q
  have inj2 : ∀ S T, n / 2 ≤ S.card → n / 2 ≤ T.card → d2 S = d2 T → 0 < d2 S → N S = N T → S = T := by
    intro S T _ _ e h q
    simp only [d2] at e h
    rw [N2 (by omega), N2 (by omega)] at q
    exact (hψ S (by omega)).2.2 T (by omega) q
  -- along a path the sets grow from below, and shrink from above
  have walk1 : ∀ j S, j ≤ d1 S → S ⊆ N^[j] S ∧ (N^[j] S).card = S.card + j := by
    intro j S
    induction j with
    | zero => exact fun _ => ⟨Finset.Subset.refl _, rfl⟩
    | succ j ih =>
      intro h
      obtain ⟨a, b⟩ := ih (by omega)
      simp only [d1] at h
      rw [Function.iterate_succ_apply', N1 (by omega)]
      obtain ⟨a', b', -⟩ := hφ (N^[j] S) (by omega)
      exact ⟨a.trans a', by omega⟩
  have walk2 : ∀ j S, j ≤ d2 S → N^[j] S ⊆ S ∧ (N^[j] S).card + j = S.card := by
    intro j S
    induction j with
    | zero => exact fun _ => ⟨Finset.Subset.refl _, rfl⟩
    | succ j ih =>
      intro h
      obtain ⟨a, b⟩ := ih (by omega)
      simp only [d2] at h
      rw [Function.iterate_succ_apply', N2 (by omega)]
      obtain ⟨a', b', -⟩ := hψ (N^[j] S) (by omega)
      exact ⟨a'.trans a, by omega⟩
  -- the end of the path; one of the two distances is `0`
  let last : Finset (Fin n) → Finset (Fin n) := fun S => N^[d1 S + d2 S] S
  have l1 {S} (h : S.card ≤ n / 2) : last S = N^[d1 S] S := by
    simp only [last]; rw [show d2 S = 0 from Nat.sub_eq_zero_of_le h, add_zero]
  have l2 {S} (h : n / 2 ≤ S.card) : last S = N^[d2 S] S := by
    simp only [last]; rw [show d1 S = 0 from Nat.sub_eq_zero_of_le h, zero_add]
  have card (S) : (last S).card = n / 2 := by
    rcases le_total S.card (n / 2) with h | h
    · rw [l1 h, (walk1 _ S le_rfl).2]; simp only [d1]; omega
    · have := (walk2 _ S le_rfl).2
      rw [l2 h]; simp only [d2] at this ⊢; omega
  have below : ∀ S T, S.card ≤ T.card → T.card ≤ n / 2 → last S = last T → S ⊆ T := by
    intro S T h1 h2 e
    rw [l1 (by omega), l1 h2] at e
    have := on_path N _ d1 step1 inj1 S T (h1.trans h2) h2 (by simp only [d1]; omega) e
    rw [← this]
    exact (walk1 _ S (by omega)).1
  have above : ∀ S T, S.card ≤ T.card → n / 2 ≤ S.card → last S = last T → S ⊆ T := by
    intro S T h1 h2 e
    rw [l2 h2, l2 (by omega)] at e
    have := on_path N _ d2 step2 inj2 T S (h2.trans h1) h2 (by simp only [d2]; omega) e.symm
    rw [← this]
    exact (walk2 _ T (by omega)).1
  have main : ∀ S T, S.card ≤ T.card → last S = last T → S ⊆ T := by
    intro S T h e
    rcases le_total T.card (n / 2) with h2 | h2
    · exact below S T h h2 e
    rcases le_total S.card (n / 2) with h1 | h1
    · have a := (walk1 _ S le_rfl).1
      have b := (walk2 _ T le_rfl).1
      rw [← l1 h1, e] at a
      rw [← l2 h2] at b
      exact a.trans b
    · exact above S T h h1 e
  refine ⟨fun S => ⟨last S, card S⟩, fun M => Subtype.ext ?_, fun S T e => ?_⟩
  · change last M.1 = M.1
    rw [l1 M.2.le, show d1 M.1 = 0 from Nat.sub_eq_zero_of_le M.2.ge]
    rfl
  · have e := congrArg Subtype.val e
    rcases le_total S.card T.card with h | h
    · exact .inl (main S T h e)
    · exact .inr (main T S h e.symm)

lemma lev_card (n : ℕ) : Fintype.card (Lev n (n / 2)) = n.choose (n / 2) := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- `comb.order.sperner.proof-by-raising-operators`. A family of subsets of a set with `n` elements in
which no member contains another one has at most `n.choose ⌊n/2⌋` members, since it has at most one in
each chain; the level `⌊n/2⌋` is such a family with this number of members. -/
theorem sperner (n : ℕ) :
    (∀ 𝓕 : Finset (Finset (Fin n)), (∀ S ∈ 𝓕, ∀ T ∈ 𝓕, S ⊆ T → S = T) →
      𝓕.card ≤ n.choose (n / 2)) ∧
    (∀ S ∈ Finset.univ.powersetCard (n / 2), ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2),
      S ⊆ T → S = T) ∧
    ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).card = n.choose (n / 2) := by
  refine ⟨fun 𝓕 h => ?_, fun S hS T hT s => ?_, by simp⟩
  · obtain ⟨c, -, hc⟩ := chains n
    rw [← lev_card, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _) fun S hS T hT e => ?_
    rcases hc S T e with s | s
    · exact h S hS T hT s
    · exact (h T hT S hS s).symm
  · rw [Finset.mem_powersetCard] at hS hT
    exact Finset.eq_of_subset_of_card_le s (by omega)

end Arche.Lessons.UniversalAlgebra.SpernerRaising
