import Mathlib
import Arche.Lessons.Rank.Extension
import Arche.Lessons.MissingAlgebra.Linear.Annihilators

namespace Arche.Lessons.MissingAlgebra.Linear.CommutingBound
open Module Matrix
open Arche.Lessons.MissingAlgebra.Linear.Annihilators (up upSize)

section Flag
variable {C : Type*} [Field C] [IsAlgClosed C]

/-- Commuting operators on a nonzero space have a common eigenvector. A smallest nonzero subspace
that all of them preserve lies in one eigenspace of each. -/
lemma eigenvector {V : Type*} [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    [Nontrivial V] (F : Set (End C V)) (comm : ∀ f ∈ F, ∀ g ∈ F, f * g = g * f) :
    ∃ v : V, v ≠ 0 ∧ ∀ f ∈ F, ∃ a : C, f v = a • v := by
  let good : Set (Submodule C V) := {W | W ≠ ⊥ ∧ ∀ f ∈ F, ∀ w ∈ W, f w ∈ W}
  obtain ⟨W, ⟨ne, inv⟩, small⟩ := wellFounded_lt.has_min good
    ⟨⊤, top_ne_bot, fun _ _ _ _ => Submodule.mem_top⟩
  obtain ⟨v, hv, v0⟩ := W.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨v, v0, fun f hf => ?_⟩
  have : Nontrivial W := ⟨⟨⟨v, hv⟩, 0, fun h => v0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨a, ha⟩ := End.exists_eigenvalue (f.restrict (inv f hf))
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  have eig : f w = a • (w : V) := congrArg Subtype.val hw.apply_eq_smul
  -- The part of `W` in the eigenspace is preserved, so it is `W`.
  let E : Submodule C V := W ⊓ End.eigenspace f a
  have gE : E ∈ good := by
    refine ⟨?_, fun g hg x hx => ⟨inv g hg x hx.1, ?_⟩⟩
    · intro h
      have : (w : V) ∈ E := ⟨w.2, End.mem_eigenspace_iff.mpr eig⟩
      rw [h, Submodule.mem_bot] at this
      exact hw.2 (Subtype.ext this)
    · change g x ∈ End.eigenspace f a
      rw [End.mem_eigenspace_iff]
      have h := LinearMap.congr_fun (comm f hf g hg) x
      change f (g x) = g (f x) at h
      rw [h, End.mem_eigenspace_iff.mp hx.2, map_smul]
  have eq : E = W := by
    by_contra h
    exact small E gE (lt_of_le_of_ne inf_le_left h)
  exact ⟨a, End.mem_eigenspace_iff.mp (eq ▸ hv : v ∈ E).2⟩

universe u
/-- The theorem on the common triangular form, which the prose cites (`lin.second.flag`): each
basis vector is sent to a combination of itself and the earlier ones. -/
lemma flag (n : ℕ) : ∀ {V : Type u} [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (_ : finrank C V = n) (F : Set (End C V)) (_ : ∀ f ∈ F, ∀ g ∈ F, f * g = g * f),
    ∃ b : Basis (Fin n) C V, ∀ f ∈ F, ∀ j, f (b j) ∈ Submodule.span C (b '' Set.Iic j) := by
  induction n with
  | zero =>
    intro V _ _ _ hn F _
    exact ⟨(finBasis C V).reindex (finCongr hn), fun _ _ j => j.elim0⟩
  | succ n ih =>
    intro V _ _ _ hn F comm
    have : Nontrivial V := nontrivial_of_finrank_pos (R := C) (by omega)
    obtain ⟨v, v0, hv⟩ := eigenvector F comm
    let L := Submodule.span C {v}
    have inv (f) (hf : f ∈ F) : L ≤ L.comap f := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨a, ha⟩ := hv f hf
      change f v ∈ L
      rw [ha]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    have size : finrank C (V ⧸ L) = n := by
      have := L.finrank_quotient_add_finrank
      rw [finrank_span_singleton v0] at this
      omega
    -- The induced operators on the quotient commute.
    let G : Set (End C (V ⧸ L)) := {g | ∃ f ∈ F, ∀ x, g (L.mkQ x) = L.mkQ (f x)}
    obtain ⟨b, hb⟩ := ih size G (by
      rintro g ⟨f, hf, h⟩ g' ⟨f', hf', h'⟩
      ext x
      change g (g' (L.mkQ x)) = g' (g (L.mkQ x))
      rw [h', h, h, h', show f (f' x) = f' (f x) from LinearMap.congr_fun (comm f hf f' hf') x])
    choose w hw using fun i => L.mkQ_surjective (b i)
    have combo (c : Fin n → C) (h : ∑ i, c i • w i ∈ L) : c = 0 := by
      have e : ∑ i, c i • b i = 0 := by
        rw [← (Submodule.Quotient.mk_eq_zero L).mpr h, ← L.mkQ_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hw]
      exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c e)
    have li : LinearIndependent C (Fin.cons v w : Fin (n+1) → V) := by
      rw [linearIndependent_finCons]
      constructor
      · exact Fintype.linearIndependent_iff.mpr fun c h =>
          congrFun (combo c (h ▸ L.zero_mem))
      · intro h
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp h
        have := combo c (hc ▸ Submodule.mem_span_singleton_self v)
        exact v0 (by rw [← hc, this]; simp)
    let e := basisOfLinearIndependentOfCardEqFinrank li (by simp [hn])
    have he : ⇑e = Fin.cons v w := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨e, fun f hf j => ?_⟩
    have vin (j) : v ∈ Submodule.span C (e '' Set.Iic j) :=
      Submodule.subset_span ⟨0, Fin.zero_le j, by rw [he]; rfl⟩
    have Lin (j) : L ≤ Submodule.span C (e '' Set.Iic j) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (vin j)
    cases j using Fin.cases with
    | zero =>
      rw [show e 0 = v by rw [he]; rfl]
      obtain ⟨a, ha⟩ := hv f hf
      rw [ha]; exact Submodule.smul_mem _ _ (vin 0)
    | succ j =>
      rw [show e j.succ = w j by rw [he]; rfl]
      have h := hb (L.mapQ L f (inv f hf)) ⟨f, hf, fun x => rfl⟩ j
      rw [← hw j] at h
      change L.mkQ (f (w j)) ∈ _ at h
      have im : b '' Set.Iic j = L.mkQ '' (w '' Set.Iic j) := by
        rw [Set.image_image]; exact Set.image_congr fun i _ => (hw i).symm
      rw [im, Submodule.span_image, Submodule.mem_map] at h
      obtain ⟨y, hy, eq⟩ := h
      have diff : f (w j) - y ∈ L := by
        rw [← Submodule.Quotient.mk_eq_zero, ← L.mkQ_apply, map_sub, eq, sub_self]
      have yin : y ∈ Submodule.span C (e '' Set.Iic j.succ) := by
        refine Submodule.span_mono ?_ hy
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i.succ, Fin.succ_le_succ_iff.mpr hi, by rw [he]; rfl⟩
      rw [← sub_add_cancel (f (w j)) y]
      exact Submodule.add_mem _ (Lin _ diff) yin

end Flag

universe u

/-- All pairs of matrices in the space commute. -/
def Commuting {K : Type*} [Field K] {n : ℕ} (A : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X

def Upper {K : Type*} [Field K] {n : ℕ} (A : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ X ∈ A, ∀ i j, j < i → X i j = 0

/-- Step 1, first half. The combinations over a larger field commute and have the same dimension. -/
lemma extend {K C : Type u} [Field K] [Field C] [Algebra K C] {n : ℕ}
    (A : Submodule K (Matrix (Fin n) (Fin n) K)) (comm : Commuting A) :
    ∃ B : Submodule C (Matrix (Fin n) (Fin n) C), Commuting B ∧ finrank C B = finrank K A := by
  let φ := algebraMap K C
  let a := finBasis K A
  -- The matrix whose rows are the entries of the basis elements.
  let M : Matrix (Fin (finrank K A)) (Fin (n * n)) K :=
    fun i k => (a i : Matrix _ _ K) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let flat (L : Type u) [Field L] : Matrix (Fin n) (Fin n) L →ₗ[L] (Fin (n * n) → L) :=
    { toFun := fun X k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have flatInj : Function.Injective (flat K) := by
    intro X Y h
    ext i j
    have h' : X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 =
      Y (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 := congrFun h _
    rwa [Equiv.symm_apply_apply] at h'
  have liM : LinearIndependent K M.row :=
    (a.linearIndependent.map' A.subtype A.ker_subtype).map' (flat K)
      (LinearMap.ker_eq_bot.mpr flatInj)
  have rk : (M.map φ).rank = finrank K A := by
    rw [← (Arche.Lessons.Rank.Extension.extension φ M).1, liM.rank_matrix, Fintype.card_fin]
  let c : Fin (finrank K A) → Matrix (Fin n) (Fin n) C := fun i => (a i : Matrix _ _ K).map φ
  have liC : LinearIndependent C (M.map φ).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      Matrix.finrank_span_range_row, rk]
  have lic : LinearIndependent C c := LinearIndependent.of_comp (flat C) liC
  refine ⟨Submodule.span C (Set.range c), ?_, by rw [finrank_span_eq_card lic, Fintype.card_fin]⟩
  intro X hX Y hY
  induction hX, hY using Submodule.span_induction₂ with
  | mem_mem X Y hX hY =>
    obtain ⟨i, rfl⟩ := hX
    obtain ⟨j, rfl⟩ := hY
    simp only [c, ← Matrix.map_mul, comm _ (a i).2 _ (a j).2]
  | zero_left => simp
  | zero_right => simp
  | add_left X Y Z _ _ _ h h' => rw [add_mul, mul_add, h, h']
  | add_right X Y Z _ _ _ h h' => rw [add_mul, mul_add, h, h']
  | smul_left r X Y _ _ h => rw [smul_mul_assoc, mul_smul_comm, h]
  | smul_right r X Y _ _ h => rw [smul_mul_assoc, mul_smul_comm, h]

/-- Step 1, second half. A change of basis makes all matrices upper triangular. -/
lemma triangular {C : Type*} [Field C] [IsAlgClosed C] {n : ℕ}
    (A : Submodule C (Matrix (Fin n) (Fin n) C)) (comm : Commuting A) :
    ∃ B : Submodule C (Matrix (Fin n) (Fin n) C), Commuting B ∧ Upper B ∧
      finrank C B = finrank C A := by
  let τ : Matrix (Fin n) (Fin n) C ≃ₐ[C] End C (Fin n → C) := Matrix.toLinAlgEquiv'
  obtain ⟨b, hb⟩ := flag n (Module.finrank_fin_fun C) (τ '' (A : Set _)) (by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    rw [← map_mul, ← map_mul, comm X hX Y hY])
  let Φ : Matrix (Fin n) (Fin n) C ≃ₐ[C] Matrix (Fin n) (Fin n) C :=
    τ.trans (LinearMap.toMatrixAlgEquiv b)
  refine ⟨A.map Φ.toLinearMap, ?_, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    change Φ X * Φ Y = Φ Y * Φ X
    rw [← map_mul, ← map_mul, comm X hX Y hY]
  · rintro _ ⟨X, hX, rfl⟩ i j hij
    change LinearMap.toMatrixAlgEquiv b (τ X) i j = 0
    rw [LinearMap.toMatrixAlgEquiv_apply]
    have h := (b.mem_span_image).mp (hb (τ X) ⟨X, hX, rfl⟩ j)
    by_contra ne
    exact absurd (h (Finsupp.mem_support_iff.mpr ne)) (not_le.mpr hij)
  · exact LinearEquiv.finrank_map_eq Φ.toLinearEquiv A

/-- `aₙ - aₙ₋₁ = ⌊n/2⌋`, for `n = m + 2`. -/
lemma floor (m : ℕ) : (m + 2) ^ 2 / 4 = (m + 1) ^ 2 / 4 + (m + 2) / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h1 : (2 * k + 2) ^ 2 = 4 * (k ^ 2 + 2 * k + 1) := by ring
    have h2 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [h1, h2]; omega
  · have h1 : (2 * k + 1 + 2) ^ 2 = 4 * (k ^ 2 + 3 * k + 2) + 1 := by ring
    have h2 : (2 * k + 1 + 1) ^ 2 = 4 * (k ^ 2 + 2 * k + 1) := by ring
    rw [h1, h2]; omega

section Cut
variable {C : Type*} [Field C] {m : ℕ}

/-- Delete one row and the column with the same number, chosen by the embedding `e`. -/
def cut (e : Fin (m + 1) → Fin (m + 2)) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) C →ₗ[C] Matrix (Fin (m + 1)) (Fin (m + 1)) C where
  toFun X := X.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cutFirst_mul (X Y : Matrix (Fin (m + 2)) (Fin (m + 2)) C) (hX : ∀ i j, j < i → X i j = 0) :
    cut Fin.succ (X * Y) = cut Fin.succ X * cut Fin.succ Y := by
  ext i j
  change (X * Y) i.succ j.succ = ∑ k : Fin (m + 1), X i.succ k.succ * Y k.succ j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, hX _ _ (Fin.succ_pos i), zero_mul, zero_add]

lemma cutLast_mul (X Y : Matrix (Fin (m + 2)) (Fin (m + 2)) C) (hY : ∀ i j, j < i → Y i j = 0) :
    cut Fin.castSucc (X * Y) = cut Fin.castSucc X * cut Fin.castSucc Y := by
  ext i j
  change (X * Y) i.castSucc j.castSucc = ∑ k : Fin (m + 1), X i.castSucc k.castSucc * Y k.castSucc j.castSucc
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hY _ _ (Fin.castSucc_lt_last j), mul_zero, add_zero]

/-- Step 2, the count. The kernel of a deletion on `A` has at least the dimension `⌊n/2⌋ + 1`. -/
lemma kernelSize (e : Fin (m + 1) → Fin (m + 2)) (A : Submodule C (Matrix (Fin (m + 2)) (Fin (m + 2)) C))
    (big : (m + 2) ^ 2 / 4 + 1 < finrank C A)
    (image : finrank C (A.map (cut e)) ≤ (m + 1) ^ 2 / 4 + 1) :
    (m + 2) / 2 + 1 ≤ finrank C (LinearMap.ker ((cut e).domRestrict A)) := by
  have h := ((cut e).domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  have := floor m
  omega

end Cut

/-- Steps 2 to 4: the bound for spaces of upper triangular matrices, by induction on `n`. -/
lemma upperBound {C : Type*} [Field C] (m : ℕ) :
    ∀ A : Submodule C (Matrix (Fin (m + 1)) (Fin (m + 1)) C), Commuting A → Upper A →
      finrank C A ≤ (m + 1) ^ 2 / 4 + 1 := by
  induction m with
  | zero =>
    intro A _ _
    have := A.finrank_le
    rw [Module.finrank_matrix] at this
    simpa using this
  | succ m ih =>
    intro A comm upper
    by_contra! big
    -- Step 2. The images under both deletions commute and are upper triangular.
    have first : (m + 2) / 2 + 1 ≤ finrank C (LinearMap.ker ((cut Fin.succ).domRestrict A)) := by
      refine kernelSize _ A big (ih _ ?_ ?_)
      · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
        rw [← cutFirst_mul X Y (upper X hX), ← cutFirst_mul Y X (upper Y hY), comm X hX Y hY]
      · rintro _ ⟨X, hX, rfl⟩ i j h
        exact upper X hX _ _ (Fin.succ_lt_succ_iff.mpr h)
    have last : (m + 2) / 2 + 1 ≤ finrank C (LinearMap.ker ((cut Fin.castSucc).domRestrict A)) := by
      refine kernelSize _ A big (ih _ ?_ ?_)
      · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
        rw [← cutLast_mul X Y (upper Y hY), ← cutLast_mul Y X (upper X hX), comm X hX Y hY]
      · rintro _ ⟨X, hX, rfl⟩ i j h
        exact upper X hX _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)
    -- The first kernel consists of the matrices with one nonzero row, the second of those with one
    -- nonzero column.
    have rowOnly (X : LinearMap.ker ((cut Fin.succ).domRestrict A)) (i : Fin (m + 1)) (j) :
        X.1.1 i.succ j = 0 := by
      cases j using Fin.cases with
      | zero => exact upper _ X.1.2 _ _ (Fin.succ_pos i)
      | succ j =>
        have h : cut Fin.succ X.1.1 = 0 := LinearMap.mem_ker.mp X.2
        exact congrFun (congrFun h i) j
    have colOnly (Y : LinearMap.ker ((cut Fin.castSucc).domRestrict A)) (i) (j : Fin (m + 1)) :
        Y.1.1 i j.castSucc = 0 := by
      cases i using Fin.lastCases with
      | last => exact upper _ Y.1.2 _ _ (Fin.castSucc_lt_last j)
      | cast i =>
        have h : cut Fin.castSucc Y.1.1 = 0 := LinearMap.mem_ker.mp Y.2
        exact congrFun (congrFun h i) j
    -- A row is a functional on the columns.
    let row : LinearMap.ker ((cut Fin.succ).domRestrict A) →ₗ[C] Dual C (Fin (m + 2) → C) :=
      { toFun := fun X => dotProductBilin C C (X.1.1 0)
        map_add' := fun X Y => map_add (dotProductBilin C C) _ _
        map_smul' := fun a X => map_smul (dotProductBilin C C) a _ }
    let col : LinearMap.ker ((cut Fin.castSucc).domRestrict A) →ₗ[C] (Fin (m + 2) → C) :=
      { toFun := fun Y i => Y.1.1 i (Fin.last _)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have rowInj : Function.Injective row := by
      intro X Y h
      apply Subtype.ext; apply Subtype.ext
      ext i j
      cases i using Fin.cases with
      | zero =>
        have := LinearMap.congr_fun h (Pi.single j 1)
        simpa [row, dotProductBilin] using this
      | succ i => rw [rowOnly X, rowOnly Y]
    have colInj : Function.Injective col := by
      intro X Y h
      apply Subtype.ext; apply Subtype.ext
      ext i j
      cases j using Fin.lastCases with
      | last => exact congrFun h i
      | cast j => rw [colOnly X, colOnly Y]
    -- Step 3. Compare the entries of `XY` and `YX` in the upper right corner.
    have orth : LinearMap.range row ≤ up (LinearMap.range col) := by
      rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      have h := congrFun (congrFun (comm X X.1.2 Y Y.1.2) 0) (Fin.last _)
      have zero : (Y.1.1 * X.1.1) 0 (Fin.last _) = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        have a : X.1.1 (Fin.last (m + 1)) (Fin.last _) = 0 := by
          rw [← Fin.succ_last]; exact rowOnly X _ _
        rw [a, mul_zero, add_zero]
        exact Finset.sum_eq_zero fun k _ => by rw [colOnly Y, zero_mul]
      rw [zero] at h
      exact h
    -- Step 4. The dimensions add up to at most `n`.
    have bound := Submodule.finrank_mono orth
    have size := upSize (LinearMap.range col)
    rw [LinearMap.finrank_range_of_inj rowInj] at bound
    rw [LinearMap.finrank_range_of_inj colInj, Module.finrank_fin_fun] at size
    omega

/-- The bound for every field. -/
lemma bound {K : Type u} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (A : Submodule K (Matrix (Fin n) (Fin n) K)) (comm : Commuting A) :
    finrank K A ≤ n ^ 2 / 4 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨B, cB, eB⟩ := extend (C := AlgebraicClosure K) A comm
  obtain ⟨T, cT, uT, eT⟩ := triangular B cB
  rw [← eB, ← eT]
  exact upperBound m T cT uT

section Equality
variable (K : Type*) [Field K] (k l : ℕ)

/-- Step 5. The matrices `c 1 + (0 B; 0 0)`. -/
def block : K × Matrix (Fin k) (Fin l) K →ₗ[K] Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K where
  toFun p := fromBlocks (p.1 • 1) p.2 0 (p.1 • 1)
  map_add' p q := by simp [fromBlocks_add, add_smul]
  map_smul' a p := by simp [fromBlocks_smul, smul_smul]

lemma block_apply (p : K × Matrix (Fin k) (Fin l) K) :
    block K k l p = p.1 • (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) +
      fromBlocks 0 p.2 0 0 := by
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  simp [block]

lemma block_mul (p q : K × Matrix (Fin k) (Fin l) K) :
    block K k l p * block K k l q = block K k l (p.1 * q.1, p.1 • q.2 + q.1 • p.2) := by
  simp only [block, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_multiply]
  simp [smul_smul, mul_comm]

/-- Step 5. These matrices form a commutative algebra. -/
def family : Subalgebra K (Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) where
  carrier := Set.range (block K k l)
  mul_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨_, (block_mul K k l p q).symm⟩
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
  algebraMap_mem' := fun a => ⟨(a, 0), by simp [block_apply, Algebra.algebraMap_eq_smul_one]⟩

lemma family_size (hl : 1 ≤ l) : finrank K (family K k l) = k * l + 1 := by
  have inj : Function.Injective (block K k l) := by
    rintro ⟨c, B⟩ ⟨d, D⟩ h
    obtain ⟨diag, rfl, -, corner⟩ := fromBlocks_inj.mp h
    have eq := congrFun (congrFun corner ⟨0, hl⟩) ⟨0, hl⟩
    have eq' : c = d := by simpa using eq
    rw [eq']
  have h := LinearMap.finrank_range_of_inj inj
  rw [Module.finrank_prod, Module.finrank_matrix] at h
  change finrank K (LinearMap.range (block K k l)) = _
  rw [h]; simp [add_comm]

end Equality

lemma sharp (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Subalgebra K (Matrix (Fin n) (Fin n) K), (∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) ∧
      finrank K S = n ^ 2 / 4 + 1 := by
  have split : n / 2 + (n - n / 2) = n := by omega
  let e : Matrix (Fin (n / 2) ⊕ Fin (n - n / 2)) (Fin (n / 2) ⊕ Fin (n - n / 2)) K ≃ₐ[K]
      Matrix (Fin n) (Fin n) K := reindexAlgEquiv K K (finSumFinEquiv.trans (finCongr split))
  refine ⟨(family K (n / 2) (n - n / 2)).map e.toAlgHom, ?_, ?_⟩
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩
    change e (block K _ _ p) * e (block K _ _ q) = e (block K _ _ q) * e (block K _ _ p)
    rw [← map_mul e, ← map_mul e, block_mul, block_mul, mul_comm p.1, add_comm (p.1 • q.2)]
  · have h := LinearEquiv.finrank_map_eq e.toLinearEquiv
      (Subalgebra.toSubmodule (family K (n / 2) (n - n / 2)))
    refine Eq.trans h ?_
    refine (family_size K _ _ (by omega)).trans ?_
    congr 1
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
        show (2 * k) ^ 2 = 4 * (k * k) by ring]; omega
    · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
        show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega

/-- lin.further.commuting-bound.proof. Schur's bound for subspaces of commuting matrices, the
special case of commutative subalgebras, and equality for some commutative subalgebra. -/
theorem commutingBound {K : Type u} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (∀ A : Submodule K (Matrix (Fin n) (Fin n) K), (∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X) →
      finrank K A ≤ n ^ 2 / 4 + 1) ∧
    (∀ S : Subalgebra K (Matrix (Fin n) (Fin n) K), (∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) →
      finrank K S ≤ n ^ 2 / 4 + 1) ∧
    ∃ S : Subalgebra K (Matrix (Fin n) (Fin n) K), (∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) ∧
      finrank K S = n ^ 2 / 4 + 1 :=
  ⟨bound hn, fun S h => bound hn (Subalgebra.toSubmodule S) h, sharp K hn⟩

end Arche.Lessons.MissingAlgebra.Linear.CommutingBound
