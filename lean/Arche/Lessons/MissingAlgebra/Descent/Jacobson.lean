import Arche.Lessons.MissingAlgebra.Descent.Derivations
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial

/-! Jacobson's correspondence between intermediate fields of a purely inseparable extension of
exponent one and restricted subalgebras of derivations. -/

open Module Finset

namespace Arche.Lessons.MissingAlgebra.Descent.Jacobson

open Derivations

section StepOne
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Step 1: the commutator of two derivations. -/
def comm (D E : Derivation R A A) : Derivation R A A :=
  Derivation.mk' (D.toLinearMap ∘ₗ E.toLinearMap - E.toLinearMap ∘ₗ D.toLinearMap) fun x y => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz,
      map_add, smul_eq_mul]
    ring

@[simp] theorem comm_apply (D E : Derivation R A A) (x : A) : comm D E x = D (E x) - E (D x) := rfl

/-- Step 1: the formula of Leibniz. -/
theorem leibniz_iter (D : Derivation R A A) (x y : A) (k : ℕ) :
    D^[k] (x * y) = ∑ ij ∈ antidiagonal k, (k.choose ij.1 : A) * (D^[ij.1] x * D^[ij.2] y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_antidiagonal_choose_succ_mul (fun i j => D^[i] x * D^[j] y),
      Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij h => ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 h).symm]
    simp only [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul, Function.iterate_succ_apply']
    ring

/-- Step 1: the `p`-th power of a derivation in characteristic `p`. -/
def pth (p : ℕ) [hp : Fact p.Prime] [CharP A p] (D : Derivation R A A) : Derivation R A A :=
  Derivation.mk' (D.toLinearMap ^ p) fun x y => by
    have hc : ∀ z, (D.toLinearMap ^ p) z = D^[p] z := fun z => pow_apply_eq_iterate _ _ _
    rw [hc, hc, hc, leibniz_iter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
      ← Nat.succ_pred_eq_of_pos hp.out.pos, sum_range_succ']
    rw [sum_eq_zero fun i hi => ?_]
    · simp only [smul_eq_mul, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self,
        Function.iterate_zero, id, Nat.sub_zero, Nat.cast_one]
      ring
    · have hlt : i + 1 < p := by
        have := mem_range.1 hi
        have := Nat.succ_pred_eq_of_pos hp.out.pos
        omega
      rw [Nat.succ_pred_eq_of_pos hp.out.pos, (CharP.cast_eq_zero_iff A p _).2
        (hp.out.dvd_choose_self i.succ_ne_zero hlt), zero_mul]

@[simp] theorem pth_apply (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (x : A) :
    pth p D x = D^[p] x := pow_apply_eq_iterate D.toLinearMap p x

end StepOne

section StepThree
variable {N F : Type*} [Field N] [Field F] [Algebra N F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

theorem factorial_ne {k : ℕ} (hk : k < p) : (k.factorial : F) ≠ 0 := fun h =>
  absurd ((hp.out.dvd_factorial).1 ((CharP.cast_eq_zero_iff F p _).1 h)) (not_le.2 hk)

/-- The projection `ε(y) = ∑ (-x)^j / j! D^j(y)`. -/
def eps (p : ℕ) (D : Derivation N F F) (x y : F) : F :=
  ∑ j ∈ range p, (-x) ^ j / (j.factorial : F) * D^[j] y

theorem eps_const (D : Derivation N F F) (hD : ∀ y, D^[p] y = 0) {x : F} (hx : D x = 1) (y : F) :
    D (eps p D x y) = 0 := by
  have key : ∀ m < p, D (∑ j ∈ range (m + 1), (-x) ^ j / (j.factorial : F) * D^[j] y) =
      (-x) ^ m / (m.factorial : F) * D^[m + 1] y := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hf := factorial_ne (F := F) hm
      have hd : D ((-x) ^ (m + 1) / ((m + 1).factorial : F)) = -((-x) ^ m / (m.factorial : F)) := by
        rw [Derivation.leibniz_div_const _ _ _ (D.map_natCast _), Derivation.leibniz_pow, map_neg, hx]
        rw [Nat.factorial_succ, Nat.cast_mul] at hf ⊢
        have h1 := left_ne_zero_of_mul hf
        have h2 := right_ne_zero_of_mul hf
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        field_simp
      rw [sum_range_succ, map_add, ih (by omega), Derivation.leibniz, hd,
        Function.iterate_succ_apply' _ (m + 1)]
      simp only [smul_eq_mul]
      ring
  have h1 := key (p - 1) (Nat.sub_lt hp.out.pos one_pos)
  rw [Nat.sub_add_cancel hp.out.one_le, hD, mul_zero] at h1
  exact h1

/-- Taylor's formula: `y = ∑ x^i / i! ε(D^i(y))`. -/
theorem taylor (D : Derivation N F F) (hD : ∀ y, D^[p] y = 0) (x y : F) :
    ∑ i ∈ range p, x ^ i / (i.factorial : F) * eps p D x (D^[i] y) = y := by
  have hbig : ∀ m, p ≤ m → D^[m] y = 0 := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Function.iterate_add_apply, hD]
  let f : ℕ → ℕ → F := fun i j =>
    x ^ i / (i.factorial : F) * ((-x) ^ j / (j.factorial : F) * D^[i + j] y)
  have h1 : ∀ i ∈ range p, x ^ i / (i.factorial : F) * eps p D x (D^[i] y) =
      ∑ j ∈ range (p - i), f i j := by
    intro i _
    rw [eps, mul_sum]
    have : ∀ j, x ^ i / (i.factorial : F) * ((-x) ^ j / (j.factorial : F) * D^[j] (D^[i] y)) = f i j :=
      fun j => by simp only [f]; rw [← Function.iterate_add_apply, add_comm j i]
    simp only [this]
    refine (sum_subset (range_mono (Nat.sub_le _ _)) fun j _ hj => ?_).symm
    simp only [f]
    rw [hbig _ (by rw [mem_range] at hj; omega), mul_zero, mul_zero]
  rw [sum_congr rfl h1, ← sum_range_diag_flip]
  have h2 : ∀ m ∈ range p, ∑ k ∈ range (m + 1), f k (m - k) =
      D^[m] y / (m.factorial : F) * (x + -x) ^ m := by
    intro m hm
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hmp := mem_range.1 hm
    have a := factorial_ne (F := F) hmp
    have b := factorial_ne (F := F) (hkm.trans_lt hmp)
    have c := factorial_ne (F := F) ((Nat.sub_le m k).trans_lt hmp)
    have e : (m.choose k : F) * (k.factorial : F) * ((m - k).factorial : F) = (m.factorial : F) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hkm]
    simp only [f, Nat.add_sub_cancel' hkm]
    field_simp
    rw [← e]
    ring
  rw [sum_congr rfl h2, sum_eq_single 0 (fun m _ hm => by simp [hm])
    (fun h => absurd (mem_range.2 hp.out.pos) h)]
  simp

omit hp [CharP F p] in
theorem iter_pow (D : Derivation N F F) {x : F} (hx : D x = 1) (i k : ℕ) :
    D^[k] (x ^ i) = (i.descFactorial k : F) * x ^ (i - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.map_natCast,
      Derivation.leibniz_pow, hx, Nat.descFactorial_succ, Nat.cast_mul]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.sub_sub]
    ring

/-- Step 3: the powers of `x` are a basis of `F` over the constants of `D`. -/
theorem one_variable (D : Derivation N F F) (hD : ∀ y, D^[p] y = 0) {x : F} (hx : D x = 1)
    (hN : ∀ y, D y = 0 → y ∈ Set.range (algebraMap N F)) :
    ∃ b : Basis (Fin p) N F, ∀ k, b k = x ^ (k : ℕ) := by
  classical
  have hli : LinearIndependent N fun k : Fin p => x ^ (k : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    by_contra hne
    push Not at hne
    obtain ⟨k, hk, hmax⟩ := (univ.filter fun k => b k ≠ 0).exists_max_image id
      (hne.imp fun i hi => by simpa using hi)
    have h1 := congrArg (D.toLinearMap ^ (k : ℕ)) hb
    rw [map_sum, map_zero, sum_eq_single k] at h1
    · rw [map_smul, pow_apply_eq_iterate] at h1
      have h2 : D^[(k : ℕ)] (x ^ (k : ℕ)) = ((k : ℕ).factorial : F) := by
        rw [iter_pow D hx, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      rw [show (⇑D.toLinearMap)^[(k : ℕ)] (x ^ (k : ℕ)) = _ from h2] at h1
      exact (smul_ne_zero (mem_filter.1 hk).2 (factorial_ne k.2)) h1
    · intro i _ hik
      rw [map_smul, pow_apply_eq_iterate]
      by_cases hi : b i = 0
      · rw [hi, zero_smul]
      · have hlt : i < k := lt_of_le_of_ne (hmax i (by simpa using hi)) hik
        rw [show (⇑D.toLinearMap)^[(k : ℕ)] (x ^ (i : ℕ)) = _ from iter_pow D hx i k,
          Nat.descFactorial_eq_zero_iff_lt.2 hlt, Nat.cast_zero, zero_mul, smul_zero]
    · simp
  refine ⟨Basis.mk hli fun y _ => ?_, fun k => by simp⟩
  rw [← taylor D hD x y, sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := hN _ (eps_const D hD hx (D^[(i : ℕ)] y))
  have : x ^ (i : ℕ) / ((i : ℕ).factorial : F) * eps p D x (D^[(i : ℕ)] y) =
      (c / ((i : ℕ).factorial : N)) • x ^ (i : ℕ) := by
    rw [Algebra.smul_def, map_div₀, map_natCast, hc]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end StepThree

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- A restricted subalgebra over `L`. -/
def Restricted (p : ℕ) [Fact p.Prime] [CharP L p] (g : Submodule L (Derivation K L L)) : Prop :=
  (∀ D ∈ g, ∀ E ∈ g, comm D E ∈ g) ∧ ∀ D ∈ g, pth p D ∈ g

/-- `L^𝔤`, the elements that are killed by all derivations in `𝔤`. -/
def constants (g : Set (Derivation K L L)) : IntermediateField K L where
  carrier := {x | ∀ D ∈ g, D x = 0}
  mul_mem' := fun hx hy D hD => by rw [Derivation.leibniz, hx D hD, hy D hD]; simp
  add_mem' := fun hx hy D hD => by rw [map_add, hx D hD, hy D hD, add_zero]
  algebraMap_mem' := fun r D _ => D.map_algebraMap r
  inv_mem' := fun x hx D hD => by rw [Derivation.leibniz_inv, hx D hD, smul_zero]

omit hp [CharP L p] in
theorem mem_constants {g : Set (Derivation K L L)} {x : L} :
    x ∈ constants g ↔ ∀ D ∈ g, D x = 0 := Iff.rfl

/-- `Der_M(L)`, as the derivations over `K` that kill `M`. -/
def der (M : IntermediateField K L) : Submodule L (Derivation K L L) where
  carrier := {D | ∀ x ∈ M, D x = 0}
  add_mem' := fun hD hE x hx => by rw [add_apply, hD x hx, hE x hx, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a D hD x hx => by rw [smul_apply, hD x hx, smul_zero]

omit hp [CharP L p] in
theorem mem_der {M : IntermediateField K L} {D : Derivation K L L} :
    D ∈ der M ↔ ∀ x ∈ M, D x = 0 := Iff.rfl

/-- The derivations that kill `M` are the derivations over `M`. -/
noncomputable def derEquiv (M : IntermediateField K L) : Derivation M L L ≃ₗ[L] der M :=
  LinearEquiv.ofBijective
    { toFun := fun D => ⟨D.restrictScalars K, fun x hx => D.map_algebraMap ⟨x, hx⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun D E h => Derivation.ext fun x => DFunLike.congr_fun (congrArg Subtype.val h) x,
      fun D => ⟨{ toFun := D.1
                  map_add' := map_add D.1
                  map_smul' := fun m x => by
                    change D.1 ((m : L) * x) = (m : L) * D.1 x
                    rw [Derivation.leibniz, D.2 m m.2]; simp
                  map_one_eq_zero' := D.1.map_one_eq_zero
                  leibniz' := D.1.leibniz }, rfl⟩⟩

omit hp [CharP L p] in
theorem comb_apply {ι : Type*} (s : Finset ι) (c : ι → L) (G : ι → Derivation K L L) (z : L) :
    (∑ k ∈ s, c k • G k) z = ∑ k ∈ s, c k * G k z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_apply, ih, smul_apply, smul_eq_mul]

omit hp [CharP L p] in
/-- Step 2: for independent derivations `E_1, …, E_n` some matrix `E_i(x_j)` is invertible. -/
theorem invertible_values {n : ℕ} (E : Fin n → Derivation K L L) (hE : LinearIndependent L E) :
    ∃ x : Fin n → L, IsUnit (Matrix.of fun i j => E i (x j)).det := by
  classical
  let v : L → Fin n → L := fun x i => E i x
  -- The vectors `(E_1(x), …, E_n(x))` span.
  have hspan : ⊤ ≤ Submodule.span L (Set.range v) := by
    by_contra hc
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun h => hc h.ge)
    have hval : ∀ w : Fin n → L, f w = ∑ i, w i * f (Pi.single i 1) := fun w => by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp
    have h0 : ∑ i, f (Pi.single i 1) • E i = 0 := Derivation.ext fun x => by
      have h1 : f (v x) = 0 := LinearMap.mem_ker.1 (hle (Submodule.subset_span (Set.mem_range_self x)))
      rw [hval] at h1
      rw [comb_apply]
      exact (sum_congr rfl fun i _ => mul_comm _ _).trans h1
    have h3 := Fintype.linearIndependent_iff.1 hE _ h0
    exact hf (LinearMap.ext fun w =>
      (hval w).trans (sum_eq_zero fun i _ => by rw [h3 i, mul_zero]))
  let B := Basis.ofSpan hspan
  have hB : ∀ i, ∃ x, v x = B i := fun i => Basis.ofSpan_subset hspan ⟨i, rfl⟩
  let e := B.indexEquiv (Pi.basisFun L (Fin n))
  let B' := B.reindex e
  choose y hy using hB
  let x : Fin n → L := fun j => y (e.symm j)
  have hx : ∀ j, v (x j) = B' j := fun j => by simp [x, hy, B']
  refine ⟨x, isUnit_iff_ne_zero.2 fun h0 => ?_⟩
  obtain ⟨c, hc, he⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hc (funext fun j => Fintype.linearIndependent_iff.1 B'.linearIndependent c ?_ j)
  funext i
  have := congrFun he i
  simp only [← hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

theorem basis_of_subspace {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (g : Submodule F V)
    [FiniteDimensional F g] :
    ∃ E : Fin (finrank F g) → V, LinearIndependent F E ∧ ∀ i, E i ∈ g :=
  ⟨fun i => (finBasis F g i).1,
    (finBasis F g).linearIndependent.map' g.subtype g.ker_subtype, fun i => (finBasis F g i).2⟩

omit hp [CharP L p] in
/-- Step 2, the choice: a basis of `𝔤` and elements with `D_i(x_j) = δ_ij`. -/
theorem dual_basis (g : Submodule L (Derivation K L L)) [FiniteDimensional L g] :
    ∃ (D : Fin (finrank L g) → Derivation K L L) (x : Fin (finrank L g) → L),
      (∀ i, D i ∈ g) ∧ LinearIndependent L D ∧ Submodule.span L (Set.range D) = g ∧
      ∀ i j, D i (x j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨E, hE, hEg⟩ := basis_of_subspace g
  obtain ⟨x, hA⟩ := invertible_values E hE
  -- Multiply by the inverse matrix.
  let A := Matrix.of fun i j => E i (x j)
  let D : Fin (finrank L g) → Derivation K L L := fun i => ∑ k, A⁻¹ i k • E k
  have hδ : ∀ i j, D i (x j) = if i = j then 1 else 0 := fun i j => by
    have h1 : (A⁻¹ * A) i j = D i (x j) := by rw [comb_apply]; rfl
    rw [← h1, Matrix.nonsing_inv_mul _ hA, Matrix.one_apply]
  have hmem : ∀ i, D i ∈ g := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hEg k)
  have hli : LinearIndependent L D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun G : Derivation K L L => G (x j)) hc
    simpa [comb_apply, hδ] using this
  refine ⟨D, x, hmem, hli, ?_, hδ⟩
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact hmem i
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

omit hp [CharP L p] in
/-- Step 2: an element of `𝔤` that kills all `x_j` is `0`. -/
theorem eq_zero_of_values {n : ℕ} {g : Submodule L (Derivation K L L)} {D : Fin n → Derivation K L L}
    {x : Fin n → L} (hs : Submodule.span L (Set.range D) = g)
    (hδ : ∀ i j, D i (x j) = if i = j then 1 else 0) {F : Derivation K L L} (hF : F ∈ g)
    (h0 : ∀ j, F (x j) = 0) : F = 0 := by
  rw [← hs, Submodule.mem_span_range_iff_exists_fun] at hF
  obtain ⟨c, rfl⟩ := hF
  have hc : ∀ j, c j = 0 := fun j => by simpa [comb_apply, hδ] using h0 j
  simp [hc]

/-- Step 2: the chosen derivations commute, and their `p`-th powers are `0`. -/
theorem commute_and_power {n : ℕ} {g : Submodule L (Derivation K L L)} (hg : Restricted p g)
    {D : Fin n → Derivation K L L} {x : Fin n → L} (hm : ∀ i, D i ∈ g)
    (hs : Submodule.span L (Set.range D) = g)
    (hδ : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    (∀ i j z, D i (D j z) = D j (D i z)) ∧ ∀ i z, (D i)^[p] z = 0 := by
  have hc : ∀ i j k, D i (D j (x k)) = 0 := fun i j k => by
    rw [hδ]; split_ifs
    · exact (D i).map_one_eq_zero
    · exact map_zero _
  constructor
  · intro i j z
    have h := eq_zero_of_values hs hδ (hg.1 _ (hm i) _ (hm j)) fun k => by
      rw [comm_apply, hc, hc, sub_zero]
    exact sub_eq_zero.1 (DFunLike.congr_fun h z)
  · intro i z
    have h := eq_zero_of_values hs hδ (hg.2 _ (hm i)) fun k => by
      obtain ⟨m, hm2⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
      rw [pth_apply, hm2, Function.iterate_add_apply]
      change (D i)^[m] (D i (D i (x k))) = 0
      rw [hc]
      exact iterate_map_zero _ _
    rw [← pth_apply, h]; rfl

/-- Step 4, one step of the tower. -/
theorem tower_step (F N : IntermediateField K L) (D : Derivation K L L) (hFD : ∀ y ∈ F, D y ∈ F)
    (hD : ∀ y, D^[p] y = 0) {x : L} (hxF : x ∈ F) (hx : D x = 1)
    (hN : ∀ y, y ∈ N ↔ y ∈ F ∧ D y = 0) : finrank N L = p * finrank F L := by
  have hle : N ≤ F := fun y hy => ((hN y).1 hy).1
  let F' := IntermediateField.extendScalars hle
  let D' : Derivation N F' F' :=
    { toFun := fun y => ⟨D y, hFD y y.2⟩
      map_add' := fun a b => Subtype.ext (map_add D _ _)
      map_smul' := fun m a => Subtype.ext (by
        change D ((m : L) * a) = (m : L) * D a
        rw [Derivation.leibniz, ((hN m).1 m.2).2]; simp)
      map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
      leibniz' := fun a b => Subtype.ext (D.leibniz _ _) }
  have hiter : ∀ k (y : F'), ((D'^[k] y : F') : L) = D^[k] y := fun k y => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  obtain ⟨b, -⟩ := one_variable (p := p) D' (fun y => Subtype.ext (by rw [hiter, hD]; rfl))
    (x := ⟨x, hxF⟩) (Subtype.ext hx) fun y hy =>
      ⟨⟨y, (hN y).2 ⟨y.2, congrArg Subtype.val hy⟩⟩, rfl⟩
  have h1 : finrank N F' = p := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have h2 := finrank_mul_finrank N F' L
  rw [h1] at h2
  exact h2.symm

/-- Step 4: `[L : L^𝔤] = p^n`. -/
theorem degree {g : Submodule L (Derivation K L L)} [FiniteDimensional L g] (hg : Restricted p g) :
    finrank (constants (g : Set (Derivation K L L))) L = p ^ finrank L g := by
  obtain ⟨D, x, hm, -, hs, hδ⟩ := dual_basis g
  obtain ⟨hcomm, hpow⟩ := commute_and_power hg hm hs hδ
  -- The field killed by the first `i` derivations.
  let N : ℕ → IntermediateField K L := fun i => constants {E | ∃ j : Fin (finrank L g), (j : ℕ) < i ∧ E = D j}
  have hNmem : ∀ i y, y ∈ N i ↔ ∀ j : Fin _, (j : ℕ) < i → D j y = 0 := fun i y =>
    ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, by rintro h _ ⟨j, hj, rfl⟩; exact h j hj⟩
  have key : ∀ i ≤ finrank L g, finrank (N i) L = p ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      have : N 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact (hNmem 0 y).2 fun j hj => absurd hj (Nat.not_lt_zero _)
      rw [this, IntermediateField.finrank_top, pow_zero]
    | succ i ih =>
      intro hi
      let k : Fin (finrank L g) := ⟨i, hi⟩
      rw [tower_step (p := p) (N i) (N (i + 1)) (D k) ?_ (hpow k) (x := x k) ?_ (by simp [hδ]) ?_,
        ih (by omega), pow_succ']
      · intro y hy
        rw [hNmem] at hy ⊢
        intro j hj
        rw [hcomm, hy j hj, map_zero]
      · rw [hNmem]
        intro j hj
        rw [hδ, ite_eq_right]
        rintro rfl
        exact lt_irrefl _ hj
      · intro y
        rw [hNmem, hNmem]
        constructor
        · exact fun h => ⟨fun j hj => h j (by omega), h k (Nat.lt_succ_self i)⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact h1 j h
          · rwa [show j = k from Fin.ext h]
  have hfin : constants (g : Set (Derivation K L L)) = N (finrank L g) := by
    ext y
    rw [hNmem, mem_constants]
    refine ⟨fun h j _ => h _ (hm j), fun h E hE => ?_⟩
    have hE' : E ∈ Submodule.span L (Set.range D) := by rw [hs]; exact hE
    clear hE
    induction hE' using Submodule.span_induction with
    | mem E hm => obtain ⟨j, rfl⟩ := hm; exact h j j.2
    | zero => rfl
    | add E F _ _ h1 h2 => rw [add_apply]; simp_all
    | smul a E _ h1 => rw [smul_apply]; simp_all
  rw [hfin, key _ le_rfl]

/-- `Der_M(L)` is a restricted subalgebra. -/
theorem restricted_der (M : IntermediateField K L) : Restricted p (der M) :=
  ⟨fun D hD E hE x hx => by rw [comm_apply, hD x hx, hE x hx, map_zero, map_zero, sub_zero],
    fun D hD x hx => by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp.out.one_le
      rw [pth_apply, hm, Function.iterate_succ_apply, hD x hx]
      exact iterate_map_zero _ _⟩

variable [FiniteDimensional K L]

theorem finite_der (h : Powers K L p) : FiniteDimensional L (Derivation K L L) := by
  obtain ⟨n, -, x, hx⟩ := generators h
  exact (values h hx).symm.finiteDimensional

/-- Step 5: `Der_{L^𝔤}(L) = 𝔤`. -/
theorem der_constants (h : Powers K L p) {g : Submodule L (Derivation K L L)}
    (hg : Restricted p g) : der (constants (g : Set (Derivation K L L))) = g := by
  have := finite_der h
  refine (Submodule.eq_of_le_of_finrank_eq (fun D hD x hx => hx D hD) ?_).symm
  obtain ⟨n, hn, x, hx⟩ := generators (h.up (constants (g : Set (Derivation K L L))))
  rw [← (derEquiv _).finrank_eq, dimension (h.up _) hx]
  exact Nat.pow_right_injective hp.out.two_le ((degree hg).symm.trans hn)

/-- Step 5: `L^{Der_M(L)} = M`. -/
theorem constants_der (h : Powers K L p) (M : IntermediateField K L) :
    constants (der M : Set (Derivation K L L)) = M := by
  ext x
  rw [mem_constants]
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := (zeros (h.up M) x).1 fun D => hx _ (derEquiv M D).2
    exact hm ▸ m.2
  · exact fun hx D hD => hD x hx

/-- `fld.inseparable.jacobson.proof`. The derivations are closed under commutators and `p`-th powers,
the two maps are well defined, inverse to each other and reverse inclusions, and the degree is
`p^dim 𝔤`. -/
theorem jacobson (h : Powers K L p) :
    (∀ (D E : Derivation K L L) x, comm D E x = D (E x) - E (D x)) ∧
    (∀ (D : Derivation K L L) x, pth p D x = D^[p] x) ∧
    (∀ M : IntermediateField K L, Restricted p (der M) ∧ Nonempty (Derivation M L L ≃ₗ[L] der M) ∧
      constants (der M : Set (Derivation K L L)) = M) ∧
    (∀ g : Submodule L (Derivation K L L), Restricted p g →
      der (constants (g : Set (Derivation K L L))) = g ∧
      finrank (constants (g : Set (Derivation K L L))) L = p ^ finrank L g) ∧
    (∀ M M' : IntermediateField K L, M ≤ M' → der M' ≤ der M) ∧
    ∀ g g' : Submodule L (Derivation K L L), g ≤ g' →
      constants (g' : Set (Derivation K L L)) ≤ constants (g : Set (Derivation K L L)) :=
  have := finite_der h
  ⟨fun _ _ _ => rfl, pth_apply p, fun M => ⟨restricted_der M, ⟨derEquiv M⟩, constants_der h M⟩,
    fun _ hg => ⟨der_constants h hg, degree hg⟩, fun _ _ hM _ hD x hx => hD x (hM hx),
    fun _ _ hg _ hx D hD => hx D (hg hD)⟩

end Arche.Lessons.MissingAlgebra.Descent.Jacobson
