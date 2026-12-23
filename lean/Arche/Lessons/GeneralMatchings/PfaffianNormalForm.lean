import Arche.Lessons.GeneralMatchings.Pfaffian
import Arche.Lessons.Forms.Alternating
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace Arche.Lessons.GeneralMatchings.PfaffianNormalForm
open Finset Equiv Pfaffian Matrix

section Order
variable {n : ℕ} {R : Type*} [CommRing R] {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}

/-- A change of the order that changes no term. -/
def Harmless (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (w : Perm (Fin n × Fin 2)) : Prop :=
  ∀ c : Word n, term A (w.trans c) = term A c

lemma Harmless.trans {w v : Perm (Fin n × Fin 2)} (hw : Harmless A w) (hv : Harmless A v) :
    Harmless A (w.trans v) := fun c => (hw (v.trans c)).trans (hv c)

/-- If the two elements of a pair are exchanged, the sign and the product change their sign. -/
lemma harmless_pair (hA : Alternating A) (k : Fin n) :
    Harmless A (swap ((k, 0) : Fin n × Fin 2) (k, 1)) := by
  intro c
  have p : ∏ l, A (c (swap (k, 0) (k, 1) (l, 0))) (c (swap (k, 0) (k, 1) (l, 1))) =
      -∏ l, A (c (l, 0)) (c (l, 1)) := by
    have e (l) : A (c (swap (k, 0) (k, 1) (l, 0))) (c (swap (k, 0) (k, 1) (l, 1))) =
        (if l = k then -1 else 1) * A (c (l, 0)) (c (l, 1)) := by
      by_cases h : l = k
      · subst h
        rw [swap_apply_left, swap_apply_right, hA.1]; simp
      · rw [swap_apply_of_ne_of_ne (by simp [h]) (by simp [h]),
          swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]
        simp [h]
    simp_rw [e, prod_mul_distrib]
    simp
  rw [term, term, Perm.sign_trans_trans, Perm.sign_swap (by simp)]
  simp only [Equiv.trans_apply]
  rw [p]
  push_cast
  ring

/-- If two pairs are exchanged, neither changes. -/
lemma harmless_pairs {k l : Fin n} (ne : k ≠ l) :
    Harmless A (prodCongrLeft fun _ : Fin 2 => swap k l) := by
  intro c
  have s : Perm.sign (prodCongrLeft fun _ : Fin 2 => swap k l) = 1 := by
    rw [Perm.sign_prodCongrLeft, Fin.prod_univ_two, Perm.sign_swap ne]; rfl
  rw [term, term, Perm.sign_trans_trans, s, one_mul]
  congr 1
  exact Equiv.prod_comp (swap k l) fun k => A (c (k, 0)) (c (k, 1))

lemma harmless_refl : Harmless A (Equiv.refl _) := fun _ => rfl

/-- Any order of the pairs. -/
lemma harmless_left (τ : Perm (Fin n)) : Harmless A (prodCongrLeft fun _ : Fin 2 => τ) := by
  induction τ using Perm.swap_induction_on with
  | one => exact harmless_refl
  | swap_mul f x y ne ih => exact ih.trans (harmless_pairs ne)

/-- Any order in each pair. -/
lemma harmless_right (hA : Alternating A) (ε : Fin n → Perm (Fin 2)) :
    Harmless A (prodCongrRight ε) := by
  suffices ∀ S : Finset (Fin n), Harmless A (prodCongrRight fun k => if k ∈ S then ε k else 1) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact harmless_refl
  | insert k S hk ih =>
    have two : ε k = 1 ∨ ε k = swap 0 1 := by generalize ε k = δ; revert δ; decide
    rcases two with h | h
    · convert ih using 3 with l
      by_cases e : l = k
      · simp [e, h, hk]
      · simp [e]
    · convert ih.trans (harmless_pair hA k) using 1
      ext ⟨l, r⟩ : 1
      by_cases e : l = k
      · subst e
        fin_cases r <;> simp [h, hk]
      · have a (s : Fin 2) : swap ((k, 0) : Fin n × Fin 2) (k, 1) (l, s) = (l, s) :=
          swap_apply_of_ne_of_ne (by simp [e]) (by simp [e])
        simp [e, a]

/-- Write the pairs of `π` in the order `τ`, and each of them in the order `ε k`. -/
noncomputable def write (x : Pairing n × Perm (Fin n) × (Fin n → Perm (Fin 2))) : Word n :=
  (prodCongrRight x.2.2).trans ((prodCongrLeft fun _ => x.2.1).trans (normal x.1))

lemma write_apply (x : Pairing n × Perm (Fin n) × (Fin n → Perm (Fin 2))) (k r) :
    write x (k, r) = normal x.1 (x.2.1 k, x.2.2 k r) := rfl

lemma term_write (hA : Alternating A) (x) : term A (write x) = term A (normal x.1) :=
  (harmless_right hA _ _).trans (harmless_left _ _)

/-- Each sequence arises once from a pairing, an order of the pairs and an order in each pair. -/
lemma write_bijective : Function.Bijective (write (n := n)) := by
  have two (δ : Perm (Fin 2)) : (δ 0 = 0 ∧ δ 1 = 1) ∨ (δ 0 = 1 ∧ δ 1 = 0) := by
    revert δ; decide
  have wr (x : Pairing n × Perm (Fin n) × (Fin n → Perm (Fin 2))) : Writes (write x) x.1 := by
    intro k
    rw [write_apply, write_apply]
    have h := (normal_spec x.1).1 (x.2.1 k)
    rcases two (x.2.2 k) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    · exact h
    · rw [← h, (x.1.2 _).1]
  constructor
  · rintro ⟨π, τ, ε⟩ ⟨π', τ', ε'⟩ h
    have e : π = π' := by
      refine Subtype.ext (Equiv.ext fun x => ?_)
      obtain ⟨⟨k, r⟩, rfl⟩ := (write (π, τ, ε)).surjective x
      have a := wr (π, τ, ε) k
      have b := wr (π', τ', ε') k
      rw [← h] at b
      have a' : π.1 (write (π, τ, ε) (k, 1)) = write (π, τ, ε) (k, 0) := by
        rw [← a]; exact (π.2 _).1
      have b' : π'.1 (write (π, τ, ε) (k, 1)) = write (π, τ, ε) (k, 0) := by
        rw [← b]; exact (π'.2 _).1
      fin_cases r
      · exact a.trans b.symm
      · exact a'.trans b'.symm
    subst e
    have q (k r) : (τ k, ε k r) = (τ' k, ε' k r) :=
      (normal π).injective (Equiv.congr_fun h (k, r))
    have q1 : τ = τ' := Equiv.ext fun k => congrArg Prod.fst (q k 0)
    have q2 : ε = ε' := funext fun k => Equiv.ext fun r => congrArg Prod.snd (q k r)
    rw [q1, q2]
  · intro c
    let s : Perm (Fin n × Fin 2) := prodCongrRight fun _ => swap 0 1
    let π : Pairing n := ⟨(c.symm.trans s).trans c, fun x => by
      obtain ⟨⟨k, r⟩, rfl⟩ := c.surjective x
      fin_cases r <;> simp [s]⟩
    have hc : Writes c π := fun k => by simp [π, s]
    obtain ⟨τ, ε, h⟩ := rewriting hc (normal_spec π).1
    exact ⟨(π, τ, ε), Equiv.ext fun ⟨k, r⟩ => (h k r).symm⟩

/-- Each pairing comes from `2ⁿ n!` sequences. -/
theorem sum_words (hA : Alternating A) :
    ∑ c : Word n, term A c = 2 ^ n * (n.factorial : R) * Pf A := by
  rw [← Fintype.sum_bijective write write_bijective _ _ fun x => (term_write hA x).symm,
    Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_pi, prod_const, nsmul_eq_mul, Pf, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  norm_num [Nat.factorial]
  ring

/-- The inner sum is a determinant with columns of `B`. -/
lemma inner (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (f : Fin n × Fin 2 → Fin (2 * n)) :
    ∑ c : Word n, ((Perm.sign (slot.symm.trans c) : ℤ) : R) * ∏ t, B (c t) (f t) =
      (B.submatrix id (f ∘ slot.symm)).det := by
  rw [det_apply']
  refine Fintype.sum_equiv (slot.equivCongr (Equiv.refl _)) _ _ fun c => ?_
  congr 1
  rw [← Equiv.prod_comp slot]
  simp

/-- The entries of `B A Bᵀ`. -/
lemma entry (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (i j) :
    (B * A * Bᵀ) i j = ∑ p : Fin (2 * n) × Fin (2 * n), A p.1 p.2 * (B i p.1 * B j p.2) := by
  rw [Fintype.sum_prod_type, Matrix.mul_apply, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [transpose_apply]
  ring

/-- Step 2, the first claim. -/
lemma alternating_congr (hA : Alternating A) (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    Alternating (B * A * Bᵀ) := by
  have sk (i j) : (B * A * Bᵀ) j i = -(B * A * Bᵀ) i j := by
    have t : Aᵀ = -A := by ext i j; exact hA.1 i j
    have : (B * A * Bᵀ)ᵀ = -(B * A * Bᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, t]; simp [Matrix.mul_assoc]
    exact congrFun (congrFun this i) j
  refine ⟨sk, fun i => ?_⟩
  -- On the diagonal the terms of `(p, q)` and `(q, p)` cancel.
  rw [entry]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => mem_univ _) fun p _ => rfl
  · rintro ⟨p, q⟩ -
    dsimp only [Prod.swap]
    rw [hA.1 p q]; ring
  · rintro ⟨p, q⟩ - nz e
    simp only [Prod.swap, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact nz (by simp [hA.2])

/-- Step 2, multiplied out. -/
lemma sum_congr_basis (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∑ c : Word n, term (B * A * Bᵀ) c = B.det * ∑ c : Word n, term A c := by
  calc
    _ = ∑ c : Word n, ∑ f : Fin n × Fin 2 → Fin (2 * n), (∏ k, A (f (k, 0)) (f (k, 1))) *
          (((Perm.sign (slot.symm.trans c) : ℤ) : R) * ∏ t, B (c t) (f t)) := by
      refine sum_congr rfl fun c _ => ?_
      rw [term]
      simp_rw [entry]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ, mul_sum,
        ← ((Equiv.curry (Fin n) (Fin 2) (Fin (2 * n))).trans
          (Equiv.piCongrRight fun _ => finTwoArrowEquiv _)).sum_comp]
      refine sum_congr rfl fun f _ => ?_
      rw [prod_mul_distrib, Fintype.prod_prod_type fun t => B (c t) (f t)]
      simp only [Fin.prod_univ_two]
      change _ * ((∏ k, A (f (k, 0)) (f (k, 1))) *
        ∏ k, B (c (k, 0)) (f (k, 0)) * B (c (k, 1)) (f (k, 1))) = _
      ring
    _ = ∑ f : Fin n × Fin 2 → Fin (2 * n), (∏ k, A (f (k, 0)) (f (k, 1))) *
          (B.submatrix id (f ∘ slot.symm)).det := by
      rw [sum_comm]
      exact sum_congr rfl fun f _ => by rw [← mul_sum, inner]
    _ = ∑ c : Word n, (∏ k, A (c (k, 0)) (c (k, 1))) *
          (((Perm.sign (slot.symm.trans c) : ℤ) : R) * B.det) := by
      refine (Fintype.sum_of_injective (fun c : Word n => (c : Fin n × Fin 2 → Fin (2 * n)))
        DFunLike.coe_injective _ _ (fun f hf => ?_) fun c => ?_).symm
      · -- `f` takes a value twice, so two columns are equal.
        have ni : ¬ Function.Injective f := fun h => hf
          ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
            ⟨h, by simp [mul_comm]⟩), rfl⟩
        obtain ⟨s, t, e, ne⟩ : ∃ s t, f s = f t ∧ s ≠ t := 
          Function.not_injective_iff.mp ni
        rw [det_zero_of_column_eq (slot.injective.ne ne) (by simp [e]), mul_zero]
      · congr 1
        exact (det_permute' (slot.symm.trans c) B).symm
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun c _ => by rw [term]; ring

/-- Step 2. Under a change of basis the Pfaffian is multiplied by the determinant. -/
theorem pf_congr {K : Type*} [Field K] [CharZero K] {A : Matrix (Fin (2 * n)) (Fin (2 * n)) K}
    (hA : Alternating A) (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    Pf (B * A * Bᵀ) = B.det * Pf A := by
  have h := sum_congr_basis (A := A) B
  rw [sum_words hA, sum_words (alternating_congr hA B)] at h
  have nz : (2 : K) ^ n * (n.factorial : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  exact mul_left_cancel₀ nz (by rw [h]; ring)

end Order

section Blocks
variable (n : ℕ) (R : Type*) [CommRing R]

/-- `n` blocks `0, 1; -1, 0` on the diagonal. -/
def J : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (blockDiagonal fun _ : Fin n => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R)).submatrix
    (slot.symm.trans (prodComm _ _)) (slot.symm.trans (prodComm _ _))

lemma J_slot (k l : Fin n) (r s : Fin 2) : J n R (slot (k, r)) (slot (l, s)) =
    if k = l then (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R) r s else 0 := by
  simp [J, blockDiagonal_apply]

lemma J_alternating : Alternating (J n R) := by
  constructor
  · intro x y
    obtain ⟨⟨k, r⟩, rfl⟩ := slot.surjective x
    obtain ⟨⟨l, s⟩, rfl⟩ := slot.surjective y
    rw [J_slot, J_slot]
    by_cases h : k = l
    · subst h; fin_cases r <;> fin_cases s <;> simp
    · simp [h, Ne.symm h]
  · intro x
    obtain ⟨⟨k, r⟩, rfl⟩ := slot.surjective x
    rw [J_slot]
    fin_cases r <;> simp

lemma J_det : (J n R).det = 1 := by
  rw [J, det_submatrix_equiv_self, det_blockDiagonal]
  simp

/-- Only the pairing `{1,2}, {3,4}, …` contributes. -/
lemma J_pf : Pf (J n R) = 1 := by
  let s : Perm (Fin n × Fin 2) := prodCongrRight fun _ => swap 0 1
  let π₀ : Pairing n := ⟨(slot.symm.trans s).trans slot, fun x => by
    obtain ⟨⟨k, r⟩, rfl⟩ := slot.surjective x
    fin_cases r <;> simp [s]⟩
  have w : Writes slot π₀ := fun k => by simp [π₀, s]
  have nm : Normal (slot : Word n) :=
    ⟨fun k => by rw [Fin.lt_def, slot_val, slot_val]; simp,
      fun k l h => by change slot _ < slot _; rw [Fin.lt_def, slot_val, slot_val]; simpa using h⟩
  rw [Pf, Fintype.sum_eq_single π₀, ← normal_unique w nm, term]
  · simp [J_slot]
  · intro π ne
    rw [term]
    by_cases z : ∃ k, J n R (normal π (k, 0)) (normal π (k, 1)) = 0
    · obtain ⟨k, hk⟩ := z
      rw [prod_eq_zero (mem_univ k) hk, mul_zero]
    · push Not at z
      refine (ne (Subtype.ext (Equiv.ext fun x => ?_))).elim
      -- Each pair of `π` lies in one block.
      have b (k) : π₀.1 (normal π (k, 0)) = normal π (k, 1) := by
        have h := z k
        obtain ⟨⟨i, r⟩, hr⟩ := slot.surjective (normal π (k, 0))
        obtain ⟨⟨j, t⟩, ht⟩ := slot.surjective (normal π (k, 1))
        rw [← hr, ← ht, J_slot] at h
        rw [← hr, ← ht]
        by_cases e : i = j
        · subst e
          fin_cases r <;> fin_cases t <;> simp [π₀, s] at h ⊢
        · simp [e] at h
      have a := (normal_spec π).1
      obtain ⟨⟨k, r⟩, rfl⟩ := (normal π).surjective x
      have a' : π.1 (normal π (k, 1)) = normal π (k, 0) := by rw [← a]; exact (π.2 _).1
      have b' : π₀.1 (normal π (k, 1)) = normal π (k, 0) := by rw [← b]; exact (π₀.2 _).1
      fin_cases r
      · exact (a k).trans (b k).symm
      · exact a'.trans b'.symm

end Blocks

section Letters
variable (n : ℕ)

/-- Polynomials with integers as coefficients in the letters `x_{ij}` with `i < j`. -/
abbrev Poly := MvPolynomial {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2} ℤ

/-- The field of rational functions in the letters. -/
abbrev Rat := FractionRing (Poly n)

/-- The matrix whose entries above the diagonal are different letters. -/
noncomputable def X : Matrix (Fin (2 * n)) (Fin (2 * n)) (Poly n) := fun i j =>
  if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
  else if h : j < i then -MvPolynomial.X ⟨(j, i), h⟩ else 0

/-- Put the entries of a given matrix for the letters. -/
lemma specialise {R : Type*} [CommRing R] {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Alternating A) : ∃ φ : Poly n →+* R, (X n).map φ = A := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => A p.1.1 p.1.2, ?_⟩
  ext i j
  rw [Matrix.map_apply, X]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp [hA.2]
  · simp [h, h.not_gt, hA.1 j i]

lemma X_alternating : Alternating (X n) := by
  constructor
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [X, h, h.not_gt]
    · simp [X]
    · simp [X, h, h.not_gt]
  · intro i; simp [X]

lemma pf_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : Pf (A.map φ) = φ (Pf A) := by
  simp [Pf, term, map_sum, map_prod]

/-- Step 3, the change of basis. -/
lemma normalForm {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hA : Alternating A) (nz : A.det ≠ 0) :
    ∃ B : Matrix (Fin (2 * n)) (Fin (2 * n)) K, B * A * Bᵀ = J n K := by
  let b := Matrix.toBilin' A
  have hb (v w) : b v w = v ⬝ᵥ A *ᵥ w := Matrix.toBilin'_apply' A v w
  have alt (v) : b v v = 0 := by
    have t : Aᵀ = -A := by ext i j; exact hA.1 i j
    have : b v v = -b v v := by
      rw [hb]
      nth_rw 1 [dotProduct_mulVec, ← mulVec_transpose, t, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    exact self_eq_neg.mp this
  have nd : Forms.Basics.regular b ⊤ := by
    intro v _ h
    refine (Nondegenerate.of_det_ne_zero nz).eq_zero_of_ortho fun w => ?_
    rw [← hb]; exact h w trivial
  obtain ⟨I, _, a, ⟨p01, p10, poff, pdiag⟩⟩ := (Forms.Alternating.alternating b alt nd).1
  have cd : Fintype.card I = Fintype.card (Fin n) := by
    have := Module.finrank_eq_card_basis a
    rw [Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_fin]; omega
  let e := (Fintype.equivOfCardEq cd).symm
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (2 * n)) (Fin (2 * n)) K,
      ∀ k r, B (slot (k, r)) = a (e k, r) :=
    ⟨Matrix.of fun x => a (e (slot.symm x).1, (slot.symm x).2), fun k r => by
      change a (e (slot.symm (slot (k, r))).1, (slot.symm (slot (k, r))).2) = _
      rw [symm_apply_apply]⟩
  refine ⟨B, ?_⟩
  ext x y
  obtain ⟨⟨k, r⟩, rfl⟩ := slot.surjective x
  obtain ⟨⟨l, s⟩, rfl⟩ := slot.surjective y
  rw [J_slot, Matrix.mul_mul_apply, transpose_transpose, ← hb, hB, hB]
  by_cases h : k = l
  · subst h
    fin_cases r <;> fin_cases s
    · simpa using pdiag _
    · simpa using p01 _
    · simpa using p10 _
    · simpa using pdiag _
  · simpa [h] using poff (e k) (e l) (fun q => h (e.injective q)) r s

/-- Step 3. The theorem for the letters, in the field of rational functions. -/
lemma letters : Pf ((X n).map (algebraMap (Poly n) (Rat n))) ^ 2 =
    ((X n).map (algebraMap (Poly n) (Rat n))).det := by
  have : CharZero (Rat n) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (Poly n) (Rat n))
  set A := (X n).map (algebraMap (Poly n) (Rat n))
  have hA : Alternating A := ⟨fun i j => by simp [A, (X_alternating n).1 i j],
    fun i => by simp [A, (X_alternating n).2 i]⟩
  have dX : (X n).det ≠ 0 := by
    intro z
    obtain ⟨φ, h⟩ := specialise n (J_alternating n ℤ)
    have := J_det n ℤ
    rw [← h, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero] at this
    exact zero_ne_one this
  have dA : A.det ≠ 0 := by
    change ((algebraMap (Poly n) (Rat n)).mapMatrix (X n)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Poly n) (Rat n))).mpr dX
  obtain ⟨B, hB⟩ := normalForm n hA dA
  have h1 : B.det * Pf A = 1 := by rw [← pf_congr hA, hB, J_pf]
  have h2 : B.det ^ 2 * A.det = 1 := by
    have := J_det n (Rat n)
    rw [← hB, det_mul, det_mul, det_transpose] at this
    rw [← this]; ring
  have nz : B.det ^ 2 ≠ 0 := left_ne_zero_of_mul_eq_one h2
  refine mul_left_cancel₀ nz ?_
  rw [h2, ← mul_pow, h1, one_pow]

/-- comb.matchings.pfaffian.proof-by-a-normal-form. The square of the Pfaffian of an
alternating matrix over a commutative ring is the determinant. -/
theorem pfaffian_sq {R : Type*} [CommRing R] {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (hA : Alternating A) : Pf A ^ 2 = A.det := by
  -- Step 1. It is enough to prove the equation for the letters.
  have h : Pf (X n) ^ 2 = (X n).det := by
    apply IsFractionRing.injective (Poly n) (Rat n)
    rw [map_pow, ← pf_map, letters, RingHom.map_det]; rfl
  obtain ⟨φ, rfl⟩ := specialise n hA
  rw [pf_map, ← map_pow, h, RingHom.map_det]; rfl

end Letters
end Arche.Lessons.GeneralMatchings.PfaffianNormalForm
