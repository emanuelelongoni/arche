import Arche.Developments.PointsWithoutOrigin.Claim4
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim7

/-!
Certificate for the claim `m7` of `dev.grp.actions.torsor.points-without-origin`, stated in the
section "Problems".

An affine space `X` for `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point `P + v` and `Q -ᵥ P`
is the shift `Q - P`. From the certificates of `m2` and `m4`:
* `average l P O = O + l_1 (P_1 - O) + ... + l_n (P_n - O)`;
* `line K P Q` is the set of the points `P + t (Q - P)` with `t` in `K`;
* `OnOneLine K A B C` says that `A`, `B`, `C` are all of the form `P + t v` with one point `P` and
  one shift `v`.
-/

open Claim2 (average average_indep exists_shift shift_eq_self)
open Claim4 (line OnOneLine)

/-- The midpoint `P + 1/2 (Q - P)` of `P` and `Q`. (Used only when 2 is not 0 in `K`.) -/
def mid (K : Type*) {V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    (P Q : X) : X := ((1 / 2 : K) • (Q -ᵥ P)) +ᵥ P

/-- The claim `m7`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- if 2 is not 0, the midpoint is the average with the weights 1/2 and 1/2
    ((2 : K) ≠ 0 → ∀ P Q O : X, mid K P Q = average ![1 / 2, (1 / 2 : K)] ![P, Q] O) ∧
    -- (1) if 2 is not 0, let `k`, `l`, `m`, `n` be the midpoints of `AB`, `BC`, `CD`, `DA`
    ((2 : K) ≠ 0 → ∀ A B C D k l m n : X,
      k = mid K A B → l = mid K B C → m = mid K C D → n = mid K D A →
        -- then `l - k = m - n`
        l -ᵥ k = m -ᵥ n ∧
        -- the weights 1/4 have the sum 1, and the average with these weights is the midpoint of `k`
        -- and `m`, of `l` and `n`, and of the midpoints of `AC` and `BD`
        (1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 : K) = 1 ∧
        ∀ O S : X, S = average ![1 / 4, 1 / 4, 1 / 4, (1 / 4 : K)] ![A, B, C, D] O →
          S = mid K k m ∧ S = mid K l n ∧ S = mid K (mid K A C) (mid K B D)) ∧
    -- (2) let `F` be a non-empty set of points that contains all averages of its points
    ((∀ F : Set X, F.Nonempty →
      (∀ (n : ℕ) (l : Fin n → K) (P : Fin n → X), ∑ i, l i = 1 → (∀ i, P i ∈ F) →
        ∀ O : X, average l P O ∈ F) →
      -- then for every `O` in `F` the set `W` of the `P - O` with `P` in `F` is a subspace, and
      -- `F = O + W`
      ∀ O ∈ F, ∃ W : Submodule K V,
        (W : Set V) = {v | ∃ P ∈ F, v = P -ᵥ O} ∧ F = {P | ∃ w ∈ W, P = w +ᵥ O}) ∧
      -- conversely, for every point `O` and every subspace `W` the set `O + W` is non-empty and
      -- contains all averages of its points
      ∀ (O : X) (W : Submodule K V),
        {P : X | ∃ w ∈ W, P = w +ᵥ O}.Nonempty ∧
        ∀ (n : ℕ) (l : Fin n → K) (P : Fin n → X), ∑ i, l i = 1 →
          (∀ i, P i ∈ {P : X | ∃ w ∈ W, P = w +ᵥ O}) →
          ∀ O' : X, average l P O' ∈ {P : X | ∃ w ∈ W, P = w +ᵥ O}) ∧
    -- (3) let `K` have three elements
    (Nat.card K = 3 →
      -- here 2 is not 0, so that there are midpoints
      (2 : K) ≠ 0 ∧
      -- if `v` is not 0, then `P`, `P + v`, `P + 2v` are three different points, and each is the
      -- midpoint of the other two
      (∀ (P Q R : X) (v : V), v ≠ 0 → Q = v +ᵥ P → R = ((2 : K) • v) +ᵥ P →
        P ≠ Q ∧ Q ≠ R ∧ P ≠ R ∧ P = mid K Q R ∧ Q = mid K P R ∧ R = mid K P Q) ∧
      -- let `A`, `B`, `C` be not on one line, and let `d = (B - A) + (C - A)`
      (∀ A B C : X, ¬ OnOneLine K A B C → ∀ d : V, d = (B -ᵥ A) + (C -ᵥ A) →
        -- `d` is not 0
        d ≠ 0 ∧
        -- each corner is different from the midpoint of the opposite side, and the line through the
        -- two has the direction `d`: it consists of the points `corner + t d`
        (A ≠ mid K B C ∧ line K A (mid K B C) = {P | ∃ t : K, P = (t • d) +ᵥ A}) ∧
        (B ≠ mid K C A ∧ line K B (mid K C A) = {P | ∃ t : K, P = (t • d) +ᵥ B}) ∧
        (C ≠ mid K A B ∧ line K C (mid K A B) = {P | ∃ t : K, P = (t • d) +ᵥ C}) ∧
        -- the three lines are different
        line K A (mid K B C) ≠ line K B (mid K C A) ∧
        line K B (mid K C A) ≠ line K C (mid K A B) ∧
        line K A (mid K B C) ≠ line K C (mid K A B))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h2 P Q O
    obtain ⟨p, rfl⟩ := exists_shift (V := V) O P
    obtain ⟨q, rfl⟩ := exists_shift (V := V) O Q
    simp only [mid, average, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      vadd_vsub, vadd_vsub_vadd_cancel_right, vadd_vadd]
    congr 1
    match_scalars <;> field_simp
    ring
  · rintro h2 A B C D k l m n rfl rfl rfl rfl
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    obtain ⟨b, rfl⟩ := exists_shift (V := V) A B
    obtain ⟨c, rfl⟩ := exists_shift (V := V) A C
    obtain ⟨d, rfl⟩ := exists_shift (V := V) A D
    have h1 : (1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 : K) = 1 := by field_simp; norm_num
    refine ⟨?_, h1, ?_⟩
    · simp only [mid, vadd_vsub, vadd_vadd, vsub_vadd_eq_vsub_sub,
        vsub_self, zero_sub]
      match_scalars <;> field_simp <;> ring
    · rintro O S rfl
      rw [average_indep (by simpa [Fin.sum_univ_four] using h1) _ O A]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [mid, average, Fin.sum_univ_four, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, vadd_vsub, vadd_vadd,
          vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, smul_zero, zero_add]
        congr 1
        match_scalars <;> field_simp <;> norm_num
  · intro F _ hF O hO
    refine ⟨{ carrier := {v | ∃ P ∈ F, v = P -ᵥ O}, zero_mem' := ⟨O, hO, (vsub_self O).symm⟩,
              add_mem' := ?_, smul_mem' := ?_ }, rfl, ?_⟩
    · rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
      refine ⟨_, hF 3 ![1, 1, -1] ![P, Q, O] (by simp [Fin.sum_univ_three]) ?_ O, ?_⟩
      · intro i; fin_cases i <;> assumption
      · simp [average, Fin.sum_univ_three]
    · rintro r _ ⟨P, hP, rfl⟩
      refine ⟨_, hF 2 ![r, 1 - r] ![P, O] (by simp [Fin.sum_univ_two]) ?_ O, ?_⟩
      · intro i; fin_cases i <;> assumption
      · simp [average, Fin.sum_univ_two]
    · ext P
      constructor
      · exact fun hP => ⟨P -ᵥ O, ⟨P, hP, rfl⟩, (vsub_vadd P O).symm⟩
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        rwa [vsub_vadd]
  · intro O W
    refine ⟨⟨O, 0, W.zero_mem, (zero_vadd V O).symm⟩, fun n l P hl hP O' => ?_⟩
    choose w hw hPw using hP
    -- the average of the points `O + w_i` is `O + l_1 w_1 + ... + l_n w_n`
    refine ⟨∑ i, l i • w i, W.sum_mem fun i _ => W.smul_mem _ (hw i), ?_⟩
    rw [average_indep hl P O' O]
    simp only [average, hPw, vadd_vsub]
  · intro hK
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype K := Fintype.ofFinite K
    have h3 : (3 : K) = 0 := by
      have := Nat.cast_card_eq_zero K
      rw [← Nat.card_eq_fintype_card, hK] at this
      exact_mod_cast this
    have h2 : (2 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h3 - h)
    have half : (1 / 2 : K) = 2 := by rw [div_eq_iff h2]; linear_combination -h3
    refine ⟨h2, ?_, ?_⟩
    · rintro P Q R v hv rfl rfl
      have h2v : (2 : K) • v ≠ 0 := smul_ne_zero h2 hv
      refine ⟨fun h => hv ?_, fun h => hv ?_, fun h => h2v ?_, ?_, ?_, ?_⟩
      · exact shift_eq_self.1 h.symm
      · have h' := vadd_right_cancel _ h
        have : (2 : K) • v - v = v := by module
        rw [← this, ← h', sub_self]
      · exact shift_eq_self.1 h.symm
      · simp only [mid, half, vadd_vsub_vadd_cancel_right, vadd_vadd]
        rw [eq_comm, shift_eq_self]
        match_scalars
        linear_combination h3
      · simp only [mid, half, vadd_vsub]
        congr 1
        match_scalars
        linear_combination -h3
      · simp only [mid, half, vadd_vsub]
    · rintro A B C h d rfl
      have ind := LinearIndependent.pair_iff.1 (Claim4.indep h)
      obtain ⟨b, rfl⟩ := exists_shift (V := V) A B
      obtain ⟨c, rfl⟩ := exists_shift (V := V) A C
      simp only [vadd_vsub] at ind ⊢
      have hd : b + c ≠ 0 := fun e => one_ne_zero (ind 1 1 (by rw [one_smul, one_smul, e])).1
      have h2d : (2 : K) • (b + c) ≠ 0 := smul_ne_zero h2 hd
      -- the shift from each corner to the opposite midpoint is `2 d`
      have eA : mid K (b +ᵥ A) (c +ᵥ A) -ᵥ A = (2 : K) • (b + c) := by
        simp only [mid, half, vadd_vsub_vadd_cancel_right, vadd_vadd, vadd_vsub]
        match_scalars <;> first | ring1 | linear_combination -h3
      have eB : mid K (c +ᵥ A) A -ᵥ (b +ᵥ A) = (2 : K) • (b + c) := by
        simp only [mid, half, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, vadd_vadd, vadd_vsub]
        match_scalars <;> linear_combination -h3
      have eC : mid K A (b +ᵥ A) -ᵥ (c +ᵥ A) = (2 : K) • (b + c) := by
        simp only [mid, half, vsub_vadd_eq_vsub_sub, vadd_vsub]
        match_scalars <;> first | ring1 | linear_combination -h3
      have hne : ∀ P M : X, M -ᵥ P = (2 : K) • (b + c) → P ≠ M := by
        rintro P M e rfl
        exact h2d (by rw [← e, vsub_self])
      have hl : ∀ P M : X, M -ᵥ P = (2 : K) • (b + c) →
          line K P M = {R | ∃ t : K, R = (t • (b + c)) +ᵥ P} := by
        intro P M e
        ext R
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨t * 2, by rw [e, smul_smul]⟩
        · rintro ⟨t, rfl⟩
          refine ⟨t * 2, ?_⟩
          rw [e, smul_smul]
          congr 2
          linear_combination -t * h3
      have self : ∀ P : X, P ∈ {R : X | ∃ t : K, R = (t • (b + c)) +ᵥ P} := fun P => ⟨0, by simp⟩
      refine ⟨hd, ⟨hne _ _ eA, hl _ _ eA⟩, ⟨hne _ _ eB, hl _ _ eB⟩, ⟨hne _ _ eC, hl _ _ eC⟩, ?_⟩
      rw [hl _ _ eA, hl _ _ eB, hl _ _ eC]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · obtain ⟨t, ht⟩ := e.symm.subset (self (b +ᵥ A))
        have ht := vadd_right_cancel _ ht
        have := ind (t - 1) t (by
          rw [sub_smul, one_smul, sub_add_eq_add_sub, ← smul_add, ← ht, sub_self])
        exact one_ne_zero (α := K) (by linear_combination this.2 - this.1)
      · obtain ⟨t, ht⟩ := e.subset (self (b +ᵥ A))
        rw [vadd_vadd] at ht
        have ht := vadd_right_cancel _ ht
        have := ind (t - 1) (t + 1) (by
          rw [← sub_eq_zero.2 ht.symm]; module)
        exact h2 (by linear_combination this.2 - this.1)
      · obtain ⟨t, ht⟩ := e.symm.subset (self (c +ᵥ A))
        have ht := vadd_right_cancel _ ht
        have := ind t (t - 1) (by
          rw [← sub_eq_zero.2 ht.symm]; module)
        exact one_ne_zero (α := K) (by linear_combination this.1 - this.2)

end Arche.Developments.PointsWithoutOrigin.Claim7
