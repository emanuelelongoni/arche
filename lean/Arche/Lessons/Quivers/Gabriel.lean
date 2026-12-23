import Arche.Lessons.Quivers.Walk
import Arche.Lessons.Quivers.Reflect

/-! Gabriel's theorem. The operation at a vertex of `Reflect.lean` is applied at the vertices
`1, 2, …, n, 1, 2, …` of `Walk.lean`. -/

namespace Arche.Lessons.Quivers.Gabriel

open Finset Rep Flip Reflect Roots Walk

universe u
variable {K : Type u} [Field K] {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {Q : Quiv I A}

omit [Fintype I] in
/-- The operation changes the dimension vector by `s_i`. -/
lemma dimv_link {i : I} {hs : ∀ a, Q.src a ≠ i} {V : Rep K Q} {V' : Rep K (Q.flip i)}
    (L : Link hs V V') : V'.dimv = s Q i V.dimv := by
  funext j
  by_cases hj : j = i
  · subst hj
    have h1 := L.finrank_add
    have h2 : nb Q j V.dimv = ∑ a : In Q j, (Module.finrank K (V.obj (Q.src a)) : ℤ) := by
      unfold nb
      simp only [hs, ite_false, add_zero]
      rw [← sum_filter]
      exact sum_subtype _ (by simp) _
    rw [s_self, h2, ← Nat.cast_sum, ← h1]
    unfold dimv
    push_cast; ring
  · rw [s_ne _ hj]
    exact congrArg Nat.cast (L.φ j hj).finrank_eq

section Stage
variable [Nonempty I]

/-- The quiver `Q'` before the step `k`. The number `p j` is the next step at which the arrows at
the vertex `j` are turned around, and every arrow goes from a larger to a smaller number. -/
structure Stage (Q Q' : Quiv I A) (num : I ≃ Fin (Fintype.card I)) (k : ℕ) : Prop where
  turned : ∀ a, (Q'.src a = Q.src a ∧ Q'.tgt a = Q.tgt a) ∨ (Q'.src a = Q.tgt a ∧ Q'.tgt a = Q.src a)
  next : ∃ p : I → ℕ, (∀ j, k ≤ p j ∧ p j < k + Fintype.card I) ∧
    (∀ j, p j % Fintype.card I = num j) ∧ ∀ a, p (Q'.tgt a) < p (Q'.src a)

variable {Q' : Quiv I A} {num : I ≃ Fin (Fintype.card I)} {k : ℕ}

omit [Fintype A] [DecidableEq I] [Nonempty I] in
lemma Stage.start (h : ∀ a, num (Q.tgt a) < num (Q.src a)) : Stage Q Q num 0 :=
  ⟨fun _ => .inl ⟨rfl, rfl⟩, fun j => num j, fun j => ⟨Nat.zero_le _, by rw [zero_add]; exact (num j).2⟩,
    fun j => Nat.mod_eq_of_lt (num j).2, h⟩

omit [Fintype A] [DecidableEq I] in
lemma eq_vtx {p : I → ℕ} (h : ∀ j, k ≤ p j ∧ p j < k + Fintype.card I)
    (h' : ∀ j, p j % Fintype.card I = num j) (j : I) : p j = k ↔ j = vtx num k := by
  have hv : (num (vtx num k) : ℕ) = k % Fintype.card I := by
    unfold vtx; rw [num.apply_symm_apply]
  constructor
  · intro e
    refine num.injective (Fin.ext ?_)
    rw [hv, ← h', e]
  · rintro rfl
    have h1 := Nat.sub_mod_eq_zero_of_mod_eq ((h' (vtx num k)).trans hv)
    obtain ⟨h2, h3⟩ := h (vtx num k)
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega

omit [Fintype A] [DecidableEq I] in
/-- All arrows at the vertex of the step `k` arrive there. -/
lemma Stage.sink (h : Stage Q Q' num k) (a : A) : Q'.src a ≠ vtx num k := by
  obtain ⟨p, h1, h2, h3⟩ := h.next
  intro e
  have h4 := h3 a
  rw [(eq_vtx h1 h2 _).2 e] at h4
  exact absurd (h1 (Q'.tgt a)).1 (by omega)

omit [Fintype A] in
lemma Stage.succ (h : Stage Q Q' num k) : Stage Q (Q'.flip (vtx num k)) num (k + 1) := by
  have hs := h.sink
  obtain ⟨p, h1, h2, h3⟩ := h.next
  set i := vtx num k
  have hpi : p i = k := (eq_vtx h1 h2 i).2 rfl
  refine ⟨fun a => ?_, Function.update p i (k + Fintype.card I), fun j => ?_, fun j => ?_, fun a => ?_⟩
  · by_cases ha : Q'.tgt a = i
    · rw [fsrc ha, ftgt ha, ← ha]
      exact (h.turned a).symm.imp And.symm And.symm
    · rw [fsrc' ha, ftgt' ha]; exact h.turned a
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      have : 0 < Fintype.card I := Fintype.card_pos
      omega
    · rw [Function.update_of_ne hj]
      have := h1 j
      have : p j ≠ k := fun e => hj ((eq_vtx h1 h2 j).1 e)
      omega
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self, Nat.add_mod_right, ← h2, hpi]
    · rw [Function.update_of_ne hj]; exact h2 j
  · by_cases ha : Q'.tgt a = i
    · rw [fsrc ha, ftgt ha, Function.update_self, Function.update_of_ne (hs a)]
      exact (h1 _).2
    · rw [fsrc' ha, ftgt' ha, Function.update_of_ne ha, Function.update_of_ne (hs a)]
      exact h3 a

lemma Stage.dimv_eq (h : Stage Q Q' num k) {V : Rep K Q'} {V' : Rep K (Q'.flip (vtx num k))}
    (L : Link h.sink V V') : V'.dimv = s Q (vtx num k) V.dimv :=
  (dimv_link L).trans (s_turn h.turned _ _)

omit [Fintype I] [Fintype A] [DecidableEq I] [Nonempty I] in
lemma dimv_nonneg (V : Rep K Q) : 0 ≤ V.dimv := fun _ => Nat.cast_nonneg _

/-- Step 4, first part: the dimension vector of an indecomposable representation lies in `Φ`. The
number `r` counts the steps up to a vector with a negative coordinate. -/
lemma form_dimv (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x) (r : ℕ) : ∀ (k : ℕ) (Q' : Quiv I A),
    Stage Q Q' num k → ∀ V : Rep K Q', V.Indec → ¬ 0 ≤ after Q num k r V.dimv →
      form Q V.dimv = 1 := by
  induction r with
  | zero => exact fun k Q' _ V _ h => absurd (dimv_nonneg V) h
  | succ r ih =>
    intro k Q' hQ V hV h
    by_cases hi : V.dimv = Pi.single (vtx num k) 1
    · rw [hi, form_single hp]
    · obtain ⟨V', ⟨L⟩, hV'⟩ := indec_kernel hQ.sink hV hi
      have h1 := ih (k + 1) _ hQ.succ V' hV' (by rw [hQ.dimv_eq L]; exact h)
      rwa [hQ.dimv_eq L, form_s hp] at h1

/-- Step 4, second part: an indecomposable representation is determined by its dimension vector.
The number of the steps up to a representation `S_i` depends only on the vector, and the way back
leads from `S_i` to the representation. -/
lemma iso_of_eq (r : ℕ) : ∀ (k : ℕ) (Q' : Quiv I A), Stage Q Q' num k →
    ∀ V W : Rep K Q', V.Indec → W.Indec → V.dimv = W.dimv → ¬ 0 ≤ after Q num k r V.dimv →
      V.Iso W := by
  induction r with
  | zero => exact fun k Q' _ V _ _ _ _ h => absurd (dimv_nonneg V) h
  | succ r ih =>
    intro k Q' hQ V W hV hW e h
    by_cases hi : V.dimv = Pi.single (vtx num k) 1
    · exact iso_of_dimv (fun a ha => absurd ha (hQ.sink a)) hi (e ▸ hi)
    · obtain ⟨V', ⟨L⟩, hV'⟩ := indec_kernel hQ.sink hV hi
      obtain ⟨W', ⟨M⟩, hW'⟩ := indec_kernel hQ.sink hW (e ▸ hi)
      refine L.iso_of M (ih (k + 1) _ hQ.succ V' W' hV' hW' ?_ ?_)
      · rw [hQ.dimv_eq L, hQ.dimv_eq M, e]
      · rw [hQ.dimv_eq L]; exact h

/-- Step 5: each nonnegative vector in `Φ` occurs. If `d` is the last vector before one with a
negative coordinate, it is `e_i`. -/
lemma exists_rep (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x) (r : ℕ) : ∀ (k : ℕ) (Q' : Quiv I A),
    Stage Q Q' num k → ∀ d : I → ℤ, 0 ≤ d → form Q d = 1 → ¬ 0 ≤ after Q num k r d →
      ∃ V : Rep K Q', V.Indec ∧ V.dimv = d := by
  induction r with
  | zero => exact fun k Q' _ d h0 _ h => absurd h0 h
  | succ r ih =>
    intro k Q' hQ d h0 hd h
    set i := vtx num k with hi
    have hd' : form Q (s Q i d) = 1 := by rw [form_s hp, hd]
    by_cases hs : 0 ≤ s Q i d
    · obtain ⟨V', hV', e⟩ := ih (k + 1) _ hQ.succ _ hs hd' h
      -- `V'` is not the exceptional representation, since `d` is nonnegative
      have hne : V'.dimv ≠ Pi.single i 1 := by
        intro h1
        rw [e] at h1
        have h2 := s_s hp i d
        rw [h1] at h2
        have h3 := h0 i
        have h4 : s Q i (Pi.single i 1) i = -1 := by
          have h5 : B Q (Pi.single i 1) (Pi.single i 1) = 2 := by
            rw [B_self, form_single hp]; rfl
          rw [s_eq, h5]; simp
        rw [← h2, h4] at h3
        exact absurd h3 (by norm_num)
      obtain ⟨V, ⟨L⟩, hV⟩ := indec_cokernel hQ.sink hV' hne
      refine ⟨V, hV, ?_⟩
      rw [← s_s hp i V.dimv, ← hQ.dimv_eq L, e, s_s hp]
    · -- all coordinates of `s_i d` are `≤ 0`, and `d` differs from it only at `i`
      have h1 := (sign hp hd').resolve_left hs
      have h2 j (hj : j ≠ i) : d j = 0 := by
        have := h1 j
        rw [s_ne _ hj] at this
        exact le_antisymm this (h0 j)
      have h3 : d = d i • Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [h2 j hj]; simp [hj]
      have h4 : d i ^ 2 = 1 := by
        rw [← hd]
        conv_rhs => rw [h3]
        have h5 : form Q (d i • Pi.single i 1 : I → ℤ) = d i ^ 2 * form Q (Pi.single i 1 : I → ℤ) := by
          unfold form
          rw [mul_sub, mul_sum, mul_sum]
          congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;>
            simp only [Pi.smul_apply, smul_eq_mul] <;> ring
        rw [h5, form_single hp, mul_one]
      have h5 : d i = 1 := by
        have := h0 i
        have : 0 ≤ d i := this
        nlinarith
      obtain ⟨V, hV⟩ := exists_simple (K := K) Q' i
      refine ⟨V, indec_of_dimv hV, ?_⟩
      rw [hV, h3, h5, one_smul]

end Stage

/-! ### The theorem -/

/-- Isomorphism as an equivalence relation on the indecomposable representations. -/
def indecSetoid (K : Type u) [Field K] {I A : Type} (Q : Quiv I A) :
    Setoid {V : Rep K Q // V.Indec} where
  r V W := V.1.Iso W.1
  iseqv := ⟨fun V => Iso.refl V.1, fun h => h.symm, fun h g => h.trans g⟩

/-- The dimension vector of a class of indecomposable representations. -/
noncomputable def dimClass (K : Type u) [Field K] {I A : Type} (Q : Quiv I A) :
    Quotient (indecSetoid K Q) → I → ℤ :=
  Quotient.lift (fun V => V.1.dimv) fun _ _ h => Iso.dimv h

omit [DecidableEq I] in
/-- Certifies `ring.quivers.gabriel.proof`. Let `Q` be a connected quiver whose form is positive on
all integer vectors `d ≠ 0`, and let `K` be any field. The dimension vector is a bijection from the
classes of the indecomposable representations of `Q` over `K` to the integer vectors `d` with
nonnegative coordinates and `q(d) = 1`. There are finitely many. -/
theorem gabriel (hc : Q.Connected) (hp : ∀ d : I → ℤ, d ≠ 0 → 0 < form Q d) :
    Set.BijOn (dimClass K Q) Set.univ {d | (∀ i, 0 ≤ d i) ∧ form Q d = 1} ∧
      Finite (Quotient (indecSetoid K Q)) := by
  classical
  have : Nonempty I := hc.1
  obtain ⟨num, hnum⟩ := exists_numbering hp
  have h0 : Stage Q Q num 0 := Stage.start hnum
  have hneg {V : Rep K Q} (hV : V.Indec) : ∃ r, ¬ 0 ≤ after Q num 0 r V.dimv :=
    exists_neg hp hc (fun h => hV.1 (isZero_iff.2 h)) (dimv_nonneg V)
  have hinj : Function.Injective (dimClass K Q) := by
    rintro ⟨V, hV⟩ ⟨W, hW⟩ e
    obtain ⟨r, hr⟩ := hneg hV
    exact Quotient.sound (iso_of_eq r 0 Q h0 V W hV hW e hr)
  have hmaps : ∀ x, dimClass K Q x ∈ {d | (∀ i, 0 ≤ d i) ∧ form Q d = 1} := by
    rintro ⟨V, hV⟩
    obtain ⟨r, hr⟩ := hneg hV
    exact ⟨dimv_nonneg V, form_dimv hp r 0 Q h0 V hV hr⟩
  refine ⟨⟨fun x _ => hmaps x, hinj.injOn, ?_⟩, ?_⟩
  · rintro d ⟨hd0, hd⟩
    have hd1 : d ≠ 0 := by
      rintro rfl
      simp [form] at hd
    obtain ⟨r, hr⟩ := exists_neg (num := num) hp hc hd1 hd0
    obtain ⟨V, hV, e⟩ := exists_rep (K := K) hp r 0 Q h0 d hd0 hd hr
    exact ⟨Quotient.mk _ ⟨V, hV⟩, trivial, e⟩
  · have := (finite_roots hc hp).to_subtype
    exact Finite.of_injective (fun x => (⟨dimClass K Q x, (hmaps x).2⟩ : {d : I → ℤ | form Q d = 1}))
      fun x y h => hinj (congrArg Subtype.val h)

end Arche.Lessons.Quivers.Gabriel
