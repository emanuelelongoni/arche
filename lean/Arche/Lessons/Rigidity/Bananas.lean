import Arche.Lessons.Rigidity.Maxwell

open Matrix Module
open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Bananas
open Shared

/-- The eight vertices: `a, b`, then `x₁, x₂, x₃`, then `y₁, y₂, y₃`. -/
abbrev Joint := Fin 2 ⊕ (Fin 3 ⊕ Fin 3)

/-- Two triangles, each joined to both of `a` and `b`; these two are not joined. -/
def bananas : SimpleGraph Joint where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr (.inl i), .inr (.inl j) => i ≠ j
    | .inr (.inr i), .inr (.inr j) => i ≠ j
    | .inr (.inl _), .inr (.inr _) => False
    | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | trivial | exact h.symm⟩
  loopless := ⟨by rintro (_ | _ | _) h <;> first | exact h | exact h rfl⟩

@[simp] lemma adj_ll (i j) : bananas.Adj (.inl i) (.inl j) ↔ False := Iff.rfl
@[simp] lemma adj_lr (i k) : bananas.Adj (.inl i) (.inr k) ↔ True := Iff.rfl
@[simp] lemma adj_rl (k i) : bananas.Adj (.inr k) (.inl i) ↔ True := Iff.rfl
@[simp] lemma adj_xx (i j) : bananas.Adj (.inr (.inl i)) (.inr (.inl j)) ↔ i ≠ j := Iff.rfl
@[simp] lemma adj_yy (i j) : bananas.Adj (.inr (.inr i)) (.inr (.inr j)) ↔ i ≠ j := Iff.rfl
@[simp] lemma adj_xy (i j) : bananas.Adj (.inr (.inl i)) (.inr (.inr j)) ↔ False := Iff.rfl
@[simp] lemma adj_yx (i j) : bananas.Adj (.inr (.inr i)) (.inr (.inl j)) ↔ False := Iff.rfl

abbrev a : Joint := .inl 0
abbrev b : Joint := .inl 1
abbrev x (i : Fin 3) : Joint := .inr (.inl i)
abbrev y (i : Fin 3) : Joint := .inr (.inr i)

/-! The counts. -/

lemma pairs_ne (S : Finset (Fin 3)) (dec : ∀ i j : Fin 3, Decidable (i ≠ j)) :
    (∑ i ∈ S, ∑ j ∈ S, @ite _ (i ≠ j) (dec i j) 1 0) = 2 * S.card.choose 2 := by
  have h : ∀ S : Finset (Fin 3),
      (∑ i ∈ S, ∑ j ∈ S, @ite _ (i ≠ j) instDecidableNot 1 0) = 2 * S.card.choose 2 := by decide
  rw [← h S]
  congr!

/-- `W` contains `e(s+t) + s(s-1)/2 + t(t-1)/2` edges. -/
lemma inside_eq (E : Finset (Fin 2)) (S T : Finset (Fin 3)) :
    inside bananas (E.disjSum (S.disjSum T)) =
      E.card * (S.card + T.card) + S.card.choose 2 + T.card.choose 2 := by
  have h := two_mul_inside bananas (E.disjSum (S.disjSum T))
  simp only [Finset.sum_disjSum, adj_ll, adj_lr, adj_rl, adj_xx, adj_yy, adj_xy, adj_yx, ite_true,
    ite_false, Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    Finset.sum_add_distrib] at h
  rw [pairs_ne, pairs_ne, Finset.card_disjSum] at h
  nlinarith

/-- The counts are right: exactly `18 = 3·8 - 6` edges, and at most `3|W| - 6` inside `W`. -/
lemma counts : bananas.edgeSet.ncard = 3 * Fintype.card Joint - 6 ∧
    ∀ W : Finset Joint, 3 ≤ W.card → inside bananas W ≤ 3 * W.card - 6 := by
  have split : ∀ W : Finset Joint, W = W.toLeft.disjSum (W.toRight.toLeft.disjSum
      W.toRight.toRight) := fun W => by
    rw [Finset.toLeft_disjSum_toRight, Finset.toLeft_disjSum_toRight]
  constructor
  · rw [← inside_univ, split Finset.univ, inside_eq]
    simp
  · intro W hW
    rw [split W] at hW ⊢
    generalize W.toLeft = E at *
    generalize W.toRight.toLeft = S at *
    generalize W.toRight.toRight = T at *
    rw [inside_eq]
    rw [Finset.card_disjSum, Finset.card_disjSum] at hW ⊢
    have he : E.card ≤ 2 := card_finset_fin_le E
    have hs : S.card ≤ 3 := card_finset_fin_le S
    have ht : T.card ≤ 3 := card_finset_fin_le T
    generalize E.card = e at *
    generalize S.card = s at *
    generalize T.card = t at *
    -- the cases `e = 0, 1, 2` with the values of the three functions of `s` and of `t`
    interval_cases e <;> interval_cases s <;> interval_cases t <;> simp_all [Nat.choose]

/-! There is always a stress. -/

/-- Equal places of `a` and `b`: six vectors in space are linearly dependent. -/
lemma stress_of_eq (p : Joint → Fin 3 → ℝ) (h : p a = p b) :
    ∃ w, IsStressFun bananas p w ∧ ∃ v v', w v v' ≠ 0 := by
  have hdep : ¬ LinearIndependent ℝ (fun k : Fin 3 ⊕ Fin 3 => p a - p (.inr k)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨μ, hμ, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let w : Joint → Joint → ℝ
    | .inl i, .inr k => if i = 0 then μ k else - μ k
    | .inr k, .inl i => if i = 0 then μ k else - μ k
    | _, _ => 0
  refine ⟨w, ⟨?_, ?_, ?_⟩, a, .inr k, by simpa [w] using hk⟩
  · rintro (i | k) (j | l) <;> rfl
  · rintro (i | (k | k)) (j | (l | l)) hv <;> first | rfl | exact absurd trivial hv
  · rintro (i | k)
    · rw [Fintype.sum_sum_type]
      have hi : p (.inl i) = p a := by fin_cases i; exacts [rfl, h.symm]
      by_cases h0 : i = 0
      · simpa [w, h0] using hμ
      · have hμ' := congrArg Neg.neg hμ
        simpa [w, h0, hi, add_comm] using hμ'
    · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have h' : p (.inl 1) = p (.inl 0) := h.symm
      simp [w, h']

/-- Five points in space: four linear equations for five unknowns. -/
lemma relation (p : Joint → Fin 3 → ℝ) (s : Finset Joint) (hs : s.card = 5) :
    ∃ l : Joint → ℝ, (∀ v ∉ s, l v = 0) ∧ (∃ v, l v ≠ 0) ∧ ∑ v, l v • p v = 0 ∧ ∑ v, l v = 0 := by
  have hdep : ¬ LinearIndependent ℝ (fun v : s => ((p v, 1) : (Fin 3 → ℝ) × ℝ)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [hs] at this
  obtain ⟨g, hg, k, hk⟩ := Fintype.not_linearIndependent_iff.1 hdep
  let l : Joint → ℝ := fun v => if h : v ∈ s then g ⟨v, h⟩ else 0
  have key : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (f : Joint → M),
      ∑ v, l v • f v = ∑ v : s, g v • f v := by
    intro M _ _ f
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro v hv
      have : v ∉ s := fun h => hv ⟨⟨v, h⟩, rfl⟩
      simp [l, this]
    · rintro ⟨v, hv⟩; simp [l, hv]
  refine ⟨l, fun v hv => by simp [l, hv], ⟨k, by simpa [l] using hk⟩, ?_, ?_⟩
  · rw [key]
    simpa [Prod.fst_sum] using congrArg Prod.fst hg
  · have := key (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
    simpa [Prod.snd_sum] using congrArg Prod.snd hg

/-- For such numbers the products `λ_v λ_w` are in balance at each `v`. -/
lemma balance_mul {p : Joint → Fin 3 → ℝ} {l : Joint → ℝ} (h1 : ∑ v, l v • p v = 0)
    (h0 : ∑ v, l v = 0) (v : Joint) : ∑ w, (l v * l w) • (p v - p w) = 0 := by
  have : ∑ w, (l v * l w) • (p v - p w) = l v • ((∑ w, l w) • p v - ∑ w, l w • p w) := by
    simp only [Finset.sum_smul, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, mul_smul]
  rw [this, h1, h0]; simp

/-- The sets `{a,b,x₁,x₂,x₃}` and `{a,b,y₁,y₂,y₃}`. -/
def left : Finset Joint := {a, b, x 0, x 1, x 2}
def right : Finset Joint := {a, b, y 0, y 1, y 2}

/-- A combination of the two stresses that is `0` on the pair `ab` is a stress of `(G,p)`. -/
lemma combine {p : Joint → Fin 3 → ℝ} {l l' : Joint → ℝ} (hl : ∀ v ∉ left, l v = 0)
    (hl' : ∀ v ∉ right, l' v = 0) (h1 : ∑ v, l v • p v = 0) (h0 : ∑ v, l v = 0)
    (h1' : ∑ v, l' v • p v = 0) (h0' : ∑ v, l' v = 0) (c c' : ℝ)
    (hab : c * (l a * l b) + c' * (l' a * l' b) = 0) :
    IsStressFun bananas p
      (fun v w => if v = w then 0 else c * (l v * l w) + c' * (l' v * l' w)) := by
  have ly : ∀ i, l (y i) = 0 := fun i => hl _ (by simp [left])
  have lx : ∀ i, l' (x i) = 0 := fun i => hl' _ (by simp [right])
  refine ⟨fun v w => ?_, ?_, fun v => ?_⟩
  · by_cases h : v = w
    · simp [h]
    · simp only [h, Ne.symm h, ite_false]; ring
  · rintro (i | (i | i)) (j | (j | j)) hv
    · fin_cases i <;> fin_cases j
      · simp
      · simpa using hab
      · have : c * (l b * l a) + c' * (l' b * l' a) = 0 := by rw [← hab]; ring
        simpa using this
      · simp
    · exact absurd trivial hv
    · exact absurd trivial hv
    · exact absurd trivial hv
    · have : i = j := not_not.1 hv
      simp [this]
    · simp [ly j, lx i]
    · exact absurd trivial hv
    · simp [ly i, lx j]
    · have : i = j := not_not.1 hv
      simp [this]
  · have e : ∀ w, (if v = w then (0 : ℝ) else c * (l v * l w) + c' * (l' v * l' w)) • (p v - p w) =
        c • ((l v * l w) • (p v - p w)) + c' • ((l' v * l' w) • (p v - p w)) := by
      intro w
      by_cases h : v = w
      · simp [h]
      · simp only [h, ite_false, add_smul, mul_smul]
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, balance_mul h1 h0, balance_mul h1' h0']
    simp

/-- As the sum of the `λ_v` is `0`, at least two of them are not `0`. -/
lemma two_ne {l : Joint → ℝ} (h0 : ∑ v, l v = 0) (h : ∃ v, l v ≠ 0) :
    ∃ v w, v ≠ w ∧ l v * l w ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  by_contra hn
  push Not at hn
  have : ∑ w, l w = l v := Finset.sum_eq_single v
    (fun w _ hw => (mul_eq_zero.1 (hn v w hw.symm)).resolve_left hv) (by simp)
  exact hv (this ▸ h0)

/-- For different places of `a` and `b`. -/
lemma stress_of_ne (p : Joint → Fin 3 → ℝ) (h : p a ≠ p b) :
    ∃ w, IsStressFun bananas p w ∧ ∃ v v', w v v' ≠ 0 := by
  obtain ⟨l, hl, hne, h1, h0⟩ := relation p left (by decide)
  obtain ⟨l', hl', hne', h1', h0'⟩ := relation p right (by decide)
  have ly : ∀ i, l (y i) = 0 := fun i => hl _ (by simp [left])
  -- some `λ_{x_i}` is not `0`
  have hx : ∃ i, l (x i) ≠ 0 := by
    by_contra hn
    push Not at hn
    have s0 : l a + l b = 0 := by
      have := h0
      rwa [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two,
        Finset.sum_eq_zero fun i _ => hn i, Finset.sum_eq_zero fun i _ => ly i, add_zero,
        add_zero] at this
    have s1 : l a • p a + l b • p b = 0 := by
      have := h1
      rwa [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two,
        Finset.sum_eq_zero fun i _ => by rw [show l (.inr (.inl i)) = 0 from hn i, zero_smul],
        Finset.sum_eq_zero fun i _ => by rw [show l (.inr (.inr i)) = 0 from ly i, zero_smul],
        add_zero, add_zero] at this
    have hb : l b = - l a := by linarith
    have ha : l a ≠ 0 := by
      intro ha
      obtain ⟨v, hv⟩ := hne
      rcases v with i | (i | i)
      · fin_cases i
        · exact hv ha
        · exact hv (hb.trans (by rw [ha, neg_zero]))
      · exact hv (hn i)
      · exact hv (ly i)
    rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at s1
    exact h (sub_eq_zero.1 ((smul_eq_zero.1 s1).resolve_left ha))
  by_cases c1 : l a * l b = 0
  · obtain ⟨v, w, hvw, hn⟩ := two_ne h0 hne
    exact ⟨_, combine hl hl' h1 h0 h1' h0' 1 0 (by simp [c1]), v, w, by simpa [hvw] using hn⟩
  by_cases c2 : l' a * l' b = 0
  · obtain ⟨v, w, hvw, hn⟩ := two_ne h0' hne'
    exact ⟨_, combine hl hl' h1 h0 h1' h0' 0 1 (by simp [c2]), v, w, by simpa [hvw] using hn⟩
  · obtain ⟨i, hi⟩ := hx
    refine ⟨_, combine hl hl' h1 h0 h1' h0' (l' a * l' b) (-(l a * l b)) (by ring), a, x i, ?_⟩
    have lx : l' (x i) = 0 := hl' _ (by simp [right])
    have ha : l a ≠ 0 := left_ne_zero_of_mul c1
    simpa [lx, ha, hi] using c2

/-! The framework is not rigid. -/

lemma not_rigid (p : Joint → Fin 3 → ℝ) : ¬ InfRigid bananas p := by
  intro hr
  have hM : finrank ℝ (motions bananas p) ≤ 6 :=
    (Submodule.finrank_mono fun u hu => Maxwell.mem_trivials.2 (hr u hu)).trans
      (Maxwell.finrank_trivials_le p)
  have hA := Maxwell.partA bananas p
  rw [counts.1] at hA
  have hS : finrank ℝ (stresses bananas p) = 0 := by simp at hA; omega
  rw [Submodule.finrank_eq_zero, stresses_eq_bot_iff] at hS
  obtain ⟨w, hw, v, v', hn⟩ := if h : p a = p b then stress_of_eq p h else stress_of_ne p h
  exact hn (hS w hw v v')

/-- geo.rigidity.false-spatial-count.witness. The graph of the two bananas has `3n-6` edges and
satisfies all counts, but no position of its joints in space is infinitesimally rigid. -/
theorem witness : 3 ≤ Fintype.card Joint ∧
    bananas.edgeSet.ncard = 3 * Fintype.card Joint - 6 ∧
    (∀ W : Finset Joint, 3 ≤ W.card → inside bananas W ≤ 3 * W.card - 6) ∧
    ∀ p : Joint → Fin 3 → ℝ, ¬ InfRigid bananas p :=
  ⟨by decide, counts.1, counts.2, not_rigid⟩

/-- geo.rigidity.false-spatial-count is false. -/
theorem refuted : ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
    G.edgeSet.ncard = 3 * Fintype.card V - 6 →
    (∀ W : Finset V, 3 ≤ W.card → inside G W ≤ 3 * W.card - 6) →
    ∃ p : V → Fin 3 → ℝ, InfRigid G p := fun h =>
  let ⟨p, hp⟩ := h Joint bananas witness.1 counts.1 counts.2
  not_rigid p hp

/-- What is true: a rigid framework in space whose joints do not lie in a plane has at least
`3n-6` rods. -/
theorem spaceCount {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (p : V → Fin 3 → ℝ)
    (hp : ¬ Maxwell.InHyperplane p) (hr : InfRigid G p) :
    3 * Fintype.card V ≤ G.edgeSet.ncard + 6 := by
  have h := Maxwell.maxwell G p
  have := ((h.2.2 (h.2.1.2.2.2.1 hp)).2 hr).1
  norm_num at this
  omega

end Arche.Lessons.Rigidity.Bananas
