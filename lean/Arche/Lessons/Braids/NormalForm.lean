import Arche.Lessons.Braids.Garside

/-! # Normal form and word problem -/

namespace Arche.Lessons.Braids.NormalForm

open Equiv Simple Garside

variable {n : ℕ}

/-- `(w₁, …, wₘ)` is left-weighted: for consecutive `w, w'` every `sᵢ` that is a prefix of `w'`
satisfies `ℓ(wsᵢ) < ℓ(w)`. -/
def LeftWeighted (L : List (Perm (Fin n))) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < L.length) (i : Fin (n - 1)),
    Pre (s i) L[k + 1] → ell (L[k] * s i) < ell L[k]

/-- The condition for two neighbours. -/
def W (w w' : Perm (Fin n)) : Prop := ∀ i, Pre (s i) w' → ell (w * s i) < ell w

lemma leftWeighted_iff (L : List (Perm (Fin n))) : LeftWeighted L ↔ L.IsChain W := by
  rw [List.isChain_iff_getElem]
  exact ⟨fun h k hk i => h k hk i, fun h k hk i => h k hk i⟩

/-- `w = α(x)`: the greatest `w` with `r(w) ∣ x`. -/
def IsAlpha (x : Positive n) (w : Perm (Fin n)) : Prop := r w ∣ x ∧ ∀ v, r v ∣ x → Pre v w

lemma exists_alpha (x : Positive n) : ∃ w, IsAlpha x w :=
  greatest_div (N := len x) (fun M _ => cl n M) x le_rfl

lemma alpha_unique {x : Positive n} {v w : Perm (Fin n)} (h : IsAlpha x v) (k : IsAlpha x w) :
    v = w := pre_antisymm (k.2 v h.1) (h.2 w k.1)

lemma ell_pp_le (x : Positive n) : ell (pp n x) ≤ len x := by
  obtain ⟨l, rfl⟩ := word_surjective x
  rw [pp_word, len_word]; exact ell_pw_le l

/-- `r(u) ∣ r(w)` holds exactly if `u ⪯ w`. -/
lemma r_dvd_iff (u w : Perm (Fin n)) : r u ∣ r w ↔ Pre u w := by
  constructor
  · rintro ⟨z, hz⟩
    have h1 := congrArg len hz
    have h2 := congrArg (pp n) hz
    simp only [len_r, len_mul, pp_r, map_mul] at h1 h2
    have h3 : u⁻¹ * w = pp n z := by rw [h2, inv_mul_cancel_left]
    have h4 := ell_mul_le u (u⁻¹ * w)
    have h5 := ell_pp_le z
    rw [mul_inv_cancel_left] at h4
    unfold Pre
    rw [h3] at h4 ⊢
    omega
  · intro h; exact ⟨_, r_pre h⟩

/-- Either `w ⪯ wsᵢ` or `ℓ(wsᵢ) < ℓ(w)`. -/
lemma not_lt_pre {w : Perm (Fin n)} {i : Fin (n - 1)} (h : ¬ ell (w * s i) < ell w) :
    Pre w (w * s i) := by
  by_contra k
  apply h
  rw [pre_mul_s] at k
  have : Pre (w * s i) (w * s i * s i) := by
    rw [pre_mul_s]
    simp only [Perm.mul_apply, s_lo, s_hi]
    exact lt_of_le_of_ne (not_lt.1 k) fun e => (lo_lt_hi i).ne (w.injective e).symm
  unfold Pre at this
  rw [inv_mul_cancel_left, ell_s, mul_assoc, s_sq, mul_one] at this
  omega

lemma lt_not_pre {w : Perm (Fin n)} {i : Fin (n - 1)} (h : ell (w * s i) < ell w) :
    ¬ Pre w (w * s i) := by
  intro k; unfold Pre at k; omega

/-- The product `r(w₁)⋯r(wₘ)` in `B_n⁺`. -/
def rprod (L : List (Perm (Fin n))) : Positive n := (L.map r).prod

@[simp] lemma rprod_nil : rprod ([] : List (Perm (Fin n))) = 1 := rfl
@[simp] lemma rprod_cons (w) (L : List (Perm (Fin n))) : rprod (w :: L) = r w * rprod L := by
  simp [rprod]
@[simp] lemma rprod_append (L K : List (Perm (Fin n))) : rprod (L ++ K) = rprod L * rprod K := by
  simp [rprod]

/-- Step 1: the first factor of a left-weighted sequence is `α` of the product. -/
lemma alpha_first (L : List (Perm (Fin n))) (w : Perm (Fin n)) (h : (w :: L).IsChain W) :
    IsAlpha (rprod (w :: L)) w := by
  induction L generalizing w with
  | nil => exact ⟨by simp, fun v hv => (r_dvd_iff _ _).1 (by simpa using hv)⟩
  | cons w₂ L ih =>
    rw [List.isChain_cons_cons] at h
    have h2 := ih w₂ h.2
    set y := rprod (w₂ :: L)
    obtain ⟨v, hv⟩ := exists_alpha (rprod (w :: w₂ :: L))
    have wv : Pre w v := hv.2 w ⟨y, by rw [rprod_cons]⟩
    have hd : r (w⁻¹ * v) ∣ y := by
      obtain ⟨z, hz⟩ := hv.1
      rw [rprod_cons, r_pre wv, mul_assoc] at hz
      exact ⟨z, cancel_left hz⟩
    have hp := h2.2 _ hd
    by_cases e : w⁻¹ * v = 1
    · rw [inv_mul_eq_one] at e
      rwa [← e] at hv
    · exfalso
      obtain ⟨i, hi⟩ := exists_s_pre e
      have := (pre_shift (u := w) (y := w⁻¹ * v) (by rwa [mul_inv_cancel_left])).1 hi
      exact lt_not_pre (h.1 i (pre_trans hi hp)) this.1

/-- Step 2 for positive braids. -/
lemma exists_weighted (N : ℕ) (x : Positive n) (hx : len x = N) :
    ∃ L : List (Perm (Fin n)), L.IsChain W ∧ (∀ w ∈ L, w ≠ 1) ∧ x = rprod L := by
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases h1 : x = 1
    · exact ⟨[], .nil, by simp, h1⟩
    obtain ⟨i, hi⟩ := exists_σ_dvd h1
    obtain ⟨w, ⟨x', hx'⟩, top⟩ := exists_alpha x
    have hw : w ≠ 1 := by
      rintro rfl
      have := top (s i) (by rwa [r_s])
      have h2 : s i = 1 := pre_antisymm this (one_pre _)
      have := ell_s i
      rw [h2, ell_one] at this; omega
    have pos : ell w ≠ 0 := fun h => hw (ell_eq_zero h)
    have hl := congrArg len hx'
    rw [len_mul, len_r] at hl
    obtain ⟨L, h2, h3, h4⟩ := ih (len x') (by omega) x' rfl
    refine ⟨w :: L, ?_, by simpa [hw] using h3, by rw [rprod_cons, ← h4, hx']⟩
    cases L with
    | nil => exact .singleton _
    | cons w₂ L =>
      rw [List.isChain_cons_cons]
      refine ⟨fun j hj => ?_, h2⟩
      by_contra q
      have pw := not_lt_pre q
      obtain ⟨z, hz⟩ : pσ j ∣ x' := by
        rw [h4, rprod_cons, ← r_s j]
        exact ((r_dvd_iff _ _).2 hj).mul_right _
      have := top (w * s j) ⟨z, by
        rw [r_pre pw, inv_mul_cancel_left, r_s, hx', hz, mul_assoc]⟩
      exact ne_mul_s w j (pre_antisymm pw this)

/-- If `ℓ(wsᵢ) < ℓ(w)` for all `i`, then `w = w₀`. -/
lemma eq_w0 {w : Perm (Fin n)} (h : ∀ i, ell (w * s i) < ell w) : w = w0 n := by
  by_contra ne
  obtain ⟨i, hi, -⟩ := exists_between (pre_w0 w) ne
  exact lt_not_pre (h i) hi

lemma w0_lt (i : Fin (n - 1)) : ell (w0 n * s i) < ell (w0 n) := by
  by_contra h
  exact ne_mul_s _ i (pre_antisymm (not_lt_pre h) (pre_w0 _))

/-- All factors `w₀` stand at the beginning. -/
lemma split_w0 (L : List (Perm (Fin n))) (h : L.IsChain W) : ∃ (m : ℕ) (K : List (Perm (Fin n))),
    L = List.replicate m (w0 n) ++ K ∧ w0 n ∉ K := by
  induction L with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons w L ih =>
    obtain ⟨m, K, e, hK⟩ := ih h.tail
    by_cases hw : w = w0 n
    · exact ⟨m + 1, K, by rw [hw, e, List.replicate_succ, List.cons_append], hK⟩
    cases m with
    | zero =>
      refine ⟨0, w :: L, rfl, ?_⟩
      have : L = K := by simpa using e
      rw [List.mem_cons, this]
      exact fun q => q.elim (fun q => hw q.symm) hK
    | succ m =>
      exfalso
      rw [e, List.replicate_succ, List.cons_append, List.isChain_cons_cons] at h
      exact hw (eq_w0 fun i => h.1 i (pre_w0 _))

lemma chain_w0 (m : ℕ) (K : List (Perm (Fin n))) (h : K.IsChain W) :
    (List.replicate m (w0 n) ++ K).IsChain W := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.isChain_cons]
    exact ⟨fun _ _ i _ => w0_lt i, ih⟩

/-- A left-weighted sequence without `1` is determined by its product. -/
lemma weighted_unique (L K : List (Perm (Fin n))) (hL : L.IsChain W) (hK : K.IsChain W)
    (nL : ∀ w ∈ L, w ≠ 1) (nK : ∀ w ∈ K, w ≠ 1) (e : rprod L = rprod K) : L = K := by
  have pos (w : Perm (Fin n)) (L) (h : ∀ v ∈ w :: L, v ≠ 1) : rprod (w :: L) ≠ 1 := by
    intro q
    have := congrArg len q
    rw [rprod_cons, len_mul, len_r, len_one] at this
    exact h w (by simp) (ell_eq_zero (by omega))
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons w K => exact absurd e.symm (pos w K nK)
  | cons w L ih =>
    cases K with
    | nil => exact absurd e (pos w L nL)
    | cons v K =>
      have h1 := alpha_first L w hL
      rw [e] at h1
      obtain rfl := alpha_unique h1 (alpha_first K v hK)
      rw [rprod_cons, rprod_cons] at e
      rw [ih K hL.tail hK.tail (fun _ h => nL _ (List.mem_cons_of_mem _ h))
        (fun _ h => nK _ (List.mem_cons_of_mem _ h)) (cancel_left e)]

lemma w0_ne_one (hn : 2 ≤ n) : w0 n ≠ 1 := by
  intro h
  have := w0_lt (n := n) ⟨0, by omega⟩
  rw [h] at this; simp at this

lemma rprod_replicate (m : ℕ) : rprod (List.replicate m (w0 n)) = pΔ n ^ m := by
  simp [rprod, pΔ]

/-- The form `Δ^k r(w₁)⋯r(wₘ)` with a left-weighted sequence without `1` and `w₀`. -/
def IsNormal (b : Braid n) (q : ℤ × List (Perm (Fin n))) : Prop :=
  LeftWeighted q.2 ∧ (∀ w ∈ q.2, w ≠ 1 ∧ w ≠ w0 n) ∧
    b = Δ n ^ q.1 * (q.2.map fun w => toBraid n (r w)).prod

lemma prod_eq (L : List (Perm (Fin n))) :
    (L.map fun w => toBraid n (r w)).prod = toBraid n (rprod L) := by
  rw [rprod, map_list_prod, List.map_map]; rfl

/-- Part (a). -/
theorem normal_exists_unique (hn : 2 ≤ n) (b : Braid n) : ∃! q, IsNormal b q := by
  -- Step 2: existence
  obtain ⟨l, x, hx⟩ := exists_frac b
  obtain ⟨L, h1, h2, h3⟩ := exists_weighted _ x rfl
  obtain ⟨m, K, rfl, hK⟩ := split_w0 L h1
  have ex : IsNormal b (m - 2 * l, K) := by
    refine ⟨(leftWeighted_iff K).2 h1.right_of_append, fun w hw =>
      ⟨h2 w (List.mem_append_right _ hw), fun e => hK (e ▸ hw)⟩, ?_⟩
    rw [prod_eq, hx, h3, rprod_append, rprod_replicate, map_mul, map_pow, ← Δ, ← mul_assoc]
    congr 1
    rw [sub_eq_neg_add, zpow_add, zpow_natCast, zpow_neg, zpow_mul, inv_pow, zpow_natCast]
    rfl
  -- Step 3: uniqueness
  have key (q q' : ℤ × List (Perm (Fin n))) (h : IsNormal b q) (h' : IsNormal b q') : q = q' := by
    obtain ⟨k, L⟩ := q
    obtain ⟨k', L'⟩ := q'
    obtain ⟨c1, n1, e1⟩ := h
    obtain ⟨c2, n2, e2⟩ := h'
    simp only [prod_eq, leftWeighted_iff] at c1 n1 e1 c2 n2 e2
    let N := k.natAbs + k'.natAbs
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = N + k := ⟨(N + k).toNat, by omega⟩
    obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = N + k' := ⟨(N + k').toNat, by omega⟩
    have form (u : ℕ) (k : ℤ) (L) (hu : (u : ℤ) = N + k) (e : b = Δ n ^ k * toBraid n (rprod L)) :
        toBraid n (rprod (List.replicate u (w0 n) ++ L)) = Δ n ^ (N : ℤ) * b := by
      rw [rprod_append, rprod_replicate, map_mul, map_pow, ← Δ, e, ← mul_assoc, ← zpow_add, ← hu,
        zpow_natCast]
    have e := toBraid_injective ((form u k L hu e1).trans (form u' k' L' hu' e2).symm)
    have ne (u) (L : List (Perm (Fin n))) (h : ∀ w ∈ L, w ≠ 1 ∧ w ≠ w0 n) :
        ∀ w ∈ List.replicate u (w0 n) ++ L, w ≠ 1 := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · rw [List.eq_of_mem_replicate hw]; exact w0_ne_one hn
      · exact (h w hw).1
    have eq := weighted_unique _ _ (chain_w0 u L c1) (chain_w0 u' L' c2) (ne u L n1) (ne u' L' n2) e
    -- the number of factors `w₀`
    have count (u) (L : List (Perm (Fin n))) (h : ∀ w ∈ L, w ≠ 1 ∧ w ≠ w0 n) :
        (List.replicate u (w0 n) ++ L).count (w0 n) = u := by
      rw [List.count_append, List.count_replicate_self,
        List.count_eq_zero.2 fun hw => (h _ hw).2 rfl, add_zero]
    have uu : u = u' := by rw [← count u L n1, eq, count u' L' n2]
    subst uu
    rw [List.append_cancel_left eq, show k = k' by omega]
  exact ⟨_, ex, fun q hq => key _ _ hq ex⟩

/-! ### Step 4: the word problem -/

/-- Part (b). `Moves` applies Artin's relations inside positive words, in both directions. -/
theorem positive_words (u v : List (Fin (n - 1))) :
    toBraid n (word u) = toBraid n (word v) ↔ Moves u v :=
  toBraid_injective.eq_iff.trans (word_eq_iff u v)

/-- The braid of a word in the letters `σᵢ` (`true`) and `σᵢ⁻¹` (`false`). -/
def val (u : List (Fin (n - 1) × Bool)) : Braid n :=
  (u.map fun q => if q.2 then σ q.1 else (σ q.1)⁻¹).prod

/-- All words that arise from `w` by one move at the beginning. -/
def headMoves (w : List (Fin (n - 1))) : List (List (Fin (n - 1))) :=
  (List.finRange (n - 1)).flatMap fun i => (List.finRange (n - 1)).flatMap fun j =>
    if i ≠ j ∧ (i :: dlTail i j) <+: w then
      [(j :: dlTail j i) ++ w.drop (i :: dlTail i j).length] else []

/-- All words that arise from `w` by one move. -/
def allMoves : List (Fin (n - 1)) → List (List (Fin (n - 1)))
  | [] => []
  | i :: w => headMoves (i :: w) ++ (allMoves w).map (i :: ·)

lemma mem_headMoves (w b : List (Fin (n - 1))) : b ∈ headMoves w ↔
    ∃ i j y, i ≠ j ∧ w = (i :: dlTail i j) ++ y ∧ b = (j :: dlTail j i) ++ y := by
  simp only [headMoves, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    split_ifs at h with c
    · obtain ⟨ne, y, rfl⟩ := c
      rw [List.drop_left, List.mem_singleton] at h
      exact ⟨i, j, y, ne, rfl, h⟩
    · simp at h
  · rintro ⟨i, j, y, ne, rfl, rfl⟩
    refine ⟨i, j, ?_⟩
    rw [ite_eq_left ⟨ne, List.prefix_append _ _⟩, List.drop_left, List.mem_singleton]

lemma mem_allMoves (a b : List (Fin (n - 1))) : b ∈ allMoves a ↔ Step a b := by
  have step : Step a b ↔ ∃ x i j y, i ≠ j ∧ a = x ++ (i :: dlTail i j) ++ y ∧
      b = x ++ (j :: dlTail j i) ++ y := by
    constructor
    · rintro ⟨x, y, u, v, h, rfl, rfl⟩
      obtain ⟨i, j, ne, rfl, rfl⟩ := (artin_iff u v).1 h
      exact ⟨x, i, j, y, ne, rfl, rfl⟩
    · rintro ⟨x, i, j, y, ne, rfl, rfl⟩
      exact ⟨x, y, _, _, (artin_iff _ _).2 ⟨i, j, ne, rfl, rfl⟩, rfl, rfl⟩
  rw [step]
  clear step
  induction a generalizing b with
  | nil => simp [allMoves]
  | cons k a ih =>
    rw [allMoves, List.mem_append, List.mem_map, mem_headMoves]
    constructor
    · rintro (⟨i, j, y, ne, h, rfl⟩ | ⟨c, hc, rfl⟩)
      · exact ⟨[], i, j, y, ne, by simpa using h, by simp⟩
      · obtain ⟨x, i, j, y, ne, rfl, rfl⟩ := (ih c).1 hc
        exact ⟨k :: x, i, j, y, ne, by simp, by simp⟩
    · rintro ⟨x, i, j, y, ne, h, rfl⟩
      cases x with
      | nil => exact Or.inl ⟨i, j, y, ne, by simpa using h, by simp⟩
      | cons l x =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨_, (ih _).2 ⟨x, i, j, y, ne, by simp, rfl⟩, by simp⟩

/-- Add to a finite set of words all words that arise by one move. -/
def grow (S : Finset (List (Fin (n - 1)))) : Finset (List (Fin (n - 1))) :=
  S ∪ S.biUnion fun a => (allMoves a).toFinset

/-- Repeat this until nothing new appears, at most `k` times. -/
def closeUp : ℕ → Finset (List (Fin (n - 1))) → Finset (List (Fin (n - 1)))
  | 0, S => S
  | k + 1, S => if grow S = S then S else closeUp k (grow S)

lemma mem_grow {S : Finset (List (Fin (n - 1)))} {b} :
    b ∈ grow S ↔ b ∈ S ∨ ∃ a ∈ S, Step a b := by simp [grow, mem_allMoves]

lemma closeUp_spec (k : ℕ) (S : Finset (List (Fin (n - 1)))) :
    S ⊆ closeUp k S ∧ (∀ b ∈ closeUp k S, ∃ a ∈ S, Moves a b) ∧
      (grow (closeUp k S) = closeUp k S ∨ S.card + k ≤ (closeUp k S).card) := by
  induction k generalizing S with
  | zero => exact ⟨subset_rfl, fun b hb => ⟨b, hb, .refl⟩, Or.inr le_rfl⟩
  | succ k ih =>
    unfold closeUp
    split_ifs with h
    · exact ⟨subset_rfl, fun b hb => ⟨b, hb, .refl⟩, Or.inl h⟩
    · obtain ⟨h1, h2, h3⟩ := ih (grow S)
      have sub : S ⊆ grow S := Finset.subset_union_left
      refine ⟨sub.trans h1, fun b hb => ?_, h3.imp_right fun h3 => ?_⟩
      · obtain ⟨a, ha, hab⟩ := h2 b hb
        rcases mem_grow.1 ha with ha | ⟨c, hc, hca⟩
        · exact ⟨a, ha, hab⟩
        · exact ⟨c, hc, .head hca hab⟩
      · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, Ne.symm h⟩)
        omega

/-- Decide whether two positive words are connected by moves: list all words that arise from the first
one. There are at most `(n-1)^L` words of the length `L`. -/
def samePositive (u v : List (Fin (n - 1))) : Bool :=
  decide (v ∈ closeUp ((n - 1) ^ u.length) {u})

lemma moves_length {u v : List (Fin (n - 1))} (h : Moves u v) : u.length = v.length := by
  have := congrArg len ((word_eq_iff u v).2 h)
  simpa using this

lemma samePositive_iff (u v : List (Fin (n - 1))) :
    samePositive u v = true ↔ word u = word v := by
  rw [samePositive, decide_eq_true_eq, word_eq_iff]
  obtain ⟨h1, h2, h3⟩ := closeUp_spec ((n - 1) ^ u.length) {u}
  set C := closeUp ((n - 1) ^ u.length) {u}
  constructor
  · intro h
    obtain ⟨a, ha, hab⟩ := h2 v h
    rwa [Finset.mem_singleton.1 ha] at hab
  · -- the number of words of this length bounds the number of repetitions
    have card : C.card ≤ (n - 1) ^ u.length := by
      let All : Finset (List (Fin (n - 1))) :=
        (Finset.univ : Finset (List.Vector (Fin (n - 1)) u.length)).image Subtype.val
      have sub : C ⊆ All := fun b hb => by
        obtain ⟨a, ha, hab⟩ := h2 b hb
        rw [Finset.mem_singleton.1 ha] at hab
        let b' : List.Vector (Fin (n - 1)) u.length := ⟨b, (moves_length hab).symm⟩
        exact Finset.mem_image.2 ⟨b', Finset.mem_univ b', rfl⟩
      calc C.card ≤ All.card := Finset.card_le_card sub
        _ ≤ (Finset.univ : Finset (List.Vector (Fin (n - 1)) u.length)).card :=
            Finset.card_image_le
        _ = (n - 1) ^ u.length := by rw [Finset.card_univ, card_vector, Fintype.card_fin]
    have closed : grow C = C := h3.resolve_right fun h => by
      rw [Finset.card_singleton] at h; omega
    intro h
    induction h with
    | refl => exact h1 (Finset.mem_singleton_self u)
    | tail _ st ih => rw [← closed]; exact mem_grow.2 (Or.inr ⟨_, ih, st⟩)

/-- A positive word for `Δ²`. -/
def fullWord (n : ℕ) : List (Fin (n - 1)) := redWord (w0 n) ++ redWord (w0 n)

/-- A positive word for `yᵢ = σᵢ⁻¹Δ²`. -/
def yWord (i : Fin (n - 1)) : List (Fin (n - 1)) := redWord (s i * w0 n) ++ redWord (w0 n)

/-- Write a word as `Δ^(-2k)x` with a positive word `x`: each letter `σᵢ⁻¹` becomes `Δ⁻²yᵢ`, and the
powers of `Δ²` are moved to the front. -/
def front : List (Fin (n - 1) × Bool) → ℕ × List (Fin (n - 1))
  | [] => (0, [])
  | (i, true) :: u => ((front u).1, i :: (front u).2)
  | (i, false) :: u => ((front u).1 + 1, yWord i ++ (front u).2)

/-- `m` copies of the word of `Δ²`, followed by `l`. -/
def pad : ℕ → List (Fin (n - 1)) → List (Fin (n - 1))
  | 0, l => l
  | m + 1, l => fullWord n ++ pad m l

/-- The algorithm for the word problem in `B_n`. -/
def sameBraid (u v : List (Fin (n - 1) × Bool)) : Bool :=
  samePositive (pad (front v).1 (front u).2) (pad (front u).1 (front v).2)

lemma word_fullWord : word (fullWord n) = pΔ n ^ 2 := by
  rw [fullWord, word_append, pow_two]; rfl

lemma σ_yWord (i : Fin (n - 1)) : pσ i * word (yWord i) = pΔ n ^ 2 := by
  have h := r_pre (pre_w0 (s i))
  rw [r_s, s_inv] at h
  rw [yWord, word_append, ← mul_assoc, pow_two]
  exact congrArg (· * pΔ n) h.symm

lemma word_pad (m : ℕ) (l : List (Fin (n - 1))) : word (pad m l) = (pΔ n ^ 2) ^ m * word l := by
  induction m with
  | zero => simp [pad]
  | succ m ih => rw [pad, word_append, ih, word_fullWord, pow_succ' _ m, mul_assoc]

lemma val_front (u : List (Fin (n - 1) × Bool)) :
    val u = (Δ n ^ 2)⁻¹ ^ (front u).1 * toBraid n (word (front u).2) := by
  induction u with
  | nil => simp [val, front]
  | cons q u ih =>
    obtain ⟨i, c⟩ := q
    have hv : val ((i, c) :: u) = (if c then σ i else (σ i)⁻¹) * val u := by simp [val]
    have comm (b : Braid n) := ((Δ_sq_comm b).inv_left.pow_left (front u).1).eq
    rw [hv, ih]
    cases c with
    | true =>
      simp only [front, word_cons, map_mul, toBraid_pσ, ite_true]
      rw [← mul_assoc, ← comm, mul_assoc]
    | false =>
      have hy : (σ i)⁻¹ = (Δ n ^ 2)⁻¹ * toBraid n (word (yWord i)) := by
        have := congrArg (toBraid n) (σ_yWord i)
        rw [map_mul, toBraid_pσ, map_pow, ← Δ] at this
        rw [(Δ_sq_comm _).inv_left.eq, ← this, mul_inv_rev, mul_inv_cancel_left]
      simp only [front, word_append, map_mul, Bool.false_eq_true, ite_false]
      rw [hy, ← mul_assoc, mul_assoc _ _ (_ ^ _), ← comm, pow_succ' (Δ n ^ 2)⁻¹]
      simp only [mul_assoc]

/-- Part (c): the algorithm is correct. -/
theorem sameBraid_iff (u v : List (Fin (n - 1) × Bool)) :
    sameBraid u v = true ↔ val u = val v := by
  rw [sameBraid, samePositive_iff, ← toBraid_injective.eq_iff, word_pad, word_pad, val_front,
    val_front]
  simp only [map_mul, map_pow]
  rw [← Δ]
  set k := (front u).1
  set l := (front v).1
  set x := toBraid n (word (front u).2)
  set y := toBraid n (word (front v).2)
  set T := Δ n ^ 2
  have e1 : T ^ (k + l) * (T⁻¹ ^ k * x) = T ^ l * x := by
    rw [inv_pow, add_comm, pow_add, mul_assoc, mul_inv_cancel_left]
  have e2 : T ^ (k + l) * (T⁻¹ ^ l * y) = T ^ k * y := by
    rw [inv_pow, pow_add, mul_assoc, mul_inv_cancel_left]
  rw [← e1, ← e2, mul_right_inj]

/-- The word problem of `B_n` is decidable, by the algorithm above and not by classical choice. -/
instance (u v : List (Fin (n - 1) × Bool)) : Decidable (val u = val v) :=
  decidable_of_iff _ (sameBraid_iff u v)

/-- `grp.braids.normal-form.proof`. Part (a): for `n ≥ 2` each braid has exactly one normal form
`Δ^k r(w₁)⋯r(wₘ)`. Part (b): positive words that are equal in `B_n` are connected by Artin's relations
inside positive words. Part (c): the explicit function `sameBraid` decides the equality of two words. -/
theorem normalForm (n : ℕ) :
    (2 ≤ n → ∀ b : Braid n, ∃! q : ℤ × List (Perm (Fin n)),
      LeftWeighted q.2 ∧ (∀ w ∈ q.2, w ≠ 1 ∧ w ≠ w0 n) ∧
        b = Δ n ^ q.1 * (q.2.map fun w => toBraid n (r w)).prod) ∧
    (∀ u v : List (Fin (n - 1)), toBraid n (word u) = toBraid n (word v) ↔
      Relation.ReflTransGen Step u v) ∧
    ∀ u v : List (Fin (n - 1) × Bool), sameBraid u v = true ↔ val u = val v :=
  ⟨normal_exists_unique, positive_words, sameBraid_iff⟩

end Arche.Lessons.Braids.NormalForm
