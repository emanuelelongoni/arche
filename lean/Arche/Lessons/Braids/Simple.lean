import Arche.Lessons.Braids.SharedA
import Arche.Lessons.Braids.Greatest

/-! # Permutation braids -/

namespace Arche.Lessons.Braids.Simple

open Equiv Finset

variable {n : ℕ}

/-! ### Step 1: the order is inclusion -/

/-- The set `{a, b}` is a pair of `Inv(w)`; it is written for ordered pairs in both orders. -/
def X (w : Perm (Fin n)) (a b : Fin n) : Prop := (a < b ∧ w⁻¹ b < w⁻¹ a) ∨ (b < a ∧ w⁻¹ a < w⁻¹ b)

instance (w : Perm (Fin n)) (a b : Fin n) : Decidable (X w a b) := inferInstanceAs (Decidable (_ ∨ _))

def D (w : Perm (Fin n)) : Finset (Fin n × Fin n) := univ.filter fun q => X w q.1 q.2

/-- `D(w)` counts every pair twice. -/
lemma card_D (w : Perm (Fin n)) : (D w).card = 2 * ell w := by
  have : D w = Inv w ∪ (Inv w).map (Equiv.prodComm _ _).toEmbedding := by
    ext ⟨a, b⟩
    simp only [D, Inv, mem_filter, mem_univ, true_and, mem_union, mem_map_equiv, prodComm_symm,
      prodComm_apply, Prod.swap_prod_mk]
    exact Iff.rfl
  rw [this, card_union_of_disjoint, card_map, ell]
  · omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h k
    simp only [Inv, mem_filter, mem_univ, true_and, mem_map_equiv, prodComm_symm, prodComm_apply,
      Prod.swap_prod_mk] at h k
    exact absurd h.1 k.1.not_gt

/-- `Inv(uv) = Inv(u) △ u(Inv(v))`. -/
lemma X_mul (u v : Perm (Fin n)) (a b : Fin n) :
    X (u * v) a b ↔ (X u a b ∧ ¬ X v (u⁻¹ a) (u⁻¹ b)) ∨ (¬ X u a b ∧ X v (u⁻¹ a) (u⁻¹ b)) := by
  simp only [X, mul_inv_rev, Perm.mul_apply]
  by_cases h : a = b
  · subst h; simp
  have h1 : u⁻¹ a ≠ u⁻¹ b := fun e => h (u⁻¹.injective e)
  have h2 : v⁻¹ (u⁻¹ a) ≠ v⁻¹ (u⁻¹ b) := fun e => h1 (v⁻¹.injective e)
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at *
  omega

lemma card_sum (u v : Perm (Fin n)) :
    2 * ell (u * v) + 2 * (univ.filter fun q : Fin n × Fin n =>
      X u q.1 q.2 ∧ X v (u⁻¹ q.1) (u⁻¹ q.2)).card = 2 * ell u + 2 * ell v := by
  have hv : (univ.filter fun q : Fin n × Fin n => X v (u⁻¹ q.1) (u⁻¹ q.2)).card = 2 * ell v := by
    rw [← card_D v]
    refine Finset.card_bij (fun q _ => (u⁻¹ q.1, u⁻¹ q.2)) (by simp [D]) ?_ ?_
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simpa using h
    · rintro ⟨a, b⟩ h
      exact ⟨(u a, u b), by simpa [D] using h, by simp⟩
  rw [← hv, ← card_D, ← card_D u]
  set A := D u
  set B := univ.filter fun q : Fin n × Fin n => X v (u⁻¹ q.1) (u⁻¹ q.2)
  have hC : D (u * v) = (A \ B) ∪ (B \ A) := by
    ext ⟨a, b⟩
    simp only [D, mem_filter, mem_univ, true_and, X_mul, mem_union, mem_sdiff, A, B]
    tauto
  have hI : (univ.filter fun q : Fin n × Fin n => X u q.1 q.2 ∧ X v (u⁻¹ q.1) (u⁻¹ q.2)) = A ∩ B := by
    ext ⟨a, b⟩
    simp [A, B, D]
  rw [hC, hI, card_union_of_disjoint]
  · have h1 := card_sdiff_add_card_inter A B
    have h2 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h2
    omega
  · rw [Finset.disjoint_left]
    intro q h k
    simp only [mem_sdiff] at h k
    exact h.2 k.1

lemma ell_mul_le (u v : Perm (Fin n)) : ell (u * v) ≤ ell u + ell v := by
  have := card_sum u v; omega

/-- Lengths add up exactly if every pair of `Inv(u)` belongs to `Inv(uv)`. -/
lemma add_iff (u v : Perm (Fin n)) :
    ell (u * v) = ell u + ell v ↔ ∀ a b, a < b → u⁻¹ b < u⁻¹ a → (u * v)⁻¹ b < (u * v)⁻¹ a := by
  have key := card_sum u v
  have : ell (u * v) = ell u + ell v ↔ (univ.filter fun q : Fin n × Fin n =>
      X u q.1 q.2 ∧ X v (u⁻¹ q.1) (u⁻¹ q.2)).card = 0 := by omega
  rw [this, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h a b ab k
    have hu : X u a b := Or.inl ⟨ab, k⟩
    have := (X_mul u v a b).2 (Or.inl ⟨hu, fun hv => h (mem_univ (a, b)) ⟨hu, hv⟩⟩)
    rcases this with h | h
    · exact h.2
    · exact absurd h.1 ab.not_gt
  · rintro h ⟨a, b⟩ - ⟨hu, hv⟩
    have hw : X (u * v) a b := by
      rcases hu with hu | hu
      · exact Or.inl ⟨hu.1, h _ _ hu.1 hu.2⟩
      · exact Or.inr ⟨hu.1, h _ _ hu.1 hu.2⟩
    rcases (X_mul u v a b).1 hw with h | h
    · exact h.2 hv
    · exact h.1 hu

lemma pre_iff (u w : Perm (Fin n)) : Pre u w ↔ ∀ a b, a < b → u⁻¹ b < u⁻¹ a → w⁻¹ b < w⁻¹ a := by
  have := add_iff u (u⁻¹ * w)
  rwa [mul_inv_cancel_left] at this

lemma pre_iff_subset (u w : Perm (Fin n)) : Pre u w ↔ Inv u ⊆ Inv w := by
  rw [pre_iff]
  constructor
  · rintro h ⟨a, b⟩ k
    rw [mem_Inv] at *
    exact ⟨k.1, h a b k.1 k.2⟩
  · intro h a b ab k
    exact (mem_Inv.1 (h (mem_Inv.2 ⟨ab, k⟩))).2

/-- `w⁻¹(a)` is the number of `b` with `w⁻¹(b) < w⁻¹(a)`; the strands are numbered from `0`. -/
lemma value (w : Perm (Fin n)) (a : Fin n) :
    (w⁻¹ a).val = (univ.filter fun b => w⁻¹ b < w⁻¹ a).card := by
  rw [← Fin.card_Iio (w⁻¹ a)]
  refine (Finset.card_bij (fun b _ => w⁻¹ b) (by simp) (fun _ _ _ _ h => w⁻¹.injective h) ?_).symm
  intro c hc
  exact ⟨w c, by simpa using hc, by simp⟩

/-- A permutation is determined by its inversions. -/
lemma pre_antisymm {u w : Perm (Fin n)} (h : Pre u w) (k : Pre w u) : u = w := by
  rw [pre_iff] at h k
  have lt (a b : Fin n) : u⁻¹ b < u⁻¹ a ↔ w⁻¹ b < w⁻¹ a := by
    rcases lt_trichotomy a b with c | rfl | c
    · exact ⟨h a b c, k a b c⟩
    · simp
    · have hu : u⁻¹ a ≠ u⁻¹ b := fun e => c.ne (u⁻¹.injective e).symm
      have hw : w⁻¹ a ≠ w⁻¹ b := fun e => c.ne (w⁻¹.injective e).symm
      constructor
      · intro q
        by_contra r
        exact q.not_gt (k b a c (lt_of_le_of_ne (not_lt.1 r) hw))
      · intro q
        by_contra r
        exact q.not_gt (h b a c (lt_of_le_of_ne (not_lt.1 r) hu))
  have : u⁻¹ = w⁻¹ := Equiv.ext fun a => Fin.ext (by rw [value, value]; simp only [lt])
  exact inv_injective this

lemma pre_refl (u : Perm (Fin n)) : Pre u u := (pre_iff _ _).2 fun _ _ _ h => h
lemma pre_trans {u v w : Perm (Fin n)} (h : Pre u v) (k : Pre v w) : Pre u w :=
  (pre_iff _ _).2 fun a b ab q => (pre_iff _ _).1 k a b ab ((pre_iff _ _).1 h a b ab q)
lemma one_pre (w : Perm (Fin n)) : Pre 1 w :=
  (pre_iff _ _).2 fun a b ab q => absurd ab (by simpa using q.not_gt)
lemma pre_w0 (w : Perm (Fin n)) : Pre w (w0 n) :=
  (pre_iff _ _).2 fun a b ab _ => by
    change Fin.rev b < Fin.rev a
    exact Fin.rev_lt_rev.2 ab

@[simp] lemma ell_one : ell (1 : Perm (Fin n)) = 0 := by
  have := one_pre (1 : Perm (Fin n)); unfold Pre at this; simp at this; exact this

/-! ### Step 2: two generators -/

/-- `Inv(sᵢ)` consists of the pair `i, i+1`. -/
lemma s_pre (i : Fin (n - 1)) (w : Perm (Fin n)) : Pre (s i) w ↔ w⁻¹ (hi i) < w⁻¹ (lo i) := by
  rw [pre_iff]
  constructor
  · intro h; exact h _ _ (lo_lt_hi i) (by simp [lo_lt_hi])
  · intro h a b ab k
    rw [s_inv, s_lt i ab] at k
    rw [k.1, k.2]; exact h

lemma ell_s (i : Fin (n - 1)) : ell (s i) = 1 := by
  have : Inv (s i) = {(lo i, hi i)} := by
    ext ⟨a, b⟩
    rw [mem_Inv, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, k⟩; rwa [s_inv, s_lt i h] at k
    · rintro ⟨rfl, rfl⟩; exact ⟨lo_lt_hi i, by simp [lo_lt_hi]⟩
  rw [ell, this, card_singleton]

lemma pre_mul_s (i : Fin (n - 1)) (u : Perm (Fin n)) : Pre u (u * s i) ↔ u (lo i) < u (hi i) := by
  rw [pre_iff]
  constructor
  · intro h
    by_contra k
    have ne : u (hi i) ≠ u (lo i) := fun e => (lo_lt_hi i).ne (u.injective e).symm
    have := h _ _ (lt_of_le_of_ne (not_lt.1 k) ne) (by simp [lo_lt_hi])
    simp only [mul_inv_rev, s_inv, Perm.mul_apply, inv_ap, s_lo, s_hi] at this
    exact absurd this (lo_lt_hi i).not_gt
  · intro h a b ab k
    simp only [mul_inv_rev, s_inv, Perm.mul_apply]
    by_contra q
    have ne : s i (u⁻¹ b) ≠ s i (u⁻¹ a) := fun e => k.ne ((s i).injective e)
    obtain ⟨h1, h2⟩ := (s_lt i k).1 (lt_of_le_of_ne (not_lt.1 q) ne.symm)
    rw [← h1, ← h2, ap_inv, ap_inv] at h
    exact ab.not_gt h

/-- Part (b), first claim. -/
lemma dl_pre {i j : Fin (n - 1)} {w : Perm (Fin n)} (h : Pre (s i) w) (k : Pre (s j) w) :
    Pre (dl i j) w := by
  rw [s_pre] at h k
  exact (pre_iff _ _).2 fun a b ab q =>
    dl_inv i j ab q (fun x y => w⁻¹ y < w⁻¹ x) (fun _ _ _ h k => k.trans h) h k

/-- Part (b), second claim. -/
lemma pre_mul_dl {i j : Fin (n - 1)} {u : Perm (Fin n)} (h : Pre u (u * s i))
    (k : Pre u (u * s j)) : Pre u (u * dl i j) := by
  rw [pre_mul_s] at h k
  refine (pre_iff _ _).2 fun a b ab q => ?_
  simp only [mul_inv_rev, Perm.mul_apply]
  by_contra r
  have ne : (dl i j)⁻¹ (u⁻¹ b) ≠ (dl i j)⁻¹ (u⁻¹ a) := fun e => q.ne ((dl i j)⁻¹.injective e)
  have := dl_inv i j q (lt_of_le_of_ne (not_lt.1 r) ne.symm) (fun x y => u x < u y)
    (fun _ _ _ h k => h.trans k) h k
  rw [ap_inv, ap_inv] at this
  exact ab.not_gt this

lemma s_pre_dl (i j : Fin (n - 1)) : Pre (s i) (dl i j) := (s_pre _ _).2 (dl_lo i j)
lemma s_pre_dl' (i j : Fin (n - 1)) : Pre (s j) (dl i j) := dl_comm j i ▸ s_pre_dl j i

/-! ### Step 3: least upper bounds -/

/-- Lengths along `u ⪯ ux ⪯ uy`. -/
lemma pre_shift {u x y : Perm (Fin n)} (h : Pre u (u * y)) :
    Pre x y ↔ Pre u (u * x) ∧ Pre (u * x) (u * y) := by
  unfold Pre at *
  simp only [inv_mul_cancel_left, mul_inv_rev, mul_assoc] at *
  have h1 := ell_mul_le u x
  have h2 := ell_mul_le x (x⁻¹ * y)
  have h3 := ell_mul_le (u * x) (x⁻¹ * y)
  rw [mul_inv_cancel_left] at h2
  rw [mul_assoc, mul_inv_cancel_left] at h3
  omega

/-- A permutation different from `1` has a prefix `sᵢ`. -/
lemma exists_s_pre {w : Perm (Fin n)} (h : w ≠ 1) : ∃ i, Pre (s i) w := by
  by_contra k
  push Not at k
  refine h (pre_antisymm ((pre_iff _ _).2 fun a b ab q => ?_) (one_pre w))
  exfalso
  have adj (c : ℕ) (hc : c + 1 < n) : w⁻¹ ⟨c, by omega⟩ < w⁻¹ ⟨c + 1, hc⟩ := by
    have := k ⟨c, by omega⟩
    rw [s_pre, not_lt] at this
    refine lt_of_le_of_ne this fun e' => ?_
    have := congrArg Fin.val (w⁻¹.injective e')
    simp at this
  have mono : ∀ d (a b : Fin n), b.val = a.val + 1 + d → w⁻¹ a < w⁻¹ b := by
    intro d
    induction d with
    | zero =>
      intro a b e
      obtain ⟨b, hb⟩ := b
      simp only at e; subst e
      exact adj _ hb
    | succ d ih =>
      intro a b e
      obtain ⟨b, hb⟩ := b
      simp only at e; subst e
      exact (ih a ⟨a.val + 1 + d, by omega⟩ rfl).trans (adj _ hb)
  exact q.not_gt (mono (b.val - a.val - 1) a b (by have := Fin.lt_def.1 ab; omega))

/-- If `u ≺ z` then `u ≺ usᵢ ⪯ z` for some `i`. -/
lemma exists_between {u z : Perm (Fin n)} (h : Pre u z) (ne : u ≠ z) :
    ∃ i, Pre u (u * s i) ∧ Pre (u * s i) z := by
  obtain ⟨i, hi⟩ := exists_s_pre (w := u⁻¹ * z) fun e => ne (inv_mul_eq_one.1 e)
  have := (pre_shift (u := u) (y := u⁻¹ * z) (by rwa [mul_inv_cancel_left])).1 hi
  rw [mul_inv_cancel_left] at this
  exact ⟨i, this⟩

lemma ne_mul_s (u : Perm (Fin n)) (i : Fin (n - 1)) : u ≠ u * s i := by
  intro e
  have e : s i = 1 := by simpa using e
  have h1 := ell_s i
  rw [e, ell_one] at h1
  omega

/-- A finite set of permutations that contains `1`, is closed under prefixes, and contains `uΔᵢⱼ`
with `usᵢ` and `usⱼ`, has a greatest element. -/
lemma greatest_perm (A : Set (Perm (Fin n))) (one : 1 ∈ A) (down : ∀ u w, w ∈ A → Pre u w → u ∈ A)
    (h : ∀ u i j, Pre u (u * s i) → Pre u (u * s j) → u * s i ∈ A → u * s j ∈ A →
      u * dl i j ∈ A) : ∃ g ∈ A, ∀ a ∈ A, Pre a g := by
  refine Greatest.greatestIn Pre pre_refl (fun _ _ _ => pre_trans) (fun _ _ => pre_antisymm) A
    A.toFinite 1 one (fun a _ => one_pre a) ?_
  intro u _ c hc d hd ⟨uc, ne, cov⟩ ⟨ud, ne', cov'⟩
  obtain ⟨i, h1, h2⟩ := exists_between uc ne
  obtain ⟨j, h3, h4⟩ := exists_between ud ne'
  have e1 := (cov _ (down _ _ hc h2) h1 h2).resolve_left (ne_mul_s u i).symm
  have e2 := (cov' _ (down _ _ hd h4) h3 h4).resolve_left (ne_mul_s u j).symm
  subst e1; subst e2
  have hu := pre_mul_dl h1 h3
  exact ⟨u * dl i j, h u i j h1 h3 hc hd, ((pre_shift hu).1 (s_pre_dl i j)).2,
    ((pre_shift hu).1 (s_pre_dl' i j)).2⟩

/-- `z` is the least upper bound of `v` and `v'`. -/
def IsJoin (v v' z : Perm (Fin n)) : Prop :=
  Pre v z ∧ Pre v' z ∧ ∀ y, Pre v y → Pre v' y → Pre z y

lemma exists_join (v v' : Perm (Fin n)) : ∃ z, IsJoin v v' z := by
  let A : Set (Perm (Fin n)) := {u | ∀ z, Pre v z → Pre v' z → Pre u z}
  obtain ⟨g, hg, top⟩ := greatest_perm A (fun z _ _ => one_pre z)
    (fun u w hw uw z h k => pre_trans uw (hw z h k)) (fun u i j ui uj hi hj z h k => by
      have hu : Pre u (u * (u⁻¹ * z)) := by
        rw [mul_inv_cancel_left]; exact pre_trans ui (hi z h k)
      have h1 := (pre_shift (x := s i) hu).2 ⟨ui, by rw [mul_inv_cancel_left]; exact hi z h k⟩
      have h2 := (pre_shift (x := s j) hu).2 ⟨uj, by rw [mul_inv_cancel_left]; exact hj z h k⟩
      have := ((pre_shift hu).1 (dl_pre h1 h2)).2
      rwa [mul_inv_cancel_left] at this)
  exact ⟨g, top v fun z h _ => h, top v' fun z _ h => h, hg⟩

lemma join_unique {v v' z y : Perm (Fin n)} (h : IsJoin v v' z) (k : IsJoin v v' y) : z = y :=
  pre_antisymm (h.2.2 y k.1 k.2.1) (k.2.2 z h.1 h.2.1)

/-! ### Step 4: multiplication by a generator -/

lemma pre_s_mul {i : Fin (n - 1)} {v : Perm (Fin n)} (h : ¬ Pre (s i) v) : Pre (s i) (s i * v) := by
  rw [s_pre] at *
  simp only [mul_inv_rev, s_inv, Perm.mul_apply, s_lo, s_hi]
  exact lt_of_le_of_ne (not_lt.1 h) fun e => (lo_lt_hi i).ne (v⁻¹.injective e)

lemma not_pre_s_mul {i : Fin (n - 1)} {v : Perm (Fin n)} (h : Pre (s i) v) :
    ¬ Pre (s i) (s i * v) := by
  rw [s_pre] at *
  simp only [mul_inv_rev, s_inv, Perm.mul_apply, s_lo, s_hi]
  exact h.not_gt

/-- `v ↦ sᵢv` respects the order in both directions. -/
lemma s_mul_pre {i : Fin (n - 1)} {v w : Perm (Fin n)} (h : ¬ Pre (s i) v) (k : ¬ Pre (s i) w) :
    Pre v w ↔ Pre (s i * v) (s i * w) := by
  rw [pre_shift (pre_s_mul k), and_iff_right (pre_s_mul h)]

/-- Part (c), the second claim. -/
lemma join_s {i : Fin (n - 1)} {v v' z : Perm (Fin n)} (h : ¬ Pre (s i) v) (h' : ¬ Pre (s i) v')
    (hz : IsJoin v v' z) : ¬ Pre (s i) z ∧ IsJoin (s i * v) (s i * v') (s i * z) := by
  obtain ⟨t, ht⟩ := exists_join (s i * v) (s i * v')
  have st : Pre (s i) t := pre_trans (pre_s_mul h) ht.1
  obtain ⟨y, rfl⟩ : ∃ y, t = s i * y := ⟨s i * t, by rw [← mul_assoc, s_sq, one_mul]⟩
  have sy : ¬ Pre (s i) y := by
    have := not_pre_s_mul st
    rwa [← mul_assoc, s_sq, one_mul] at this
  have zy : Pre z y := hz.2.2 y ((s_mul_pre h sy).2 ht.1) ((s_mul_pre h' sy).2 ht.2.1)
  have sz : ¬ Pre (s i) z := fun q => sy (pre_trans q zy)
  have := ht.2.2 (s i * z) ((s_mul_pre h sz).1 hz.1) ((s_mul_pre h' sz).1 hz.2.1)
  have e : y = z := pre_antisymm ((s_mul_pre sy sz).2 this) zy
  exact ⟨sz, e ▸ ht⟩

/-! ### Step 5: the braid of a permutation -/

/-- The first `i` such that `sᵢ` is a prefix of `w`. -/
def descent (w : Perm (Fin n)) : Option (Fin (n - 1)) :=
  (List.finRange (n - 1)).find? fun i => w⁻¹ (hi i) < w⁻¹ (lo i)

/-- A word of at most `k` letters for `w`: take away prefixes `sᵢ` one after the other. -/
def redAux : ℕ → Perm (Fin n) → List (Fin (n - 1))
  | 0, _ => []
  | k + 1, w => match descent w with
    | none => []
    | some i => i :: redAux k (s i * w)

/-- A reduced word for `w`. It is computed, not chosen. -/
def redWord (w : Perm (Fin n)) : List (Fin (n - 1)) := redAux (ell w) w

lemma ell_s_mul {i : Fin (n - 1)} {w : Perm (Fin n)} (h : Pre (s i) w) :
    ell w = ell (s i * w) + 1 := by
  have h : ell w = ell (s i) + ell ((s i)⁻¹ * w) := h
  rw [ell_s, s_inv] at h; omega

lemma ell_eq_zero {w : Perm (Fin n)} (h : ell w = 0) : w = 1 := by
  by_contra k
  obtain ⟨i, hi⟩ := exists_s_pre k
  have := ell_s_mul hi; omega

lemma redAux_spec (k : ℕ) (w : Perm (Fin n)) (h : ell w = k) :
    pw (redAux k w) = w ∧ (redAux k w).length = k := by
  induction k generalizing w with
  | zero => exact ⟨(ell_eq_zero h).symm, rfl⟩
  | succ k ih =>
    unfold redAux
    split
    · next e =>
      exfalso
      have ne : w ≠ 1 := by rintro rfl; simp at h
      obtain ⟨i, hi⟩ := exists_s_pre ne
      rw [s_pre] at hi
      have := List.find?_eq_none.1 e i (List.mem_finRange i)
      simp only [decide_eq_true_eq] at this
      exact this hi
    · next i e =>
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      have hl := ell_s_mul ((s_pre i w).2 this)
      obtain ⟨h1, h2⟩ := ih (s i * w) (by omega)
      exact ⟨by rw [pw_cons, h1, ← mul_assoc, s_sq, one_mul], by simp [h2]⟩

@[simp] lemma pw_redWord (w : Perm (Fin n)) : pw (redWord w) = w := (redAux_spec _ w rfl).1
@[simp] lemma length_redWord (w : Perm (Fin n)) : (redWord w).length = ell w :=
  (redAux_spec _ w rfl).2

lemma ell_pw_le (l : List (Fin (n - 1))) : ell (pw l) ≤ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := ell_mul_le (s i) (pw l)
    rw [ell_s] at this
    simp only [pw_cons, List.length_cons]; omega

lemma reduced_tail {i : Fin (n - 1)} {l : List (Fin (n - 1))}
    (h : (i :: l).length = ell (pw (i :: l))) : l.length = ell (pw l) ∧ Pre (s i) (pw (i :: l)) := by
  have h1 := ell_pw_le l
  have h2 := ell_mul_le (s i) (pw l)
  rw [ell_s] at h2
  simp only [pw_cons, List.length_cons] at h ⊢
  refine ⟨by omega, ?_⟩
  unfold Pre
  rw [ell_s, s_inv, ← mul_assoc, s_sq, one_mul]; omega

/-- The word of `Δᵢⱼ` that begins with `i`. -/
def dlTail (i j : Fin (n - 1)) : List (Fin (n - 1)) :=
  if i = j then [] else if i.val + 1 = j.val ∨ j.val + 1 = i.val then [j, i] else [j]

lemma pw_dlTail (i j : Fin (n - 1)) : pw (i :: dlTail i j) = dl i j := by
  unfold dlTail dl; split_ifs <;> simp [mul_assoc]

/-- The two words of `Δᵢⱼ` have the same product in `B_n⁺`: these are Artin's relations. -/
lemma word_dlTail (i j : Fin (n - 1)) : word (i :: dlTail i j) = word (j :: dlTail j i) := by
  unfold dlTail
  by_cases e : i = j
  · subst e; rfl
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    split_ifs with c d d
    · rcases c with c | c
      · simpa [mul_assoc] using pσ_near i j c
      · simpa [mul_assoc] using (pσ_near j i c).symm
    · omega
    · omega
    · rcases lt_or_gt_of_ne ne with c | c
      · simpa using pσ_far i j (by omega)
      · simpa using (pσ_far j i (by omega)).symm

lemma ell_dl (i j : Fin (n - 1)) : (i :: dlTail i j).length = ell (dl i j) := by
  have le : ell (dl i j) ≤ (i :: dlTail i j).length := pw_dlTail i j ▸ ell_pw_le _
  refine le_antisymm ?_ le
  have h1 : ell (dl i j) = ell (s i * dl i j) + 1 := ell_s_mul (s_pre_dl i j)
  by_cases e : i = j
  · subst e; simp [dlTail]; omega
  have h2 : s i * dl i j = pw (dlTail i j) := by
    rw [← pw_dlTail, pw_cons, ← mul_assoc, s_sq, one_mul]
  have hj := s_pre_dl' i j
  rw [s_pre] at hj
  have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
  unfold dlTail at *
  rw [ite_eq_right e] at *
  split_ifs at * with c
  · -- the product `sⱼsᵢ` has length two
    have : Pre (s j) (s j * s i) := pre_s_mul (by
      rw [s_pre, s_inv, Fin.lt_def, s_val, s_val, lo_val, hi_val]; split_ifs <;> omega)
    have := ell_s_mul this
    rw [← mul_assoc, s_sq, one_mul, ell_s] at this
    rw [h1, h2]; simp [this]
  · rw [h1, h2]; simp [ell_s]

/-- Two reduced words for one permutation have the same product in `B_n⁺`. This is Matsumoto's theorem
for the symmetric group, proved directly from part (b). -/
lemma word_eq_of_reduced : ∀ (N : ℕ) (a b : List (Fin (n - 1))), a.length = N → pw a = pw b →
    a.length = ell (pw a) → b.length = ell (pw b) → word a = word b := by
  intro N
  induction N with
  | zero =>
    intro a b ha e ra rb
    have hb : b.length = 0 := by rw [rb, ← e, ← ra, ha]
    rw [List.length_eq_zero_iff.1 ha, List.length_eq_zero_iff.1 hb]
  | succ N ih =>
    intro a b ha e ra rb
    have hb : b.length = N + 1 := by rw [rb, ← e, ← ra, ha]
    obtain ⟨i, a, rfl⟩ := List.exists_cons_of_length_eq_add_one ha
    obtain ⟨j, b, rfl⟩ := List.exists_cons_of_length_eq_add_one hb
    obtain ⟨ra', pi⟩ := reduced_tail ra
    obtain ⟨rb', pj⟩ := reduced_tail rb
    set w := pw (i :: a) with hw
    have pd : ell w = ell (dl i j) + ell ((dl i j)⁻¹ * w) := dl_pre pi (e ▸ pj)
    let c := redWord ((dl i j)⁻¹ * w)
    have first (i j) (hd : dl i j * pw c = w) (hl : ell w = ell (dl i j) + c.length) (a)
        (ha : (i :: a).length = N + 1) (hw : w = pw (i :: a)) (ra : a.length = ell (pw a))
        (rl : ell w = N + 1) : word (i :: a) = word (i :: dlTail i j ++ c) := by
      have e1 : pw (dlTail i j ++ c) = pw a := by
        rw [← pw_dlTail, hw] at hd
        simpa [mul_assoc] using hd
      have hd' := ell_dl i j
      simp only [List.length_cons] at ha hd'
      have := ih a (dlTail i j ++ c) (by omega) e1.symm ra (by
        rw [e1, ← ra, List.length_append]; omega)
      rw [word_cons, this, List.cons_append, word_cons]
    have hc : dl i j * pw c = w := by simp [c]
    have lc : ell w = ell (dl i j) + c.length := by simp [c, pd]
    rw [first i j hc lc a ha hw ra' (by rw [← ra, ha]),
      first j i (dl_comm i j ▸ hc) (dl_comm i j ▸ lc) b hb e rb' (by rw [← ra, ha]),
      word_append, word_append, word_dlTail]

/-- The permutation braid `r(w)`: the product in `B_n⁺` of a reduced word for `w`. -/
def r (w : Perm (Fin n)) : Positive n := word (redWord w)

lemma r_pw {l : List (Fin (n - 1))} (h : l.length = ell (pw l)) : r (pw l) = word l :=
  word_eq_of_reduced _ _ _ rfl (by simp) (by simp) h

@[simp] lemma len_r (w : Perm (Fin n)) : len (r w) = ell w := by simp [r]
@[simp] lemma pp_r (w : Perm (Fin n)) : pp n (r w) = w := by simp [r]
@[simp] lemma r_one : r (1 : Perm (Fin n)) = 1 := by
  have := r_pw (n := n) (l := []) (by simp)
  simpa using this
@[simp] lemma r_s (i : Fin (n - 1)) : r (s i) = pσ i := by
  have := r_pw (n := n) (l := [i]) (by simp [ell_s])
  simpa using this
lemma r_mul {u v : Perm (Fin n)} (h : ell (u * v) = ell u + ell v) : r (u * v) = r u * r v := by
  have := r_pw (n := n) (l := redWord u ++ redWord v) (by simp [h])
  simpa [r] using this
lemma r_pre {u w : Perm (Fin n)} (h : Pre u w) : r w = r u * r (u⁻¹ * w) := by
  have := r_mul (u := u) (v := u⁻¹ * w) (by rwa [mul_inv_cancel_left])
  rwa [mul_inv_cancel_left] at this

/-- `grp.braids.simple.proof`. Part (a): `u ⪯ w` holds exactly if `Inv(u) ⊆ Inv(w)`, this is a partial
order, `1` is the least and `w₀` the greatest element. Part (b): both claims on `Δᵢⱼ`. Part (c): least
upper bounds exist and are unique, and the rule for `sᵢ`. Part (d): the map `r` exists, is unique, and
`p(r(w)) = w`. -/
theorem simple (n : ℕ) :
    -- (a)
    ((∀ u w : Perm (Fin n), Pre u w ↔ Inv u ⊆ Inv w) ∧
      (∀ u : Perm (Fin n), Pre u u) ∧
      (∀ u v w : Perm (Fin n), Pre u v → Pre v w → Pre u w) ∧
      (∀ u w : Perm (Fin n), Pre u w → Pre w u → u = w) ∧
      (∀ w : Perm (Fin n), Pre 1 w) ∧ (∀ w : Perm (Fin n), Pre w (w0 n)) ∧
      ∀ a : Fin n, (w0 n a).val = n - 1 - a.val) ∧
    -- (b)
    ((∀ (i j : Fin (n - 1)) (w : Perm (Fin n)), i ≠ j → Pre (s i) w → Pre (s j) w →
        Pre (dl i j) w) ∧
      ∀ (i j : Fin (n - 1)) (u : Perm (Fin n)), i ≠ j → Pre u (u * s i) → Pre u (u * s j) →
        Pre u (u * dl i j)) ∧
    -- (c)
    ((∀ v v' : Perm (Fin n), ∃! z, IsJoin v v' z) ∧
      ∀ (i : Fin (n - 1)) (v v' z : Perm (Fin n)), ¬ Pre (s i) v → ¬ Pre (s i) v' →
        IsJoin v v' z → ¬ Pre (s i) z ∧ IsJoin (s i * v) (s i * v') (s i * z)) ∧
    -- (d)
    ∃ r : Perm (Fin n) → Positive n,
      (r 1 = 1 ∧ (∀ i, r (s i) = pσ i) ∧
        ∀ u v, ell (u * v) = ell u + ell v → r (u * v) = r u * r v) ∧
      (∀ r' : Perm (Fin n) → Positive n, (r' 1 = 1 ∧ (∀ i, r' (s i) = pσ i) ∧
        ∀ u v, ell (u * v) = ell u + ell v → r' (u * v) = r' u * r' v) → r' = r) ∧
      ∀ w, p n (toBraid n (r w)) = w := by
  refine ⟨⟨pre_iff_subset, pre_refl, fun _ _ _ => pre_trans, fun _ _ => pre_antisymm, one_pre, pre_w0,
      fun a => ?_⟩, ⟨fun _ _ _ _ => dl_pre, fun _ _ _ _ => pre_mul_dl⟩,
    ⟨fun v v' => ?_, fun _ _ _ _ => join_s⟩, r, ⟨r_one, r_s, fun _ _ => r_mul⟩, ?_, pp_r⟩
  · change (Fin.rev a).val = _
    rw [Fin.val_rev]; omega
  · obtain ⟨z, hz⟩ := exists_join v v'
    exact ⟨z, hz, fun y hy => join_unique hy hz⟩
  · rintro r' ⟨h1, hs, hm⟩
    have key : ∀ k (w : Perm (Fin n)), ell w = k → r' w = r w := by
      intro k
      induction k with
      | zero => intro w hw; rw [ell_eq_zero hw, h1, r_one]
      | succ k ih =>
        intro w hw
        obtain ⟨i, hi⟩ := exists_s_pre (w := w) (by rintro rfl; simp at hw)
        have hl := ell_s_mul hi
        have e : w = s i * (s i * w) := by rw [← mul_assoc, s_sq, one_mul]
        have add : ell (s i * (s i * w)) = ell (s i) + ell (s i * w) := by
          rw [← e, ell_s]; omega
        rw [e, hm _ _ add, r_mul add, hs, r_s, ih _ (by omega)]
    exact funext fun w => key _ w rfl

end Arche.Lessons.Braids.Simple
