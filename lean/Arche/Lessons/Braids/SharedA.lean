import Arche.Lessons.Braids.Defs

/-! # Inversions, prefixes and lengths in the symmetric group

The definitions of `grp.braids.simple` for permutations of `Fin n`, and the elementary facts on
values of permutations that the proofs use. As in `Defs`, all indices are shifted by one. -/

namespace Arche.Lessons.Braids

variable {n : ℕ}

/-- `Inv(w)`: the pairs `a < b` with `w⁻¹(a) > w⁻¹(b)`. -/
def Inv (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => q.1 < q.2 ∧ w⁻¹ q.2 < w⁻¹ q.1

/-- `ℓ(w)`: the number of inversions. -/
def ell (w : Equiv.Perm (Fin n)) : ℕ := (Inv w).card

/-- `u ⪯ w`: `u` is a prefix of `w`. -/
def Pre (u w : Equiv.Perm (Fin n)) : Prop := ell w = ell u + ell (u⁻¹ * w)

instance (u w : Equiv.Perm (Fin n)) : Decidable (Pre u w) := inferInstanceAs (Decidable (_ = _))

/-- `w₀`, with `w₀(a) = n + 1 - a` for the strands `1, …, n`; for `Fin n` this is `a ↦ n - 1 - a`. -/
def w0 (n : ℕ) : Equiv.Perm (Fin n) := Fin.revPerm

/-- `Δᵢⱼ`: `sᵢsⱼ` if `|i-j| ≥ 2` and `sᵢsⱼsᵢ` if `|i-j| = 1`. The atom defines it only for `i ≠ j`; the
convention `Δᵢᵢ = sᵢ` lets some proofs treat two equal generators together with different ones. -/
def dl (i j : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  if i = j then s i else if i.val + 1 = j.val ∨ j.val + 1 = i.val then s i * s j * s i else s i * s j

lemma mem_Inv {w : Equiv.Perm (Fin n)} {a b : Fin n} :
    (a, b) ∈ Inv w ↔ a < b ∧ w⁻¹ b < w⁻¹ a := by simp [Inv]

lemma ap_inv (u : Equiv.Perm (Fin n)) (x : Fin n) : u (u⁻¹ x) = x := u.apply_symm_apply x
lemma inv_ap (u : Equiv.Perm (Fin n)) (x : Fin n) : u⁻¹ (u x) = x := u.symm_apply_apply x

lemma lo_lt_hi (i : Fin (n - 1)) : lo i < hi i := by simp [Fin.lt_def]

lemma s_val (i : Fin (n - 1)) (x : Fin n) :
    (s i x).val = if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  unfold s
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, lo_val, hi_val]
  split_ifs <;> simp

@[simp] lemma s_inv (i : Fin (n - 1)) : (s i)⁻¹ = s i := Equiv.swap_inv _ _
@[simp] lemma s_sq (i : Fin (n - 1)) : s i * s i = 1 := Equiv.swap_mul_self _ _
@[simp] lemma s_lo (i : Fin (n - 1)) : s i (lo i) = hi i := Equiv.swap_apply_left _ _
@[simp] lemma s_hi (i : Fin (n - 1)) : s i (hi i) = lo i := Equiv.swap_apply_right _ _

/-- `sᵢ` reverses the order of `i, i+1` and of no other pair. -/
lemma s_lt (i : Fin (n - 1)) {a b : Fin n} (h : a < b) :
    s i b < s i a ↔ a = lo i ∧ b = hi i := by
  simp only [Fin.lt_def, s_val, Fin.ext_iff, lo_val, hi_val] at *
  split_ifs <;> omega

lemma near_val (i j : Fin (n - 1)) (h : i.val + 1 = j.val) (x : Fin n) :
    ((s i * s j * s i) x).val =
      if x.val = i.val then i.val + 2 else if x.val = i.val + 2 then i.val else x.val := by
  simp only [Equiv.Perm.mul_apply]
  by_cases h0 : x.val = i.val
  · have h1 : (s i x).val = i.val + 1 := by simp [s_val, h0]
    have h2 : (s j (s i x)).val = i.val + 2 := by simp [s_val j, h1, ← h]
    simp [s_val i (s j _), h2, h0]
  by_cases h1 : x.val = i.val + 1
  · have h1' : (s i x).val = i.val := by simp [s_val, h1]
    have h2 : (s j (s i x)).val = i.val := by
      rw [s_val j, h1', ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [s_val i (s j _), h2, h1]
  have h1' : (s i x).val = x.val := by simp [s_val, h1, h0]
  by_cases h2 : x.val = i.val + 2
  · have h3 : (s j (s i x)).val = i.val + 1 := by simp [s_val j, h1', ← h, h2]
    simp [s_val i (s j _), h3, h2]
  · have h3 : (s j (s i x)).val = x.val := by
      rw [s_val j, h1', ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [s_val i (s j _), h3, h2, h1, h0]

lemma near_lt (i j : Fin (n - 1)) (h : i.val + 1 = j.val) {a b : Fin n} (ab : a < b) :
    (s i * s j * s i) b < (s i * s j * s i) a ↔
      (a = lo i ∧ b = hi i) ∨ (a = lo i ∧ b = hi j) ∨ (a = lo j ∧ b = hi j) := by
  simp only [Fin.lt_def, near_val i j h, Fin.ext_iff, lo_val, hi_val] at *
  split_ifs <;> omega

lemma far_lt (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) {a b : Fin n} (ab : a < b) :
    (s i * s j) b < (s i * s j) a ↔ (a = lo i ∧ b = hi i) ∨ (a = lo j ∧ b = hi j) := by
  simp only [Fin.lt_def, Equiv.Perm.mul_apply, s_val, Fin.ext_iff, lo_val, hi_val] at *
  split_ifs <;> omega

/-- The three forms of `Δᵢⱼ`, up to the exchange of `i` and `j`. -/
lemma dl_cases (i j : Fin (n - 1)) :
    (i = j ∧ dl i j = s i) ∨
    (i.val + 1 = j.val ∧ (dl i j)⁻¹ = s i * s j * s i) ∨
    (j.val + 1 = i.val ∧ (dl i j)⁻¹ = s j * s i * s j) ∨
    (i.val + 2 ≤ j.val ∧ (dl i j)⁻¹ = s i * s j) ∨
    (j.val + 2 ≤ i.val ∧ (dl i j)⁻¹ = s j * s i) := by
  unfold dl
  split_ifs with e c
  · exact Or.inl ⟨e, rfl⟩
  · rcases c with c | c
    · exact Or.inr (Or.inl ⟨c, by simp [mul_assoc]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, by rw [s_near j i c]; simp [mul_assoc]⟩))
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    rcases lt_or_gt_of_ne ne with d | d
    · have d : i.val + 2 ≤ j.val := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by rw [mul_inv_rev, s_inv, s_inv, s_far i j d]⟩)))
    · have d : j.val + 2 ≤ i.val := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, by simp⟩)))

/-- The pairs that `Δᵢⱼ` reverses: each transitive relation that holds for the pairs `i, i+1` and
`j, j+1` holds for all of them. -/
lemma dl_inv (i j : Fin (n - 1)) {a b : Fin n} (h : a < b) (k : (dl i j)⁻¹ b < (dl i j)⁻¹ a)
    (R : Fin n → Fin n → Prop) (tr : ∀ x y z, R x y → R y z → R x z)
    (hi' : R (lo i) (hi i)) (hj : R (lo j) (hi j)) : R a b := by
  rcases dl_cases i j with ⟨e, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> rw [d] at k
  · rw [s_inv, s_lt i h] at k
    rw [k.1, k.2]; exact hi'
  · have e1 : lo j = hi i := Fin.ext c.symm
    rcases (near_lt i j c h).1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hi', tr _ _ _ hi' (e1 ▸ hj), hj]
  · have e1 : lo i = hi j := Fin.ext c.symm
    rcases (near_lt j i c h).1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hj, tr _ _ _ hj (e1 ▸ hi'), hi']
  · rcases (far_lt i j c h).1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hi', hj]
  · rcases (far_lt j i c h).1 k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hj, hi']

/-- `Δᵢⱼ` reverses `i, i+1`. -/
lemma dl_lo (i j : Fin (n - 1)) : (dl i j)⁻¹ (hi i) < (dl i j)⁻¹ (lo i) := by
  rcases dl_cases i j with ⟨e, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> rw [d]
  · simp [lo_lt_hi]
  · exact (near_lt i j c (lo_lt_hi i)).2 (Or.inl ⟨rfl, rfl⟩)
  · exact (near_lt j i c (lo_lt_hi i)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact (far_lt i j c (lo_lt_hi i)).2 (Or.inl ⟨rfl, rfl⟩)
  · exact (far_lt j i c (lo_lt_hi i)).2 (Or.inr ⟨rfl, rfl⟩)

lemma dl_comm (i j : Fin (n - 1)) : dl i j = dl j i := by
  unfold dl
  by_cases e : i = j
  · subst e; rfl
  · have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    split_ifs with c d d
    · rcases c with c | c
      · exact s_near i j c
      · exact (s_near j i c).symm
    · omega
    · omega
    · rcases lt_or_gt_of_ne ne with c | c
      · exact s_far i j (by omega)
      · exact (s_far j i (by omega)).symm

/-- The permutation of a word. -/
def pw (l : List (Fin (n - 1))) : Equiv.Perm (Fin n) := (l.map s).prod

@[simp] lemma pw_nil : pw ([] : List (Fin (n - 1))) = 1 := rfl
@[simp] lemma pw_cons (i) (l : List (Fin (n - 1))) : pw (i :: l) = s i * pw l := by simp [pw]
@[simp] lemma pw_append (l k : List (Fin (n - 1))) : pw (l ++ k) = pw l * pw k := by simp [pw]

/-- The permutation of a positive braid. -/
def pp (n : ℕ) : Positive n →* Equiv.Perm (Fin n) := (p n).comp (toBraid n)

@[simp] lemma pp_pσ (i : Fin (n - 1)) : pp n (pσ i) = s i := by simp [pp]

@[simp] lemma pp_word (l : List (Fin (n - 1))) : pp n (word l) = pw l := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

end Arche.Lessons.Braids
