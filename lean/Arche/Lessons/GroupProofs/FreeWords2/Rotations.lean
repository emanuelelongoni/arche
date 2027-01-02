import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The rotations that fix a word form a subgroup of the integers, and the ways of writing the word
as a power are read off from its generator. Words are lists over any alphabet. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.Rotations

variable {A : Type*}

/-- The rotation of `c = y₁ ⋯ y_N` by the integer `k`: the word `y_{j+1} ⋯ y_N y₁ ⋯ y_j`, where
`0 ≤ j < N` and `j ≡ k` modulo `N`. -/
def rot (k : ℤ) (c : List A) : List A :=
  c.drop (k % c.length).toNat ++ c.take (k % c.length).toNat

/-- The word `t ^ m`: `m` copies of `t` side by side. -/
def pow (t : List A) (m : ℕ) : List A := (List.replicate m t).flatten

/-- The letter of `c` in the place `i`, the places being counted from `0` and read modulo `ℓ(c)`. -/
def place (c : List A) (i : ℤ) : Option A := c[(i % c.length).toNat]?

/-! ### Powers of words -/

theorem pow_succ (t : List A) (m : ℕ) : pow t (m + 1) = t ++ pow t m := by
  simp [pow, List.replicate_succ]

theorem pow_one (t : List A) : pow t 1 = t := by simp [pow]

theorem pow_add (t : List A) (m n : ℕ) : pow t (m + n) = pow t m ++ pow t n := by
  rw [pow, List.replicate_add, List.flatten_append]
  rfl

theorem length_pow (t : List A) (m : ℕ) : (pow t m).length = m * t.length := by simp [pow]

theorem pow_mul (t : List A) (i m : ℕ) : pow (pow t i) m = pow t (i * m) := by
  induction m with
  | zero => simp [pow]
  | succ m ih => rw [pow_succ, ih, Nat.mul_succ, Nat.add_comm, pow_add]

/-- The letters of `t ^ m` repeat with period `ℓ(t)`. -/
theorem getElem?_pow (t : List A) (m i : ℕ) (h : i < m * t.length) :
    (pow t m)[i]? = t[i % t.length]? := by
  induction m generalizing i with
  | zero => simp at h
  | succ m ih =>
    rw [pow_succ]
    by_cases hi : i < t.length
    · rw [List.getElem?_append_left hi, Nat.mod_eq_of_lt hi]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_mod_left]
      exact ih j (by rw [Nat.succ_mul] at h; omega)

/-! ### Rotations move the places -/

theorem length_rot (k : ℤ) (c : List A) : (rot k c).length = c.length := by
  simp only [rot, List.length_append, List.length_drop, List.length_take]
  omega

theorem toNat_lt {c : List A} (ne : c ≠ []) (k : ℤ) : (k % c.length).toNat < c.length := by
  have := List.length_pos_iff.mpr ne
  have h₁ := Int.emod_nonneg k (b := c.length) (by omega)
  have h₂ := Int.emod_lt_of_pos k (b := c.length) (by omega)
  omega

/-- The letter in place `i` of `rot k c` is the letter in place `i + k` of `c`. -/
theorem place_rot {c : List A} (ne : c ≠ []) (k i : ℤ) : place (rot k c) i = place c (i + k) := by
  have hN := List.length_pos_iff.mpr ne
  rw [place, place, length_rot, rot, ← List.rotate_eq_drop_append_take (toNat_lt ne k).le,
    List.getElem?_rotate (toNat_lt ne i)]
  congr 1
  have h₁ := Int.emod_nonneg i (b := c.length) (by omega)
  have h₂ := Int.emod_nonneg k (b := c.length) (by omega)
  have h₃ := Int.emod_nonneg (i + k) (b := c.length) (by omega)
  zify
  rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂, Int.toNat_of_nonneg h₃, ← Int.add_emod]

/-- A word is determined by its length and by the letters in its places. -/
theorem ext_place {c c' : List A} (l : c.length = c'.length) (h : ∀ i, place c i = place c' i) :
    c = c' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < c.length
  · have := h i
    rwa [place, place, ← l, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast] at this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem rot_ne {c : List A} (ne : c ≠ []) (k : ℤ) : rot k c ≠ [] := by
  rw [← List.length_pos_iff, length_rot]
  exact List.length_pos_iff.mpr ne

theorem rot_zero (c : List A) : rot 0 c = c := by simp [rot]

theorem rot_rot {c : List A} (ne : c ≠ []) (j k : ℤ) : rot j (rot k c) = rot (j + k) c :=
  ext_place (by simp only [length_rot]) fun i => by
    rw [place_rot (rot_ne ne k), place_rot ne, place_rot ne, Int.add_assoc]

theorem rot_length (c : List A) : rot c.length c = c := by simp [rot]

/-- Rotating `u v` by `ℓ(u)` gives `v u`. -/
theorem rot_append (u v : List A) : rot u.length (u ++ v) = v ++ u := by
  rcases eq_or_ne v [] with rfl | hv
  · simp [rot]
  have := List.length_pos_iff.mpr hv
  have e : ((u.length : ℤ) % (u ++ v).length).toNat = u.length := by
    rw [List.length_append, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [rot, e, List.drop_left, List.take_left]

/-- The set `P(c)` of the integers `k` with `rot k c = c`, as a subgroup of the integers. -/
def periods (c : List A) (ne : c ≠ []) : AddSubgroup ℤ where
  carrier := {k | rot k c = c}
  zero_mem' := rot_zero c
  add_mem' {j k} hj hk := by
    change rot (j + k) c = c
    rw [← rot_rot ne, show rot k c = c from hk, show rot j c = c from hj]
  neg_mem' {k} hk := by
    have h := rot_rot ne (-k) k
    rw [show rot k c = c from hk, neg_add_cancel, rot_zero] at h
    exact h

theorem mem_periods {c : List A} {ne : c ≠ []} {k : ℤ} : k ∈ periods c ne ↔ rot k c = c := Iff.rfl

/-- The generator `d` of `P(c)`. -/
theorem exists_generator (c : List A) (ne : c ≠ []) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∣ c.length ∧ ∀ k : ℤ, rot k c = c ↔ (d : ℤ) ∣ k := by
  obtain ⟨a, ha⟩ :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq (periods c ne)).mp inferInstance
  have key : ∀ k : ℤ, rot k c = c ↔ (a.natAbs : ℤ) ∣ k := fun k => by
    rw [← mem_periods (ne := ne), ← ha, Int.mem_zmultiples_iff,
      Int.natAbs_dvd]
  have dvd : a.natAbs ∣ c.length := Int.natCast_dvd_natCast.mp ((key _).mp (rot_length c))
  exact ⟨a.natAbs, Nat.pos_of_dvd_of_pos dvd (List.length_pos_iff.mpr ne), dvd, key⟩

/-- If `rot d c = c` and `d` divides `ℓ(c)`, then `c` is a power of its prefix of length `d`: each
letter equals the one in the place below `d` that is congruent to it. -/
theorem eq_pow {c : List A} (ne : c ≠ []) {d : ℕ} (hd : 1 ≤ d) (dvd : d ∣ c.length)
    (h : ∀ k : ℤ, (d : ℤ) ∣ k → rot k c = c) : c = pow (c.take d) (c.length / d) := by
  have hN := List.length_pos_iff.mpr ne
  have le := Nat.le_of_dvd hN dvd
  have lz : (c.take d).length = d := by rw [List.length_take]; omega
  have total : c.length / d * (c.take d).length = c.length := by rw [lz, Nat.div_mul_cancel dvd]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < c.length
  · rw [getElem?_pow _ _ _ (by rwa [total]), lz, List.getElem?_take_of_lt (Nat.mod_lt _ hd)]
    have hm : i % d < c.length := (Nat.mod_le i d).trans_lt hi
    -- compare the places `i % d` and `i = i % d + d (i / d)`
    have p := place_rot ne (d * (i / d) : ℕ) (i % d : ℕ)
    rw [h _ ⟨(i / d : ℕ), by push_cast; ring⟩, ← Nat.cast_add, Nat.mod_add_div, place, place,
      ← Int.natCast_emod, ← Int.natCast_emod, Int.toNat_natCast, Int.toNat_natCast,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at p
    exact p.symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [length_pow]; omega)]

/-- There are exactly `d` different rotations. -/
theorem card_rotations {c : List A} (ne : c ≠ []) {d : ℕ} (hd : 1 ≤ d)
    (key : ∀ k : ℤ, rot k c = c ↔ (d : ℤ) ∣ k) : (Set.range fun k : ℤ => rot k c).ncard = d := by
  have same : ∀ j k : ℤ, rot j c = rot k c ↔ (d : ℤ) ∣ j - k := fun j k => by
    rw [← key]
    constructor
    · intro h
      have := congrArg (rot (-k)) h
      rw [rot_rot ne, rot_rot ne, neg_add_cancel, rot_zero] at this
      rwa [sub_eq_neg_add]
    · intro h
      have := congrArg (rot k) h
      rwa [rot_rot ne, add_sub_cancel] at this
  have e : (Set.range fun k : ℤ => rot k c) =
      (fun i : ℕ => rot (i : ℤ) c) '' (Finset.range d : Set ℕ) := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      have h₁ := Int.emod_nonneg k (b := d) (by omega)
      have h₂ := Int.emod_lt_of_pos k (b := d) (by omega)
      refine ⟨(k % d).toNat, by simp; omega, (same _ _).mpr ?_⟩
      rw [Int.toNat_of_nonneg h₁]
      exact ⟨-(k / d), by linarith [Int.emod_add_mul_ediv k d]⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro i hi j hj h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have := Int.eq_zero_of_abs_lt_dvd ((same i j).mp h) (by rw [abs_lt]; omega)
  omega

/-- A prefix of `z ^ n` whose length is `i ℓ(z)` is `z ^ i`, and the rest is `z ^ (n - i)`. -/
theorem split_pow {z u v : List A} {n i : ℕ} (hz : z ≠ []) (h : u ++ v = pow z n)
    (l : u.length = i * z.length) : u = pow z i ∧ v = pow z (n - i) := by
  have hl := congrArg List.length h
  rw [List.length_append, length_pow, l] at hl
  have hi : i ≤ n := Nat.le_of_mul_le_mul_right (by omega) (List.length_pos_iff.mpr hz)
  rw [show n = i + (n - i) by omega, pow_add] at h
  have := List.append_inj h (by rw [l, length_pow])
  simpa using this

/-- Statement 3, read off from the generator `d` of the periods of `w w'`. -/
theorem commuting {w w' : List A} (h : w ++ w' = w' ++ w) :
    ∃ (t : List A) (i j : ℕ), w = pow t i ∧ w' = pow t j := by
  rcases eq_or_ne w [] with rfl | hw
  · exact ⟨w', 0, 1, by simp [pow], (pow_one w').symm⟩
  rcases eq_or_ne w' [] with rfl | _
  · exact ⟨w, 1, 0, (pow_one w).symm, by simp [pow]⟩
  have ne : w ++ w' ≠ [] := by simp [hw]
  obtain ⟨d, hd, dvd, key⟩ := exists_generator _ ne
  obtain ⟨i, hi⟩ := Int.natCast_dvd_natCast.mp ((key w.length).mp ((rot_append w w').trans h.symm))
  have lz : ((w ++ w').take d).length = d := by
    have := Nat.le_of_dvd (List.length_pos_iff.mpr ne) dvd
    rw [List.length_take]
    omega
  have := split_pow (i := i) (by rw [← List.length_pos_iff]; omega)
    (eq_pow ne hd dvd fun k => (key k).mpr) (by rw [lz, hi, Nat.mul_comm])
  exact ⟨_, _, _, this⟩

/-- `grp.free.rotations-of-a-word.proof-rotations-form-a-subgroup`. Let `c` be a non-empty word of
length `N`.

1. `rot 0 c = c` and `rot j (rot k c) = rot (j + k) c`. The integers `k` with `rot k c = c` form a
subgroup `P` of the integers that contains `N`, and `P` consists of the multiples of some `d ≥ 1` that
divides `N`. For this `d` and the prefix `z` of `c` of length `d`: `c = z ^ (N / d)`, and `c` has
exactly `d` different rotations.
2. For `m ≥ 1`: `c = t ^ m` iff `t = z ^ i` for some `i ≥ 1` with `i m = N / d`. So `z` is the shortest
word of which `c` is a power, and `z` is not `t ^ m` for any `m ≥ 2`.
3. If `w w' = w' w` as words, then `w` and `w'` are powers of one word. -/
theorem periods_of_a_word (A : Type*) :
    (∀ c : List A, c ≠ [] →
      (rot 0 c = c ∧ ∀ j k : ℤ, rot j (rot k c) = rot (j + k) c) ∧
      ∃ (P : AddSubgroup ℤ) (d : ℕ), (P : Set ℤ) = {k | rot k c = c} ∧ (c.length : ℤ) ∈ P ∧
        1 ≤ d ∧ d ∣ c.length ∧ P = AddSubgroup.zmultiples (d : ℤ) ∧
        c = pow (c.take d) (c.length / d) ∧ (Set.range fun k : ℤ => rot k c).ncard = d ∧
        (∀ (t : List A) (m : ℕ), 1 ≤ m →
          (c = pow t m ↔ ∃ i, 1 ≤ i ∧ i * m = c.length / d ∧ t = pow (c.take d) i)) ∧
        (∀ (t : List A) (m : ℕ), c = pow t m →
          (c.take d).length ≤ t.length ∧ (t.length = (c.take d).length → t = c.take d)) ∧
        ∀ (t : List A) (m : ℕ), 2 ≤ m → c.take d ≠ pow t m) ∧
    ∀ w w' : List A, w ++ w' = w' ++ w →
      ∃ (t : List A) (i j : ℕ), w = pow t i ∧ w' = pow t j := by
  refine ⟨fun c ne => ⟨⟨rot_zero c, rot_rot ne⟩, ?_⟩, fun _ _ => commuting⟩
  obtain ⟨d, hd, dvd, key⟩ := exists_generator c ne
  have hN := List.length_pos_iff.mpr ne
  have lz : (c.take d).length = d := by
    have := Nat.le_of_dvd hN dvd
    rw [List.length_take]
    omega
  have hc := eq_pow ne hd dvd fun k => (key k).mpr
  have hz : c.take d ≠ [] := by rw [← List.length_pos_iff]; omega
  have roots : ∀ (t : List A) (m : ℕ), 1 ≤ m →
      (c = pow t m ↔ ∃ i, 1 ≤ i ∧ i * m = c.length / d ∧ t = pow (c.take d) i) := by
    intro t m hm
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      -- rotating by the length of `t` moves the first copy of `t` to the end
      have r : rot t.length c = c := by
        have := rot_append t (pow t n)
        rwa [← pow_succ, show pow t n ++ t = pow t (n + 1) by rw [pow_add, pow_one], ← h] at this
      obtain ⟨i, hi⟩ := Int.natCast_dvd_natCast.mp ((key _).mp r)
      have len : c.length = (n + 1) * t.length := by rw [← length_pow, ← h]
      have im : i * (n + 1) = c.length / d := by
        rw [len, hi, show (n + 1) * (d * i) = d * (i * (n + 1)) by ring, Nat.mul_div_cancel_left _ hd]
      have ht : t = pow (c.take d) i := by
        refine (split_pow (v := pow t n) (n := c.length / d) hz ?_ (by rw [lz, hi, Nat.mul_comm])).1
        rw [← hc, ← pow_succ, ← h]
      refine ⟨i, Nat.pos_of_ne_zero ?_, im, ht⟩
      rintro rfl
      rw [hi] at len
      simp at len
      exact ne len
    · rintro ⟨i, -, im, rfl⟩
      rw [pow_mul, im]
      exact hc
  have shortest : ∀ (t : List A) (m : ℕ), c = pow t m →
      (c.take d).length ≤ t.length ∧ (t.length = (c.take d).length → t = c.take d) := by
    intro t m h
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; exact ne (by simpa [pow] using h))
    obtain ⟨i, hi, -, rfl⟩ := (roots t m hm).mp h
    rw [length_pow]
    refine ⟨Nat.le_mul_of_pos_left _ hi, fun e => ?_⟩
    have : i = 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < (c.take d).length) (by omega)
    rw [this, pow_one]
  refine ⟨periods c ne, d, rfl, rot_length c, hd, dvd, ?_, hc, card_rotations ne hd key, roots,
    shortest, fun t m hm h => ?_⟩
  · ext k
    rw [mem_periods, key, Int.mem_zmultiples_iff]
  · have l := (shortest t (m * (c.length / d)) (by rw [← pow_mul, ← h]; exact hc)).1
    have e := congrArg List.length h
    rw [length_pow] at e
    have : 2 * t.length ≤ m * t.length := Nat.mul_le_mul_right _ hm
    omega

end Arche.Lessons.GroupProofs.FreeWords2.Rotations
