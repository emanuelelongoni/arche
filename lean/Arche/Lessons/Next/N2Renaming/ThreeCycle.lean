import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-! # Four uses of one permutation give a 3-cycle, and `A_n` is simple

Certificates for `grp.renaming.three-cycle.proof` and `grp.renaming.simple-by-two-commutators`.
Mathlib's theorem that the alternating groups are simple is not used. -/

namespace Arche.Lessons.Next.N2Renaming.ThreeCycle

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The 3-cycle `(a b c)`. -/
def cyc (a b c : α) : Perm α := swap a c * swap a b

theorem cyc_1 {a b c : α} (ab : a ≠ b) (bc : b ≠ c) : cyc a b c a = b := by
  simp [cyc, swap_apply_of_ne_of_ne ab.symm bc]

theorem cyc_2 {a b c : α} : cyc a b c b = c := by simp [cyc]

theorem cyc_3 {a b c : α} (ac : a ≠ c) (bc : b ≠ c) : cyc a b c c = a := by
  simp [cyc, swap_apply_of_ne_of_ne ac.symm bc.symm]

theorem cyc_other {a b c z : α} (a' : z ≠ a) (b' : z ≠ b) (c' : z ≠ c) : cyc a b c z = z := by
  simp [cyc, swap_apply_of_ne_of_ne a' b', swap_apply_of_ne_of_ne a' c']

/-- `grp.permutations.conjugation-relabels` for a 3-cycle. -/
theorem cyc_conj (x : Perm α) (a b c : α) : x * cyc a b c * x⁻¹ = cyc (x a) (x b) (x c) := by
  have h (u v : α) : x * swap u v * x⁻¹ = swap (x u) (x v) := by
    rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]
  calc x * cyc a b c * x⁻¹ = (x * swap a c * x⁻¹) * (x * swap a b * x⁻¹) := by unfold cyc; group
    _ = _ := by rw [h, h]; rfl

variable [Fintype α]

theorem cyc_isThreeCycle {a b c : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (cyc a b c).IsThreeCycle := isThreeCycle_swap_mul_swap_same ac ab bc.symm

/-- A use of `x`: one of the permutations `g x g⁻¹` and `g x⁻¹ g⁻¹` with an even `g`. -/
def IsUse (x u : Perm α) : Prop :=
  ∃ g ∈ alternatingGroup α, u = g * x * g⁻¹ ∨ u = g * x⁻¹ * g⁻¹

/-- `p` is a product of at most `k` uses of `x`. -/
def Uses (x : Perm α) (k : ℕ) (p : Perm α) : Prop :=
  ∃ l : List (Perm α), l.length ≤ k ∧ (∀ u ∈ l, IsUse x u) ∧ l.prod = p

theorem Uses.mul {x p q : Perm α} {j k : ℕ} (hp : Uses x j p) (hq : Uses x k q) :
    Uses x (j + k) (p * q) := by
  obtain ⟨l, hl, ul, rfl⟩ := hp
  obtain ⟨m, hm, um, rfl⟩ := hq
  refine ⟨l ++ m, by rw [List.length_append]; omega, fun u hu => ?_, List.prod_append⟩
  exact (List.mem_append.1 hu).elim (ul u) (um u)

theorem Uses.mono {x p : Perm α} {j k : ℕ} (hp : Uses x j p) (h : j ≤ k) : Uses x k p :=
  hp.imp fun _ hl => ⟨hl.1.trans h, hl.2⟩

/-- Conjugating a product of uses by an even permutation gives a product of as many uses. -/
theorem Uses.conj {x p : Perm α} {k : ℕ} (hp : Uses x k p) {h : Perm α}
    (hh : h ∈ alternatingGroup α) : Uses x k (h * p * h⁻¹) := by
  obtain ⟨l, hl, ul, rfl⟩ := hp
  refine ⟨l.map (MulAut.conj h), by simpa using hl, fun u hu => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    obtain ⟨g, hg, e | e⟩ := ul v hv
    · exact ⟨h * g, mul_mem hh hg, .inl (by rw [e, MulAut.conj_apply]; group)⟩
    · exact ⟨h * g, mul_mem hh hg, .inr (by rw [e, MulAut.conj_apply]; group)⟩
  · rw [← map_list_prod, MulAut.conj_apply]

/-- The inverse of a product of uses is a product of as many uses. -/
theorem Uses.inv {x p : Perm α} {k : ℕ} (hp : Uses x k p) : Uses x k p⁻¹ := by
  obtain ⟨l, hl, ul, rfl⟩ := hp
  refine ⟨(l.map fun u => u⁻¹).reverse, by simpa using hl, fun u hu => ?_,
    (List.prod_inv_reverse l).symm⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hu)
  obtain ⟨g, hg, e | e⟩ := ul v hv
  · exact ⟨g, hg, .inr (by rw [e]; group)⟩
  · exact ⟨g, hg, .inl (by rw [e]; group)⟩

/-- Step 1: two uses with a product `w ≠ e` that moves at most five points. -/
theorem five_points (h4 : 4 ≤ Fintype.card α) {x : Perm α} (hx : x ≠ 1) :
    ∃ w, Uses x 2 w ∧ w ≠ 1 ∧ ∃ Y : Finset α, Y.card ≤ 5 ∧ ∀ z ∉ Y, w z = z := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ a := by
    by_contra h
    exact hx (Equiv.ext fun a => not_not.1 fun e => h ⟨a, e⟩)
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, x a, x (x a)} : Finset α) := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun c _ => h c : Finset.univ ⊆ ({a, x a, x (x a)} : Finset α))
    have := Finset.card_le_three (a := a) (b := x a) (c := x (x a))
    rw [Finset.card_univ] at *
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨ca, cb, cxb⟩ : c ≠ a ∧ c ≠ x a ∧ c ≠ x (x a) := hc
  set b := x a with hb
  let g := cyc a b c
  have hg : g ∈ alternatingGroup α :=
    (cyc_isThreeCycle ha.symm ca.symm cb.symm).mem_alternatingGroup
  -- the relabelled cycle
  have relabel : x * g * x⁻¹ = cyc b (x b) (x c) := cyc_conj x a b c
  have second : g * x * g⁻¹ * x⁻¹ = g * (cyc b (x b) (x c))⁻¹ := by rw [← relabel]; group
  refine ⟨g * x * g⁻¹ * x⁻¹, ?_, fun e => ?_, {a, b, c, x b, x c}, Finset.card_le_five,
    fun z hz => ?_⟩
  · have one : Uses x 1 (g * x * g⁻¹) := ⟨[g * x * g⁻¹], le_rfl, by simpa using ⟨g, hg, .inl rfl⟩, by simp⟩
    have two : Uses x 1 x⁻¹ := ⟨[x⁻¹], le_rfl,
      fun u hu => ⟨1, one_mem _, .inr (by simp [List.mem_singleton.1 hu])⟩, by simp⟩
    exact one.mul two
  · -- `g` sends `b` to `c`, the relabelled cycle sends `b` to `x b`
    have same : g = cyc b (x b) (x c) := by rwa [second, mul_inv_eq_one] at e
    have v := congrArg (fun p : Perm α => p b) same
    have hbx : b ≠ x b := fun e => ha.symm (x.injective e)
    simp only [g, cyc_2, cyc_1 hbx (x.injective.ne cb.symm)] at v
    exact cxb v
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨za, zb, zc, zxb, zxc⟩ := hz
    rw [second, Perm.mul_apply, inv_eq_iff_eq.2 (cyc_other zb zxb zxc).symm]
    exact cyc_other za zb zc

/-- Step 2, the three shapes: an even permutation `≠ e` that moves at most five points. -/
theorem shapes {w : Perm α} (even : w ∈ alternatingGroup α) (hw : w ≠ 1) {Y : Finset α}
    (hY : Y.card ≤ 5) (fix : ∀ z ∉ Y, w z = z) :
    w.IsThreeCycle ∨
    (∃ p q r s, [p, q, r, s].Nodup ∧ w = swap p q * swap r s) ∨
    ∃ p q r s t, [p, q, r, s, t].Nodup ∧ w p = q ∧ w q = r ∧ w r = s ∧ w s = t ∧ w t = p ∧
      ∀ z ∉ ({p, q, r, s, t} : Finset α), w z = z := by
  have size : w.supportFinset.card ≤ 5 := (Finset.card_le_card fun z hz => by
    by_contra h; exact mem_supportFinset_iff.1 hz (fix z h)).trans hY
  have sum := w.sum_cycleType
  have low : ∀ n ∈ w.cycleType, 2 ≤ n := fun n => two_le_of_mem_cycleType
  have few := Multiset.card_nsmul_le_sum low
  have pos := card_cycleType_pos.2 hw
  have par : Even (w.cycleType.sum + w.cycleType.card) := by
    have := mem_alternatingGroup.1 even
    rw [sign_of_cycleType] at this
    by_contra odd
    rw [(Nat.not_even_iff_odd.1 odd).neg_one_pow] at this
    exact absurd this (by decide)
  rw [smul_eq_mul] at few
  have cases : w.cycleType.card = 1 ∨ w.cycleType.card = 2 := by omega
  rcases cases with one | two
  · obtain ⟨n, hn⟩ := Multiset.card_eq_one.1 one
    rw [hn] at sum par
    simp only [Multiset.sum_singleton, Multiset.card_singleton] at sum par
    have := low n (by simp [hn])
    obtain rfl | rfl : n = 3 ∨ n = 5 := by obtain ⟨k, hk⟩ := par; omega
    · exact .inl hn
    · -- one cycle of length five
      right; right
      have cycle : w.IsCycle := card_cycleType_eq_one.1 one
      have ord : orderOf w = 5 := by rw [cycle.orderOf, ← sum]
      obtain ⟨p, hp, -⟩ := cycle
      have cycle : w.IsCycle := card_cycleType_eq_one.1 one
      have move (k : ℕ) (h0 : 0 < k) (h5 : k < 5) : (w ^ k) p ≠ p := fun e => by
        have := orderOf_dvd_of_pow_eq_one ((cycle.pow_eq_one_iff' hp).2 e)
        rw [ord] at this
        exact absurd (Nat.le_of_dvd h0 this) (by omega)
      have m2 : w (w p) ≠ p := move 2 (by omega) (by omega)
      have m3 : w (w (w p)) ≠ p := move 3 (by omega) (by omega)
      have m4 : w (w (w (w p))) ≠ p := move 4 (by omega) (by omega)
      have m5 : w (w (w (w (w p)))) = p := by
        have : (w ^ 5) p = p := by rw [← ord, pow_orderOf_eq_one]; rfl
        exact this
      have nodup : [p, w p, w (w p), w (w (w p)), w (w (w (w p)))].Nodup := by
        simp [w.injective.eq_iff, hp.symm, m2.symm, m3.symm, m4.symm]
      refine ⟨p, w p, w (w p), w (w (w p)), w (w (w (w p))), nodup, rfl, rfl, rfl, rfl, m5,
        fun z hz => ?_⟩
      have all : ({p, w p, w (w p), w (w (w p)), w (w (w (w p)))} : Finset α) =
          w.supportFinset := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;>
            simp [mem_supportFinset_iff, w.injective.eq_iff, hp]
        · rw [← sum]
          exact (List.toFinset_card_of_nodup nodup).symm.le.trans (by simp)
      rw [all, mem_supportFinset_iff, not_not] at hz
      exact hz
  · -- two exchanges
    right; left
    obtain ⟨m, n, hmn⟩ := Multiset.card_eq_two.1 two
    rw [hmn] at sum par
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.card_cons, Multiset.card_singleton] at sum par
    have := low m (by simp [hmn])
    have := low n (by simp [hmn])
    obtain ⟨rfl, rfl⟩ : m = 2 ∧ n = 2 := by obtain ⟨k, hk⟩ := par; omega
    have sq (z : α) : w (w z) = z := by
      have ord : orderOf w = 2 := by rw [← lcm_cycleType, hmn]; decide
      have : (w ^ 2) z = z := by rw [← ord, pow_orderOf_eq_one]; rfl
      exact this
    obtain ⟨p, hp⟩ : ∃ p, w p ≠ p := by
      by_contra h
      exact hw (Equiv.ext fun a => not_not.1 fun e => h ⟨a, e⟩)
    obtain ⟨r, hr, out⟩ : ∃ r ∈ w.supportFinset, r ∉ ({p, w p} : Finset α) :=
      Finset.exists_mem_notMem_of_card_lt_card (Finset.card_le_two.trans_lt (by omega))
    rw [mem_supportFinset_iff] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
    obtain ⟨rp, rq⟩ : r ≠ p ∧ r ≠ w p := out
    have sp : w r ≠ p := fun e => rq (by rw [← e, sq])
    have nodup : [p, w p, r, w r].Nodup := by
      simp [w.injective.eq_iff, hp.symm, rp.symm, rq.symm, sp.symm, hr.symm]
    refine ⟨p, w p, r, w r, nodup, Equiv.ext fun z => ?_⟩
    have all : ({p, w p, r, w r} : Finset α) = w.supportFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp [mem_supportFinset_iff, w.injective.eq_iff, hp, hr]
      · rw [← sum]
        exact (List.toFinset_card_of_nodup nodup).symm.le.trans (by simp)
    rw [Perm.mul_apply]
    by_cases hz : z ∈ ({p, w p, r, w r} : Finset α)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [swap_apply_of_ne_of_ne rp.symm sp.symm, swap_apply_left]
      · rw [swap_apply_of_ne_of_ne rq.symm (w.injective.ne rp.symm), swap_apply_right, sq]
      · rw [swap_apply_left, swap_apply_of_ne_of_ne sp (w.injective.ne rp)]
      · rw [swap_apply_right, swap_apply_of_ne_of_ne rp rq, sq]
    · have f : w z = z := by rw [all, mem_supportFinset_iff, not_not] at hz; exact hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [swap_apply_of_ne_of_ne hz.2.2.1 hz.2.2.2, swap_apply_of_ne_of_ne hz.1 hz.2.1, f]

omit [Fintype α] in
/-- Step 2, the second case: `(q f)(r s) (p q)(r s) = (q f)(p q) = (p f q)`. -/
theorem second_case {p q r s f : α} (h : [p, q, r, s].Nodup) (hf : f ∉ ({p, q, r, s} : Finset α)) :
    cyc p q f * (swap p q * swap r s) * (cyc p q f)⁻¹ * (swap p q * swap r s)⁻¹ = cyc p f q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, Finset.mem_insert, Finset.mem_singleton] at h hf
  obtain ⟨⟨pq, pr, ps⟩, ⟨qr, qs⟩, rs⟩ := h
  obtain ⟨fp, fq, fr, fs⟩ := hf
  have carry (u v : α) : cyc p q f * swap u v * (cyc p q f)⁻¹ =
      swap (cyc p q f u) (cyc p q f v) := by
    rw [mul_swap_eq_swap_mul, mul_inv_cancel_right]
  have conj : cyc p q f * (swap p q * swap r s) * (cyc p q f)⁻¹ = swap q f * swap r s := by
    calc _ = (cyc p q f * swap p q * (cyc p q f)⁻¹) * (cyc p q f * swap r s * (cyc p q f)⁻¹) := by
          group
      _ = _ := by
          rw [carry, carry, cyc_1 pq (Ne.symm fq), cyc_2, cyc_other (Ne.symm pr) (Ne.symm qr)
            (Ne.symm fr), cyc_other (Ne.symm ps) (Ne.symm qs) (Ne.symm fs)]
  calc _ = swap q f * swap p q := by
        rw [conj, mul_inv_rev, swap_inv, swap_inv, mul_assoc, ← mul_assoc (swap r s),
          swap_mul_self, one_mul]
    _ = cyc p f q := by
        ext z
        simp only [cyc, mul_apply, swap_apply_def]
        grind

omit [Fintype α] in
/-- Step 2, the third case: with `h = (p q r)` one gets `h w h⁻¹ = (q r p s t)` and
`h w h⁻¹ w⁻¹ = (p q s)`. -/
theorem third_case {w : Perm α} {p q r s t : α} (h : [p, q, r, s, t].Nodup) (hp : w p = q)
    (hq : w q = r) (hr : w r = s) (hs : w s = t) (ht : w t = p)
    (out : ∀ z ∉ ({p, q, r, s, t} : Finset α), w z = z) :
    cyc p q r * w * (cyc p q r)⁻¹ * w⁻¹ = cyc p q s := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true] at h
  obtain ⟨⟨pq, pr, ps, pt⟩, ⟨qr, qs, qt⟩, ⟨rs, rt⟩, st⟩ := h
  set k := cyc p q r with hk
  have kp : k p = q := cyc_1 pq qr
  have kq : k q = r := cyc_2
  have kr : k r = p := cyc_3 pr qr
  have ks : k s = s := cyc_other (Ne.symm ps) (Ne.symm qs) (Ne.symm rs)
  have kt : k t = t := cyc_other (Ne.symm pt) (Ne.symm qt) (Ne.symm rt)
  -- the conjugate is `(q r p s t)`
  have val {u v : α} (e : w u = v) : (k * w * k⁻¹) (k u) = k v := by simp [mul_apply, e]
  have c1 : (k * w * k⁻¹) q = r := by have := val hp; rwa [kp, kq] at this
  have c2 : (k * w * k⁻¹) r = p := by have := val hq; rwa [kq, kr] at this
  have c3 : (k * w * k⁻¹) p = s := by have := val hr; rwa [kr, ks] at this
  have c4 : (k * w * k⁻¹) s = t := by have := val hs; rwa [ks, kt] at this
  have c5 : (k * w * k⁻¹) t = q := by have := val ht; rwa [kt, kp] at this
  rw [mul_inv_eq_iff_eq_mul]
  ext z
  rw [mul_apply (cyc p q s)]
  by_cases hz : z ∈ ({p, q, r, s, t} : Finset α)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · rw [c3, hp, cyc_2]
    · rw [c1, hq, cyc_other (Ne.symm pr) (Ne.symm qr) rs]
    · rw [c2, hr, cyc_3 ps qs]
    · rw [c4, hs, cyc_other (Ne.symm pt) (Ne.symm qt) (Ne.symm st)]
    · rw [c5, ht, cyc_1 pq qs]
  · have wz := out z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have kz : k z = z := cyc_other hz.1 hz.2.1 hz.2.2.1
    have := val wz
    rw [kz] at this
    rw [this, wz, cyc_other hz.1 hz.2.1 hz.2.2.2.1]

theorem even_of_uses {x p : Perm α} (hx : x ∈ alternatingGroup α) {k : ℕ} (h : Uses x k p) :
    p ∈ alternatingGroup α := by
  obtain ⟨l, -, ul, rfl⟩ := h
  refine Subgroup.list_prod_mem _ fun u hu => ?_
  obtain ⟨g, hg, rfl | rfl⟩ := ul u hu
  · exact mul_mem (mul_mem hg hx) (inv_mem hg)
  · exact mul_mem (mul_mem hg (inv_mem hx)) (inv_mem hg)

/-- Step 2, part (a): at most four uses of `x` give a 3-cycle. -/
theorem part_a (h5 : 5 ≤ Fintype.card α) {x : Perm α} (hx : x ∈ alternatingGroup α)
    (ne : x ≠ 1) : ∃ c : Perm α, c.IsThreeCycle ∧ Uses x 4 c := by
  obtain ⟨w, use, w1, Y, hY, fix⟩ := five_points (by omega) ne
  have again {h : Perm α} (hh : h ∈ alternatingGroup α) : Uses x 4 (h * w * h⁻¹ * w⁻¹) :=
    (use.conj hh).mul use.inv
  rcases shapes (even_of_uses hx use) w1 hY fix with three | ⟨p, q, r, s, nodup, rfl⟩ |
    ⟨p, q, r, s, t, nodup, hp, hq, hr, hs, ht, out⟩
  · exact ⟨w, three, use.mono (by omega)⟩
  · obtain ⟨f, -, hf⟩ : ∃ f ∈ (Finset.univ : Finset α), f ∉ ({p, q, r, s} : Finset α) :=
      Finset.exists_mem_notMem_of_card_lt_card
        (Finset.card_le_four.trans_lt (by rw [Finset.card_univ]; omega))
    have eq := second_case nodup hf
    simp only [List.nodup_cons, List.mem_cons, not_or, Finset.mem_insert,
      Finset.mem_singleton] at nodup hf
    refine ⟨cyc p f q, cyc_isThreeCycle (Ne.symm hf.1) nodup.1.1 hf.2.1, ?_⟩
    rw [← eq]
    exact again (cyc_isThreeCycle nodup.1.1 (Ne.symm hf.1) (Ne.symm hf.2.1)).mem_alternatingGroup
  · have eq := third_case nodup hp hq hr hs ht out
    simp only [List.nodup_cons, List.mem_cons, not_or] at nodup
    refine ⟨cyc p q s, cyc_isThreeCycle nodup.1.1 nodup.1.2.2.1 nodup.2.1.2.1, ?_⟩
    rw [← eq]
    exact again
      (cyc_isThreeCycle nodup.1.1 nodup.1.2.1 nodup.2.1.1).mem_alternatingGroup

/-- The cited `grp.permutations.an-generated-by-3-cycles`, with its bound: an even permutation that
moves at most `m ≥ 2` points is a product of at most `m - 2` 3-cycles. -/
theorem few_three_cycles (m : ℕ) : ∀ g ∈ alternatingGroup α, g.supportFinset.card ≤ m + 2 →
    ∃ l : List (Perm α), l.length ≤ m ∧ (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = g := by
  induction m with
  | zero =>
    intro g hg size
    refine ⟨[], le_rfl, by simp, ?_⟩
    by_contra ne
    have two : g.supportFinset.card = 2 :=
      le_antisymm size (two_le_card_supportFinset_of_ne_one (Ne.symm ne))
    have odd := (card_supportFinset_eq_two.1 two).sign_eq
    rw [mem_alternatingGroup.1 hg] at odd
    exact absurd odd (by decide)
  | succ m ih =>
    intro g hg size
    by_cases small : g.supportFinset.card ≤ m + 2
    · obtain ⟨l, hl, h⟩ := ih g hg small
      exact ⟨l, by omega, h⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∈ g.supportFinset := Finset.card_pos.1 (by omega)
    obtain ⟨c, hc, out⟩ : ∃ c ∈ g.supportFinset, c ∉ ({a, g a} : Finset α) :=
      Finset.exists_mem_notMem_of_card_lt_card (Finset.card_le_two.trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
    have ga := mem_supportFinset_iff.1 ha
    have three := cyc_isThreeCycle ga.symm (Ne.symm out.1) (Ne.symm out.2)
    have fa : ((cyc a (g a) c)⁻¹ * g) a = a := by
      rw [mul_apply, inv_eq_iff_eq, cyc_1 ga.symm (Ne.symm out.2)]
    have sub : ((cyc a (g a) c)⁻¹ * g).supportFinset ⊆ g.supportFinset.erase a := by
      intro z hz
      rw [mem_supportFinset_iff] at hz
      have za : z ≠ a := fun e => hz (e ▸ fa)
      refine Finset.mem_erase.2 ⟨za, mem_supportFinset_iff.2 fun e => hz ?_⟩
      rw [mul_apply, e, inv_eq_iff_eq, cyc_other za (fun e' => ga (g.injective (by rw [e'] at e; exact e)))]
      exact fun e' => mem_supportFinset_iff.1 hc (e' ▸ e)
    have card := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem ha] at card
    obtain ⟨l, hl, cycles, prod⟩ :=
      ih _ (mul_mem (inv_mem three.mem_alternatingGroup) hg) (by omega)
    refine ⟨cyc a (g a) c :: l, by simpa using hl, ?_, by rw [List.prod_cons, prod]; group⟩
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact three
    · exact cycles d hd

/-- Step 3, part (b): every even permutation is a product of at most `4 (n - 2)` uses of `x`. -/
theorem part_b (h5 : 5 ≤ Fintype.card α) {x : Perm α} (hx : x ∈ alternatingGroup α)
    (ne : x ≠ 1) {y : Perm α} (hy : y ∈ alternatingGroup α) :
    Uses x (4 * (Fintype.card α - 2)) y := by
  obtain ⟨c, three, use⟩ := part_a h5 hx ne
  obtain ⟨l, hl, cycles, rfl⟩ := few_three_cycles (Fintype.card α - 2) y hy
    ((Finset.card_le_univ _).trans (by omega))
  have each : ∀ d : Perm α, d.IsThreeCycle → Uses x 4 d := fun d hd => by
    -- `grp.permutations.three-cycles-conjugate-in-an`
    obtain ⟨k, hk⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj
      (by rwa [Nat.card_eq_fintype_card]) (σ := ⟨c, three.mem_alternatingGroup⟩)
      (τ := ⟨d, hd.mem_alternatingGroup⟩) three hd)
    have : k.val * c * k.val⁻¹ = d := congrArg Subtype.val hk
    exact this ▸ use.conj k.property
  have total : Uses x (4 * l.length) l.prod := by
    clear hl hy
    induction l with
    | nil => exact ⟨[], by simp, by simp, rfl⟩
    | cons d l ih =>
      rw [List.prod_cons, List.length_cons, show 4 * (l.length + 1) = 4 + 4 * l.length by ring]
      exact (each d (cycles d (by simp))).mul (ih fun e he => cycles e (by simp [he]))
  exact total.mono (by omega)

/-- `x = (1 2)(3 4)⋯(99 100)`, on the points `0, …, 99`. -/
def pairs : Perm (Fin 100) where
  toFun i := if i.val % 2 = 0 then i + 1 else i - 1
  invFun i := if i.val % 2 = 0 then i + 1 else i - 1
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- `grp.renaming.three-cycle.proof`: both parts of `grp.renaming.three-cycle`, and its example. The
points `1, …, 100` of the example are `0, …, 99` here. -/
theorem three_cycle :
    (∀ n : ℕ, 5 ≤ n → ∀ x ∈ alternatingGroup (Fin n), x ≠ 1 →
      (∃ c : Perm (Fin n), c.IsThreeCycle ∧ Uses x 4 c) ∧
      ∀ y ∈ alternatingGroup (Fin n), Uses x (4 * (n - 2)) y) ∧
    (∀ i, pairs i ≠ i) ∧
    (let g : Perm (Fin 100) := cyc 0 1 2
     let h : Perm (Fin 100) := cyc 0 2 4
     let w := g * pairs * g⁻¹ * pairs⁻¹
     w = swap 0 2 * swap 1 3 ∧ h * w * h⁻¹ * w⁻¹ = cyc 0 4 2) := by
  refine ⟨fun n hn x hx ne => ?_, by decide +kernel, ?_⟩
  · have card : 5 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
    refine ⟨part_a card hx ne, fun y hy => ?_⟩
    have := part_b card hx ne hy
    rwa [Fintype.card_fin] at this
  · have first : (cyc 0 1 2 : Perm (Fin 100)) * pairs * (cyc 0 1 2)⁻¹ * pairs⁻¹ =
        swap 0 2 * swap 1 3 := Equiv.ext (by decide +kernel)
    refine ⟨first, ?_⟩
    rw [first]
    exact Equiv.ext (by decide +kernel)

/-- `grp.renaming.simple-by-two-commutators`: for `n ≥ 5` the group `A_n` is simple. -/
theorem simple_by_two_commutators (n : ℕ) (hn : 5 ≤ n) : IsSimpleGroup (alternatingGroup (Fin n)) := by
  -- Step 1: it contains `(1 2 3)`
  have three : (cyc ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ : Perm (Fin n)).IsThreeCycle :=
    cyc_isThreeCycle (by simp) (by simp) (by simp)
  have : Nontrivial (alternatingGroup (Fin n)) :=
    ⟨⟨⟨_, three.mem_alternatingGroup⟩, 1, fun e => three.ne_one (congrArg Subtype.val e)⟩⟩
  -- Step 2: a normal subgroup with an element `x ≠ e` contains all products of uses of `x`
  refine ⟨fun N normal => or_iff_not_imp_left.2 fun nontrivial => ?_⟩
  obtain ⟨x, xN, ne⟩ := N.bot_or_exists_ne_one.resolve_left nontrivial
  refine (Subgroup.eq_top_iff' N).2 fun y => ?_
  obtain ⟨l, -, uses, prod⟩ := (three_cycle.1 n hn x x.property
    fun e => ne (Subtype.ext e)).2 y y.property
  have inside : ∀ u ∈ l, u ∈ N.map (alternatingGroup (Fin n)).subtype := fun u hu => by
    obtain ⟨g, hg, rfl | rfl⟩ := uses u hu
    · exact ⟨⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹, normal.conj_mem x xN ⟨g, hg⟩, rfl⟩
    · exact ⟨⟨g, hg⟩ * x⁻¹ * ⟨g, hg⟩⁻¹, normal.conj_mem _ (inv_mem xN) ⟨g, hg⟩, rfl⟩
  obtain ⟨z, zN, hz⟩ := Subgroup.list_prod_mem _ inside
  rwa [show y = z from Subtype.ext (prod.symm.trans hz.symm)]

end Arche.Lessons.Next.N2Renaming.ThreeCycle
