import Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners


namespace Arche.Lessons.Astra.ZooDihedralGroups1.Vertices

open Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners Real Equiv
variable {n : ℕ} [NeZero n]

theorem chord (j k : ZMod n) :
    dist (corner n j) (corner n k) = 2 * sin (π * (k-j).val / n) := by
  rw [dist_corner, ZMod.toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : ((k-j).val : ℝ) < n := by exact_mod_cast ZMod.val_lt _
  rw [show 2 * π * ((k-j).val / (n : ℝ)) / 2 = π * (k-j).val / n by ring]
  exact abs_of_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
    (by positivity) ((div_le_iff₀ hn).mpr (mul_le_mul_of_nonneg_left h.le pi_pos.le))))

theorem adjacent (hn : 3 ≤ n) (g : Dih n) (x : ZMod n) :
    cornerMap n g (x+1) = cornerMap n g x + 1 ∨
    cornerMap n g (x+1) = cornerMap n g x - 1 := by
  let m := (cornerMap n g (x+1) - cornerMap n g x).val
  have d : dist (corner n (cornerMap n g x)) (corner n (cornerMap n g (x+1))) =
      dist (corner n x) (corner n (x+1)) := by
    rw [cornerMap_spec, cornerMap_spec]
    exact (g : ℂ ≃ᵢ ℂ).isometry.dist_eq _ _
  have : Fact (1 < n) := ⟨by omega⟩
  rw [chord, chord, add_sub_cancel_left, ZMod.val_one, Nat.cast_one, mul_one] at d
  have e : sin (π * m / n) = sin (π / n) := by linarith
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have lt : (m:ℝ) < n := by exact_mod_cast ZMod.val_lt _
  have base : π / n ∈ Set.Icc (-(π/2)) (π/2) :=
    ⟨by linarith [pi_pos, show 0 < π / n by positivity],
      by rw [div_le_iff₀ np]; nlinarith [pi_pos]⟩
  have lo : 0 ≤ π * m / n := by positivity
  have hi : π * m / n ≤ π := (div_le_iff₀ np).mpr (mul_le_mul_of_nonneg_left lt.le pi_pos.le)
  have cast : (m : ZMod n) = cornerMap n g (x+1) - cornerMap n g x := ZMod.natCast_zmod_val _
  by_cases h : π * m / n ≤ π/2
  · have eq := strictMonoOn_sin.injOn ⟨by linarith [pi_pos], h⟩ base e
    have hm : m = 1 := by
      field_simp at eq
      exact_mod_cast eq
    rw [hm, Nat.cast_one] at cast
    left
    linear_combination -cast
  · have eq := strictMonoOn_sin.injOn (x₁ := π - π*m/n)
      ⟨by linarith [pi_pos], by linarith⟩ base ((sin_pi_sub _).trans e)
    have hm : n = m + 1 := by
      field_simp at eq
      exact_mod_cast (show (n:ℝ) = m + 1 by linarith)
    have hz : (m : ZMod n) + 1 = 0 := by
      rw [← Nat.cast_add_one, ← hm, ZMod.natCast_self]
    right
    linear_combination hz - cast

theorem affine (hn : 3 ≤ n) (g : Dih n) :
    ∀ x, cornerMap n g x = (cornerMap n g 1 - cornerMap n g 0) * x + cornerMap n g 0 := by
  let p := cornerMap n g
  have step (x : ZMod n) : p (x+1+1) = 2 * p (x+1) - p x := by
    have ne : p (x+1+1) ≠ p x := p.injective.ne (by
      intro h
      exact (small_ne hn).2 (by linear_combination h))
    change cornerMap n g _ ≠ cornerMap n g _ at ne
    unfold p
    rcases adjacent hn g x with h|h <;> rcases adjacent hn g (x+1) with k|k <;>
      rw [k,h] <;> first | ring1 | exfalso; apply ne; rw [k,h]; ring
  have aux (i : ℕ) : p i = (p 1 - p 0) * i + p 0 := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more i a b =>
      push_cast at b ⊢
      rw [← one_add_one_eq_two, ← add_assoc, step, b, a]
      ring
  intro x
  simpa only [ZMod.natCast_zmod_val] using aux x.val


noncomputable def realise (p : Bool × ZMod n) : Dih n :=
  if p.1 then rot n ^ p.2.val else rot n ^ p.2.val * refl n

theorem action (p : Bool × ZMod n) (x : ZMod n) :
    cornerMap n (realise p) x = (if p.1 then x else -x) + p.2 := by
  cases p with
  | mk s k =>
    cases s <;> simp [-map_pow, realise, map_mul, Perm.mul_apply, cornerMap_refl, cornerMap_rot_pow]

theorem determined (hn : 3 ≤ n) (g h : Dih n) (a : cornerMap n g 0 = cornerMap n h 0)
    (b : cornerMap n g 1 = cornerMap n h 1) : g = h := by
  apply cornerMap_injective hn
  ext x
  rw [affine hn g, affine hn h, a, b]

theorem covers (hn : 3 ≤ n) (g : Dih n) : ∃ p, realise p = g := by
  rcases adjacent hn g 0 with h|h <;> rw [zero_add] at h
  · exact ⟨(true, cornerMap n g 0), determined hn _ _ (by simp [action])
      (by simp [action, h, add_comm])⟩
  · exact ⟨(false, cornerMap n g 0), determined hn _ _ (by simp [action])
      (by simp [action, h, sub_eq_add_neg, add_comm])⟩


theorem count (hn : 3 ≤ n) :
    (∀ k ε : ZMod n, ε = 1 ∨ ε = -1 → ∃! g : Dih n,
      cornerMap n g 0 = k ∧ cornerMap n g 1 = k + ε) ∧
    (∀ g : Dih n, ∃ k ε : ZMod n, (ε = 1 ∨ ε = -1) ∧
      cornerMap n g 0 = k ∧ cornerMap n g 1 = k + ε) ∧
    Nat.card (Dih n) = 2 * n := by
  refine ⟨?_, ?_, ?_⟩
  · intro k ε he
    have ex : ∃ g : Dih n, cornerMap n g 0 = k ∧ cornerMap n g 1 = k + ε := by
      rcases he with rfl|rfl
      · exact ⟨realise (true,k), by simp [action, add_comm]⟩
      · exact ⟨realise (false,k), by simp [action, add_comm]⟩
    obtain ⟨g,a,b⟩ := ex
    exact ⟨g, ⟨a,b⟩, fun h hh => determined hn _ _ (hh.1.trans a.symm) (hh.2.trans b.symm)⟩
  · intro g
    rcases adjacent hn g 0 with h|h <;> rw [zero_add] at h
    · exact ⟨_,1, Or.inl rfl,rfl,h⟩
    · exact ⟨_,-1, Or.inr rfl,rfl,by rw [h, sub_eq_add_neg]⟩
  · have inj : Function.Injective (realise (n := n)) := by
      rintro ⟨s,b⟩ ⟨t,c⟩ he
      have atx (x : ZMod n) := congrArg (fun g => cornerMap n g x) he
      have h := atx 0
      have k := atx 1
      cases s <;> cases t <;> simp [action] at h k ⊢ <;> subst c
      all_goals first | rfl | exact False.elim ((small_ne hn).2 (by first | linear_combination k | linear_combination -k))
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨inj,covers hn⟩), Nat.card_prod]
    simp [Nat.card_eq_fintype_card, ZMod.card]

theorem turns (i : ℤ) (x : ZMod n) : cornerMap n (rot n ^ i) x = x + i := by
  cases i with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using cornerMap_rot_pow m x
  | negSucc m =>
    rw [zpow_negSucc, map_inv]
    apply (cornerMap n (rot n ^ (m+1))).injective
    rw [show ∀ (f : Perm (ZMod n)), f (f⁻¹ x) = x from fun f => f.apply_symm_apply x, cornerMap_rot_pow]
    push_cast
    ring

def number (x : ZMod n) := x.val + 1


theorem labels (hn : 3 ≤ n) :
    Function.Injective (cornerMap n) ∧
    (∀ g x, corner n (cornerMap n g x) = (g : ℂ ≃ᵢ ℂ) (corner n x)) ∧
    (∀ f : Perm (ZMod n), f ∈ (cornerMap n).range ↔
      ∃ b ε : ZMod n, (ε = 1 ∨ ε = -1) ∧ ∀ x, f x = ε*x + b) ∧
    Nonempty (Dih n ≃* (cornerMap n).range) ∧ Nat.card (cornerMap n).range = 2*n ∧
    (∀ i : ℤ, ∀ x, cornerMap n (rot n ^ i) x = x + i ∧
      cornerMap n (refl n * rot n ^ i) x = -x - i) ∧
    (∀ x, cornerMap n (rot n) x = x + 1 ∧ cornerMap n (refl n) x = -x ∧
      number (cornerMap n (rot n) x) = (if number x = n then 1 else number x + 1) ∧
      number (cornerMap n (refl n) x) = (if number x = 1 then 1 else n+2-number x)) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n →
      (n+2-j = j ↔ n%2 = 0 ∧ j = n/2+1) ∧
      (j < n+2-j ↔ j ≤ (n+1)/2) ∧ n+2-(n+2-j) = j) ∧
    (Finset.Icc 2 ((n+1)/2)).card = (if n%2 = 0 then n/2-1 else (n-1)/2) ∧
    n+2-2 = n ∧ n+2-((n+1)/2) = (if n%2 = 0 then n/2+2 else (n+3)/2) := by
  let e := MonoidHom.ofInjective (cornerMap_injective hn)
  refine ⟨cornerMap_injective hn, cornerMap_spec, ?_, ⟨e⟩,
    (Nat.card_congr e.toEquiv).symm.trans (count hn).2.2, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro f
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨_,_,?_,affine hn g⟩
      rcases adjacent hn g 0 with h|h <;> rw [zero_add] at h
      · left; linear_combination h
      · right; linear_combination h
    · rintro ⟨b,ε,h,hf⟩
      rcases h with rfl|rfl
      · exact ⟨realise (true,b), by ext x; simp [action,hf]⟩
      · exact ⟨realise (false,b), by ext x; simp [action,hf]⟩
  · intro i x
    refine ⟨turns i x, ?_⟩
    rw [map_mul, Perm.mul_apply, turns, cornerMap_refl]
    ring
  · intro x
    have : Fact (1 < n) := ⟨by omega⟩
    refine ⟨cornerMap_rot x,cornerMap_refl x,?_,?_⟩
    · rw [cornerMap_rot, number, ZMod.val_add, ZMod.val_one]
      unfold number
      have := ZMod.val_lt x
      split
      · rename_i h; rw [h, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [cornerMap_refl]
      by_cases h : x = 0
      · simp [h,number]
      · have : NeZero x := ⟨h⟩
        have hx := ZMod.val_lt x
        have hz : x.val ≠ 0 := by simpa using h
        unfold number
        rw [ZMod.val_neg_of_ne_zero]
        split <;> omega
  · intros; omega
  · rw [Nat.card_Icc]; split <;> omega
  · split <;> omega

end Arche.Lessons.Astra.ZooDihedralGroups1.Vertices
